import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s1797628 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 3211591) (lf 17314136068) (lf 17314136068)) (lf 10773348923201055662084) (lf 35738356146207) (lf 13208364209916567142438)) (node (node (lf 92919001325701) (lf 3441023) (lf 92919001325701) (lf 92919001325701)) (lf 163831125229612) (lf 125907571875973) (lf 69826438291503)) (node (node (lf 30238650343447) (lf 139654083887216) (lf 30238650343447) (lf 30238650343447)) (lf 106114751733905) (lf 7449731143) (lf 17114816731)) (node (lf 52231030431767) (lf 101717107974313) (lf 15101305051) (lf 3449251))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (lf 30239321546759) (lf 140200686117023) (lf 62129454243881)) (node (node (lf 918828891648401540) (lf 105563317338136) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218149) (lf 126457663250566) (lf 1144046262788145326)) (node (lf 1253401) (lf 11363464596172608667668) (lf 53331750412361) (lf 2089087)) (node (lf 18144022470673) (lf 12953526441) (lf 140202833862815) (lf 3473689))) (node (node (node (lf 13355786375) (lf 3391845) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 96718788228421268288241712) (lf 132506789388489)) (node (node (lf 7674566190327676371080) (lf 109962437656616) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702671) (lf 7969930299079227113608) (lf 141303419363505)) (node (lf 119309428007049) (lf 846776247694688404) (lf 123709085556937) (lf 70927023743041)) (node (lf 53330676293649) (lf 35738222026805) (lf 106390194929469984315408416) (lf 3424553))) (node (node (node (lf 22541666230281) (lf 3309935) (lf 22541666230281) (lf 22541666230281)) (lf 101716705222823) (lf 7121298999747529801888) (lf 132507057823949)) (node (node (lf 29138736029701) (lf 139650862661696) (lf 29138736029701) (lf 29138736029701)) (lf 35737416572945) (lf 7315496973) (lf 2023655)) (node (lf 981886983952621714) (lf 9076653869361651925142) (lf 6510288921) (lf 17248821441)) (node (lf 123708011454621) (lf 12953559221) (lf 59930162274341) (lf 3522869)))) (node (node (node (node (lf 9798992004) (lf 3408201) (lf 9798992004) (lf 9798992004)) (lf 99517145063557) (lf 69823216705591) (lf 131407143297191)) (node (node (lf 110511187435657) (lf 83572547584016) (lf 110511187435657) (lf 110511187435657)) (lf 12483674284) (lf 125358017388676) (lf 140203907735783)) (node (lf 1252030385236402182) (lf 7084346957107568115856) (lf 14027448519) (lf 17249034461)) (node (lf 122606352326807) (lf 106115288719513) (lf 123709890863261) (lf 3383707))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (lf 56628540137479) (lf 105015642808479) (lf 57731139051561)) (node (node (lf 96217938927759) (lf 86871887822876) (lf 96217938927759) (lf 96217938927759)) (lf 1433647) (lf 99135754527523827993837576) (lf 62129856716849)) (node (lf 84628054252196339615170568) (lf 1387141674136010772) (lf 62127843418185) (lf 1720445434923302974)) (node (lf 35736342749209) (lf 1531963) (lf 1008928926708908190) (lf 3391773))) (node (node (node (lf 11208417415) (lf 3539301) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 96718788228420168508112928) (lf 128108474212521)) (node (node (lf 7674638256168252833928) (lf 1474612) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 8560262142083443753096) (lf 9445818464107210014896)) (node (lf 7969822186296669536392) (lf 1396149973103861798) (lf 132505178579089) (lf 17249067249)) (node (lf 123705863954589) (lf 35738221977629) (lf 141302345490593) (lf 3162411))) (node (node (node (lf 79790579942186610048679940) (lf 3457393) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 101716705222821) (lf 9445602264933327044768) (lf 15906676941)) (node (node (lf 3556941829) (lf 131954818023496) (lf 3556941829) (lf 3556941829)) (lf 106114751783081) (lf 14027432077) (lf 16577781943)) (node (lf 103914654638235) (lf 1515577) (lf 15101272217) (lf 3162371)) (node (lf 123708011454609) (lf 103915996946589) (lf 1603340847750348836) (lf 3473719)))) (node (node (node (node (lf 2483101701) (lf 3539273) (lf 2483101701) (lf 2483101701)) (lf 125905692565637) (lf 106115691405495) (lf 9076843046387410583718)) (node (node (lf 7379454313395251101828) (lf 105562780467216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094009381) (lf 1468216364308684806) (lf 140203907735727)) (node (lf 100615985504407) (lf 12282405043) (lf 14966972615) (lf 17248919773)) (node (lf 7010483411371519295630) (lf 12416639129) (lf 1826911) (lf 3490065))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1543577607) (lf 1543577607)) (lf 100617059377319) (lf 7084410014100092207262) (lf 128108608659657)) (node (node (lf 113811198828687) (lf 1277980) (lf 113811198828687) (lf 113811198828687)) (lf 4228243495) (lf 110514274869385) (lf 111225898279995991999184944)) (node (lf 119307280507029) (lf 103915996995749) (lf 53331750363153) (lf 9445881521099734106334)) (node (lf 18143888220177) (lf 12685107355) (lf 53332690051153) (lf 3522847))) (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (lf 89462576903014139050622984) (lf 141300197744829) (lf 15638012073)) (node (node (lf 10403111059) (lf 1490998) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715618958) (lf 1794255) (lf 2056439)) (node (lf 87421711769747) (lf 105015777091763) (lf 132506252353681) (lf 17249067233)) (node (lf 106113677910161) (lf 106115557187765) (lf 9445746397716005191888) (lf 3309867))) (node (node (node (lf 92918464454791) (lf 3252619) (lf 92918464454791) (lf 92918464454791)) (lf 6789194545579406164104) (lf 55530505183301) (lf 1080994217999302828)) (node (node (lf 86321931657349) (lf 1884262) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607919) (lf 15906611405) (lf 140753999036632)) (node (lf 8117288054694580748428) (lf 35737953558569) (lf 14967070875) (lf 3227907)) (node (lf 29140078370853) (lf 7084401006900703232156) (lf 1062977070778040484) (lf 3375425)))) (node (node (node (node (lf 4630814725) (lf 3260747) (lf 4630814725) (lf 4630814725)) (lf 1026919682631049348) (lf 106115691372703) (lf 62129454243941)) (node (node (lf 42333143965709) (lf 139647641436176) (lf 42333143965709) (lf 42333143965709)) (lf 12685025453) (lf 127007083520135) (lf 131407143362735)) (node (lf 711652314142883974) (lf 12282388627) (lf 14966972559) (lf 140754267504828)) (node (lf 8191210140627843072142) (lf 101716973658265) (lf 140202833862875) (lf 3293463))) (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (lf 127005875314855) (lf 1581121) (lf 15638257865)) (node (node (lf 82209907429036952849055752) (lf 1294366) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449600047) (lf 119311039013061) (lf 132507192107241)) (node (lf 119307817394325) (lf 103915996881045) (lf 114912858284177) (lf 9445881518900173848766)) (node (lf 53330676293661) (lf 12550824091) (lf 106389051217826615441096736) (lf 3227943))) (node (node (node (lf 40133315338245) (lf 3244397) (lf 40133315338245) (lf 40133315338245)) (lf 89464347826477860678582280) (lf 106115557171361) (lf 62129722662957)) (node (node (lf 1220629) (lf 1572928) (lf 1220629) (lf 1220629)) (lf 62126769446959) (lf 7315529805) (lf 2056371)) (node (lf 120407060603027) (lf 100617327796375) (lf 6241689621) (lf 2105569)) (node (lf 106113677893785) (lf 12685107381) (lf 9445746396616225063072) (lf 3391797))) (node (node (node (lf 110512261111943) (lf 3416479) (lf 110512261111943) (lf 110512261111943)) (lf 8560118009301034123400) (lf 6778626117) (lf 62129856897071)) (node (node (lf 702645114753925252) (lf 139653010145376) (lf 702645114753925252) (lf 702645114753925252)) (lf 132503030833321) (lf 5436465223) (lf 140753059381432)) (node (lf 8117414157133615890572) (lf 35737953542169) (lf 6510321693) (lf 3318163)) (node (lf 55528088969221) (lf 69823350956091) (lf 1892455) (lf 3506497))))) (node (node (node (node (node (lf 1106053) (lf 3227975) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 69823350956079) (lf 131407277777063)) (node (node (lf 110511187370117) (lf 3473791) (lf 110511187370117) (lf 110511187370117)) (lf 1433773) (lf 125358017413317) (lf 69826438094895)) (node (lf 30238247673863) (lf 132504104607913) (lf 5302181903) (lf 17114816699)) (node (lf 86441664369572614550765582) (lf 101717107974297) (lf 123709890977949) (lf 3482023))) (node (node (node (lf 11074117765) (lf 3391829) (lf 11074117765) (lf 11074117765)) (lf 56628540153895) (lf 105015911309471) (lf 57731273269289)) (node (node (lf 918828892453707908) (lf 109961363914776) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992653) (lf 1646665) (lf 1144045712428351662)) (node (lf 48929945346057) (lf 1387141674337476644) (lf 62127843434569) (lf 69826438225983)) (node (lf 35736342749213) (lf 12953526425) (lf 140202699612319) (lf 3490073))) (node (node (node (lf 10134610055) (lf 3424613) (lf 10134610055) (lf 10134610055)) (lf 819750800968704134) (lf 96718788228421268288241696) (lf 132506789388457)) (node (node (lf 7674638247921714299016) (lf 1376296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040468655) (lf 8560226109437932765320) (lf 141303419347177)) (node (lf 6789122479188201341064) (lf 846777897163456660) (lf 132505178579145) (lf 70927023611969)) (node (lf 88521357631641) (lf 35738222026781) (lf 123710025212121) (lf 3457321))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 40133852274697) (lf 40133852274697)) (lf 97318121824393) (lf 9445602264933595545776) (lf 132507057823917)) (node (node (lf 1677893637) (lf 1638472) (lf 1677893637) (lf 1677893637)) (lf 62126769446953) (lf 14027432133) (lf 2023607)) (node (lf 1286173) (lf 9076626847213796245654) (lf 5973286937) (lf 17248952545)) (node (lf 106113677861009) (lf 106115557073053) (lf 1603340847951945796) (lf 3359031)))) (node (node (node (node (lf 1089541) (lf 3424585) (lf 1089541) (lf 1089541)) (lf 125906229469349) (lf 34638307647519) (lf 9076870068535266394310)) (node (node (lf 110512261177481) (lf 85771570872336) (lf 110512261177481) (lf 110512261177481)) (lf 1417261) (lf 1630279) (lf 132507192058063)) (node (lf 87421443301523) (lf 8855301943827497320616) (lf 14966989007) (lf 17249034429)) (node (lf 87421577519247) (lf 12953526455) (lf 15101304989) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3277149) (lf 13221798021) (lf 13221798021)) (lf 10846928735012546469894) (lf 140200551833775) (lf 62129453998121)) (node (node (lf 113810124972175) (lf 92369446043676) (lf 113810124972175) (lf 113810124972175)) (lf 3288719399) (lf 99135754527527676485877768) (lf 62129722499121)) (node (lf 84628054252200188107210760) (lf 11363464596172608667668) (lf 44535388905489) (lf 14093889002892771967038)) (node (lf 53328528793625) (lf 4228358203) (lf 1144037465621479582) (lf 3440925))) (node (node (node (lf 13355901063) (lf 3359079) (lf 13355901063) (lf 13355901063)) (lf 26940786663461) (lf 106115691421881) (lf 16175145161)) (node (node (lf 10134659219) (lf 125356405981236) (lf 10134659219) (lf 10134659219)) (lf 12819226767) (lf 22146564172) (lf 9445818464107209818288)) (node (lf 7969822190145161576584) (lf 1396149973103861782) (lf 132506252353737) (lf 17249067233)) (node (lf 88521357598865) (lf 35738221912093) (lf 123709890961617) (lf 3195179))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 101716168319113) (lf 9445602263833815416992) (lf 15906676909)) (node (node (lf 86321931657363) (lf 139651399532616) (lf 86321931657363) (lf 86321931657363)) (lf 97318524493969) (lf 14832738501) (lf 16577667257)) (node (lf 121506840682645) (lf 35737953558581) (lf 14564270233) (lf 3187075)) (node (lf 8264866511433774596240) (lf 12685058221) (lf 13134568226422339960868) (lf 3506487)))) (node (node (node (node (lf 4630585349) (lf 3162443) (lf 4630585349) (lf 4630585349)) (lf 125906229436549) (lf 106115691405471) (lf 9076870068535266164902)) (node (node (lf 7379454317793297612932) (lf 109960827043856) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7315234853) (lf 1468229558850871302) (lf 132507191861423)) (node (lf 100615582834823) (lf 12550840499) (lf 16040714439) (lf 17248788669)) (node (lf 8191075032088930599054) (lf 106115288703145) (lf 69825498701903) (lf 3211543))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (lf 96218610196615) (lf 9371810785588751548590) (lf 128108608659625)) (node (node (lf 927837191354310790) (lf 123155772080156) (lf 927837191354310790) (lf 927837191354310790)) (lf 3154436111) (lf 119311039013063) (lf 111225898279995991998988336)) (node (lf 119307817394327) (lf 103915996995733) (lf 62127843385361) (lf 9445881521099734106302)) (node (lf 35736342732825) (lf 12819325107) (lf 53332690051105) (lf 3178789))) (node (node (node (lf 22541666164743) (lf 3506535) (lf 22541666164743) (lf 22541666164743)) (lf 89464347826477860678582308) (lf 141300197744817) (lf 8855486620552901755048)) (node (node (lf 12013723795) (lf 131953610063926) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 14631420108) (lf 2023651)) (node (lf 102815008792731) (lf 105015777091751) (lf 8855446076609906966728) (lf 17249067201)) (node (lf 123705863954577) (lf 106115557187741) (lf 9445746397716005191840) (lf 3326251))) (node (node (node (lf 110510650499207) (lf 3449251) (lf 110510650499207) (lf 110510650499207)) (lf 8560118009301034123428) (lf 42336097181701) (lf 1957999)) (node (node (lf 99516339658901) (lf 1966192) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849681) (lf 15906480269) (lf 140753999036600)) (node (lf 8117414157133615939732) (lf 35737953558553) (lf 1126021967399051418) (lf 3252619)) (node (lf 55528357437477) (lf 1564735) (lf 1044961022799544484) (lf 3408193)))) (node (node (node (node (lf 9463472261) (lf 3293515) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 140200686117047) (lf 57731273498697)) (node (node (lf 86321394720901) (lf 85772107743256) (lf 86321394720901) (lf 86321394720901)) (lf 15906250925) (lf 127007486173319) (lf 140203773255855)) (node (lf 819742003801809042) (lf 837769598330101906) (lf 16040714383) (lf 140754267373756)) (node (lf 8191210140077751713934) (lf 12416622761) (lf 123710025195679) (lf 3375385))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (lf 127004935774343) (lf 70922862583857) (lf 15638257833)) (node (node (lf 97316510998665) (lf 123155906297886) (lf 97316510998665) (lf 97316510998665)) (lf 91277957943850287122137102) (lf 119310502109321) (lf 141303419363565)) (node (lf 119307280490633) (lf 846777897163571364) (lf 132506252353743) (lf 9408965512754617893054)) (node (lf 35736342700049) (lf 16845856923) (lf 106390194929471084095537184) (lf 3309863))) (node (node (node (lf 22541666164741) (lf 3309933) (lf 22541666164741) (lf 22541666164741)) (lf 89464347826477860678565896) (lf 106115557105825) (lf 1639371844329504812)) (node (node (lf 15944596496389) (lf 123158187999296) (lf 15944596496389) (lf 15944596496389)) (lf 35737416605737) (lf 7315497029) (lf 1859763)) (node (lf 102815008776339) (lf 105015642742935) (lf 1531274456746983444) (lf 2105537)) (node (lf 123705863938201) (lf 12685107357) (lf 15504023779) (lf 3424565))) (node (node (node (lf 84122371432581) (lf 3359103) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034107016) (lf 6778560517) (lf 69826572574799)) (node (node (lf 810733704834072708) (lf 131956697071716) (lf 810733704834072708) (lf 810733704834072708)) (lf 106114751766673) (lf 6376005711) (lf 2089211)) (node (lf 1302559) (lf 31339638497305) (lf 53332555702301) (lf 3326211)) (node (lf 55528894341157) (lf 35738356211759) (lf 1612349146718330950) (lf 3522881))))) (node (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 69823350956063) (lf 128108608413863)) (node (node (lf 110512261111941) (lf 3506559) (lf 110512261111941) (lf 110512261111941)) (lf 1532077) (lf 112163609419908) (lf 13503521126143398363182)) (node (lf 30238650327047) (lf 132503030800529) (lf 7449862223) (lf 16846119099)) (node (lf 88521357615255) (lf 12416639157) (lf 14832853149) (lf 3514795))) (node (node (node (lf 13221601413) (lf 3473749) (lf 13221601413) (lf 13221601413)) (lf 56627600613383) (lf 140200551866551) (lf 62129454227529)) (node (node (lf 17043571204103) (lf 1245208) (lf 17043571204103) (lf 17043571204103)) (lf 15906349229) (lf 44535120437257) (lf 1974385)) (node (lf 84628054144109948558278664) (lf 1387141674337476628) (lf 62128917192783) (lf 1720445434923434078)) (node (lf 53328528793629) (lf 12416524441) (lf 140202699514015) (lf 3522841))) (node (node (node (lf 11208351879) (lf 3457381) (lf 11208351879) (lf 11208351879)) (lf 1035923583082487942) (lf 96718788228421268288176160) (lf 15638241481)) (node (node (lf 7674638256168252850316) (lf 131952670539816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 8560262138234951729288) (lf 132507057856721)) (node (lf 7969714099905612644488) (lf 1499191) (lf 132506252353741) (lf 70926084087873)) (node (lf 88521357631633) (lf 33539064504349) (lf 123710025212065) (lf 3506473))) (node (node (node (lf 40134926016521) (lf 3408241) (lf 40134926016521) (lf 40134926016521)) (lf 128104984289447) (lf 9445602264933595545760) (lf 16175177933)) (node (node (lf 3556974613) (lf 125357748158536) (lf 3556974613) (lf 3556974613)) (lf 62125695639569) (lf 14832771277) (lf 17114783975)) (node (lf 85837127663781805736280084) (lf 9076653869361651826838) (lf 53332287234073) (lf 17248952513)) (node (lf 123705863905425) (lf 12953559213) (lf 1603340847951945764) (lf 3408183)))) (node (node (node (node (lf 872488965) (lf 3457353) (lf 872488965) (lf 872488965)) (lf 125905424130181) (lf 69823216672815) (lf 9076870068535266394278)) (node (node (lf 110512261243017) (lf 86871082516496) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 56630151028807) (lf 132507192058031)) (node (lf 100615582834835) (lf 8855234388183685070992) (lf 16040730831) (lf 16846266589)) (node (lf 105014032031895) (lf 101717107875993) (lf 14832738461) (lf 3293449))) (node (node (node (lf 7231862348606289805445) (lf 3211615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10847144907794660253702) (lf 140200551833759) (lf 132506789404901)) (node (node (lf 96217938911367) (lf 98966515908636) (lf 96217938911367) (lf 96217938911367)) (lf 4228259887) (lf 99135754527527676485861384) (lf 62129454063665)) (node (lf 84628054252200188107194376) (lf 101716973740197) (lf 62128917192781) (lf 141304358887615)) (node (lf 53328528793617) (lf 12819341499) (lf 1144037465621381278) (lf 3490077))) (node (node (node (lf 13356032135) (lf 3408231) (lf 13356032135) (lf 13356032135)) (lf 57727112241189) (lf 106115691421873) (lf 16175145129)) (node (node (lf 10403094675) (lf 105565330604086) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 1695949) (lf 9445818464106941382832)) (node (lf 7969822190145161560200) (lf 1396146674501730326) (lf 123709085524113) (lf 17249067201)) (node (lf 106113677910169) (lf 33538661785629) (lf 123709890961569) (lf 3244331))) (node (node (node (lf 79791760605864921497911300) (lf 3506545) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 101716705222793) (lf 1613893) (lf 130307497500845)) (node (node (lf 99516071190675) (lf 1835104) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849705) (lf 15906480325) (lf 17248887001)) (node (lf 121508719730829) (lf 31339772813353) (lf 123159866572952) (lf 3195139)) (node (lf 8265006124671624773784) (lf 12685058205) (lf 130307766132901) (lf 3522871)))) (node (node (node (node (lf 2483200005) (lf 3195211) (lf 2483200005) (lf 2483200005)) (lf 810742502202318980) (lf 140200686117051) (lf 9076870067985174806694)) (node (node (lf 1155085) (lf 1179664) (lf 1155085) (lf 1155085)) (lf 7315365933) (lf 127007486189767) (lf 140203773452495)) (node (lf 100615985488019) (lf 12148170899) (lf 13893165199) (lf 15906611389)) (node (lf 8191210140627843104918) (lf 106115288703129) (lf 69825498701855) (lf 3227927))) (node (node (node (lf 4764803079) (lf 3440993) (lf 4764803079) (lf 4764803079)) (lf 127005338443943) (lf 9371810785588751483038) (lf 16175145191)) (node (node (lf 26939175837705) (lf 125354795368476) (lf 26939175837705) (lf 26939175837705)) (lf 7449468967) (lf 119310502125705) (lf 111225898279995991730552880)) (node (lf 119307280507017) (lf 103916265447589) (lf 62128917192721) (lf 9445881521099733975230)) (node (lf 53328528777241) (lf 12819325083) (lf 53332690018337) (lf 3309861))) (node (node (node (lf 40133852209159) (lf 3539303) (lf 40133852209159) (lf 40133852209159)) (lf 89464347790445215167578120) (lf 141300197744801) (lf 1941613)) (node (node (lf 12013756563) (lf 139650191573046) (lf 12013756563) (lf 12013756563)) (lf 35737416622121) (lf 5436448837) (lf 2023603)) (node (lf 120407194837147) (lf 105015777091735) (lf 8855378520966094717072) (lf 141304358904001)) (node (lf 123708011454623) (lf 12953559227) (lf 9445746397716005126304) (lf 3457327))) (node (node (node (lf 92919001325703) (lf 3187075) (lf 92919001325703) (lf 92919001325703)) (lf 8560081976655523119240) (lf 6778593349) (lf 69826572574823)) (node (node (lf 99516071190661) (lf 2080894) (lf 99516071190661) (lf 99516071190661)) (lf 106114751766697) (lf 8707854109071898083468) (lf 140753998905528)) (node (lf 8117414157133615939724) (lf 31339772715033) (lf 1810525) (lf 3260675)) (node (lf 29139809902597) (lf 35738356244535) (lf 1062975421309026468) (lf 3440961)))) (node (node (node (node (lf 10000343173) (lf 3342667) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 106115691307167) (lf 57731273498665)) (node (node (lf 95118293082253) (lf 86871619387416) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 113263121064070) (lf 1144046262788341934)) (node (lf 819738705199775878) (lf 1482805) (lf 8781650092566125265038) (lf 137454792966332)) (node (lf 1318945) (lf 12416622745) (lf 140202833862863) (lf 3408153))) (node (node (node (lf 10134560903) (lf 3539297) (lf 10134560903) (lf 10134560903)) (lf 127005875364007) (lf 35738221944865) (lf 128108608430249)) (node (node (lf 97317584773257) (lf 100066832859176) (lf 97317584773257) (lf 97317584773257)) (lf 11879702695) (lf 119311039013001) (lf 132507192107185)) (node (lf 119307817394313) (lf 846777897163571348) (lf 123709085573265) (lf 2105473)) (node (lf 53328528744465) (lf 9224227824150620029082) (lf 106390194929471084095471648) (lf 3375401))) (node (node (node (lf 40133852209157) (lf 3342701) (lf 40133852209157) (lf 40133852209157)) (lf 101716168335525) (lf 141300197728433) (lf 1639370194458083372)) (node (node (lf 29139004497941) (lf 125357211287616) (lf 29139004497941) (lf 29139004497941)) (lf 62125695672361) (lf 5167947789) (lf 137455464104114)) (node (lf 837756402579759250) (lf 7010591510958326464662) (lf 1777753) (lf 17248952545)) (node (lf 106113677893777) (lf 106115557138605) (lf 15436906723) (lf 3473717))) (node (node (node (lf 92918464454789) (lf 3383707) (lf 92918464454789) (lf 92918464454789)) (lf 385069) (lf 11953940561512800755716) (lf 69826572574767)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 132504104607917) (lf 7449747535) (lf 2056411)) (node (lf 34636696838159) (lf 35737953443865) (lf 6241755165) (lf 3350935)) (node (lf 55528894275589) (lf 35738356211743) (lf 1612349146718330918) (lf 3547567))))) (node (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 34638576148511) (lf 127008828350631)) (node (node (lf 92919001391241) (lf 3539327) (lf 92919001391241) (lf 92919001391241)) (lf 1532079) (lf 125357748953220) (lf 13503584176538181550126)) (node (lf 1252017190694215686) (lf 132504104607889) (lf 100949364644900102929432590) (lf 17249034477)) (node (lf 105014166282391) (lf 106115288719529) (lf 15101305037) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (lf 56628540203047) (lf 140200551866527) (lf 62129454227497)) (node (node (lf 87420906365063) (lf 125354526933016) (lf 87420906365063) (lf 87420906365063)) (lf 15906218125) (lf 99135754527527676485877828) (lf 62129856946225)) (node (lf 84628054252200188107210772) (lf 1387139475112755220) (lf 53331750395977) (lf 1720445434923434046)) (node (lf 18144022437905) (lf 7084382990303170461848) (lf 1144037465621479630) (lf 3375389))) (node (node (node (lf 13355835527) (lf 3506533) (lf 13355835527) (lf 13355835527)) (lf 1035927981531652230) (lf 96718788228421268019740704) (lf 15638241449)) (node (node (lf 7674638256168252850312) (lf 139649252048936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11745419407) (lf 8560262142083443769480) (lf 9445818464107210014928)) (node (lf 7969822190145161576596) (lf 34638307581975) (lf 123709085556881) (lf 2105599)) (node (lf 106113677910173) (lf 35738221977645) (lf 123710025179297) (lf 3522857))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 40134926082057) (lf 40134926082057)) (lf 128104447402121) (lf 9445602264933595480224) (lf 16175177901)) (node (node (lf 3557007381) (lf 126457259802696) (lf 3557007381) (lf 3557007381)) (lf 62126769446929) (lf 15906513101) (lf 17114783927)) (node (lf 85837127663781805736230924) (lf 9076653868811560468630) (lf 15101272265) (lf 17248821441)) (node (lf 123708011454617) (lf 12953559197) (lf 1603338648727093284) (lf 3424567)))) (node (node (node (node (lf 1409359877) (lf 3490121) (lf 1409359877) (lf 1409359877)) (lf 125906229502117) (lf 69823216672799) (lf 8781695141208057757862)) (node (node (lf 7379382255801213173892) (lf 92368640737296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315267629) (lf 56629748359175) (lf 140203907735759)) (node (lf 87421443301511) (lf 8855301943827497320592) (lf 14027448463) (lf 16846135485)) (node (lf 122606218076311) (lf 12416639145) (lf 1008927827197264028) (lf 3457297))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (lf 10847144912193109417990) (lf 140200551768223) (lf 15638257893)) (node (node (lf 113810124955783) (lf 105563585773596) (lf 113810124955783) (lf 113810124955783)) (lf 7449485359) (lf 119310502125765) (lf 111225898279995991999184976)) (node (lf 101715094462613) (lf 101716973740181) (lf 62128917192777) (lf 140204578824383)) (node (lf 53330676293663) (lf 12685107379) (lf 1843297) (lf 3522845))) (node (node (node (lf 7305658333200028598407) (lf 3424615) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26940786663433) (lf 106115691421857) (lf 132506789159081)) (node (node (lf 12013707411) (lf 109963377180726) (lf 12013707411) (lf 12013707411)) (lf 16040452239) (lf 1794253) (lf 9445818463007429755056)) (node (lf 32437673631771) (lf 11437260579666835849238) (lf 132505178546321) (lf 17249067249)) (node (lf 123705863954585) (lf 11658617006051033448476) (lf 141302345441441) (lf 3260715))) (node (node (node (lf 84122371432583) (lf 3539313) (lf 84122371432583) (lf 84122371432583)) (lf 128104984289417) (lf 5167980613) (lf 15906480301)) (node (node (lf 99516339626131) (lf 1867876) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783057) (lf 13758931085) (lf 17248755897)) (node (lf 6936696433977169445004) (lf 31339772813337) (lf 14967087323) (lf 3219847)) (node (lf 1351717) (lf 12684992669) (lf 1062977070778040516) (lf 3277117)))) (node (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (lf 1026915284316102788) (lf 106115691372719) (lf 1908841)) (node (node (lf 24740957921293) (lf 131951059927056) (lf 24740957921293) (lf 24740957921293)) (lf 11879686309) (lf 113812943986823) (lf 140203773452463)) (node (lf 100615985488007) (lf 12550856883) (lf 16040845519) (lf 140754267504860)) (node (lf 8191210140627843104910) (lf 12953526453) (lf 1576312652513787934) (lf 3277079))) (node (node (node (lf 2617434119) (lf 3473761) (lf 2617434119) (lf 2617434119)) (lf 100616656707719) (lf 9371806279240076607646) (lf 132506789404841)) (node (node (lf 82209907429036952849072136) (lf 131951865233436) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228243471) (lf 128106595147913) (lf 111225898279994892218925104)) (node (lf 101715631349909) (lf 101716973625493) (lf 132505178595529) (lf 9445881521099197104318)) (node (lf 53328528777233) (lf 16845889723) (lf 106390194929471084095537232) (lf 3211559))) (node (node (node (lf 40134925950983) (lf 3178861) (lf 40134925950983) (lf 40134925950983)) (lf 89464347826474012186542088) (lf 106115557171377) (lf 62129722662989)) (node (node (lf 801725406134829203) (lf 109964048269376) (lf 801725406134829203) (lf 801725406134829203)) (lf 35737416622097) (lf 6241787981) (lf 2056419)) (node (lf 102814874558611) (lf 105015642841255) (lf 8855446076609906966672) (lf 2105585)) (node (lf 88521223381137) (lf 103916399665309) (lf 9445746397715736690848) (lf 3375413))) (node (node (node (lf 110511187370119) (lf 3219847) (lf 110511187370119) (lf 110511187370119)) (lf 8560118005452542083208) (lf 4899512325) (lf 62129856897103)) (node (node (lf 99516339626117) (lf 131956428636256) (lf 99516339626117) (lf 99516339626117)) (lf 97318390276241) (lf 1695823) (lf 135255501242552)) (node (lf 8117414155484147122316) (lf 35737953542185) (lf 6510321741) (lf 3293443)) (node (lf 55528894308389) (lf 35738356244511) (lf 1062977070777794724) (lf 3473729)))) (node (node (node (node (lf 11074084997) (lf 3359055) (lf 11074084997) (lf 11074084997)) (lf 56628003282983) (lf 140200686117039) (lf 62129454243913)) (node (node (lf 112710479126669) (lf 98966247473176) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 126457260597382) (lf 1080995317645164718)) (node (lf 819742003734659206) (lf 33538661720085) (lf 1712209) (lf 140753327849660)) (node (lf 18144022470681) (lf 106115288604825) (lf 123710025097375) (lf 3424537))) (node (node (node (lf 11208302727) (lf 3375461) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 96716463925156082222497824) (lf 16175145189)) (node (node (lf 6493974569610265067656) (lf 105564391079976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819243183) (lf 8560262142083443769540) (lf 141303419363537)) (node (lf 119309428072601) (lf 828761849185206420) (lf 132505178595473) (lf 70927023743073)) (node (lf 53330676293657) (lf 1548349) (lf 106390194929471083827036192) (lf 3408169))) (node (node (node (lf 40134925950981) (lf 3285391) (lf 40134925950981) (lf 40134925950981)) (lf 128104447402149) (lf 141300197695665) (lf 16175177957)) (node (node (lf 1946361877) (lf 131954281152576) (lf 1946361877) (lf 1946361877)) (lf 62126769446957) (lf 7315628109) (lf 2089207)) (node (lf 981886983818403986) (lf 9076653869361651925158) (lf 6510288969) (lf 17248952513)) (node (lf 123705863938193) (lf 106115557138589) (lf 1876069) (lf 3506485))) (node (node (node (lf 110510650499205) (lf 3408255) (lf 110510650499205) (lf 110510650499205)) (lf 483373) (lf 125907840344261) (lf 69826438291535)) (node (node (lf 17044108140551) (lf 139653412798566) (lf 17044108140551) (lf 17044108140551)) (lf 132503030833297) (lf 6375989319) (lf 2056379)) (node (lf 52228882882575) (lf 106115288719541) (lf 1567305453124812828) (lf 3416479)) (node (lf 10773132750418941878276) (lf 69823350956087) (lf 1612345848116068390) (lf 3178821))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x240e0d183fd0885 0xd761ae86d506c9 0xd963cf88731069 0xd0a482c31106c1) (w 0xa22483c0f70412 0x130a484c415083e 0x20c004490b8c7a 0x21e4420490d80ee)) (q (w 0xc92488c865121f 0xe5419e491381ca 0x21f43f1491587be 0xd2c48cc79b122f) (w 0x39448ec1271237 0x14c02d8000923f 0x103410e83489243 0x1f3410082811247))) (q (q (w 0x1dc43b587730f66 0x18323d9c0010ed2 0x1c9a492c6d50db6 0x24a63a089278cea) (w 0x5c40bc83b102c1 0x24b637d87169257 0x24be07680f50011 0x22498c87d10f5)) (q (w 0x26c499c10b021e 0xf2406e8324926b 0x1d1c496493786f2 0x1d6c3ac88da925b) (w 0x24e6368871691b7 0xa2249dc1cf0295 0x1ea220ec413083a 0x1d3438d493d90f2)))) (q (q (q (w 0x194437c493f8df6 0x1f6c43987aa9283 0x250e1e6832102ce 0x1ea44a2c8790fe5) (w 0x251e43b88148f53 0x24fa4a4c6fb0e35 0x21f4418494b87c2 0x253e2df894d90f6)) (q (w 0x1f6a4a8c7470de1 0x245c3eb47db90e6 0x2556216835c92a7 0x20cc4abc8791045) (w 0x20e641d883892b3 0x25762df895b8ff2 0x25143ec495f888a 0xc844b1c43f12c3))) (q (q (w 0x259637d87188643 0x25024b3c3ff0e51 0x21f43f849698736 0x25b63a5894892d7) (w 0xd244b7c9170fe1 0x6424b9c44712e3 0x192c37c49758386 0x25e636a833c92ef)) (q (w 0xd224bdc2f50511 0x11aa4bec2b70566 0x70c0c9497f8606 0x260e279871c9303) (w 0x23d24c2c7e30691 0x21f443149878dbe 0x1bda4c5c84b1313 0x1c7a4c6c6510dc6))))) (q (q (q (q (w 0x1de43cc498f8cbe 0x1e664b784468ef3 0x206a3c2c7850f59 0xa0426587d1105e) (w 0x264611b83628f5b 0xcf24c9c6e30de9 0x194437b4995862a 0x26661f0871a932f)) (q (w 0x1f4e140877d0fa5 0xd724cdc6e706c1 0x2424231499d846e 0x1c6a4cfc3e10406) (w 0x1bfc14449a187da 0x1fd41f984469347 0x1e564388794934b 0x5f42df895b088d))) (q (q (w 0x138c263417d82fe 0xa5c144417f898a 0x26a643c87d8934f 0x26ae2c686650e3d) (w 0x209c4d6c83b0fbd 0x26c62b588e2935f 0x26ce422886b1049 0x184a4dac9590b81)) (q (w 0xcf24dbc2390dd2 0x8c41ae49b987da 0x109621282889377 0x11224b5c96b10f5) (w 0x26d42ad49bd92c2 0x209e41d8826936b 0x26fe36f87470de5 0x23624e0c39b0de5)))) (q (q (q (w 0x9ea4e1c8ed03ce 0x172438d49c58606 0x271e32a871e8b93 0x1b1a4e4c87d1095) (w 0x1bf42b949cb8cbe 0x273e2c385d0939b 0xa024e8c58509a5 0x1b7c37a47d18fa2)) (q (w 0x26264c4887a93a7 0x18f44eac23b04f1 0x27662c589a093af 0x134a4edc1550325) (w 0x1764288856f09d6 0x5642b949dd8bae 0x24ce49988b882b3 0x224dcc3111371))) (q (q (w 0x9e24efc113021a 0x11aa4f0c64f0606 0x238a4f1c1d907ce 0x25bc22149e5892a) (w 0xb8c4de832a93cf 0x1d1c47a49bd83ee 0x1fcc22183ff13d3 0x236419287d90efe)) (q (w 0xda411c83a111a2 0x1d6c46c49eb8e7a 0x1d5c47989bd13db 0x1cf41b489eb1186) (w 0x27be1e489ec93d7 0x23bc0dc83c913d5 0x9c07885f31162 0x23241d188d90052)))))) (q (q (q (q (q (w 0xc924f5c0d9073a 0xf2448189f192c2 0x3ac0c888b11172 0x4dc4f58009019a) (w 0x1cf41b480d9025e 0x232446883a311b2 0x90c16282c7073a 0x512097c3a50722)) (q (w 0x225449981378112 0x27ae0ce81c1035e 0x23cc1ff82e312e5 0x27ce3a3875711ea) (w 0xda410d800513d6 0x234446c88c30e7a 0xe8c1d28391025e 0x157437086f70de2))) (q (q (w 0x18143038561114a 0x1cf44f949f5809a 0x27de04d80be93e7 0x7040dc88951162) (w 0x243400489f3033a 0x236416382bd13ea 0xe8c46188d10486 0x1bc41b483a50722)) (q (w 0x13410d86e10dee 0x1584452855d0c0a 0x27d6028814c921b 0x228a4fcc55f11c5) (w 0xffc1a449fb8abe 0xffc4f3834893fb 0x243648689f893cf 0x27e63ec88790f7d)))) (q (q (q (w 0x1fd24ffc0f10299 0x169a500c7c110e6 0x64428885718ae2 0x6bc44e4a038332) (w 0x6bc2028446913b 0x281e439880a940b 0x1bec3984a09906a 0x220443987e69417)) (q (w 0x22223f3c7290692 0x21c43b8488980ca 0x283e00087cd141b 0x1f02508c3eb0511) (w 0x284e43387c190e6 0x19540f786b704a6 0x284250ac5ef0be6 0x285e19e8a1187b2))) (q (q (w 0x132c0008a0d102d 0x286641c85be941b 0x17ba50dc311067d 0x19a42f84a1d8cd2) (w 0x28861b58348943f 0x288e1ed83ef0511 0x13d2512c58d13a1 0xa24004866f0052)) (q (w 0x5540a980cd09a6 0x2894511817902ea 0x2437e8158819b 0x33404f809b09a6) (w 0x1ca2066c1c5144a 0xed42194159929a 0x1dea0bac1990326 0x21042f144338efa))))) (q (q (q (q (w 0xa74144477b8efe 0xcfc19e84230efb 0x22420c311120a 0xc5c36e4a2781de) (w 0x265607789949453 0x26e2515c9070012 0x7dc1294a2d81de 0xa22518c627145f)) (q (w 0xffc5104a33862e 0x134c3378288946b 0x1c7c38d86fd0dfe 0x119251bca251446) (w 0x256c2214a398822 0x28f64b084429477 0x14bc2e04a3f864a 0x1b3414d86c69483))) (q (q (w 0x291617184469487 0x291e15e82610485 0x203a381c7030511 0x292e3e28a499076) (w 0x18ac29782590956 0x1e1c3d24a4d85c6 0x11a41f1841c8f4b 0x16fa527c1c708d6)) (q (w 0x37c4564a518a6a 0x294e3b88000915b 0x1e244c24a558ee6 0x295e1628242930b) (w 0x296616282bd08c5 0x119a52dc7d9064d 0x12a252ec2c5057a 0x29144614a5f8c52)))) (q (q (q (w 0x297a522c1bf07fe 0x28cc1b04a5f80ce 0xc4419d4a61847a 0xc5c1db86dc94c7) (w 0xede11e828914c2 0x9643e3c7870f8d 0x1fb63c387ec94cb 0xa22533c3150011)) (q (w 0xdcc4fe4a69846a 0x14bc31584aa94d7 0x3941b7832694db 0x1f863c387e094df) (w 0x286a507ca0f0501 0x28242e04a1b870a 0x3941bd8a5a94e3 0x29d61be8a4c94e7))) (q (q (w 0x156c0f7846d0be5 0x29ce072882314e6 0x23ea53bc7cd0501 0x205c2654a798c52) (w 0x29f61e8828894f7 0xf5e1f483d70511 0xd0c19e820914cd 0x21a6435886887d3)) (q (w 0x170435b8a67906e 0x170450484a694ff 0x14bc23a86251503 0x11d431284a69507) (w 0x90c37f8a28950b 0x290c15e82610512 0x1b641a042618d9a 0x2a1e2978a849487))))))) (q (q (q (q (q (q (w 0x26d253ac06714e9 0x21e43ce4a898af2 0x21e609687d98fb2 0x1efa545c2e31461) (w 0x1e1c4374a8d921e 0x1e1e29a87fb0d6e 0x24a547c0270679 0xa7419e4a91803e)) (q (w 0x2a5607283269527 0x2a5e080840f123d 0x2a663ad83a10de5 0x2a6e19d870b0db9) (w 0x1e661ff879914d5 0x1e84406c86b1019 0x22b607288ac953b 0x4b206ac0d50635))) (q (q (w 0xe145314a9f953a 0x2a8e3fa84469543 0x2a963b987711241 0x17c2553c3851209) (w 0x4041a74aa98cd6 0x288448c812c9557 0x6d44574aad81ca 0x255c3ce4aaf837e)) (q (w 0x1dac3b480009563 0x28ae1cd8a2a8ed3 0x1122559c40f1555 0x289a55ac77f0fe6) (w 0xf5c550833d004e 0x1f0a513c311070a 0x2ae63d08ab790d6 0x289a55dc9210259)))) (q (q (q (w 0x40c0954a27847a 0x23341be88bc957b 0xdcc1ba88be917b 0xdf446148bd917a) (w 0x234245fc23911b2 0x1d6c45f88d906e6 0x181437083690de6 0x296c0fb88ee917f)) (q (w 0x22c2539c0e514e6 0x147c45c8895019a 0x60403089ef0b22 0x112422385bb0b82) (w 0x1fcc4198127025a 0x2794539877f0f3a 0x8f446182e314ea 0x13410d848b0472))) (q (q (w 0x22fc48686070c0a 0x23cc07281bf0e7a 0x1e2c03640cd8eae 0x1704008876b0a5e) (w 0xa044188a5b0f92 0xb9c16c87890efe 0x1f9408183c1078e 0x247c4f387990fc6)) (q (w 0xffc4f98a6b155a 0x86c47980cd11a2 0x1d5c39e88bf121a 0x1d1c47a80e5037e) (w 0x1dcc0088a52819b 0xa043eb87cd14de 0xf041e382d90f12 0x279c3cc87e30206))))) (q (q (q (q (w 0xffc5358aad123e 0x1dbc3c981088303 0x10141e382810f96 0x111c22483f90806) (w 0x3943cd87f1024e 0x1f3602982e30302 0x1fd4529c8730f3d 0x422556c12714b7)) (q (w 0x1e043cf812702fa 0x149428385bf106a 0x205c26585930cf6 0x1dc43b787730f26) (w 0x1e2440f89210eda 0x60407280530f9a 0x5f624582e3037e 0xa240aa83170779))) (q (q (w 0x287c554870709a6 0x7bc47788b90be2 0x94454583f3080a 0x1e0c3fa87c3088e) (w 0x4b43cf87a10f02 0x29d417189e502fa 0x8e411e88c31446 0x23cc458818111a2)) (q (w 0x3342bc857711ea 0x181410d848b01ca 0x1cf445f890d0c0e 0x3360df87570e8e) (w 0x12bc4f284f509a5 0x1c2414f856d0966 0x1bdc53a86fd0e0e 0xedc46186dd1536)))) (q (q (q (w 0x234411c8311070a 0x86c2d7848b13fa 0x33446486070c0a 0x243445288bf13da) (w 0x23cc3a388f50dc2 0x9420bec7e30eae 0x2a6c171892103de 0x8e418883851186)) (q (w 0x86c370834d11a2 0x1dcc3b8875711e6 0x164c29684cb102e 0x20d43e185bb0b82) (w 0x1e7c3d087810f06 0x1f8c0be80fd024e 0x33446481bf0c0e 0x243445f873d13da))) (q (q (w 0x1d5c479874711ea 0x5f645280df0af2 0x1e2c3b88abb00d9 0x204c40b876b0ee6) (w 0x164c29685350996 0x17040188013094a 0x49c096855b0b76 0x1e243cd88211062)) (q (w 0x6fc2bc80df02fa 0x229445f873d13da 0x23cc3a388f5121a 0x27cc461417d8eae) (w 0x289c1f688d11456 0x334464817d1162 0x13410d89ed037e 0x1cca066c8a5117e)))))) (q (q (q (q (q (w 0x29ac47a817d8df6 0x86c4e08243058a 0xfcc51e4251809a 0x1bec1e487331226) (w 0x60451b88f51162 0x9441d388c9046a 0x22fc48686090436 0x1bc42b684950de6)) (q (w 0x16bc30286e1019a 0x1d1445281bf0872 0x23ca128c7e311a2 0x1341288a470d9a) (w 0x15b425986f30c12 0x181437080cd0de2 0x2ad453942518b5e 0xb8c45885790792))) (q (q (w 0x1d140df88c3146e 0x12964a28822876f 0x181447983b71191 0x8f41c282610c0e) (w 0x182402682510472 0x1bcc45f890d0c0e 0x1bc42b684950966 0x16bc30286e1019a)) (q (w 0x24dc4644251914a 0x8f41c28a371162 0x15b424a86f311a2 0x181437080cd0de2) (w 0x1e243eb88a50b5e 0xe6c464426184a2 0x23cc0c08a45076f 0x22c20c0c1bf0e86)))) (q (q (q (w 0x28dc2dd85078af2 0x5f450582c50b22 0x20c40df849511ea 0xd1452386cd0302) (w 0x1bc42b684b3009a 0x1fc413086090b5e 0x33437982510f12 0x229445f86050dc2)) (q (w 0x23ca0c0c21b121a 0x1b340c082518e8a 0x1341308345148e 0x15b425986f30c12) (w 0x181437080cd0de2 0x295c0be41818b5e 0xd1446c88f51532 0x23641c588d084c3))) (q (q (w 0x2354162817c8e13 0x1bcc54c838b0486 0x23341a9817c8ed7 0x1bcc130876b11c2) (w 0x181438486f284c3 0x71c52e43538dc2 0x74444a476b87ce 0x3f403085910332)) (q (w 0x20cc093812d0b76 0x2a5c3bf88b90f3a 0x3942bc81b514e6 0x22e40ce8a968edf) (w 0x22c41f3876b14ba 0x230c464873f0ede 0x90c16382c511e6 0xd143798a99072e))))) (q (q (q (q (w 0xd1452386cd11b2 0x12cc0c0826106a6 0x33437986f10ada 0x1342d786e1117e) (w 0x243430386090c0a 0x17409640cd914a 0xa243838a288303 0xd4e29788f284c3)) (q (w 0x8d41cd8a1107d1 0x90c1888a1687d3 0x1dbe070812c8ed7 0x1dc63c487e30699) (w 0xc921a9c35313c9 0x238a3b9c7a3135a 0x35a3bfc12d00ce 0x256c2e040d782a2))) (q (q (w 0x1e0e1ce88c88f03 0x6744f94789819a 0x1440328895018e 0x230c47988d1149a) (w 0x8f446c87571362 0x1d6c1f4876b057a 0x1424486848b0436 0x1bdc2b5849d0a2a)) (q (w 0x13449786050dc2 0x1e263c488c9019a 0x1b843c487830de5 0x23423c4c0cd0c0a) (w 0x230c3cfc8d906e2 0x1d6c1f4876b047a 0x1b843c483690de6 0x134464892f0c0a)))) (q (q (q (w 0xddc46143e9819a 0x1d6c3c4c8d90ed7 0x3023e6c3910de6 0x2aa4130481780f6) (w 0x120c242802b0be2 0x19ac514828884c3 0x2932241c5ef0e0e 0x55c21a470780ca)) (q (w 0x292c545415782a2 0xd4c46c88ef150a 0x122c4d888c311e6 0x1d5c3ad82610906) (w 0x127437b84cd047a 0x8e430387cd009a 0x1b8410d890d07d2 0x1bcc06683910c0a))) (q (q (w 0x3341c886050dc2 0x120e2b586f684c3 0x1b8430280cd0722 0x2a1c467426184c2) (w 0x20ec3f4880f146a 0x2a2c3e187c510d6 0x203e43e87bc8f9b 0x24d4060481f8fc6)) (q (w 0x22c444a8175010e 0x6bc0dc81c11172 0x21c06341758872 0xb4c17388951047) (w 0x22520bac175088e 0xf2417388b103ae 0x5d40ce89e7088e 0x28d43f1887d0fe2)))))))) (q (q (q (q (q (q (q (w 0x142428888d107fe 0x1c84026849d0a2a 0x5d610d88f30e86 0x5d43f1c36b11a1) (w 0x8d41d286f30eae 0xfa406686050dc2 0x10144af417584c2 0x28540128484906b)) (q (w 0x1f3444a88ef0186 0x2934315805100ca 0x23cc17188e306a6 0x145428484cd0916) (w 0x1b321a9c3770e86 0xaf41a987cd8eae 0x86c0ba82431186 0x243430486070c0a))) (q (q (w 0x1274284826107d2 0xe8c46c4175809a 0x1b840ba89ed0de6 0x22620bac0cd0c0a) (w 0x1f3406389010e0e 0x238409f8141118e 0xe941d18a4711d6 0x1bcc50586f106d2)) (q (w 0x142428a817513d2 0x1b8410d849d0a22 0x1824302804d0916 0x50613080cd121a) (w 0x5d60ce89f311a1 0x22c444a808313ed 0x4bc0dc81c113d6 0x181c10d88d113e6)))) (q (q (q (w 0x90c52382c706d2 0x1bdc0268261074a 0x3342b586050de2 0xe9446181750dc2) (w 0x15ac37886f706d2 0x9840a086050dc2 0xe8c46c821b019a 0x1b840a0856b0dee)) (q (w 0x2882066c0cd0c0a 0xee436e412f87fa 0x251c41641418776 0xb8422441758996) (w 0xd4e1ce86f684c3 0x208a1ddc3dd14f9 0x129422343e9860a 0x111c4b7834e894b))) (q (q (w 0x1c1e2b386f08c0f 0x1bec3988511093a 0x13430486e10c0a 0x1bc2302c0cd11da) (w 0x181447a48238dc2 0x20b61c286f28c0b 0x23e244cc4ed0be1 0x22fe30280cd0eb2)) (q (w 0x20fa463caad0891 0x1d1c45f487d90fa 0x56c0cd46058c0a 0xd8245fc423022a) (w 0x4b2466c3910222 0x19c31582591572 0x18ac033825891ab 0x3dc14b8216921b))))) (q (q (q (q (w 0xf7c19e833b08d6 0xf8419e492183c2 0x10da49ac217004e 0xa14235846303aa) (w 0xcec49a82970506 0x25161bd88c8926b 0x32c107892101f1 0xa2419e8a63004e)) (q (w 0x104420b83110776 0xd7c46c89218ece 0x1b8c4a2831106c6 0x251609083690492) (w 0x11a423282ef0775 0x1c642f6833a928f 0x1be437a86d10daa 0x25be06580f892bf))) (q (q (w 0x119423582fb1211 0x1b6414b833a935b 0x23424f2c29b0e32 0x31a4a2c375128a) (w 0x19d439249e98152 0x53e0a787ac93d7 0x1ad243dc87d10f5 0x21cc440487d9312)) (q (w 0x27b6490835e9313 0x1b8431a87630de5 0xa0c142843493e7 0x18bc2ed8610942b) (w 0xc5408d4a178dc2 0x46208dca1b067e 0xc32510c0050006 0x11a423282c30532)))) (q (q (q (w 0xc444f68362944f 0x21ac3d0812493db 0x22c43e1819f01be 0xcf40f783df04aa) (w 0x22e408c80cb0236 0xeea08dc0fd0242 0x7542348465057a 0x86c024835b0236)) (q (w 0x1bcc30b855d0622 0x1bd42b388e300ce 0x1c7a08dc7670dc6 0xa8414b846b0b9a) (w 0x10441dd82891542 0x1bd408d8aa7058a 0x2a8208dc6e30ece 0x236212ac311151e))) (q (q (w 0xdec1b488c90236 0x11d42f3411b928a 0x19c03088928f87 0xf4c1f18288928b) (w 0x28ae2d0873487c7 0xcea51bc6450ded 0x28f61428313042e 0x46e1ba811b11a1)) (q (w 0x4924f6c6e313d9 0x2342255c4ab153a 0x173438d4a4586ea 0x1341b14a4d8db2) (w 0x144c3504a578096 0x19fc34087ac94bb 0x29ce2ed860c8cff 0x1ac453ac87310cd)))))) (q (q (q (q (q (w 0xcfa53ec5fd109e 0x2a1e07a814d003e 0xf8a547c9110d61 0x2a66234846b082e) (w 0xbc414483e31471 0x176251cca9905fa 0x210a2a0c5870a82 0x257c49a484390e6)) (q (w 0x1d9c12488c907c2 0x1b8c36f86d50ad2 0x2a6e41d8846926b 0x22941b4836d1269) (w 0x195438c49358236 0x1b8c49a88d0953b 0x26264c4884e926b 0x232255ac6e311a1))) (q (q (w 0xbf420e4abb87c2 0x214255fc46508d6 0x24d446c485190d6 0x203e407884a926b) (w 0x1bd2425c08313fd 0xda44528569126a 0x46e46c87670236 0x106c399860306bd)) (q (w 0x211643588448c07 0x24d60a5801d028d 0x2b06370862f0ded 0xd0a561c6350df1) (w 0x29d44054ac581e6 0x19429984ad0d6e 0x29d615e84689017 0x2b1e1ee83bb083a)))) (q (q (q (w 0x119423582fb0839 0xbbc05482d09593 0xf741dd8ac7083a 0xbf414442d19592) (w 0x11942358411082e 0x2b1e11e835e87bb 0xa22565c48b0bfd 0x54c1de4acd8822)) (q (w 0x1b9c20d835e959f 0x7400f834295a3 0x2b5632f871895a7 0x269a56bc76113b1) (w 0x10430849a7857e 0xd0c18989a695b3 0x1cca4d3c46b067a 0x1b6c19d4adb8dae))) (q (q (w 0x2b7e29984ac95bb 0x2570c4e70bb1 0x25c0a744338866 0x2b8e0d0816502ce) (w 0xd7a572c0650959 0xd8a573c41714ea 0x10e408d4ae98482 0x2bb63b3899295d7)) (q (w 0x79c1b483e108d5 0x2bae3b38aeb05a6 0x10d2577c0a7018d 0x29405b4435875a) (w 0x10962158424814b 0xd7a578c213067d 0x10ac3998af38592 0xd8a57ac6e70df6))))) (q (q (q (q (w 0x2bde1888905058a 0x111457cc96b0e55 0xa2257dc7410cea 0x2bf636886ff15ee) (w 0x10d64828af70869 0x47a549ca93067d 0x2bea57fc0050006 0x2bac3cf4afb85c6)) (q (w 0x1e7e1b486f50dc6 0x225a575c6750d61 0x1e7a580c2e305c2 0x1ff43fd479f8eb2) (w 0x2c0e20284448ff7 0x10d2582c2bd06b9 0xc4419e8af71082 0x1e7e2b4879e960f))) (q (q (w 0x2bd61888af51421 0x1e8a584c3e111b1 0x24842314b0b9536 0xda41248b090ece) (w 0x23643cf811b05a6 0x1e8c54d85e69243 0x1c7a54dc19f024a 0x91431782170542)) (q (w 0x7842e680f9000e 0x95419e833b08d6 0x2bb44168af707c2 0x23643b389ed0dc6) (w 0xda412483111242 0x46e3cf811b05a6 0x24860ea841d08d1 0x1e7c08d8a451149)))) (q (q (q (w 0x1c00180f88237 0x2916024835e93db 0x2292427c873109d 0x46e3cf811b06fa) (w 0x1e7e1f283d50511 0x21ce3cf82c302f9 0x11a2576c6d90e65 0x17c2582c417160a)) (q (w 0x15a44c94b098536 0x1ff43d84b0d86d2 0x2c363ac8b0c8f63 0x234208dc11b1191) (w 0x2c36586811b06da 0x22924bbc56712ed 0x46e586811b06f6 0x1c5c2fac6d70be9))) (q (q (w 0xa242138734961b 0x269c2324b0f8e06 0x1b4439c49a787c2 0xc5408f47378e6e) (w 0xa7c10b411f8622 0x1b8c55347398046 0x3561dc80d4954f 0x25da1dcc6e31059)) (q (w 0x3cc48a482d8ec6 0x244e1b78912922b 0x9524bbc07913ad 0x1b8c4664255870a) (w 0x26361c7898c919b 0x27924ebc3771515 0xdbc54b49e587d6 0x29863748a609517))))))) (q (q (q (q (q (q (w 0x247a54bc1d11591 0xdcc3cc491f86de 0x26f61bb89bc8f33 0x202a541c55f1505) (w 0x1174439480b85ca 0x180e373860288bb 0x2102168c1d105a1 0x37c54d484195ee)) (q (w 0x1dde3bb800090e7 0x23b6c76d0001 0x1f2414040018eea 0x1f263e582808eeb) (w 0xaea140c7cf0501 0x204c26542bb8faa 0x1f3e40a84ca8f97 0x132a3eac8190995))) (q (q (w 0x207426548139036 0x1e3e435878e8997 0x1e4215dc86b0575 0x20ec3d147919076) (w 0x1ebe3fe87ae8f47 0x1f2a3bac8750ee9 0x21dc3b647cb90ea 0x1f2643b87c88edb)) (q (w 0x1ee23e7c8770f9d 0x21c440147b990e2 0x642f80008ffb 0x1f52140c85f0501) (w 0x20bc3c647d590be 0x1dde41787768f1b 0xd72401c82f1025 0x18ac405481394c2)))) (q (q (q (w 0x1136226845c9017 0xc9a22ec393133d 0x7dc2f5481583ee 0x206e0fb83229033) (w 0xcfc549801f042d 0x20be3748610903b 0xa9438d483b8472 0xafc187485f8ce2)) (q (w 0x21c614b821890d7 0x131a43ac4251335 0x10c243bc54b0c9e 0x1bec5058735059a) (w 0xc44104833e9337 0x217e42f8716933f 0x224e47482e71125 0x14d412d8a130d6d))) (q (q (w 0x11a2509c2e500c2 0x107e3cf844d083e 0x119417782fb1599 0x105c234444d88d6) (w 0x11343cf82ef14c3 0x2b262ba85bc9537 0x290220fc41f08c9 0x1d140df8a418aca)) (q (w 0x2c461df8448959b 0xc4c589c0270675 0xafc1448a3d947a 0x269c235846513ca) (w 0xd0c39c8178962b 0x2c6606f855a962f 0x156a58dc52f0959 0x37c558c12d1562))))) (q (q (q (q (w 0x29c42564b1d8af2 0x17843e3825a94e3 0x2b345388a7f107a 0x19c1718745037e) (w 0x14b453f4b1f8a5e 0x7bc2f34b218cae 0x156c06c83431647 0x2c9e1508670964b)) (q (w 0x2c964ab890f1649 0x3402984fb1419 0x59c09685bb0b82 0x1fe449e8a531072) (w 0x2c8422487f30fea 0x1d14171857901be 0xfb446c8aaf1162 0x24f61df862707c2))) (q (q (w 0xcec557c4f1164d 0x1b4436a87190e36 0x2ca64d48324964f 0x1c7c38d829b1345) (w 0x87c1128a0e9657 0x2cbe37d8734965b 0x85a58ac3e11629 0xcec19e80270542)) (q (w 0x2cc638f871b0db2 0x28f61898a3d0679 0x2cce17d82ef0511 0x19d459ac2230bf9) (w 0x149429684ca966f 0x2cee32b86ae9673 0x96259ec0db0259 0x16fa59fc12b068e)))) (q (q (q (w 0x1122391c6b50e46 0x1e944374b4185c6 0x1f1c3d28b3e9687 0x20f44378722967f) (w 0x2d1600087968e47 0x38c01b8b478212 0x1e94096812b04b2 0x195c5064b498f8e)) (q (w 0x216c32e4b4b83f2 0x40c219485b9006 0x2d36096812b01c6 0x2d3e02d80530865) (w 0x164c2654b4d969a 0x2ce42e085bf0aee 0x132a5a8c561169a 0x1adc35a86570cf6))) (q (q (w 0x7e4110843296a7 0x2d3e5a7825b04b2 0x298a4e3c575138d 0x5642dd4b5586fe) (w 0xd2a5acc57516af 0x40448e4b5b922e 0x3640f7834096bb 0x2d8637f871a96bf)) (q (w 0xa061e782810fdd 0x96a590c5771641 0x1f04529812d16be 0x2d3c59c8b5296bf) (w 0x2d8e27780a296a7 0x2d9644881c5115d 0xfec59f8aa514ed 0x11241e5844707ea)))))) (q (q (q (q (q (w 0x16543954aa58ff6 0x2d3c2654b67881e 0x13c6278871a96d3 0x12b412d85e10d6d) (w 0x3225b5c0670a5e 0x11d42564b6d8136 0x1fc0644b6f80ce 0x1d34597407f8136)) (q (w 0x1ce0398aee96e3 0x2fa577c6750bf5 0x17025b9c0a7013a 0x3fc0954b758a5a) (w 0x40c52a4b7780a6 0x7740e3888c96f3 0xab4157872696f7 0x2dfe3a6896496fb))) (q (q (w 0x196a5c0c6671211 0xa3c3e5c7cb10ae 0x196e147865a9707 0x2e16188837f0679) (w 0x17fa5c3c42d165d 0xaac2fe40398072 0x38c0964b89855e 0x11e45064b8b80b6)) (q (w 0x17ea5c7c55b171b 0x2e125c8c4ff0a0a 0x9c10b4b9387c2 0xe601b8038972b) (w 0x29ea5cbc4d90cb5 0xf845314b998a42 0x199c20e4b9b86fe 0xd0436c871a973b)))) (q (q (q (w 0x2e8626f85e2973f 0x85a5d1c6550e2d 0x14c55e4ba58cce 0x4b455c825a957b) (w 0x135426c877a974f 0x2ea6080834c89ab 0x25925d5c68f1415 0x3125d6c3eb0cce)) (q (w 0x252229fc0ab0a7e 0x2e743674baf8e92 0xb6c3e84bb188ce 0x8f43064bb385aa) (w 0xfb45d74bb58d1a 0x118a5dbc5791162 0x2e525dcc37f0832 0x2e4c5cd8bb913ca))) (q (q (w 0x12b25cac3e106fe 0x2ee62df8a099412 0x2eee2238a0104b1 0x95a5dec21d07f6) (w 0xfe43944bbf8436 0x1fd42214bc18f5a 0x1e945a64bc394a6 0xb545e084cb110e)) (q (w 0x1f045b44bc185b6 0x296e52d812c96d3 0x111a5e2c9310e55 0x10145a34af995f2) (w 0x20f43d28b57024e 0x2eca5e3c7430b76 0x1fec22183c30eee 0x16c0298b8f1052))))) (q (q (q (q (w 0x26243954bc981be 0x1e8440684ac9797 0x179c5468256979b 0x95a5e7c223151b) (w 0x246c0954bd18446 0x2ec25e9c40f0202 0x1d7c183854f03a2 0x2cd428085fe9763)) (q (w 0x1c92280c2230c3a 0x20142484bd58ce6 0x2b2e4e48aca900b 0x85c1508b590e3d) (w 0x2d661c28a6304aa 0x2aca5ebc6ff0e31 0x1fec3f68447049e 0x13ee27d85ba9567))) (q (q (w 0x37c5e484a5171d 0x85a252c05300b6 0x2f261c28a6304aa 0x1c625ecc68d0c25) (w 0x2f6e1448a110cce 0x2dde5bb8b8b14a9 0x2f225eec46d0951 0x10d65538435142a)) (q (w 0x1a2439886d70c19 0x182a5efc6350e9e 0x1a2406687310dae 0x2f7e3a7863517be) (w 0xd245f0c7ed10a9 0x2f962c9880297c7 0xd3a5dec2d51779 0x29ea48cc12b1232)))) (q (q (q (w 0x24c43934be78b26 0x124c52f880717d3 0x2f9c43087fd0d0a 0x164c1ff874317ca) (w 0x29545f387e68d0b 0x2464081847b08f2 0x2e3623d8b8c8fcf 0x2dba5f5c57916ad)) (q (w 0x243c40685e3172e 0x21641a487e50fd2 0x18a45e781f914aa 0x216648c810308ea) (w 0x9644c2c9850f79 0x2e7a42cc62910b2 0x14845e04b9787da 0x11d42bb86851772))) (q (q (w 0x38c5064bc18c52 0x29c455885210a4e 0x1fd42908b6897db 0x2f0434284471772) (w 0x18a423a8bed0aee 0x2da608089188d0b 0x1caa5e0cbc51061 0xff45b44bc5910e)) (q (w 0x111c4ad85ba96d3 0x1d5c1f689aa92b7 0x2fbe3a3896497db 0x4aa53cc62b14f1) (w 0x86c07e82591572 0x2ae6188835f120a 0x2d265b78b491021 0x2fbc5f8c6550ef5))))))))) (q (q (q (q (q (q (q (q (w 0x2166111885897e7 0x2462342c3ff0d0a 0x1a1634281030442 0x1f04503886916d5) (w 0x111a5b5c7f50fee 0x16fc41e87fb167e 0xeea59fc74505c6 0x2a5c1688947059a)) (q (w 0xbc414442d183a2 0x2efc1b142fd85fa 0x2efe5d689088777 0xd9609683650b7d) (w 0x16da5fac8330b71 0x1ce40b74a099412 0x2d6c3f84bf78682 0x16ec559883c97f3))) (q (q (w 0x2ace207859517a6 0x5fe0bf84890989 0x90a5adc3ff16b5 0x2f4e308860b0592) (w 0x156a551ca531545 0x8425f495992b2 0x122425f4bfb898e 0x2ffe1118bba97fb)) (q (w 0x1a7a589cb130679 0x13c45f74c01859a 0x300e1fe860689e3 0x1c9254ec3bf1539) (w 0x2d42602c5bb129a 0x215442987a51072 0x301e2d7856c96a3 0x1b7c4a88c098242)))) (q (q (q (w 0x303605480c49817 0x303e348842f0e65 0x30461c28af51791 0x109c5f786b90e65) (w 0x22e46078bdb1422 0x3044468822316d2 0x18d447886fb175a 0x19c2b281bf0492)) (q (w 0x238c60587470dbe 0xefc4a44b6991b2 0x2c7c5b585750892 0x2da447982e30e8a) (w 0x159446c81bf0e8e 0x2c7e47788e30c52 0x1a12563c429158d 0xee44688bbd07fe))) (q (q (w 0x19c2b281bf0eae 0x1d0c47788e30c52 0x1a9446c8b1f11ea 0x1d5c2b686f48d0b) (w 0x48446886e3070a 0xffc42c4b698b5e 0x1a1431a88f116d2 0x19c2b281bf0d4a)) (q (w 0x2c7c47a88ef11c6 0x10145a4468591b2 0xb8c5b5844707fe 0x1d0c34288f30a5e) (w 0x19c3148b1f11ea 0x6fc47788e30aca 0x124004468591b2 0x10d450a80cb06be))))) (q (q (q (q (w 0x21661c283110dc6 0x71400480a7017d 0x29545f34a2d945a 0x28b44588579178e) (w 0xa5c39c80d910b2 0x954550833d1642 0x24f431382e31792 0x1d1c3ab88f511e6)) (q (w 0x23bc12483b90e7a 0xe1418888d9037e 0x14c02d805111a2 0x2a8242cc061112a) (w 0x2bd460887190542 0x28b61c287470df6 0x2c7e2ca840515f1 0x17f4590c84f0fe9))) (q (q (w 0xd8c1f9821b088e 0xe1418886e3154e 0x2449e82549693 0x22e45a48117022a) (w 0xb8c3a28675163e 0x192c31c88f311e2 0x23640df88ef0c2e 0x92451688f50d0a)) (q (w 0x2d7c4d28ab89693 0x23cc49e862705c6 0x1d0c1dc88590eae 0x92451688f51692) (w 0x1b8c46c81bf11de 0x158446883850622 0x1b7c3a786f090b3 0x2d341698aa2934b)))) (q (q (q (w 0x14dc34984cb0f9a 0x199c269828909ee 0x268438f86ff0dfa 0x22c41ff8bed07da) (w 0x2edc2bc857711ea 0x2a8e3ab81bf0aea 0x2f6c2ee83130db9 0x1f3455cc6910d12)) (q (w 0xb4c17088950a9e 0x2d2637d86df0eae 0x282c1f9859112b5 0x2d2455c895b82fa) (w 0x2ae63ab86df0df6 0xc4c269869317b5 0x2e7c1a0870d0b0a 0x225a4c3ed0cca))) (q (q (w 0x85c5a480ef00e6 0x199c2a781c500fe 0x1f9c1108b8c80e7 0x2fac2c984a5163a) (w 0x1b3c3e680731162 0xb4c17088950a9e 0xffc47787570492 0x2ae447a8ab31172)) (q (w 0x6fc42c86851546 0x9342f4407391b2 0x2e3426a84d90f32 0x170452a859317ce) (w 0x20e45c58abd0b76 0x1fd43fc890f14a6 0xffc03984470fe6 0x23bc5518ab911ea)))))) (q (q (q (q (q (w 0x216434288d9037e 0xac26140738ac2 0xd045fb8217017a 0xc4c1da8b5d01b2) (w 0x14445ed83091172 0x282c1f982bf0b4a 0x14dc347817d0f9a 0xfb44d0858509a6)) (q (w 0x15745d686fb17da 0x134a03fc7570de2 0x1a443478a1109e2 0x2cbc0be88b90b46) (w 0x1bec3ab83f307fa 0x13c42d1858e849b 0x303c5088b0f175e 0x37c1268b5d1172))) (q (q (w 0x2eb42ae807f1162 0x261c47a86f10df6 0x16bc3ab80730e86 0x1a1446c81bf0492) (w 0xfec140407390b2 0x2a94223844907ea 0x19cc358886f0ff6 0x19c42ba828b12b6)) (q (w 0x2fbc278871b0caa 0x1bec378855d127a 0x6fc18e86df0e8e 0xb8c477862710b2) (w 0x236403988f30e8a 0x1f044348b5280ff 0xffc22387f50fee 0xb8c3a2807f11ea)))) (q (q (q (w 0x23bc03988f30c4e 0x1ce42c88d9037e 0x19543fd8b1117dd 0xb8c59a8a7d10aa) (w 0x2d3c402407f8446 0x14c4e487c10bfe 0x111c5dd87f10fea 0x19cc33b817d07e6)) (q (w 0xb8c36f874700fe 0x2c84223407f8446 0x1fc47a83ff166e 0x23cc47882e30e8a) (w 0x1cc30b864b0c72 0x6fc34284a310b2 0x22e2039c8ef11b2 0xb4444a407f8202))) (q (q (w 0x1bd4325856c849b 0x2c4c5d2833a8503 0xc2636886d50e32 0xf8418482810de5) (w 0x9242d781210eca 0x22e2140c073072e 0x9360d581bd049a 0x1cfc23183f316b1)) (q (w 0x23d42ae89e50b2a 0x1bd45e4819d1172 0xf8458a8b95145a 0xe5c12486e30eb6) (w 0x129614088f300e6 0x22e226cc50d0d41 0x108406c868596ba 0xa84231834307e6))))) (q (q (q (q (w 0x2dfc278867113ca 0x2c9c37a855d0df6 0x1f9e1cb875b07c2 0x2cda402c1210ad9) (w 0x302431c88f116a2 0x1bd43f388f50e7e 0xf84593824d0de6 0x189c25288d10eb6)) (q (w 0x1cc1cb828111e6 0x13fc2df407391de 0xd2a126c521094e 0x16fa140c10107fa) (w 0xec24844a59722 0x13ee27d85c08923 0x13fe1fd82270691 0x2de43f3c2290699))) (q (q (w 0x21663e88a770eee 0x13f627e84f90bf5 0xb4c13c44a5894a 0x6c062493d8436) (w 0x8c41af495b818e 0x7fe14981fe9547 0xa4e23d80e30ab5 0x182c302c6050c19)) (q (w 0x1272552c6df0e42 0x1be2559c04b0a22 0x28a55cc64b0eca 0x2c4606280c70036) (w 0x1bd258ec0f30679 0x1d444e94b218eb2 0x2d2628884a0966f 0x2d3604180f50299)))) (q (q (q (w 0x17225a7c6e702f9 0x1d7438b45c98b8a 0x15a43718b2096a3 0x2d6632f871696a7) (w 0x107e20d86e7083d 0xf543cf82fd14c1 0xac10b43dd87ba 0x207640e814c96bf)) (q (w 0x2b62574c6e915d1 0x15a459b4ad9807e 0x274e3a989d2966f 0x1e7c23186bd16fd) (w 0x107a5b4c17d0d22 0x1824122441f8e9a 0x5f2304c04d0592 0x1d7c1ee4b6b8e9a))) (q (q (w 0x2e2e3ad86f487bb 0x1ada5c6c7570de9 0x11d45dc4b918a6a 0xb9c29a8a7e972b) (w 0x72c087814a974b 0x12342fd4bad80de 0x19d439546778cee 0x2ef62028595176f)) (q (w 0x2f1e35a8a670b81 0x532184c309164d 0x11f25f5c147007a 0x85a23ec7690ffe) (w 0x11923ffc33f1526 0x83c2f84bed8eb6 0x1b843794bf78cc6 0x1b8431a86f29813))))))) (q (q (q (q (q (q (w 0x182c066860c9817 0x30462ed85f0819b 0x1d3c609c63f0de5 0x3c403d8142982b) (w 0x18bc2ed85ee982f 0x2bce1668af29833 0xc443718a45154d 0x306e4c485fc948b)) (q (w 0x2c6260ec7571825 0x2bb45684b1988ea 0x912576c23d0d2e 0x2ccc5274c1f8092) (w 0x176c0664c2187a6 0x1bca611c6e10c5e 0x3072612c6e10c5e 0x11aa613c65f1272))) (q (q (w 0x2a5a614c1dd1666 0x1b7c5974c219842 0x30b63a987349857 0x1c9a617c06315bd) (w 0x7a454d4c319312 0x2c662b18b189537 0x156a619c2e70d69 0x179261ac55f08ea)) (q (w 0x63c0b84c378c32 0x152c2eb418f8312 0x25fe1c9897e8baf 0x27fa61cc5db0db9) (w 0x6fc09349ff8102 0x15e42ad4c3b86e6 0x1d6c4cc4c3d81be 0x1cdc1678198987f)))) (q (q (q (w 0x310e05881989883 0x31161cc820b0685 0x310a623c0e70649 0x2fec5fe4c438b3e) (w 0x1bec1f2871897fb 0xe944cb4c498cd6 0x312e3338bee932f 0x28aa626c6fb181d)) (q (w 0x1d6436f86fb085e 0x31463ac89d8989f 0x51a629c7e11091 0x31561d1856903ce) (w 0xcf209bc1cb026d 0x192c4d24c57873a 0x316e1cb833c98b3 0x40462ec36f0695))) (q (q (w 0x72c043814298bf 0x30ae3a38c2a98c3 0x30f2631c6391045 0x1fcc4ab8c3d8ac2) (w 0x2fe65fc844298cb 0x1be2633c2e1088d 0x31a62b483a30ece 0x31ae37086350de1)) (q (w 0x317a636c62f1045 0x7242e94c5f881e 0x31c619a85f098df 0x30063988c010e69) (w 0xc143664c738dbe 0x265e2b5899698eb 0x1c7a35ec6bd08cd 0x6cc2214c7795c2))))) (q (q (q (q (w 0x31ee0d4844298f3 0xb142344c7d87fa 0x197c5eb4c7f84e6 0x32062ed85f297af) (w 0x244a641c3ff0695 0x18ec37b4c85877e 0x322617186b4990f 0x2f12645c8690d65)) (q (w 0x253c3954bc58fda 0x1b54375833c991b 0x32461cb86f2991f 0x324e37d83ed15a9) (w 0x3256367850d0d91 0x1b22626c7491899 0x6e42214c978d26 0x326e11d82769933))) (q (q (w 0x1bda64ec1b9147d 0x86c12c4c9f8722 0x328e2a584c89943 0x1bd2652c23904ed) (w 0x15d45d14ca78e8e 0x32a63ab86f29747 0xd8a655c41b06b9 0x18d46544cad8472)) (q (w 0x1b8c3228c9e995f 0xb8421f4cb18ad6 0x82c076833e9967 0x32de046814a996b) (w 0x8525d5c59d1755 0x56c1de4cb9853e 0xef61c0833c82b7 0x32ee31e808504ed)))) (q (q (q (w 0x12fc5fd84ed0911 0x32fe16186a0997b 0x330610583130675 0x1b224bdc2e912f5) (w 0x1c7c511868d05da 0x3316374835e9987 0x1222241c6e10905 0x137c2654cc78052)) (q (w 0x28a63748a289993 0x332e204840d0f59 0x852528c73f14a1 0x17bc14e8ccd8056) (w 0x1b5c668c5f1199f 0x1d5c32f898f0e2e 0x290639f8a4099a7 0x19da66ac5db1075))) (q (q (w 0x6bc44646778c3e 0x6fc44e4cd78382 0xed61da815e913b 0xa225a7c425169d) (w 0x1c5c1528cd9875a 0xcbc18d4cdb8e36 0xed40c9432f819e 0x269e3ad89a6876b)) (q (w 0x1a7a66ac63319a9 0x2b9a66ec2cf0a36 0x2f0c0934cdf8db2 0x203e40785fc9787) (w 0x29ca551c4171545 0x1840964a73847a 0x338e40f89fc99c3 0x33962c386710e31)))))) (q (q (q (q (q (w 0x1192673c20f1551 0x1b940be4ce9839a 0x2f2c2fe4ceb8d12 0x19343a786f29797) (w 0x33be276848499db 0x33c636f87510de5 0x3182679c7531921 0x14c42e04cf58732)) (q (w 0x2f6611a8bd899ef 0xf461c983d11981 0x127267cc1b10259 0x33f63068cfb8a26) (w 0x1be267fc31706bd 0xe3c37b4d018ad2 0x159c37c4d038dc6 0x13cc15386709a0b))) (q (q (w 0x2dd62bb8b74854f 0x1c6a5a9c39116a5 0x1b8c64f4d078b16 0x33a61cf8ce8993f) (w 0x1762684c6910f3d 0x1ba45394d0b8a16 0x2b3e18b8ace94e7 0x2e2a686c29b0ce1)) (q (w 0x14343514d0f8746 0x1212688c6c90d9e 0x1514367402b8056 0x161c63b45458cca) (w 0xb4c1df846a98ef 0x331e2758cc69a27 0x3122522c3851489 0x1d246754c498e9a)))) (q (q (q (w 0x329e36f8ca699d7 0x267a679c6df19e5 0x1b945ef499f8702 0x33637080cc97bf) (w 0x30b2563c6e9158d 0x1b8461c4c2d8dbe 0x309e3ab8c269873 0x120a649c7491925)) (q (w 0xe6465a44838c72 0x2f6631b8bd8996b 0x2af2577c61915dd 0xdcc1404abd86ea) (w 0x2ef63a08bbc8503 0x31f2278c6fb09e1 0xe5c4d34c7d86e6 0x11763a6845c934f))) (q (q (w 0x2c7a5b7c62916dd 0x1d545df4b1f835e 0x2efe1748c7e8eab 0x2a6a576c6e915d9) (w 0x18745e74a9b8ec2 0x1c8e39f8722979f 0x10d25b4c74d16d1 0x18dc6614435870a)) (q (w 0x2cfe1b98b3e98ff 0x16ae2d584d10b59 0x16b630786d30c25 0x32d2307c6df1829) (w 0x187459a4613862a 0x13c63a384f0966b 0x2c7a5b7c56316dd 0x10ac5764b1f8e86))))) (q (q (q (q (w 0x305631f8cd295db 0x2cfa21ac6e30869 0xa40bf4b3f837e 0x80c5cd4cb5898a) (w 0x132e2bb84ca9987 0x1dda669c1f70bcd 0x222445140db81b6 0xa9c0bc4889928a)) (q (w 0xeac01c8a0e9147 0xd341298323055a 0x1fb43e387e10692 0xa3419142ad8446) (w 0x1f1c3f082ad04a6 0x2614129428d8446 0x88c30e8b890572 0xe43bb42ad966a))) (q (q (w 0xc9c2f3834d002e 0x1ef44d4890f122e 0x88c30e81f70f7e 0xa340078326802f) (w 0x1a9c32d428d8fc2 0x21242f385e509b6 0x5c12b8253051a 0x18743e8877510ae)) (q (w 0x2cd40fb82ad0446 0xa3c26d87ca802f 0x21242f385e50d4e 0x94c59a8501051a) (w 0xa36111861d04ae 0x95a156c1fd064d 0x282a112c22500a6 0xe3c37945018e96)))) (q (q (q (w 0xbfc367465b8dc6 0x7240b046a78cce 0x5dc0bc80050eeb 0x268242bc739042e) (w 0x32a25c4c6fd0b0a 0x13b438f4d158c9a 0x34661c289929a2f 0x17c468dc4eb0055)) (q (w 0x347632f8c270bde 0x179a68fc64d0cb5 0x2e1a629c32718a6 0x191c1394b878dce) (w 0x348e1d583489a43 0x1b72157c2af0bf9 0x1c7a692c6fb0dce 0x2c72693c66707d6))) (q (q (w 0x8dc13b4b1d8732 0xc07d4d2980ea 0x195c2f140fb800e 0x70c0af4d2b88e2) (w 0x23d2696c1990336 0xd72697c8b90b2a 0x34c620b82310266 0x6de44681b71151)) (q (w 0x6dc0d281ad1115 0x14d429888e8836f 0x342e68585d29a67 0x1c72505c7471415) (w 0xa3c42d4d358b16 0x27aa147c6af0d6a 0xc441de494f929e 0xb2c1518cd8877b)))))))) (q (q (q (q (q (q (q (w 0x6544c0817102e6 0xd2401b81068597 0x21f439549818696 0x64e0e9819290fb) (w 0x33662a3853d09a5 0x16ea5c3c74b170d 0x16a269bc5bf09ae 0x101463d4d398ade)) (q (w 0x34ee3238d0298f7 0x34f603a823704f1 0x8b269fc7571a3d 0x1ca26a0c7770f76) (w 0x350e3a18595080a 0x28fa6a2c92506c5 0x18326a3c37901ca 0x35262ed82390c66))) (q (q (w 0x352e47781f71185 0x3536328808d04f5 0x221c3fd87e30885 0x1d0c0d784051a86) (w 0x353e10d82708fc7 0x23ec23a8b830bc5 0x16fc69b85210a5e 0x21fc48785950abe)) (q (w 0x185c22288851072 0x110c3b586470c9a 0x10146a188870ff6 0xca25c1c743035e) (w 0x179c35585bd0ab2 0x86c13881ef0bca 0x224c33a80870bfa 0x2e0c47388e511d2)))) (q (q (q (w 0x21fc48787e10b2a 0x221441c8881109e 0x185c1b4844505a6 0x1944323863b0c9a) (w 0x221c3fd84430ed6 0x1d0c0d784051a86 0x1fec2218379114a 0x6bc2028d43110e)) (q (w 0xde445245598e86 0x350c44387fb0886 0x1aae3a181af080a 0x265a5c1c55d1a05) (w 0x2f2c4734d518dc6 0x1ab629786a90d5a 0x8e43568ca911e5 0x354437182790436))) (q (q (w 0x165444288390b7e 0x1dac3f185590d56 0x1114169844306d2 0x10146a188870ff6) (w 0x225a356c743035e 0x32a469988930a5e 0x354437186ad010e 0x165444288390b7e)) (q (w 0x1dac3f185590d56 0x1fec222844306d2 0x6bc2028d43110e 0x1f8c2ac8b830e86) (w 0x221c3fd84430ed6 0x1d0c0d784051a86 0xd8c11882888ab3 0x1aae36886d90dfe))))) (q (q (q (q (w 0x9c011816102ed 0x18645e54161800a 0x1da43c546ad8cea 0x1ed2036c06d0ed3) (w 0x806100878b8eee 0x1f8e0eb80870295 0x1ee653b87b90455 0x21f2449c6df1415)) (q (w 0x14bc35a48978a5e 0x1b7c37088fe9707 0x23e43a2890091ff 0x1d043a188f691f3) (w 0x150c36348f791f2 0xfd45d948f98cca 0x345a699c4430892 0x34245b54d1789d6))) (q (q (w 0x9e400f82729a13 0x354636c87169a87 0x8026a9c19f1515 0x35561918325002a) (w 0x2d326abc2110bed 0xe045314d59872a 0x356e1188a328703 0xe3c371835d06c2)) (q (w 0xd746ad88749abb 0x3d41c18af09ab7 0x357e212873a95e3 0x28326b0c3c9188d) (w 0x1ba46564d6388de 0x35963718b8c995b 0x17c26b3c37500e5 0x86c3064d698056)))) (q (q (q (w 0x35b63748d489ad7 0x96a6b7c0410939 0x1343054d7183ee 0x1b545894d738c1a) (w 0x52c065814c9627 0x35de40f82589aeb 0x2aaa6bcc2230691 0x88c48c4aab8446)) (q (w 0x34163228d049233 0x35ee3a986df0e65 0xc8c2048295002d 0x272448b89a91af2) (w 0x1efc48785e50f7a 0xd8200bc61d03ee 0x94a14ac35f183e 0x27e41914017802e))) (q (q (w 0x121260fc1f704b6 0x33342f74d7d8052 0x3c40a14d7f8be2 0x360e3728b6a9b03) (w 0x1c02580471a59 0x1240228d2c9b0b 0x46c4614045800e 0x46e2b3849c8093)) (q (w 0x34b61c6811106b9 0x1f4a6c3c6751705 0x11026c4c3c1078e 0x7dc00b4d8b92c2) (w 0x2eea00bc61d0446 0x334a6c6c1bf00ce 0x6fc2234cd388ea 0x3ac0858c609b1f)))))) (q (q (q (q (q (w 0x1b9c2168a2a9b23 0x365636a833a9b27 0x94a6cbc06704b5 0x1342504d99965a) (w 0xfc13182449b37 0x367618f844884c7 0x30126cfc80f145d 0x86c51a4da18ac2)) (q (w 0x36960f7832a9b47 0x6ae2ca81ab129d 0xde44a7c0e51651 0x5860b082169b4f) (w 0x36a632c86570f59 0x2ffa52dca5b0891 0x209c58c4bff87fe 0x2de453b4dab8fbe))) (q (q (w 0x179c0ff85e29b5b 0x7cc16d825a83ff 0x7e423d85e683e7 0x11c45d085c09b5f) (w 0xfe439344718a4e 0x36c63e98b389743 0x36ce53b822114a9 0x11a26dac2e30881)) (q (w 0x15dc2e04db7870e 0x8b43e487b69b73 0x100c1fc87d09b77 0x36de20c8db69b7b) (w 0x12c625b84b10bed 0x17f225bc0811b01 0xc8a15cc2b10572 0x1f8422083490496)))) (q (q (q (w 0x2602125c7fb0fda 0x8843bb4b45968a 0x36fe23a8b249b03 0x319a06bc31901ad) (w 0x15d42e04c678382 0x370e3f08d609b83 0x27625c3c5a1170d 0x162c5cb49d98eba)) (q (w 0x20ac2bf4b978eba 0x9c07c457f8faa 0x4a2415cb931736 0x1d845984dc580a6) (w 0x19d41474dc787c2 0x71c0f088ba851f 0x372617182589177 0x372e1e381fb0655))) (q (q (w 0x373632f86410d9d 0x26e607983831371 0x11aa655c3891955 0xd826e7c3e10ec2) (w 0x18426e8c3890836 0x105c1444dd38482 0x375e1b08dd58822 0x3766007801504b5)) (q (w 0x376e1ca81e71b9d 0x1eca6eec41908c9 0x13a3d9c1f703e2 0x1b9c6e8404f814e) (w 0x377e26f865c9ba3 0xfde1fb840114ed 0x263c1df8da51619 0x8c65c44018cbe))))) (q (q (q (q (w 0x32e60288258961b 0x36960f883cd0655 0x3786373841b0e69 0x14026f1c6d70bdd) (w 0x17ba6f2c6e50d2e 0x19ac10a4de78c5a 0x379e2ed8de69bd3 0x1ada6f5c11706b9)) (q (w 0xfec3e84ded85c6 0x37c616984689bdf 0x2d940e881c71115 0x22cc0ea88a896cb) (w 0xbd448448b39176 0x17c245dc46508d6 0x37ce32182070cc6 0x25ea6fac075048d))) (q (q (w 0xd0c19e845d0626 0xf544bd445d87c2 0x37e64bd84689bef 0x22ec1f283d51212) (w 0x1bfc67248bb8e9a 0x27944bd8b2b07a2 0xf846e7897f05d2 0x1194208897a87a3)) (q (w 0x25ec530497f88d6 0x29864bf83d50f3e 0x1cd2672c42f0511 0x6626fdc6e7084a) (w 0x2be08780af076a 0x3202016c09b0059 0xf1c3e843b58c66 0x197c2fb4c818782)))) (q (q (q (w 0x33740cc4dfd8c86 0xa2437284270e6e 0x10bc6204dff961e 0x226c073889e9883) (w 0x27c338489b915a 0x227e0bc871d013a 0x242e29c84951215 0x222a6ffcc411bfd)) (q (w 0x2232700c1c30396 0x223670088a903ae 0xed2700c0870299 0xbac05f4e038416) (w 0x5c40bc818b1446 0x288c4a441718136 0x44c4ce4e058e96 0xbb417c8288933b))) (q (q (w 0x2740a9828885db 0x381e511817902e6 0xe0245dc39f1175 0x108c14443818416) (w 0x37dc6db44238852 0x1b64105889e9b6f 0x37de1f6833d0686 0x227c38e84f30141)) (q (w 0xd0c36c820313b2 0x241c58e8c4502f2 0x227e1cc83ed01e6 0x28424ecc4251ab5) (w 0x23e438c86cf0586 0x1c7a2a1c6650a86 0x5441654c45853a 0x356e508871a8597))))))) (q (q (q (q (q (q (w 0xc8a704c0790985 0x30ca705c3c703f6 0xf41384c338a66 0x162c6208e049c1b) (w 0x381618c8cac9883 0x31063a585a11881 0x6600c83c70401 0x20ea100c0a90181)) (q (w 0x383e31e8cad0db6 0x260a708c6550bc9 0x37dc10180a10db2 0x241c1a18179067a) (w 0x260e11c8cc48143 0x37aa1e8c76107a1 0x36dc4bf4deb846e 0x37de17682789b6f))) (q (q (w 0x36de3b081d51b6d 0x384e03a810f0285 0x98a165c10b0595 0x11840a182310472) (w 0x118620c81111a5a 0x11ac696c2f50839 0x25ec4904ce999d2 0x9c270ac3e507aa)) (q (w 0x358a70bc23300ea 0x19f4393447788ee 0x386621489ba9ac7 0x1ba466a8a5d1a91) (w 0x12d418b8df69a93 0x193c11c8e0f195a 0x1d7429d85d49bef 0x386e33e86b09c1f)))) (q (q (q (w 0x283a70ec79f08c9 0x197c6f14a0f81d2 0x387e0d888909bc7 0xf8a710c5370d45) (w 0x25fc54c82e985d2 0x18ec67e861092ff 0x388e52e860c99fb 0x1ad2712c5671281)) (q (w 0x14d45e34e2794ce 0x2a4c6eb8b069c53 0x383408c4e2b8622 0xc08980f89c1b) (w 0x1d1c4a44e2d8196 0x341e3ac8d069293 0xbe46fb8d6f04f1 0xb3452e85130512))) (q (q (w 0x18ec492883b0dee 0xd8c18b86db06ba 0x15ac65b42f98dc6 0x37de31d8c08996f) (w 0x1832717c2071551 0x70467b4e318d1a 0x38ce2a885d899ef 0x167c7074e358eba)) (q (w 0x3cc0eb80a09c1f 0x1c45b94e3787da 0x38e63ae8b5896e7 0x38ee32f86430be1) (w 0xa22562c3ed1589 0x2aa41444e3d8cd6 0x390627584849c7f 0xf4264dc63d1935))))) (q (q (q (q (w 0x2b7471f4e4383ce 0x9ec15e8a111982 0x2343248cc184ee 0x43c49d4e3f8416) (w 0x1d8c37c493b80ea 0xbac13c4e458c9a 0x3926376827a9c8f 0x1322725ccef0be1)) (q (w 0x5fc26685090912 0x393e2b48b209c9b 0x2fba728c7fb10dd 0x1832729c4f10ce2) (w 0x9e272ac7270ce6 0x82c6604e578586 0x19343ab86f89983 0x321e3708c869cb3))) (q (q (w 0x17cc2f8802919dd 0x1b4c36a833f19df 0x39765f085fc9cb7 0x382264dc0791935) (w 0x270224bc4970a6e 0xa22704c6df0e8e 0xcf41a183130406 0x2dca1ebc3d71cbf)) (q (w 0x1b443794b7385ee 0x17f261fc75b187e 0x3892730c679044e 0x16242694e638eb2) (w 0x394422345838b06 0x30b62108c2c8b13 0x4aa39dc69b0e75 0xb3466d4bcd979a)))) (q (q (q (w 0x282e37d8c2b1416 0x31ba732c6fb1455 0x15a47224c6f8b16 0x25fe0f0897e9c8b) (w 0x191c1058e5b1381 0x1a5437285009cb7 0x399e2b7858e8a03 0x15b272dc39b1cb5)) (q (w 0x15b44e94e698ca2 0x39b62b589409cd7 0x33b2737c20b1b29 0x29a47184ced8dbe) (w 0x39c636b86ff0512 0x1c64232866b0839 0x386e16c8e1a9ce7 0x22da73ac0550251))) (q (q (w 0x2c2413a48b783b6 0x8e467e4275840e 0x33f62118d5c9613 0x83424086d30be5) (w 0xd7439689249cef 0x2273cc239195a 0x18ec73c4e7b94ae 0x39f64d78d609cf3)) (q (w 0x91a25bc1c3096d 0x39fe13d8277057a 0x3292665cccb0e4d 0xb4c35a4e818c66) (w 0x19ec3d64e838a3e 0x3a1e32386f69d0b 0x3a260de85350b81 0x33fe4bd845319fd)))))) (q (q (q (q (q (w 0x296a745ca5507ed 0x296e0dd806305ce 0x25fa746c42906cd 0x1b8c584497f870e) (w 0x39161d28e449613 0x49a2ebc5670bad 0x191c32d4e8f8352 0x3a4e1c78df69d23)) (q (w 0x3a560d483fd123d 0x1bca736c3a51cd9 0x12d413c4e978c8e 0x1be274cc2391076) (w 0x22cc2324e9b8c8e 0x3524166835c9167 0x111a74ec2391ada 0xa2274fc1c105ce))) (q (q (w 0x3a7a750c2f705d6 0x3a8e29a81c112ba 0x39419280191529 0x6cc096401986f2) (w 0x320e1b58c829d4b 0x2e9230ac49d0c29 0x6b45284ba58e8a 0x37be1fa8dee835b)) (q (w 0x1b9434b842f02f9 0xf5420e8df89d4f 0x33a60e68ce907ca 0x37e62028741176d) (w 0x2592754c3bf02f1 0xbb464b4eab8cd6 0x3252756c3db1446 0x197c7568bd705da)))) (q (q (q (w 0x192473b4c958c86 0x39de3f089128c93 0x2942757c08b04f5 0x14d41738e270382) (w 0x14a6294857e94a3 0x9b471d85450911 0x21dc5fd84bf04d6 0xe946fb426b8a96)) (q (w 0x15161c7899284db 0x21de3578a670b7d 0x293c4c9cd2d08c9 0x39a42a24a67838e) (w 0x2f540664bfb8cb6 0x38544c9846a97ab 0x2724146499383aa 0x1ece0fa87b29a5b))) (q (q (w 0x341a70ac2bf1655 0x14242ea4e3b87ce 0x19456f4e698a22 0x2b962988ae49d63) (w 0x212441f87c71a59 0x2422696c1f70bca 0x16343384c499892 0x29b60328a6c9d67)) (q (w 0x1bec3998517165d 0x15ac32286f89d6b 0x2c542e68b309d6f 0x279420e4eb987c2) (w 0x2f4a6e7cdcf08ca 0x6f46704cfb99f6 0x3af61bd88c29d77 0x3afe12280cb06c5))))) (q (q (q (q (w 0x3b06245821b142d 0x2512761c6390e0d 0xf545994ec59536 0x10640e8844d08d2) (w 0xe5c1f083089d8f 0x1f8440a4ec98eb6 0x296414a4ecb9052 0x1914383429586be)) (q (w 0x28447558b0e8e0f 0x290a587cb2f085e 0xa6c4844a438e72 0x7644f1896508ca) (w 0xb2434f4ecd87ce 0x3b462b48d0e9d9f 0x15a4721895f1629 0xf841cb875b03ce))) (q (q (w 0x390e36b871a962b 0x2e7638c8b9d08c5 0x259210ac29d0429 0x37725c0cceb1702) (w 0x37a42f94ddd839a 0x84c2f94de98bde 0x14dc3674ed38902 0x1bf417e847f09a6)) (q (w 0xc5c6624ed58bde 0x3b664bd82789daf 0x2b545eb86d71da9 0x1a5c6c14ed58cbe) (w 0x3b6e34b860c9b07 0xed6240820d0769 0xa3276ec8330b6d 0x7dc3f48ab710a2)))) (q (q (q (w 0x3b8649889ea9dbf 0x2c160e681111609 0x2660b3809915c5 0x1842571c2c314e5) (w 0x24246c14e239c46 0x3b526c1c79f07ca 0xe1c6db4ed58c82 0x3b8e6618dd49b6f)) (q (w 0x23a6e6c54b1b99 0x1f641954ee5807a 0x3ba65eb82fc9dcf 0x66a182c3050d9d) (w 0x29a476d4eeb81fa 0x2872534c6e50512 0x19943674a1d88fe 0x3bb633382889db7))) (q (q (w 0x1b22777c2f30f99 0x27a2778c6670532 0x1ba46a249e985e6 0x3bce15e86c89a8b) (w 0x34b2567cacf0511 0x1a445a74d2d8c3a 0x179277aca2307de 0x1a4c3634ef78c3a)) (q (w 0x3bce1648ef29df3 0x1aa35cc6b9169d 0xa5c367406b8382 0x3bee6bf85f10972) (w 0x1b443698cd115a9 0x334631f87570cbe 0x3bee31f8efb0bdd 0x19fa35cc6670d71)))))))))) (q (q (q (q (q (q (w 0x1c96394872507f2 0x25b2213c42719c9 0x1ae45f7496d8b16 0x1bfc5da828899cb) (w 0x345c0154efd8dae 0x2b5436b85ef0be2 0xae31f865f0eae 0x1bd2608c62d1821)) (q (w 0x2f5277fc6e30722 0x21943584bd58dae 0x1a7e34f817c9e03 0x2b8638b8ae110bd) (w 0x3b0a547ca8f186d 0xb041854c378dc2 0x204a761c0c90182 0x4440a54f038846))) (q (q (w 0x1ddc6404f058722 0x8744c289d69e0f 0x19f4742498587f6 0x38f637f8e3c9d0b) (w 0x1c743358423159d 0x19a42c68716959f 0x20dc6ef8c8a9e13 0x3c2e273885e9bbf)) (q (w 0x3c362b481db0bb1 0x288c38d8e3d0e3d 0x32e63e38cb89c7b 0xfc234fceb50d3d) (w 0x3c2c38b4f0f875a 0xa24337871e9e17 0x8f47464f119446 0x3c4e2428de89d1b)))) (q (q (q (w 0x31145544f158006 0xb646404c458cd6 0x292e5258b1a9e2f 0x29ca78cc58b1c79) (w 0x25742244f1b8d2e 0x3a3278fc1c11e3b 0x362c1924e8d8dd2 0xb3c30a4f2187fe)) (q (w 0x2d8a056c0b1015a 0xaf41314615804a 0xaf61888af084c7 0x34a24cec38d1339) (w 0x1d2c5d54af1871a 0x2eae3128d2a96c7 0x34f2694c3a51a99 0x22c4854d2b871a))) (q (q (w 0x11761c9845c9217 0x32da61fc397187d 0x1d8c2eb4cb7874a 0x34f63ae8dcc8baf) (w 0x357a5dac6e91769 0x18a46694d4d8dce 0x2aae1ba8aaa99a7 0x281200bc36d002d)) (q (w 0xe4c1e84a058e86 0x227e0ed889e87a3 0x38fa6afc38f1cf1 0x1d0470d43998732) (w 0x386e3a28e9e9b9b 0x33a271fc62b1d61 0xe1c5304ce9873e 0x6b62ca81ac94c3))))) (q (q (q (q (w 0x1ae273cc7491de9 0x1c05746b98d86 0x11861c48460815f 0x2e92361c1c91881) (w 0x1d347664ba58382 0x117e22f8cfe9883 0x3a8a31ec63d1d31 0x40474a4cff8e8a)) (q (w 0x347631f8d1c9d2b 0x2b274cc36d1dbd 0x89c15740ad858e 0x225e39f8896855f) (w 0x6aa6cfc61d1b3d 0xdc469941ab8e7e 0x2861f680a09a67 0x294274fc7611d71))) (q (q (w 0x18645474a518e86 0x3a8e1b58f20951f 0x3632146c1f70519 0xdc45ff4d8d86fa) (w 0x1ece1b687b297ff 0x2652135c75d04d5 0xdb46bc499587da 0x227e2c5889e9af3)) (q (w 0x2ba5b9c1c516e5 0x73423040af89a2 0xb2e07582ca88c3 0xa324c9c7611325) (w 0x288c567428d86da 0x5c60e28170959f 0x32ba135c64f04d5 0x1d6461b4caf8dc2)))) (q (q (q (w 0x3ae61ce84829d63 0x37965978de519b5 0x2c82766c64b1951 0x3cc4bc4edf8ace) (w 0x1b4c68e4ef587da 0x16845874d1d983a 0xfb42c58b30961f 0xa0c0038ebe9e43)) (q (w 0x95419e8bc901f2 0x3afe18886e3070a 0x32244c5c98b0bf9 0x31c456a4f238436) (w 0x15ac37c4f258cbe 0x3ca633a8bca9e4f 0x3cae315862311f9 0x3bb2796c2d91b1d))) (q (q (w 0x288c38d871f0dfe 0x14dc34986cc9ddb 0x1bfc71782888a6f 0x4b2567cacf0dae) (w 0xc12797c1bb00c6 0xe9468043058aa2 0x3cc61df8d069a03 0x3a8a799c9531af1)) (q (w 0x2adc1464f358792 0x3cde3eb87dd1392 0x274a79cc1f7064e 0xe2c76f4f3b8746) (w 0x34342354edf8dc6 0x1fc421f4d0d8e32 0x3cfe6d182789e7b 0x94a7a0c4eb0e2d)))))) (q (q (q (q (w 0x6cc0934f438c42 0x1dc63b8879a9e8b 0x5927a3c1550329 0xe241ee41658f52) (w 0x353e1698d4e8f53 0xa22261c03f0985 0x8fc50b4f498d26 0x3604640423f8932)) (q (w 0x36061b6898513ae 0x96a7a5c3d91479 0x1e0470d4a4b9496 0x1cea3c0c1c10a6a) (w 0x1cda39dc5a5085e 0x1b242c782bf0ade 0x2d6432f86410a86 0x2b5450886911926))) (q (q (w 0x2a922a1c7490df6 0x324e2ed862f0d2a 0x2e7c37f82a110ad 0x31441f68b890e3e) (w 0x14f42ea48578b16 0x2e7e3fc843e8a7b 0x232e46580e71169 0x34d233ec67d15f1)) (q (w 0x162c45181791486 0x215e42b875d07da 0xffc3408bc509fd 0x290e3ab8c6a9147) (w 0x9e45e2c3171d41 0x1b7c4a84c5186be 0x34d61ff872a92a3 0x1c627a6ca111cbd)))) (q (q (q (w 0x1a2421286671de2 0x33ae37d874919d6 0x152c50886910d8d 0x1bec3a4854315aa) (w 0x166c2e945438cbe 0x333c60846c78b02 0xe344ec4ccf8bb6 0x3bc60748f0693b3)) (q (w 0xa221ebc0f307ad 0x29a25b0ca1116c2 0x109466286db062e 0xb346a44a698472) (w 0x9fc1e08d549a93 0x35564d4881484ff 0xf1c6de867d0fa1 0x3c0233ecf170782))) (q (q (w 0x134a780c6271aaa 0xcc1174f0798ee 0xf1c15887c90f6e 0x1bf442f40338782) (w 0x1d5c32f8efa845f 0x2f72158c5db1486 0x389c2df47c98916 0x389e1c58b8a97bb)) (w 0x2caa77dcd83127d 0x7a7c46705de 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26910703620),(11,38387195256937462955900969),(12,762601289891228060354668077062),(21,132506520715452),(22,59243416400319521383055493),(25,252559415383350816358554460169),(28,1612345848115683335),(34,549711270910478348705445650567),(36,15100870713),(39,59847953106111429574983815),(53,5354796317494725334120294602817540),(54,2656511299395967303684),(57,8412530502474181976089),(63,86865109786647),(76,47189460025184831154822283122685673489),(80,594277716566278400133328773268),(82,673463561658670725436381659143),(86,74357461319985226751139983),(87,67103020661321796974485639),(102,1071984270166999137),(106,100067639189659),(107,6752224489640178122899),(109,1823973793681547270),(125,98966516703367),(141,1013429226996031622),(143,815249949449183366),(151,11437274089915827929119),(155,65289410566464070132859025),(160,135255098351771),(167,23576857594774246954082331),(171,76773873955536453938405523),(172,1589841045729558590),(173,75564874335441879278280851),(176,37887460549781589250162963966414012573),(178,97019691495217125602312212),(184,4462548584597240239246883005988997),(186,23555850316),(190,1153061708850118846),(191,70126110225834137407783044),(192,693273021061321329719944314885),(199,67405731727066671241920652),(201,68010268423848631332905102),(213,314470925933356879830466158617),(214,106390158108042179712901137),(219,711654512695975969),(249,732891939054790170753278222344),(255,881501563393400291938766487556),(256,62870599701049876713406600),(266,851279296895164548),(274,732891939128536606404528775175),(279,9445813955008950657228),(287,1040457421494280327),(293,8782600290678562586169165715251241),(294,58492684761830381863098606585945554976),(296,131950053171265),(298,103366375415941),(304,792320313167218020417991344145),(305,126455716831369),(309,596755411546369240252766691497),(310,140752991887513),(314,70126147164342885991891080),(319,762601289743627087817367420934),(320,1396151622303997977),(326,108209781791927237838544937),(327,61147084269006323537666786193780097100),(329,12544240884268300181509),(330,42540285907390561996526975170991505576),(339,131957302001805),(342,11363649243757330726917),(343,13208337187765825708079),(344,8892371100949498200232),(348,1612345848116011055),(349,128452426897000134244352014),(350,1031424932129742981),(357,67103500276667713489936531),(360,9445602261634590695569),(372,869298643810984093),(374,132503634845865),(380,76775312770053954499559574),(382,132504104681649),(386,77380144848956865694212241),(388,77380366173832761182691496),(400,1318510146938183532983522861252628),(407,837771247731761301),(425,1108013066178961561),(430,855785096552431766),(434,21269615559049534883906320337264082952),(448,1031427681043259561),(460,1031434827734524057),(474,1040457421494231173),(475,12416524340),(476,140753059111093),(477,402935199927678033832746598931485962829832),(478,846777347407683732),(488,1013416031178530976),(491,6789217066326523355289),(494,1085473625417900192),(497,106115557081245),(500,72845455238512379174199438),(507,1783461190794838047),(512,6247616056071058836743342417944596),(526,106115691282591),(527,1148524020201087136),(529,105015642783903),(530,140200551833772),(531,140200551743647),(537,27447574532),(538,628942455813065196065067876502),(550,77378373745326616365760657),(558,1148524019999645844),(559,77682560577619534850367654),(560,58337607596429223683891348),(568,59157785537553327587255174784510140448),(571,42885852995590),(574,3689691127900639641604),(577,127007083397273),(584,1468216364308684839),(587,72846340853387245947003015),(594,7261974186584418533846203960516640),(597,17281748995341499459303909360840900616),(600,8707894637619850805385),(603,55616823417928518548504709),(609,70125372288515545213755527),(613,224306882388046),(618,1878058225996800077),(620,1144046262788169902),(632,17114439868),(637,106390194929469984315400224),(638,1612345848116158543),(639,11437445232199427612719),(640,1148544913673797839),(643,10469777501),(660,34155696597854727220830236),(667,77380144830928721678827695),(670,77379554490089513927573649),(671,72845418376549429549342860),(672,9445746394416463552672),(673,9408924972660786012341),(674,140751985369257),(684,4685909879624235917343),(696,1144037465621381275),(703,432396696753373212),(705,123709890871453),(708,111528129518700475409891360),(725,139653010940062),(726,1071984270166769830),(740,1126023616867565729),(747,1085491220154228896),(762,1130533264211607716),(769,5192928283521324121560996096958642),(770,74357719601440902302195838),(771,2596309380212937400788363063328790),(772,131404995559591),(775,140203907653816),(777,1031423831812808851),(778,108313439338637),(798,571996610465446166234165280937),(804,1112515015532159109),(813,140753059111081),(827,1612350795918467145),(830,67128610250038444596627878262922977312),(831,4685972950910813814828),(834,391215651069860185667801391124),(847,77380661402831324217589934),(851,9445818460806795600017),(853,9261094287950489133206),(854,316951037621258201802096492582),(860,1148550412037333175),(862,633898146713357608616604434592),(865,1148541610709196950),(867,9445746396066468855967),(897,140204578291884),(899,1153056759906836681),(900,12415664182),(913,71780887918211005427820056093351346208),(914,945824880326195115322514087980),(923,1153061708313116862),(924,125355601207437),(925,9408965512752537133215),(938,1148550409084199093),(948,17783898116),(949,92363339276341),(950,26373832708),(951,693273020434118520414937350149),(952,1265542285307985942),(953,1265544484398473236),(954,68010120971497080356036754),(955,27179139076),(956,3318039),(957,1878060425221546052),(958,103916332499109),(959,693306871537672866496394764308),(960,2596428233036138033124200908521489),(961,12416393268),(962,3514653),(963,794796195016892411218057625617),(964,105564391022645),(965,19662946308),(966,3318025),(967,3481873),(968,3514641),(970,3252503),(972,316951035850154568803049275417),(975,12953559214),(977,3514649),(978,3547417),(980,1085473625350602905),(982,351322556269445164),(983,3547421),(984,3547423),(985,767561209891778574583377207302),(988,17531416839961858464342022),(992,3449129),(993,1603338648727134244),(995,3547433),(996,99139259899807235830259720),(997,504463086884323372),(998,1085498367650955440),(999,26374422604),(1000,222105241501740),(1001,224854020571180),(1002,26911293516),(1004,2531609),(1005,3449141),(1008,3547445),(1009,65288783422203759506407569),(1011,11437445227251557908487),(1014,3547447),(1021,3547457),(1022,3252551),(1023,68915560935102388437680260),(1025,27179728972),(1026,123159866572825),(1029,316946806196354540473571155985),(1030,3481929),(1031,1337629569448730662),(1033,8523251547150365327510),(1034,11363649243757330898964),(1035,62870046267194771252543621),(1036,107598382910851808959569961),(1037,11363649245956555579433),(1038,4624924235346818366299457996398740),(1039,2548009),(1041,140753059504344),(1043,3514709),(1045,7121267470699968266386),(1046,132506252288184),(1047,8560329705973257527462),(1050,174245675325580069713647632897311406030879),(1052,3514721),(1053,8560329705973257527465),(1056,74355727132377067642077332),(1057,3449189),(1058,3481957),(1061,65289410679057909577621637),(1063,3449191),(1064,3481959),(1067,68917073568110934525976724),(1068,6287802010311601287231926847086596),(1069,490947340199886892),(1071,9445858997602831007948),(1076,3481969),(1077,8855301951524280041616),(1080,1026919682966593668),(1081,17282012686471875147927888374372941832),(1082,9408668240540568223894),(1083,21269940117223320082491742647799644192),(1084,93392766444406249623814152),(1085,3137893),(1086,2596462900193605457090606491222064),(1092,900803498021822473),(1094,725163654659670032),(1097,17114710238),(1099,2576145827361938038853907807453232),(1100,8560320698774472663204),(1101,98966516727829),(1102,711652310518341665),(1103,1013409433303359641),(1105,316951037252282768137499631663),(1110,98966515687445),(1113,633883637795520632507118895132),(1115,8855450553817697746972),(1117,1148524019194265753),(1118,864791195288018969),(1119,8191196642473344655502),(1123,21269432945554116374103402128552935444),(1125,1026919681556774933),(1126,855784546461016217),(1130,18777130473263230519975806581998821396),(1133,17247764544),(1147,1144046261780881473),(1148,9445818464106941358281),(1151,16576921702),(1153,792320313167218020418930860061),(1154,9076653869361651949718),(1155,6936804533563372576901),(1156,140200686117036),(1157,8523328117690751852689),(1158,732894658104826098746225115161),(1159,3416421),(1160,3023205),(1161,1387141674270367769),(1162,869294245831483545),(1163,3383607),(1164,17115595451297405072822095441796710408),(1165,1265545583910117398),(1166,217896187330714006963292913684),(1167,26598655675514100539138070),(1168,77379554359465331444252831),(1169,11437553313642615005225),(1170,1071984270166614182),(1171,14093889002892973367358),(1172,14093884491596093202494),(1173,544759509646406076895413289100),(1174,17114693852),(1175,99516071190662),(1176,3383679),(1177,84122774044702),(1178,7969822190145161576581),(1179,1387144422915022873),(1180,140754066178268),(1181,68010047175517984443801735),(1182,8560118005450527875111),(1183,140202498072764),(1184,1153040265353035945),(1185,1866120348840281120601586962432012),(1186,900799093062967305),(1187,77378373754333815486283921),(1188,17114562748),(1189,140202498072757),(1190,3137889),(1191,1878034033720860697),(1192,17114661080),(1193,2548021),(1194,9408668240539762811030),(1195,3416405),(1196,1589821251902799892),(1197,7674638256168252850309),(1198,97021019827457707723063328),(1199,9445764408813832044725),(1200,2629941),(1201,93391917921215851992055840),(1202,140754603049148),(1203,14093889002891697987639),(1204,1153040265353011369),(1205,3137857),(1206,140202833576093),(1207,702645114888167556),(1208,1445689569004937254),(1209,316932297389274585057173225504),(1210,57429843203460139597349006),(1211,8523301086745796616327),(1212,1112492474403037332),(1213,106115355779241),(1214,1396146674501804047),(1215,9445746381770603176093),(1216,93702007689092710464208920),(1217,8523251547150365376681),(1218,279804976653770172915364782121),(1219,2023550),(1220,3137895),(1221,1661888742619406374),(1222,118760746180777),(1223,1153054011127726268),(1224,74355727132375419045724295),(1225,1013416031379857567),(1226,101167217746067),(1227,135253420482713),(1228,1153058958325850293),(1229,633902378211913122306214772894),(1230,855784545856987271),(1231,824258248953725061),(1232,1153058958325751965),(1233,16845750444),(1234,140203907678424),(1235,106115020095636),(1236,3416373),(1237,1153054009516851357),(1238,77380661164111953577377937),(1239,2793781),(1240,14563876936),(1241,2924885),(1242,316941969902780275446457303060),(1243,8781695141206178586793),(1244,100617461932185),(1245,7010591510958125162646),(1246,2596428234244067602451461721817108),(1247,17114661048),(1248,1153056760107802793),(1249,88520954478656),(1250,72846340790327503502999688),(1251,140750105714781),(1252,3383655),(1253,9445818464106941554896),(1254,122060556427418),(1255,9445746397715736690893),(1256,121509860966557),(1257,140202229637304),(1258,70126220762169645747732615),(1259,89464680070542517336350758),(1260,9408663730893022765206),(1261,67103463383179566070808718),(1262,77379554463061318557016224),(1263,100615582834820),(1264,72845197092194933510815880),(1265,9445602261634255134873),(1266,1153022671824756909),(1267,316951035850177091200373538848),(1268,72845455265533977341075592),(1269,14093889002892973367390),(1270,85772108734599),(1271,141291338244125),(1272,1445688469493293076),(1273,132506655137976),(1274,7969822190145161560073),(1275,53198639728292136364343429),(1276,2531625),(1277,900803494868099096),(1278,11437553318590484504614),(1279,65288783422205409042309253),(1280,2629929),(1281,628941247145531512119742349454),(1282,96718751479049957943935007),(1283,3449161),(1284,21269757543346214512906990909785669640),(1285,1153061708849987804),(1286,42886053806084),(1287,2140061028622279024646),(1288,12685058222),(1289,21269940112270350741091513161824280593),(1290,1144019871287582878),(1291,127008962560166),(1292,129662016957052695440130080),(1293,100617461989524),(1294,1044961022799618249),(1295,1044961022799618212),(1296,86871620378757),(1297,12685000861),(1298,14832746653),(1299,5192891141994123632034088530215056),(1300,1126026915603767479),(1301,77380661420849020926410911),(1302,1148543261587447976),(1303,732891939054749636707565772838),(1304,732894659137843769623208861734),(1305,100617327853740),(1306,11437553318590417379366),(1307,1108011416911683768),(1308,77380144655275690619568285),(1309,106692426240241958979567648),(1310,8412562077158187901096),(1311,316932297389292600005774016532),(1312,871548175221081538409928065049),(1313,16175128792),(1314,104465887043719),(1315,833265998501306502),(1316,3514697),(1317,153824911779821020458324547491185597644808),(1318,9445746394965078335649),(1319,9445602261634255151261),(1320,2576145827361938038853908814110737),(1321,3449113),(1322,26642268164),(1323,9076694401758298259591),(1324,9445602263833815408807),(1325,21269940062743378814000690716452487185),(1326,1144046262788087982),(1327,812119194395110487953636663321),(1328,1153027619761234080),(1329,846777897297813668),(1330,130870057148278909912268808),(1331,77378373745326615426228381),(1332,77077581330115492394139817),(1333,11437553318590417256473),(1334,812122821504678280811744927761),(1335,1387138925356941337),(1336,21269757543345609902387198359876403208),(1337,8781695141208258961583),(1338,77378373754333815083688096),(1339,217707194990636),(1340,1080989261941514281),(1341,26575749196),(1342,316946806270231605805735870502),(1343,21269940112270350741253668589885849632),(1344,21269757543345609902387198360010915872),(1345,316946805938140666283980013600),(1346,99136086627472196929921094),(1347,65288783476258500376731781),(1348,316941969755170287460276215828),(1349,38386641647448567889256473),(1350,257522056057313784711849738248),(1351,316946806270231605255845838884),(1352,7379454324941129851014),(1353,828761849185280148),(1354,1387139475112755225),(1355,9445602263833815277713),(1356,77378373727311667630702749),(1357,1013416031379972241),(1358,140754266464317),(1359,99437395542479395497345032),(1360,103366375415972),(1361,74356059178275094828277929),(1362,1148548762434330850),(1363,104465887043734),(1364,1044961022799356068),(1365,93695551328666361425813529),(1366,97019543903250137147949076),(1367,1080994217999442085),(1368,227807566105550905620778090504),(1369,122608969900183),(1370,2023478),(1371,3481897),(1372,1085486270942552248),(1373,12953559092),(1374,84628054247701536751951879),(1375,77380144655277889709932703),(1376,127008962707640),(1377,1153054011261911224),(1378,828761848245624985),(1379,8523224525002509770911),(1380,106393626163482031922216992),(1381,1860096054491144230),(1382,106389641527147772022104089),(1383,574473397348981031906311397533),(1384,9408708773487305965734),(1385,846777897163235461),(1386,1153058959735431356),(1387,1126023614854242461),(1388,9076843046387410083975),(1389,9445881518900173889726),(1390,1022420481855627428),(1391,812122821762932697843544236040),(1392,633900866833304714877219831968),(1393,8560329707621518287023),(1394,812120101421584147895967621137),(1395,633899656173292975843179880608),(1396,8523224525002509566087),(1397,911162559226249511320073068592),(1398,77380661335251488196714671),(1399,13208440776058035019846),(1400,8560113501852780404871),(1401,9076874545743393079471),(1402,9445881487560468258997),(1403,9076626847213997645974),(1404,2596462899286320620911296640319520),(1405,2576145825245948775514051426197536),(1406,9261094287951093137558),(1407,100066162565253),(1408,1080943079768596521),(1409,792320315454636805755605614623),(1410,77378373727311667563585689),(1411,628947895979257966596365402260),(1412,8523413685533043662982),(1413,2924825),(1414,98967322140813),(1415,77380661402825276568019103),(1416,515044718053547161499015979150),(1417,1112492474403037317),(1418,123708011618457),(1419,4624934140076169162931527503552660),(1420,12544240884267293581337),(1421,812122821762973238486863740936),(1422,6936791021115223023769),(1423,38387453493345594139607071),(1424,135255031480504),(1425,1603372184033337412),(1426,8458230325794783761826883509616708),(1427,77380366227897947212153013),(1428,1878034033720860692),(1429,1153042463503818926),(1430,3800290512154562715652),(1431,1153061708849987774),(1432,77379665161529163200766120),(1433,106115355779217),(1434,13208364209366676987945),(1435,140202833543321),(1436,224307956162641),(1437,911162558709727164258098741325),(1438,693273020434023943173495128069),(1439,153824911779835880272710558003357758464008),(1440,792320314938127971692275114016),(1441,3023129),(1442,767541564773422847918925201412),(1443,243210874095976452),(1444,126458804101254),(1445,34156176249227788937371654),(1446,65289410679069454651039877),(1447,1153061708312797356),(1448,1126032413833306332),(1449,15100993689),(1450,869298094457921700),(1451,316951037030921854098539528224),(1452,1153058959735431388),(1453,15237582597774652137494),(1454,217896187330714006963695591444),(1455,1026929028479910053),(1456,1153042463034032300),(1457,1148553161084772559),(1458,725166955476254736),(1459,115457138711697588155244575),(1460,9408947495604309180600),(1461,1148553160883183806),(1462,62870636594536924620849285),(1463,12101519019901194674201),(1464,1148553159809441982),(1465,6383334645262242160775),(1466,106390195001530327132381216),(1467,983009019246844143406284005401),(1468,1787959290313760772),(1469,869283249304879120),(1470,1720445434922934319),(1471,140203571814588),(1472,9445881516150924779708),(1473,911162558709727164257830248496),(1474,869298094457921684),(1475,140202833535135),(1476,140752186679453),(1477,135254427312312),(1478,135256105222328),(1479,841829755485601125530127613956),(1480,911162558709718157058575302673),(1481,106115154485396),(1482,21269757553250641595341720375697604616),(1483,8892344052960971694228),(1484,1783478784189104201),(1485,106115154485412),(1486,633900866870040556694299607199),(1487,129357461054751069939564576),(1488,14093889002892771729467),(1489,140754266464349),(1490,279807093712985204193801805841),(1491,17281748935912820717339926705188536328),(1492,11437233557518174904345),(1493,1603343596529492041),(1494,7969822189595405721735),(1495,140203907580092),(1496,72846340826361249599316113),(1497,1819489987478298665),(1498,8892375605650314944687),(1499,115457138711699237825658942),(1500,21269757543346214365297005674463756296),(1501,21269757464108379263739997547835686920),(1502,115457101755155197662339103),(1503,633895424932924320242417828000),(1504,13023977846617617973310),(1505,21269432945554720984623190829835665428),(1506,824257149979140241),(1507,21269940117222110898395189689482346528),(1508,8412562074958963245224),(1509,316951037510582242058978181158),(1510,17281748995341499385625023305551626248),(1511,255046175978743031858834210824),(1512,732891939128536614101445804040),(1513,609136625549358428175966994566),(1514,945862058669541000096066052190),(1515,1153054011127464123),(1516,9076883578782177681577),(1517,9445858998149767930030),(1518,21269940117222110898404196888737087520),(1519,1148550411634589793),(1520,2941239),(1521,1616826354845016102),(1522,1824027674583752780),(1523,1783495277937418316),(1524,1860057023371919422),(1525,7969822190145161560199),(1526,869299194305118368),(1527,17114693820),(1528,1878131343721537604),(1529,15385733078739818684484),(1530,125731864331660682236395552),(1531,8892375604550803300525),(1532,316932297389292600005908234262),(1533,1153044662191464600),(1534,70126110225837986101665990),(1535,21270224056100978138143382098443239432),(1536,633902378359595187678180262094),(1537,2596309378399511746347576529772566),(1538,316951037510550711913650257952),(1539,119310434631777),(1540,140753059504312),(1541,140753663484088),(1542,62870636662092569238446220),(1543,77380661420849022000029855),(1544,1085497268072390820),(1545,1153056760712175800),(1546,1085493419043094696),(1547,55616491367525793297211525),(1548,129757876101316),(1549,1724939137402593318),(1550,135256105328824),(1551,257522055762165886130237808648),(1552,9445602261633114284177),(1553,130857387728993),(1554,140752992379064),(1555,132506520879288),(1556,77378373745327715944472721),(1557,17114579134),(1558,1148555358832697503),(1559,812122821762932697843544301585),(1560,1616862643493912638),(1561,911162558709727164256219570193),(1562,12544240887017348079636),(1563,140752992346313),(1564,137454457495730),(1565,693275741697858329887904022548),(1566,1531277204183556121),(1567,127558114353333),(1568,1148524020200874137),(1569,68009715161149554038136982),(1570,9445777926762090168493),(1571,1387141674337476637),(1572,140203102052543),(1573,140203907317933),(1574,1148553161084362911),(1575,140202833469599),(1576,4990047224107304998504239606145160),(1577,31435797858558812415623188),(1578,1013416029299327124),(1579,846776247694598292),(1580,140203907547337),(1581,869298094323679380),(1582,11437260579116945711126),(1583,11437553313092724842521),(1584,55616823417926319323906193),(1585,140752992272585),(1586,1445708811263516697),(1587,792320314347832162433081090065),(1588,127558449897625),(1589,140753663484120),(1590,140752992379096),(1591,9445746397715736289437),(1592,71335183677961894706487477),(1593,77380661420845722727334094),(1594,77380144857964063808102545),(1595,9445746394416463446176),(1596,792320313167227029817275949081),(1597,792320315454636805756142477337),(1598,96718788228420168440864793),(1599,77380144848956315602854045),(1600,1819489987679658030),(1601,11437553318590417379350),(1602,1387212592770359321),(1603,127008090030249),(1604,911162558709727164256689332265),(1605,128453091209504457738551344),(1606,2596462899286431431994423353262112),(1607,1112508417590075540),(1608,1153056760107901109),(1609,140203236565199),(1610,9445818459157461016733),(1611,77380144848956864486310063),(1612,792320314347832162433349648413),(1613,8523301086745326813319),(1614,2596388609282367413288210192900116),(1615,127557845835929),(1616,89466672332408328712167432),(1617,72846340934460285912645768),(1618,70126220762173494038659208),(1619,17114529976),(1620,135256105353400),(1621,9408708772936409096342),(1622,8523224525002509721750),(1623,16175128760),(1624,125907571761305),(1625,792301272474878625566232412177),(1626,70126110225834137407889544),(1627,905316444572688534),(1628,130871274849564955372757030),(1629,69822882502617717389164677),(1630,71637415128356456089854150),(1631,1144046262788145329),(1632,8560320675683117637768),(1633,869295345544569001),(1634,8523251547150365376678),(1635,125359158239381),(1636,224307687694414),(1637,945824880326226631723812577324),(1638,887308094182588581),(1639,596758434119240263244606505128),(1640,1112521614481064104),(1641,1603336997580480553),(1642,1040457421293019305),(1643,711647912471830561),(1644,123709689569425),(1645,1153058958325833902),(1646,131957436235919),(1647,633901169285962898889598427296),(1648,693273020434064477219409002513),(1649,10957937972674036162598),(1650,9445881516151058956471),(1651,1044961022799421613),(1652,1153027618821628057),(1653,1148550411701772471),(1654,140203907285161),(1655,8560320698774136848533),(1656,140203303641272),(1657,140203303379125),(1658,54710129053215347442876561),(1659,871548476862218111511356252177),(1660,693273020434010430175254290440),(1661,4990064567963310287396450707243142),(1662,824253301151490198),(1663,279803768798005835247582117905),(1664,1153049063056547993),(1665,127557845835945),(1666,1153047413789368504),(1667,137454054506653),(1668,9408947495604309180605),(1669,9445746396616225054880),(1670,5192915901098432129683747402875040),(1671,135254427312281),(1672,633902075796053850299794063534),(1673,9445602261633180606513),(1674,135256104960169),(1675,140751247286460),(1676,140751985369269),(1677,121509458256037),(1678,132506520715448),(1679,140753663090857),(1680,8449437544858776813732),(1681,11437256077716543168550),(1682,140202900644018),(1683,1153054010523426989),(1684,905320293467455641),(1685,8560113505701406646407),(1686,32644797613768524266119209),(1687,139648580722783),(1688,537324314509877519239433429145),(1689,1000352270530815682286933319712),(1690,115457138711697587953999927),(1691,106390194929471083827011616),(1692,1008928926910234782),(1693,125908578394281),(1694,1085493419378811056),(1695,16174735529),(1696,3763342978612457422852),(1697,8560118009301034123397),(1698,71939646596753318401589398),(1699,38688024583653881635143705),(1700,628946084324734182053226406057),(1701,125355600289829),(1702,9408965508355497320620),(1703,6789163017631221293095),(1704,140753327849651),(1705,38386641647448567822131225),(1706,15385039451826013151252),(1707,8707908163811694452869),(1708,65289410719601851297374341),(1709,1153058958325751982),(1710,855784546058444950),(1711,9482774998797564321942),(1712,1387144423116546077),(1713,14093889002892973031471),(1714,132505648169143),(1715,8412530502474114867225),(1716,71335183677961895713243333),(1717,9076870068535266394151),(1718,1071983720276615337),(1719,113263121064073),(1720,732891939054749636707565772808),(1721,9076870068535266394247),(1722,7969822190145161552008),(1723,93997819650032720083730440),(1724,11437445230550093045801),(1725,1148555359906439358),(1726,112163609419925),(1727,71335183677961894102401192),(1728,6003873047657548238179299882246148),(1729,140203236270269),(1730,549711271242537766876087525511),(1731,7464243685181435978719089910161456),(1732,1842007985816510510),(1733,93394242224481038057799728),(1734,21269757543339866656112722941657268249),(1735,792320314347832162433081147417),(1736,55616823417928518548480145),(1737,9445881521098324369567),(1738,1112492474403037348),(1739,732891938021731965830582009881),(1740,49183545469673846654589233726350458884),(1741,126457663250599),(1742,6490688005465702435804645159075861),(1743,272377942209133270787797884966),(1744,316951037510550711913649799193),(1745,11437733496661043765301),(1746,93089354384378223936118804),(1747,1878036782768365593),(1748,4169455108548314218542),(1749,11400542751697301381145),(1750,17531453733450004876681220),(1751,1603338648726872069),(1752,4169401054356327219244),(1753,17531453733450005950554116),(1754,792320314938127972792055300137),(1755,1013416031312748703),(1756,106390194929467784755257376),(1757,30829748429675369062522886),(1758,1819524072808636460),(1759,8458230325794783761826883509616713),(1760,106393626163482031519563808),(1761,1950094376537858077),(1762,693273020434064473370916978695),(1763,68917073743765065499582632),(1764,732894659248564768110910160904),(1765,93091014645394101443600404),(1766,111225861386506744799698991),(1767,633893309312758013988479172767),(1768,9408708772937214402710),(1769,74357498236005667501957255),(1770,106115691372716),(1771,74356059178275094828253334),(1772,89464347826477860678443013),(1773,1013416031178588313),(1774,77378373745326616365752473),(1775,60487033815750567526978445582319091756),(1776,9445881521098123124919),(1777,1130536013192274116),(1778,633902378359595182730042392796),(1779,1085497268072390852),(1780,70126147164355531113824388),(1781,7010591510957722427527),(1782,911162558709718157057434591273),(1783,1819489987813892140),(1784,9445602264933326913585),(1785,1085493419445690537),(1786,69519950026403262925840521),(1787,140752992010409),(1788,115457101755155197461012511),(1789,9445881521098123042988),(1790,1085493417432391844),(1791,633902377990552182424838856854),(1792,65288783422205408773832849),(1793,1040457421158785193),(1794,8523224525001905586323),(1795,66497340266405617623793809),(1796,140203303280809),(1797,11363649248705334648877),(1798,3732399173048976748290823439966354),(1799,8892344074404334141599),(1800,1603411766451937316),(1801,55616823422433217687486599),(1802,1153042463705235633),(1803,55617081744409742328144007),(1804,6789226074075533926550),(1805,96718234970215894479208465),(1806,9445602264933327028384),(1807,7084198277837396090905),(1808,76775681952659249403863214),(1809,628947897750361596845895303334),(1810,1153045213155360937),(1811,135254427312311),(1812,21269940117222110898395189687334731793),(1813,76775866172376166591283348),(1814,824244503850426503),(1815,1044961022799356073),(1816,74357830281905344559308966),(1817,77380144799410672119316625),(1818,8892344074404938121361),(1819,594277716566278400133127413905),(1820,1126032413363544284),(1821,137454054547613),(1822,1153047413453602973),(1823,99136086568917154631327761),(1824,121509458256004),(1825,140752723869884),(1826,132506252026009),(1827,70124486727690471911596168),(1828,77681490625927014222430344),(1829,70126147164357731277897860),(1830,70126110225837436143992964),(1831,135255031218329),(1832,3023169),(1833,1148549861677170860),(1834,7748489605220487460358430147993662),(1835,72241877839982844467003528),(1836,132505648169129),(1837,1153047412111483049),(1838,1400679964231917606),(1839,6936804533563708219540),(1840,13208377720715449131055),(1841,123708548513961),(1842,9445881518899301171359),(1843,1008928926910218396),(1844,9445746396615621009568),(1845,9408848393872518611096),(1846,140750978621593),(1847,9113723000093628866729),(1848,75869172064397314860875945),(1849,633900866427318698925270237343),(1850,693273021061321325871452291079),(1851,1950091627691679769),(1852,1148550408815698077),(1853,74356280539203979342659716),(1854,1535763210819772445),(1855,574473698252265855907775185030),(1856,69823915520293541906776200),(1857,111228886940776205038501992),(1858,4685981962508115066924),(1859,1108011416911544489),(1860,871548477452536442068228317201),(1861,2398360480550102286340),(1862,8523220018653901873302),(1863,693273020766173423990835691540),(1864,140752857784489),(1865,140752992002217),(1866,3246919721188786954265),(1867,1153056759906500777),(1868,11474338740137988890665),(1869,1153047413185249449),(1870,628946084029577244935070228630),(1871,68917073730254266617471144),(1872,102266461036689),(1873,316951035850177090650483589140),(1874,693273020766173422891324047368),(1875,1153061707842969759),(1876,8117288054694178029629),(1877,1153061707708858541),(1878,633898146602654633872724402333),(1879,70125113957525223174865041),(1880,15503990985),(1881,8855504633851429617821),(1882,1153061708849864894),(1883,1153047412178616473),(1884,127007083372697),(1885,693275741697817789794676277265),(1886,92362802372633),(1887,569521333779792990280233484440),(1888,127008961519655),(1889,4868293345967529398097962876371080),(1890,557133471090673830554729914377),(1891,9445602261634724913297),(1892,1112514465239572648),(1893,12581134352622161305620),(1894,135256105099448),(1895,1080995317645164711),(1896,135255031292057),(1897,8560320698774204096645),(1898,9445818459157058560188),(1899,8523251548799699968166),(1900,70124818818631641123307656),(1901,9445818460806795862192),(1902,125733008043305150890836048),(1903,123708548587703),(1904,15237587135462965567582),(1905,869299743725363369),(1906,7379382259649973657732),(1907,10367340416192292880404),(1908,9445818459156521648305),(1909,8191210140077751648279),(1910,1153054010523369629),(1911,8892402627796626956433),(1912,2398351478299656626182),(1913,9445818463007429484711),(1914,1112490275178258585),(1915,13134568225872583925796),(1916,77380144848956864553672879),(1917,140203236491457),(1918,75869172064397314860966060),(1919,140751985369241),(1920,21269940117223319971626608078147100692),(1921,8523224525002106986646),(1922,7969817686545936883848),(1923,77379554472072916327956640),(1924,1153058958929928349),(1925,9445858997602831007953),(1926,9445746396615687774361),(1927,7084410015749225414812),(1928,9445723870369737457821),(1929,574473397570436550677390229636),(1930,574473397570436550677390229639),(1931,14905478154053432549425),(1932,1153047413789147293),(1933,9408884439714383716527),(1934,21269615559049534883946868129153810464),(1935,21269615559049534883946868129153810449),(1936,77379665184044962112929949),(1937,3387479350616099174390046891974697),(1938,633900866870216219622574071989),(1939,1153049061446058137),(1940,316951037621262706501235490854),(1941,1080990361453142057),(1942,6490688019974324958245132823814169),(1943,693273021061361875310730182673),(1944,137454054252605),(1945,11400551742402673942569),(1946,316951035850154571552499408916),(1947,11400551763843150684201),(1948,31133566349611409837727764),(1949,140202229637273),(1950,124521757776292553240739872),(1951,51512290811308670691255920481228218421),(1952,1153058959399690437),(1953,732894659211630743168798212132),(1954,693273020766173422891324063764),(1955,67103463518288104782012566),(1956,1085498915728867500),(1957,1026923531727184040),(1958,828761848916811924),(1959,77379369892027893688828049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1797628,get4 s1797628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1797628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36f42218f17088d 0x66428580c69e2f 0x38542354f518156 0x357c17c4e1588ca) (w 0x20ea17cc239071e 0x2c2631d8b090096 0x9cc6a182a10431 0x3d4e15f82889abf)) (q (w 0x288c04f82eb1819 0xe843ad8df685d7 0x3d5e16f8dbc9eab 0x32920b8c07d02e1) (w 0x241aa8423040a 0x35b21aac117022a 0xf2c3e84d499a92 0x3d5c2244f598786))) (q (q (w 0x16846f24f578886 0x379637d86e50e96 0x3c5c7ab827d1901 0x3c5e038804e84fb) (w 0x3a8a7adc3a11bed 0x39527aec3c705be 0x3bb272ac6d10dae 0x78470a4f5f847a)) (q (w 0x16bc3b088b29ec3 0xf9c3b08f609167 0x18ec17c865a9ec3 0x36766ce825a85f3) (w 0x29e4474862711c9 0x3d8e1f38e1494f3 0x112422183f91765 0x3d9618f825a9767)))) (q (q (q (w 0x36763fd87c71b39 0x16a27b3c5a51125 0x3027b4c4cd099e 0x381a7b5c0250042) (w 0x2e642df4e07838a 0xb8c78e4b999a6e 0xb9c4474d378a5e 0x2c04462488f85c6)) (q (w 0x4347024f1d911e 0x15c3bb410d871a 0x3db603282589c0b 0x3c5a7b7ca1510d5) (w 0x37544094f718916 0x96c4fc832a9ee7 0x52c0a3805101b2 0x3dde1d28c869eeb))) (q (q (w 0x1e7a6c5cd8b1035 0x3de6234846b058a 0x2e027bdc11112a9 0x18b46674b819b06) (w 0x34c45304ccf8cbe 0x15c40cc439f873e 0x15c60548f510322 0x34c6181839308c5)) (q (w 0x1b641c982030675 0xe4c6988b9d083a 0x10da5cec3e10606 0x342221bc283050a) (w 0x2422684c3e51212 0x312e36f8d091896 0x230a7a8c3a11d2d 0xa142184f7d86da))))) (q (q (q (q (w 0x1a3c7b344318506 0x107c0c489549ecf 0x6262108c2b0716 0x2a766968a9d1035) (w 0x3dfe75e876b1141 0x374773cee70259 0x1dcc61d4f818792 0x2cd27c1c3c901ba)) (q (w 0xfcc339834f17c2 0x2f861118c2b1126 0xe5c37a895f1d91 0x23dc4704ec987c2) (w 0xbb464b828891c3 0x197c36b86ff1c5e 0xe4c7374c978c86 0x1b5c6384e6f87c2))) (q (q (w 0x2d64613898f182a 0x1bd2613c63f0cbe 0x3cf2638c6e30716 0x239a7c2c917077e) (w 0x3cae79588e90c42 0x2d82280c59d0a01 0x13342424f879a4e 0xe2c7664f899bd2)) (q (w 0x1a447774f8b8dc6 0x3e36178879e9ddf 0x34ca799cf331539 0x15ec2e04d339eb2) (w 0x111a7c7c5270af7 0x34cc1fd8f9185aa 0x3e4e1f08b309a67 0x2c427c8c4031f21)))) (q (q (q (w 0xa22151c0c50546 0xe245824f9585e6 0xc2e14c830a960b 0x50a2bdc52d0af5) (w 0x16c59e4f9780de 0x3e6602d876e967b 0xb6e1e582db0891 0xfa60e580a907d1)) (q (w 0x2e727cdc2ad0eed 0x1d7c6984b9d8ebe 0x2e6a771c3e11dc6 0x4c2f54f9d8416) (w 0x3bcc4f045eb8022 0x3b642088ed69f3f 0x3b660e985d49daf 0x3e862648041097d))) (q (q (w 0x6027d1c3bf12c9 0x1edc3dd876d01b6 0x36c0c087768edb 0x6061438f8681b7) (w 0x2da23ddc2d3118d 0x7044454b699896 0x258440d488b8372 0x6e41e489618892)) (q (w 0x3e9602f825a9f0f 0x1ca7d3c4090e51 0xe2c4e94fa986fa 0x18a423a8c529f57) (w 0x1ae43384fad83ee 0x2fbc27885ed0542 0x1ae61dc8af51542 0x2b3a57ac3ef17dd)))))) (q (q (q (q (q (w 0x3940934acf8c8e 0x8746d94faf8ac2 0x3ec63158b829b67 0x18443458a570939) (w 0x1341214a578c1a 0x29d2121c60d0c16 0x5a40ae4a75858a 0x5760c280d10762)) (q (w 0x186c2f18b0b1e5d 0xda42b180df08ea 0x225445288f111de 0x1be446c88b111c6) (w 0x15545218e390d8a 0x1c5c32a84cf09a2 0x1aca0c2c6fd0b02 0xffc22383b19ca2))) (q (q (w 0x234433a874105ce 0x2364479889511e2 0x3414371898706d2 0x30dc2a58f0b0e0e) (w 0x2c2e38b86550a3e 0x61637e8581030a 0x7540e485d1033a 0x16042e981d3039e)) (q (w 0x174c0b485729f67 0x61422c86f882d3 0x1c6c0ce85510d8a 0x61637e85810e2e) (w 0x31ec4688e910091 0x1abc43787fb18fa 0x23d430f87410cea 0x31b446c8c7311e2)))) (q (q (q (w 0x155433888f303d2 0x19541528169030a 0x238c38d8717077e 0x133c26888b9114a) (w 0x174428f85d30dfa 0x34120b4cfb30b02 0x2c2c38d8f0b08b2 0x6162a6854b033a)) (q (w 0x17442e986fd02d2 0x1bf40c241698b02 0x6162c085d10ba6 0x1b1469687830df1) (w 0x12446188f10caa 0x3914521871711a2 0x155471c88ef1dfe 0x13440b481e5030a))) (q (q (w 0x17442e986fd099e 0xe1c4dd41698b02 0x1e7c0ae89ba830b 0x1bf43b0871b089e) (w 0x57602483690b02 0x160437e85c90ae5 0x17b410c415d82ba 0x3b942a6c27904e2)) (q (w 0x8c44dd8a210e2e 0xf94227845b0f3e 0x1bf42c0899902ba 0x79c0f481d50ec2) (w 0x57676f804906d2 0x4b22aac2e511a9 0x15741df85738ee6 0x3740318c710e36))))) (q (q (q (q (w 0x22c444a88a511c6 0x1bf42c089991192 0x79c0f4819d0ec2 0x15ca0aecedf02ba) (w 0xefc44d85738362 0x1c6c44488a50aba 0x3b7c3718b531642 0x230c1c58a9b112a)) (q (w 0x23244588a610092 0x1d8437e85811332 0x57637e8e3b02ba 0x3b8c6618b271bad) (w 0xdfe18883e106fe 0xe1c22789bb0f3d 0x350c04782788b93 0x26ee23a85e291ab))) (q (q (w 0x2c2e2b18edf11c5 0x1954404890f1375 0x18c23a871f15be 0x185c47988ef0b9a) (w 0x347c7488c7111c6 0x298476f86e30de6 0xe1c54d88950ec2 0x32c1bf4c739616)) (q (w 0xdfe5c98f9d1056 0x3832415cc731149 0x3a441af82190632 0x17241188a210dc6) (w 0xf94227845b0f3e 0x36dc530837f1056 0xdfe3b0838712fe 0x22c446488ad0ae5)))) (q (q (q (w 0x113e1df83e707c2 0x29642328a4d06bd 0x2caa22dc761082e 0x1d842318e1d0b9a) (w 0x19ac477445b88b6 0x2922b9c71f1aaa 0x23cc16984770a66 0x134c1ee846b09ee)) (q (w 0x15d42c385cd0ab6 0x2a6c44a815d0ec2 0x19ac6e388c8814b 0x1243b0871f0ae6) (w 0x255c3c780a51186 0x3754096879d0f42 0x113c22d84191172 0x238c7628a9b112a))) (q (q (w 0x22944618b0b1dbe 0x1d84638837f0092 0x2322052c6e30716 0x364072815d9726) (w 0x22ca052c8a5014a 0x6c422788b90832 0x2a6c7628895034e 0x2c2c0528edf0716)) (q (w 0xdfc02488a51186 0xdfe6aa879c814b 0xf7638f86550bc5 0x2d4c052444f921e) (w 0x1cfc33d872a814b 0x4c2ad445b8b26 0x20f43d280e3025a 0x2e3a2b9c83312ae))))))) (q (q (q (q (q (q (w 0xa4c093812d0062 0x176c317860a8b93 0xf540ad478f8dc2 0xa1c186415b8dfe) (w 0x18dc738482b850a 0xc40098a0c8c6f 0x4e093812d0ab6 0x19763e9885d0cb9)) (q (w 0x9b23e9c52d1675 0xf242ac426d8e8e 0x22ce31785f2915b 0x180a4bfca0714d9) (w 0xa641448703075e 0x106c576846908ca 0x204c1668d448c07 0x28e2409c283047a))) (q (q (w 0x28e61c881d90eca 0x29366bd85171d9d 0x2cca536c20504e1 0x32c08c4a9b862e) (w 0x3f406c884095db 0x3292420c12b025a 0x22585c38f0c76 0x9dc5788b2b8102)) (q (w 0x2cee086838d0472 0x237a4e2c64d1389 0x16bc47b88e10e7e 0x2e4e3258f2691c3) (w 0x31ce36f87470d3d 0x165a608c65f1821 0x1234253417582ea 0x1d2456a44a789fa)))) (q (q (q (w 0x3a45a244fd8df6 0x8a424786008b2f 0x1d263b28b928c03 0x16245c14b458746) (w 0x25642db45898e8a 0x31f6204872692b3 0x17ea652c0e51f59 0x2e9a248c5fd0922)) (q (w 0x38922fdc1bf05c6 0x3a6a661c7670742 0x6ec2244db78742 0x6ec6704dc785ce) (w 0x3836734849c99c3 0x1a8271dc57507b9 0x39a6308860b0592 0x124653d87fd0921))) (q (q (w 0xe2c6f086d906c1 0x2f4a3fec6df0836 0x2740b74e718c72 0x39c63708e70813b) (w 0x2ba74dc5691dfd 0x5a2762c59f039e 0x1bc004474b8e96 0x1d4595407b80f6)) (q (w 0x2cae4d48d6080eb 0x12a426a848f1419 0x98226ac475095a 0x243c3e142618382) (w 0x1c603889d49d9f 0xa0c14b82a11a21 0x34460d98f8093ab 0x17ba76fc7651825))))) (q (q (q (q (w 0xf8a771c63f0cc2 0xb8c7a14ee585de 0xb8c31585889e4f 0x11a414e841c9e87) (w 0x3e060e88a970602 0xba652782e914cd 0x211a533c2830d41 0x28cc6eb4a199432)) (q (w 0x2f460338bd09467 0x34606580d102dd 0x1be2165c1c30595 0x314a6ebc7630c7e) (w 0xefc1ee4f9d83ee 0x14a21eec90f1b4e 0x176c45945238a46 0x22ce6e1883c8a53))) (q (q (w 0x19c23ec4dd08f9 0x4b40b3855b00a6 0x1e8c3c28827167a 0x18143c744dd81be) (w 0x28fa302c5db11fe 0x23fe1b581b301ba 0x190e33086430d9d 0x1cca330cc311669)) (q (w 0x7947194a27944e 0x30c61ff86ac967b 0x26ea6e1c2cd0511 0x18642af852f1432) (w 0x2dd425284909433 0xffc1118f289c67 0x24c44944fb38c42 0x1d0c2e088311f6b)))) (q (q (q (w 0x152476d4fb78a5e 0x19c626686708a93 0x2a1458d80570925 0x2e9a249c52f0c56) (w 0x2f32071c1f901c6 0x370a0d3c533034e 0xeb436786cd054a 0x2f3624784a8950b)) (q (w 0x2b6e36f8adb0199 0x2af408182210ee1 0x2af660d87268ee3 0x65a561c7651585) (w 0xbc41f14c1b82aa 0x293c0e38abf957e 0x2a64772844c9b87 0x18340268e0c9db7))) (q (q (w 0x1c1c31785db0f1e 0x1345234e0d8dc2 0x3ba2026c60b0c1a 0x2952178c2f10f3e) (w 0x1c9a523c05d00aa 0xa5c5344ee587fe 0x1a63b480689dd3 0x1c6a01cc0390fcd)) (q (w 0xbc235dc71d0d76 0x193c63a42f18ebe 0x14842db464f8a9e 0x1f45b647698b26) (w 0x2db65f38b988fcf 0x319a5ccc7011801 0x1f846234c7587fe 0x75c0514c47907a)))))) (q (q (q (q (q (w 0x1a827dcc0c3018e 0xdcc2234fbb859a 0x18946194fbd87fe 0x176c3198e2e9867) (w 0x9427784849f7f 0x37e44c48aee804b 0x37e64b584429313 0x3d4e1d682991ea5)) (q (w 0x3744584fc184e2 0x1fa44c04fc3914a 0x3fc7454fc587fe 0x1ba424c8dd281ff) (w 0x17c41528aa09ba7 0xb341b34e8b841e 0x3f1e374823d14e6 0x176c37486ff0db9))) (q (q (w 0x3a2c1444fc98622 0x3a2e7e485db047a 0x1cbc2f886631f75 0xd8c36e8289066e) (w 0xc440658fc706ce 0x183441785131f92 0x198e37485db1d16 0x83c2f882a50681)) (q (w 0xa241c28af2854b 0x3a2c3068663054a 0xc442ed86e91f92 0x1aec72085ee854b) (w 0x1a84508865f1dfa 0x1834025849b1f8e 0x1ba46e98241105e 0x242ed8ce70622)))) (q (q (q (w 0x12744174241854a 0x284411e8a730d32 0x84c7698cef0682 0xc442ed82410006) (w 0x90618885db1a4a 0x5560aa859b0325 0x64e4618dc911e5 0x37541f0820f16a9)) (q (w 0x2a4c43a8b06854b 0xcdc1dd46638622 0x2219bc31103de 0x902077c0ef01ee) (w 0x6bc2c440f78c5e 0x13cc2778c188483 0xf843b08dce8777 0x37467c44ef83aa))) (q (q (w 0x379c68d8c1089e7 0x18bc30246bb8cbe 0x43e0878f968c0b 0x1cbe02a805d0f15) (w 0x31a3c5c3871545 0x54c0cb482f9d42 0x29ce3718e2690eb 0x1d2a302c5f90c09)) (q (w 0x105c0c2474b8b32 0xe261c48ddc830b 0x271220bc36d1a59 0x104c0ad49c58742) (w 0x1ff63a987fc82b7 0x3c423a6c74d1701 0x1d7c76a4aa38b1a 0x2d561bc8d10960f))))) (q (q (q (q (w 0x3d82491c36d1245 0x1d1c35c4b818b16 0xdee1bd8ca48d73 0x3eca31bc6d10c6d) (w 0x3d4c5424ca58e82 0x33861be8ce0950b 0x3bf23b8c3750ee1 0x1d143c04cef8da2)) (q (w 0x26161b689848f03 0x307a2a1c6410a85 0x1d047ae464186da 0x2f463118bd0983f) (w 0x3e72618c7411861 0xdc463a4cf98c3a 0x34463a08f5698eb 0x9f268dc3771b15))) (q (q (w 0xde47c1427d8e82 0x34b61b88d329a4b 0x34da699c3771f0d 0xddc6ce4d378e8a) (w 0x2a761b68a9c86ef 0x3cca33ec7410cf9 0x1ba452b436d86da 0x69e03181a68dd3)) (q (w 0x262071c05b01c5 0xb0405940998342 0x22059c0c90182 0x34c66241a1876a) (w 0x8e46a48dd30012 0x682160c5db1d3a 0xe1c4c141a18632 0x11c4ed43879baa)))) (q (q (q (w 0x392a4edc49d09a6 0x295e2ed8e030416 0x362e2ca840f1919 0x125434c84d9097d) (w 0x36e26cec639019a 0x12042f94db98a4e 0x17d456a46318c62 0xc8a6e4c75f0cbe)) (q (w 0x3b926e7c1f71e6e 0x37760d983ff1bf2 0xa226f3c39b190d 0x37ce36d83171be6) (w 0x1aa180c3011d5d 0x70c7a3406b837e 0x23241ce86f49bf3 0x28345238bcc9c4f))) (q (q (w 0x129e2b184a714f6 0x4741aa838f1305 0x38025e6c0051442 0xb9c7de4e0183ca) (w 0x35c2720c7410376 0x9145684d718c52 0x180e089860315ce 0x2ff2573c6750cc1)) (q (w 0xd3a25fc4bf09d6 0x1efa1a7c90d103e 0x207e3148d971d9e 0x2baa725c3851191) (w 0x1d9468f4aeb8c42 0x3a2e18c88cc9a3f 0x1ba274ec2231b3d 0x9ea374c2390c7a)))))))) (q (q (q (q (q (q (q (w 0x11fc7714eaf841a 0x12740258a029dab 0x297428980ad059a 0x280e4c28c80815b) (w 0xc32771c49d17a5 0x119414c8a2719be 0x2b6a186c41b08d2 0x1cd23a7c74f0d12)) (q (w 0x912513c7010b46 0x3c12122c6090986 0x29d41f144c38ad6 0x198a1f1c27908d6) (w 0x2fd2304c1350276 0x11dc2ad4a759d9e 0x1fec3bb8d2c88ef 0x1704538883d00ae))) (q (q (w 0x32ac36c8a4c95b7 0x1ff620d87fd1ba2 0x11a41868a9b0c05 0x3eac37987fd0266) (w 0x106c3738f51184a 0x9943014a4d8ea6 0x3eac379813308d2 0x2b443a9841b0dce)) (q (w 0x180e1b482659ba2 0x7347b48d3910bd 0x35ec59b8517083e 0x293430186d91bc2) (w 0x106c35283690ea6 0x156c26f8a0c8c07 0x34443e54a4d88ea 0xefc27c85e31006)))) (q (q (q (w 0x2cc40f98b6f14be 0x243c55b880d0ff2 0x1e843d185750afa 0x6cc0968ab10f3a) (w 0x157474f875911b2 0x19c23a86290bbe 0x15b4024837b1192 0x7ce12484a30242)) (q (w 0x162c1f687591661 0x15b41bd88c90bbe 0x1f2e12484a30242 0x1e742ba8bf10e2d) (w 0x23d40968ab10df6 0x22c446c81f30366 0x177c2ae87cb1d3e 0x232403384750c52))) (q (q (w 0x1d64124804906f6 0x7ce25181210ada 0x1dc427c8daf1419 0x243c4068b6f14be) (w 0x2ac43ce87a10afa 0x11d431481b3025a 0x18a42f1477180ce 0xfb438f865508ea)) (q (w 0xdec46487711162 0x13e426b857e8f97 0x209c5b78a5f0ab6 0x162c3e588471492) (w 0x236446887711162 0x1d640f98397070a 0x23242d784750aba 0x9242b6804906f6))))) (q (q (q (q (w 0x215a0f9c4a30242 0x92403988ed03c2 0x39446480d90bbe 0x78646c80df1162) (w 0x7841ba8b8511a1 0x232406c88d907be 0x78606f88b101ca 0x108c1af821b1519)) (q (w 0x1ffc54981ef1442 0xc443718a1b0cc6 0x1f2e2ef8249070a 0x1d64546cd0b1e0d) (w 0x215c07780a702aa 0x22c445c858b07da 0x6cc0d480fd112a 0x4b40948ce1033a))) (q (q (w 0x19c2b1824903e6 0xdec4648fa911da 0x5563d285df06fa 0x22e408087cb11a1) (w 0x215c0ce81c90256 0x55406c80df1162 0x18a421c82490f4a 0x19c2b1812108ea)) (q (w 0xdec4648fa911da 0x5820aac5df06fa 0x2e5c0c08b891a4e 0x225456f88f30eba) (w 0x162c42b81c903be 0x3ea41f6881111da 0x78446488b102aa 0x92406c80e501be)))) (q (q (q (w 0x158c23a86290bbe 0x14ac2bf416180ce 0x20345b78a5f09f2 0x11d40968ab10f42) (w 0x1242d780670ac6 0x1bf454641818492 0x23640f0cad70ec2 0x7cc0c0819d0376)) (q (w 0xfb42c5816302c2 0x7820c0c37b1192 0x28320f0c3ed0b16 0x156c0fc84f909ae) (w 0x20a440f8b6f14be 0x23640aa82e31022 0x23cc077802f03c2 0x22540ef88571c6a))) (q (q (w 0x162c1bd88c90302 0x11d42ef82490092 0x5560b081f30ac6 0x23641ba8a7311a1) (w 0x3b220c0cfa900e6 0x60447682490ec2 0x5840f9837b1192 0x1d6468c41e18bbe)) (q (w 0x78446c877111a2 0x23b402481551162 0x9240b081f30302 0xdec46485630bbe) (w 0x58611c8ed682ab 0x10446ea897b14d9 0x1cfc0ac81ac83c3 0x1943148a7082b3)))))) (q (q (q (q (q (w 0x22944d8853108ea 0x15740e088ef1f52 0x7ce5bb83f6835b 0x7bc50b87c90a51) (w 0x1f0412c8d970436 0x3e520fcc067140e 0x70c65b42ff85fe 0x6bc2ca8b5687ef)) (q (w 0x2b645e944d7880a 0x35436e44f99ade 0x32240fc88668a57 0xb8c2978c230ce6) (w 0x123454041f98c56 0x81465d448d8a42 0x1dc649283668aff 0x1f2631982071675))) (q (q (w 0x12c404780211aad 0x9cc74082f70536 0x12c53482070f92 0x23e11c8cd50c66) (w 0x4b402e872f03fd 0xa243818a288537 0x2160428eae8963 0x39d2186cedb0619)) (q (w 0x13445cc46338206 0x2eb46ba80088e5f 0x7341ca89b11ab2 0x2ba3e4c0890946) (w 0x2fc27485530a16 0x1be053806f018e 0x29e18a80ed18b5 0x240a180f300dd)))) (q (q (q (w 0x114c22880a700f6 0xb443b287c9039a 0x1be0bd8933072a 0x34bc479873f16ad) (w 0x11ac4d6830711ea 0xf841f983950eb6 0x22e40d2857903c6 0x22c447680f500de)) (q (w 0x185426040a781e6 0x20e42de851f0182 0x23c439f8bb7110a 0x2d14241843711e6) (w 0x34bc08980430096 0x274c0a588e311ea 0x694053855d0abe 0x23b403785791172))) (q (q (w 0x2407988b1072a 0x3b403d81e301ea 0x251a021cb1507e6 0xe540f180430eb6) (w 0x1be1f08bec8087 0x29e1788a3d05f9 0xe541f08ddb07a2 0xf8405340af83ce)) (q (w 0x263c59840a78606 0x7bc7678832818f 0x188c1a188ef0b72 0x157409c8d1d0a62) (w 0x32bc76488e311e2 0x230c0638575168a 0x23b40e68d2f033a 0x22542318755015e))))) (q (q (q (q (w 0x1d7c053846b03c6 0x323a057c39507c2 0x2bc68a8e590272 0xf843af80a708d6) (w 0x277c48240af872a 0x1d744e542bd857a 0x150436384d285e3 0x1cdc7a986ca872b)) (q (w 0x134c2ce868f0a76 0x197c56a85810b0e 0x22e2228c6fb1c72 0x10861f984211556) (w 0xf844528ad500e5 0x258c1924453815e 0x161c26944c18792 0x134a2dec5810a17))) (q (q (w 0x24a230ac5990b3a 0x131a347c3ff1106 0x86c24582791d06 0x214443485fd15de) (w 0x230c04686510d1e 0x186433a83ff0cc2 0x111c3c388948d1f 0x3602363c19d03ae)) (q (w 0x1fd46aa87c11bb2 0x189c1b882e30fe6 0x17ac297806a8e6f 0x94c12d8ded0442) (w 0x3f1455b884510d2 0xdc439b8447140a 0x1de43c681f70c4e 0xffc1718d1b1902)))) (q (q (q (w 0x360468d406b930a 0xab22f5c2e307fe 0x17ac6ec898112a6 0xdc40d78fc5156e) (w 0x346c64087790c4e 0x17ae4c283ff05c6 0x17ac57c867b1b51 0x3204035865717ca)) (q (w 0xb8c4c28d1b0782 0x2602035c3ff06e2 0x8746d48fa70b2a 0x177c7d4891713fa) (w 0x24c422d87cf0f26 0xffc17184470fe2 0x393a2f5c65706e2 0x1eb239bc6e1073a))) (q (q (w 0x195c39487270a0a 0x141632c87f11262 0x29ec5a58fa514a9 0x2e8433d86570c4e) (w 0x87475888e30a0a 0x2b9c47889fd0442 0x1f043f88931122e 0xffc17184470fea)) (q (w 0x280c68d421d86e2 0x116c2f588031192 0x1fc4498821d11da 0xffc1b882e3088e) (w 0x245c4c0421d8cae 0x124a2f5c7f10a0b 0x201c75c88e308ea 0x23b447885b50a0a))))))) (q (q (q (q (q (q (w 0x1fb44c04493914a 0xf3c2498fa7110e 0x20043f785eb0882 0xb8c3e787d50f26) (w 0x195c1b883ff15ce 0x23240dc81af0cb2 0x23b410e81bf00d6 0x265403d8142879f)) (q (w 0x1fb41a580fd073a 0xf3a249c0f3110e 0xffc1b8849308b6 0x6e445888a5033a) (w 0x1ac46481c1112a 0x876476821d037e 0xf3e2ed862d17ed 0x124e37287010e69))) (q (q (w 0x34aa282c75d139d 0x36422dacaf110e2 0x28ec56645eb874a 0x3522316c373037e) (w 0x8e46628cad011e 0x128c0908e6a811f 0x1d2447546e58b5e 0x293a394c3a31202)) (q (w 0x26c45394749957e 0xfcc74c83488eab 0x373c1df875d88c6 0x88c00b8f7d05a6) (w 0x3b24464475f9182 0x2b0c473875f0f0f 0x1be431f88e50c9a 0x1ca23afc3a30eca)))) (q (q (q (w 0x1d54467875f194e 0x1d564d883a311d2 0x1d723afc9b11e75 0x373c00b83bf05a6) (w 0x23147be88fd0446 0x3adc736863911f6 0x1d6c5a283a30df2 0x1d545a288d31362)) (q (w 0x2c9a394c75f0e52 0x2e2c1f0875b12be 0x1ca43afc8c90ebb 0x1d545a289b10746) (w 0x11aa394c9b114e6 0xe5c3b283e1014e 0x1bc2053c8c911e6 0xa4c5c747558c8a))) (q (q (w 0x2714162877c8f1b 0xeb454284bd13c2 0xc0c4a0846908d6 0xeb632587650742) (w 0x234447a81bd1515 0x10743bec8951172 0x16e23c9cdd51212 0xf943c945b9988e)) (q (w 0x11a42358a850a9e 0x1df23c9c7650c96 0x104620884150826 0x104e4618f3911dd) (w 0xc1c20883d508c9 0x10463b2879305fa 0x34240be86bd17dd 0x1d9447a89871896))))) (q (q (q (q (w 0x22e45d88894882b 0x245c3d18c5f1d76 0x352c53787d70fbe 0x1af60728ebd160e) (w 0x22e402885711129 0x2a2c0968ebb01fa 0x1f7c0da87a31f5e 0x1e7c1f383251162)) (q (w 0x1af41df84570896 0x234446184150e42 0x3af432585af01ca 0x23cc208838b075a) (w 0x3a646bc4411814e 0x15c6156885888af 0x238a3becb7917cd 0x1ca445285610822))) (q (q (w 0x2d240208ca28823 0x2ff2020c54b13ba 0x3ac4378804119a2 0xeb43258765063a) (w 0x15042eb854b0ace 0x104447685670eca 0x29e47180a711e6 0x116447a86bd11d9)) (q (w 0x32bc3a68eb10aba 0x23bc79c88f11486 0x192c07288d11186 0x3b321d6cf8b1d7a) (w 0xeb46688b0708b2 0xeb605388e3063a 0x22c454581c71171 0x1b22208c19d11a2)))) (q (q (q (w 0x27122a0c6cf1c42 0x1af600180790432 0x29dc2bc80971285 0x10245bc88ed112a) (w 0x1f5c48b8349069a 0x10441b780dd0656 0x27140f782190016 0xefc32786cd097a)) (q (w 0x91c1548a590592 0x357c333821b0d7a 0x330c325831d033a 0x3d544a0855d0606) (w 0xe8469f876511a2 0x150425e8f9e848f 0x91a25ec3030d9e 0x1c847aa84bd0cbe))) (q (q (w 0xe844a0864b014e 0x91e3b288e3075a 0x91c2a0c9871a29 0x1ca445283ad0742) (w 0x23441ba8452848f 0x1d9464886d10772 0x134416686a2875b 0x5ac0f5858f0c9e)) (q (w 0x30fc3328d31067a 0x230c25e8b9d07c2 0x324447686d5075a 0x192c55c882d19e6) (w 0xe5c60588a511c6 0x1ca43b282471192 0x7ae47980a7814e 0x1a0411382af0575)))))) (q (q (q (q (q (w 0xaea123c40d12fa 0x25f4340822716fa 0x13ec2e442af881a 0x252c55783428577) (w 0x6421d6c3e116fe 0x7fa0cac1950a32 0xf41ae41ff8f6a 0x2f6c464440d807e)) (q (w 0x1e003811a88a7 0x35fa25ec75b1921 0x2d6227dc6a10506 0x14667df86370d76) (w 0x112231bc6bb184d 0x1c2461243b18762 0xac431b464f8e7a 0x3a4c07b82510d03))) (q (q (w 0x946468864f0e7a 0x193e7c88c811765 0x3a443608df30dd1 0x176c3178bb5071e) (w 0x1af62b281f88d47 0x30e2360cb0905f1 0x19b425846e98e02 0x1ba4269847f1832)) (q (w 0x18bc2ed8c931e36 0x14342a944b18632 0xf240e288b08cdb 0x2c7c1d880bf1172) (w 0x147c2ab8ae3059e 0x131452e88f51b3a 0x3dc46489510992 0x287406686730b5e)))) (q (q (q (w 0x18bc60c86550bb6 0x33845a186b2898b 0x22e22abc2e30a6a 0x1e940e28d8f03e6) (w 0xf1c43788b10ff6 0xb8c1d886b30792 0x15842ab8895037e 0x14c43c41f381ca)) (q (w 0x14b42928a0d152a 0x10e42598ec303e6 0x22540df800b0ed6 0x19cc07285610aae) (w 0xa2437f8a2883e7 0x13140f98611047a 0x230c45282e3037e 0x2c34108801f0caa))) (q (q (w 0x12043188c1903de 0x176c31780cd0dc2 0x7ce07b88c90ed6 0x1440e28b551161) (w 0x216a11ec0c3018a 0x14d42ab89b509be 0x2c3414b823d112a 0xa241458aa903de)) (q (w 0x13dc28b851b117e 0x45474686a109b2 0x3942b08b1f1172 0x229447a82e3037e) (w 0x19cc2ed85df1186 0xc6407b88c90ed6 0x37a4004846d0962 0x374c06680f703e6))))) (q (q (q (q (w 0xb020f9c5db0c5e 0x7cc1c783b5137e 0x176c36041f38c5e 0xefc6e0871a847b) (w 0x1acc43688390762 0xec62b289fa8583 0x230c45286bd11c5 0x23240f9823d0ed6)) (q (w 0x234412888f301ee 0x1a841088f8883e7 0x44478188131552 0x23d41718b1f1172) (w 0x8f4461876b11e6 0x7cc1c88cb1137e 0x33433980f71192 0x336468862f0bb6))) (q (q (w 0x3343ab8d3f0d01 0xaa066c8d101ee 0x7ce07b8d3f199e 0x2362108c6a31a75) (w 0x1d6c61240cd819a 0x33606688d10716 0x10e41c588db1849 0xed63ac88ec84a3)) (q (w 0x3b04254448198da 0x369c3df88090326 0x23cc461862b00ce 0x12c62b488ec8953) (w 0x5e437e86ff0ee9 0x162c683800502ee 0x345c4588d7d090a 0x9425483bf0792)))) (q (q (q (w 0xcaa0bbc8e308da 0x22c44d4858b1d52 0x2e9c5aa87bf033a 0x7bc586802704b6) (w 0x18ac0bb85291bd2 0x159c47180e500ce 0x230c45288ed05c6 0x3dfc1da88d911e6)) (q (w 0x176c240855d0962 0x94407b88c90c5e 0x7ca066c8d1019a 0x30e207bc0f70562) (w 0x3dc06641778e0a 0x374c0d040cd91a2 0x35b4108823d011e 0x18bc46880cd071e))) (q (q (w 0x3ba4585408f8bb6 0x18f428984b5197e 0x18ec370883b0c1a 0x22066c239071e) (w 0x285464d80f7822a 0x260c11c857f052e 0x122448541a18db6 0x684211830f1442)) (q (w 0x1a84266823908be 0x1b6c57989830e5a 0x7ce7a682188343 0x32c0f98f551429) (w 0x9cc4bb8009022a 0x2bcc39681a11a86 0x196c24186e10472 0x33436d898305f2))))))))) (q (q (q (q (q (q (q (q (w 0x6861c7863b1a06 0x32c14b82bf03e5 0x2f340048b0b04f2 0x6844db8499096a) (w 0xbe406686db1306 0xe3c31d8d030906 0x1b6c36040cd8472 0x1b8439681a186be)) (q (w 0x18ec32d8239071e 0xe3c37081a083e7 0x2ab46c741a18472 0x1d642b6421186f2) (w 0x23c066865b1a06 0x1d6432d423d8c76 0x115406242518c76 0x205a17cca15053e))) (q (q (w 0x9e40048f6f0046 0x4cc09a811302c2 0x8f459d810d0222 0x146c41d86db195a) (w 0xb347dd8a5d09b2 0x340c11c838f03e6 0x23c06681a10c76 0x8c0608f6e8227)) (q (w 0x4d473d816104f2 0x2cec08681110266 0x226c10840238472 0x23b444e8135914a) (w 0x1cf4681855d04a2 0x196c16981a107e6 0x2364464863b019a 0x2c2c05e80bb01a2)))) (q (q (q (w 0x285406583bd0432 0x3f451081191ede 0x8e431d865b08be 0x3340d08f530dc2) (w 0x14cc0d884aa8177 0x22bc448862501ba 0x228446f88d711ba 0x23b44458134817b)) (q (w 0x5bc46480bd04a2 0x7403e801b1526 0xd542118e7b00a2 0x2ec08a818d030e) (w 0x8e4169845f1ea6 0xfcc32d873d0aba 0x145401180fd0916 0x684025849d0a12))) (q (q (w 0x18ec1c780cd1a06 0x265458840bb8dc2 0x26540f640bd871e 0xe1c10c80bd0b9e) (w 0x2354004811505f2 0x8c05d8d4304e6 0x196c11c838f0dc2 0x145428484cd0342)) (q (w 0x33431d8d03093a 0x4342b640238096 0x33431d8d030012 0x28841028b3a8177) (w 0x3534678842d0176 0x2acc02586d70046 0x26dc3068d45124a 0x8e406681a10226))))) (q (q (q (q (w 0x18ec04786e1071e 0x2ee3a98f5a8047 0x358a05ecbe504f9 0x369c6e58c811b7a) (w 0x1fc43f989311352 0x26d42bb80bd17ca 0x3360df84750a5e 0x1743fd877704f9)) (q (w 0x16fc5dc883d00aa 0x6fc2978625019a 0x8c46840cd88ea 0x3462a385d88047) (w 0x2042086c58b0e3d 0x1940e08ae506ee 0x4660328a4a8227 0x2ac43ce8575089d))) (q (q (w 0x2ba40044135825a 0xc4407a80ed13be 0x76c079881c81db 0x61e1bd88e282c3) (w 0x230c4778eb11192 0x2d4c011808f114a 0x3c84458418d91a2 0x8c047818d070a)) (q (w 0x387a0c6c75911a2 0x1f143d188410366 0x32421a8889066e 0x27b407c8a910196) (w 0x1ce414b85cd0b96 0x954598833d1792 0x58c052804914c6 0x185c68c855d0622)))) (q (q (q (w 0x229446187590772 0x1ffa07ccb53070a 0x2bdc5638a2112de 0xc4451680f91422) (w 0x3ac45a986e1070a 0x61c45240f982c6 0x23240c3c8ef1186 0x23c0c680f90343)) (q (w 0x3ac44688b530046 0x63601188c281f3 0x7b61c280e51191 0x2d1a0f9cd550fe5) (w 0x49c0f9844701fe 0x1d144de83c705c6 0x17ec029805b037e 0x158407fc37f0c4e))) (q (q (w 0x23c0f68d4b11de 0x23241b488f30046 0x1c240c688d1070a 0x6364688391114a) (w 0x111c4eb803304b5 0x7dc3f987bf1682 0x2fba019c2e30c4e 0x257450241ed8caa)) (q (w 0x21e440a41f38b2a 0x8e67d488c88423 0x23ba11ec3e104a9 0x946471837b011e) (w 0x346a166c7530619 0xca17cc3c107f2 0x44445c81af1d9e 0x39c45881d70286)))))) (q (q (q (q (q (w 0x1947d6889501b2 0x1d141718a4b00a2 0x11d445288d90f12 0x17e42af88ef03ee) (w 0x63412888e314f2 0x23c01188d111e6 0xb4c08c88948067 0xc360ec89e31db6)) (q (w 0x22c419bc0e71f59 0x11d4452875b061a 0x238c53c81f70abe 0x34bc0328a08861b) (w 0x11341c48575112a 0x11d43ad83e51c2a 0x22942978f730abe 0x3b721aac8f50e7e))) (q (q (w 0x22c21bbc55f1d9e 0x15d42bc8e1507ce 0x7dc297875b06ee 0x22941aa81111a5e) (w 0x2e521aac8f50e7e 0x22540328a730aba 0x6740e681e31a5e 0x180c47a873f06aa)) (q (w 0x14bc53c830d114a 0x23440c6825111c6 0x23bc01988f3011e 0x6747d74033811e) (w 0x3fc46c425181fa 0x1d6c2ae8ebd01ca 0x120c60486f7114a 0x23bc0fb86390dc2)))) (q (q (q (w 0xcc047802311e6 0xce01188c3031a 0x238c31c875b0771 0x1ffc07688a502aa) (w 0x3fe4778311047a 0x22e469781af1069 0xefc088852f0abe 0x120c19e866311c6)) (q (w 0x3ea417188a501da 0x23d439f80ff11b2 0x232446183110dc2 0x63401988c9145a) (w 0x23cc4688023011e 0x130a011c0f911da 0x682019c0890396 0x23c1c8838f186e))) (q (q (w 0x8c31a87630772 0x23b401188d113e6 0x3b674988d08113 0xe446358c070111) (w 0x3e646880231816 0x6fc07fc0e50421 0x8463ef8814831b 0x2a147af868d0ee1)) (q (w 0x15e438d88b11446 0x3ebc07e82bb0aea 0x8443d188271072 0x22542a786a719de) (w 0x23d43a1818d00c2 0x1c2407281bf19d6 0x3e445288c311de 0x2324044808f0dc2))))) (q (q (q (q (w 0x157407686350772 0x302c1c8836918d6 0x8c3ab88d10046 0x22944d88c9e8047) (w 0x131c35f84d88113 0x285c73882c9007e 0xfe2ed8023068a 0x1a845e984cd1e29)) (q (w 0x208a047c5db14ba 0x8d471840ed8eb2 0x29c402f8ada81f3 0x14bc2af81b90af2) (w 0x6361d08c8680bf 0x862108c2e71e3d 0x9dc24d8cbf1846 0x8ec027807116e6))) (q (q (w 0x229463488ec809f 0x8f60ce8bf880e3 0x229447685691eed 0x9ec1898ea0861b) (w 0x42c0048209067e 0x21c0e58cf5021e 0xd563128dbe8217 0xdee660861300e9)) (q (w 0x1d453889950a0d 0xd4506438580a2 0x29c432b867b00b2 0x14bc5418a7f178e) (w 0xb9c0e084750c4a 0x8d472b892480b3 0x22c41f683d7163a 0x7041c280590af2)))) (q (q (q (w 0x23bc23a86250a5e 0x38dc458438586f6 0xdda1c3c5750af2 0x3cc0f7810b1a5e) (w 0x23bc312852f158a 0x42e1c388f306f6 0x26d4007803500d1 0x22c40dc8a8314e2)) (q (w 0xe1444a83870216 0xdec477862508ea 0x3e479852f0492 0xd607389ef1939) (w 0x1fb4223893d1469 0xffc2e0883d0ff6 0xdc2cb406986d6 0x320c51a8327006f))) (q (q (w 0xdac1ff87ed0fc2 0x5bc04d89328217 0x220b7c1d70286 0x3640788477005e) (w 0x20a441e876902de 0x3a841ed81530216 0x21c13b827903de 0x3a8405f42779172)) (q (w 0x12dc0b781530316 0x288c00480f10136 0x17ac13b82350476 0x75c03481af1172) (w 0x14bc3c08895010e 0xdac01a88b111e6 0x15744d8800f1192 0x23d41ff863b1eee))))))) (q (q (q (q (q (q (w 0x32bc13688e10046 0xe946fb8f5511b2 0x5c44994069861a 0x220a9c0870286) (w 0x54c0788131009e 0x2254027c5eb010e 0x6740d781c11172 0xe94657826d0c76)) (q (w 0x9b431d804e8263 0x22e40e183a5195e 0x245c3ca8980809f 0x386c67f87f117ce) (w 0x22c4479804f112a 0x3c464836b006a 0x18ec7bb855d1362 0x238401188f507fe))) (q (q (w 0x3d5446c8caf04da 0x15dc2ba83a51bee 0x3a12027c30d00d2 0x15646c583c1078e) (w 0x15d42bb8131009e 0xdac01a88b100d2 0xffc297800f1192 0x26c447a88e111e6)) (q (w 0x9b46578df711b2 0x8c1d28f770aba 0x22941868f550c76 0xd2c01b8348801f) (w 0x1fb422181af006f 0x3bc2027c36b0ff6 0x320c1918327020a 0xdac3f687e10216)))) (q (q (q (w 0x1fb44438ee480d3 0x3acc38c4105946a 0x42e37f82851c86 0x256418f804f1079) (w 0x4c623a83770b6e 0x1b844528ed111d9 0x90c52e803e82df 0x176c01183450dc2)) (q (w 0x23620b8cc6d0c5e 0x62e01188f507fe 0x30ac136c5a11171 0xfcc01188d907fa) (w 0x62e0b7818b11da 0x68c1e489631035 0x92e1b8824a84ef 0x261440a8221141d))) (q (q (w 0xdc41e083c71462 0x22dc63b422185c6 0x10fa142c3bf0792 0xc360ce81e51602) (w 0x15a4521874111e5 0x88468d431f91ea 0xdee6b088b48443 0xdec1108d611155)) (q (w 0x1fcc3fa89a90f82 0x7940ed888f088e 0x3c1a110c049033a 0x259c443824b077e) (w 0x17642c88f0b0dfa 0x3cd2125cd0b0ba6 0x22c21bdc8b51196 0xdec68d83858792))))) (q (q (q (q (w 0x230c171824b0b16 0x23d418f88f30442 0x389c6368a430e6e 0x8c2b486e10eb2) (w 0x22c413b88ee8443 0x794136888f1186 0x282c78585d91e1a 0x31b452180490a16)) (q (w 0x140437087591c4e 0x7962b4874b0df6 0x26a42ec87f30619 0x161c14283231e16) (w 0x231447d84d303ee 0x140437d874b03ca 0x290c6368e270442 0x15a402486e10eb2))) (q (q (w 0x2294476800f0316 0x4620b7c16f11b2 0x232444a8f7d03ee 0x1b6437f89151852) (w 0xb4c70a858d1a1a 0x23bc0ec89e307ce 0x3df419b411991e6 0x225454b8d2e8317)) (q (w 0x20244198e3f0b6e 0x1c8423a852f06aa 0x10c44a41e58e7e 0x202447a8e3f075a) (w 0xf842bc835503ca 0x464458818b1192 0x23bc4798a7908ea 0x230c612855d1362)))) (q (q (q (w 0x1d6c6878caf0906 0x5bc00780230dc2 0x3e4a08cc8d90746 0x23a0f2c75b072e) (w 0xd143708c930d32 0x2292047c62f0046 0x226429441198232 0x1b8467d8aa48443)) (q (w 0x23d2125c023068a 0x8c1f983ff0e9e 0x9b631a811902de 0x110213bc3711185) (w 0x18bc4a842858556 0x37a43348f40861b 0x1d1c4df839d1e26 0x15ac12580030df6))) (q (q (w 0x3c2ed862f061a 0x5dc269424b91de 0xa2427881778626 0x1a5c1d38ce71422) (w 0x18bc6118c93137e 0xd1412588a70bb6 0x10e40b7800f0046 0x2fa4431424b8232)) (q (w 0x1d0c1ff862b1706 0x92c47a816f05c6 0x238c33980230232 0x2aa2186c00f1186) (w 0x2c040618fb9053e 0xc34479429f85a6 0x308c477430d8d16 0x7ca186c16f061a)))))) (q (q (q (q (q (w 0x13ea0f9c743035e 0x176c37083531486 0x3054533431f8c5e 0x30c66b43379afe) (w 0xa1c1678d851e86 0x3eec65f8e6911e6 0xcdc1ce8caf0d42 0x306447184e309d6)) (q (w 0x134c46186690776 0x1b842d38ee309f2 0x3c13b85af068a 0x8c12588f507fe) (w 0x176c18688a50232 0x23bc61186730c5e 0x2874269430d82de 0x308c636803f0a26))) (q (q (w 0x18e40b7800f0bb6 0x92c186856b11de 0x222c57c403f914a 0x16ac4ba81371602) (w 0xc6c069832f0b22 0x9dc2d78c39139a 0x46447a874307fe 0x3eec46184830ce6)) (q (w 0x8c1a286fd0a56 0x318c268831f0e22 0x290c0b882cf050e 0xfc2ed862f06a6) (w 0x22942b5824b0dc2 0x5bc4778c23001e 0x176c2678f12826f 0xc45283530c5e)))) (q (q (q (w 0x176c31781371dc6 0x3c01f84d111de 0xc363708023068a 0x238c479897f1129) (w 0xc7e3a184470fea 0xc7c0ce80ad19ad 0x122c0238fb9053e 0x197c7348cbf0cda)) (q (w 0x12147898c1919ce 0xc186855d1186 0x1b8409b8ee309f2 0x3c13b85af068a) (w 0x8c12588f507fe 0x133c26888a50232 0x308c31785db007e 0x1a1a01fc16f11de))) (q (q (w 0x2304120855f049a 0x288c2ac881b0552 0x281c3f989a9077e 0x111c3fc88390fea) (w 0x2b613b83fd035e 0x292c0748e051405 0x157c0fb8fad1a36 0x1d1c505413787fe)) (q (w 0x116c49187ac8483 0x195c5f788f507fe 0x24c44378ded0caa 0xefc1e383c1122e) (w 0x35c432087bd0f8e 0x3c08c827705c6 0x18940b7852f0046 0x11d409b424b807e))))) (q (q (q (q (w 0x9360dc8a88826f 0x8c471847500bd 0x177c00788c314f2 0x5bc3a28a43007e) (w 0x3eb4471429f8232 0x22c407988c9061b 0x230c06c8277053e 0xfc00780230232)) (q (w 0x27d218fca4311e6 0xffc10e8a4b0d8e 0x1d1c56288f503de 0x1b844648e27073a) (w 0x8c00782770b5e 0xb8c0b78745007e 0xcbe08c8a4311e6 0x2fcc32a88651bd9))) (q (q (w 0x3a9c45c433797de 0x218419b8a23015a 0x15c47a87770e8e 0xc34125813701d2) (w 0x11d42af88b1065e 0x14bc3a282e3053e 0x230c53c88e311e6 0x46413b816f0bf2)) (q (w 0xfc2ef8023001e 0xd5202bc31f1486 0x22340798b170aea 0x22c41ce83ed10ca) (w 0x23246f6880b03e6 0x1ac10e852f00be 0x177c13b85af05c6 0x11d446186290e86)))) (q (q (q (w 0x4de55b8a2e815b 0xf1c01b8db30fd2 0xffc17c8d1b03e6 0x1f0a0f9c0e90e86) (w 0x7cc16a80691092 0x20620f9c1f70c52 0x1b3c03486551092 0x1a60fb82d305aa)) (q (w 0xf1c6d98ce3145d 0x147c03482f91a36 0x232418680e903e6 0x18d46578757073a) (w 0x18a423a80ad11e6 0x157401f827711c6 0xffc00780571186 0x5bc08c87430046))) (q (q (w 0xf046d9834880af 0x1fb43f0881b1c16 0x9dc13687c31092 0x8c314800f0232) (w 0x22e2034c03f03ee 0x288c4b08ea7035e 0xb8c2978337077e 0x22c403488f30e8a)) (q (w 0x5bc186818b01d2 0x1d1c011811904ee 0x230c314805711ea 0x238c01f8475001e) (w 0xcdc1f688b080d3 0x23cc3a2852f00be 0x1a4464839d195e 0x23d4471862908ea)))))))) (q (q (q (q (q (q (w 0x3c01188c300ae 0x229401f811902de 0x230c03588f280af 0x8c521803f02de) (w 0x208c39e8119001e 0x15c31c895111ea 0xfe2b588a4801f 0x3c4648eb91149)) (q (w 0x30e2007c057007e 0x134c00486fd062a 0x5c450e823f0d32 0x379c2ed8c231da6) (w 0x23b431c89511486 0x23b40c08c630eb2 0x379c00787591186 0x181a01fc8c918c6))) (q (q (w 0x230a02bc3ff1e3a 0x1a6476805f9ace 0x342035c15511dd 0x1ac47140ad83be) (w 0xfc317800f01a3 0x4664648de71186 0x1a447981f911b1 0x8c1a2800f117a)) (q (w 0x48447688e30762 0x230c411873d001e 0x23246f3803f0232 0x1d7201fc11901da) (w 0x290c464803f072e 0x1d8c1cd8636807f 0x4842b688c913e6 0x882034c03f001e)))) (q (q (q (w 0x1c7a076c62f0bb6 0x287c3348587066a 0x1a6437e84d28233 0x30e20b7cb610e36) (w 0xcd40b781718e1a 0x12142948c19065a 0x33ec0018ce70232 0x1b842ed8023068a)) (q (w 0x238a0b7c39b0c5e 0x2c044798bbb0c56 0x28e05180c3128a 0x77c0e4807f00ad) (w 0x15e0ce83ff0146 0x15c60c81711c19 0x240498485062a 0x230c026860506d2))) (q (q (w 0xb1c10d811919ce 0x46c28482430c1a 0x23643c785db1ae6 0x4842b686ef02de) (w 0x18bc1cd803f001e 0x1b844648023068a 0x238c405889480af 0x9401080c311e6)) (q (w 0x17c4294865508da 0xb1c28480570426 0x183402688c30236 0x5bc3c78d730486) (w 0xd14370839b0dde 0x176c2ae88c90046 0x3c090856d0c5e 0x1d646124025807e))))) (q (q (q (q (w 0x4842b68069004a 0x23b2012c03f001e 0xfc012804d8ace 0x15e31d89c0804b) (w 0x1d6447181551186 0x159c464800f0dc2 0x9447688ef007e 0x159c31b80d0804b)) (q (w 0x270400788ed1186 0xfc46486e10c6a 0x15a034c0250e7a 0x5bc30240578dc2) (w 0x23cc0358741184a 0x23b42b388e31186 0x1a401f800f11b2 0x2324012873d00ae))) (q (q (w 0x30947ad8e9e804b 0x232401283970ece 0x3a012c03f11da 0x942d7803f100a) (w 0xdd446140698946 0x30e25188048147 0x20cc5238be70b75 0x2ac44da89570a4e)) (q (w 0x8a08cc475186a 0x94464800f00be 0x3c9434689a282ab 0x5542ed8c23079e) (w 0x18d465787570736 0x5be01288c911e6 0x5c62c883f31855 0xb643548c7d0f59)))) (q (q (q (w 0x17047de845b05be 0x1fcc0df83ff16ea 0x5520c0c87f1066 0x16ea0c5c63b0c5e) (w 0x324446c41df9782 0x3b920f9c73d0e8a 0x19cc7de87f11262 0x5544618c2305c6)) (q (w 0x7cc25e88d9037e 0x5bc37088c90316 0x7e6011800f004a 0x246a10ec2351c8d) (w 0x164c5f3801316f2 0x3642ad8b5708f2 0xa4c10e8a111cbe 0x7e40458cc111de))) (q (q (w 0xffc4ab8781112a 0x1bbc3a388f50302 0x5bc0f988e30aba 0x23640df802306e6) (w 0x1b84464818b097a 0x3c012803f00d2 0x1a5c0bb82888303 0x23d46738a1d1926)) (q (w 0x5540fc85db1846 0x62c471818100ae 0x15e03480251192 0x380c01084bb14ad) (w 0x19c438e40699982 0x18442d686d7197e 0x326c4bb84990406 0x265448380090476)))))) (q (q (q (q (w 0x1a9437088b107da 0x942bc857502de 0x18ec1cd806900ae 0x4842b688c9007e) (w 0x942d7803f001e 0x217a01fc1f90e42 0x3a9c34b8c231ed2 0x1d1c37d8a0b1ab6)) (q (w 0x15c2ba803f11ea 0x942d7816f0d4a 0x2dfa012c6e11192 0xe9c22588451c22) (w 0x205431389bf0fba 0x6844778d4b0c72 0xc74011836f068a 0x308c0078121004a))) (q (q (w 0x3943a386e102fa 0x3c01288c311ea 0xfcc0da8684807f 0x15bc24988b1185a) (w 0x360c27884d30b0a 0x18e44df83a71df6 0xd1401f869511c6 0x3942ae802306de)) (q (w 0x940078121063a 0xfe47a86fb0e8e 0xf2427889d11161 0x282c1f98d47077e) (w 0x9400786e11856 0x15bc26940578e8e 0x1bec3a384f10e36 0x15e445985ba80d3)))) (q (q (q (w 0x16440348a231162 0xdbc34b869500ae 0x3c0df8023004a 0x394c2d2843080af) (w 0xfcc6a383bf00d2 0x15c611817d1126 0x1b8446c81bf0e8a 0x3c0128023068a)) (q (w 0x3d5402bc6a50e8e 0xfe47a855d007e 0x336c54284b317b1 0x22e20aac6fb175e) (w 0x15bc5ae84d31ece 0x236447c81bf02aa 0x2f7c1d383f311c6 0x18d465786890e9e))) (w 0x1b8401f81eb11e6 0x1574011836f068a 0x3c090831d01ca 0xfe47a8747004a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26910703620),(3,1013429226996031635),(7,1892376),(9,56497869123355513540706377574400598036),(11,38387195256937462955900969),(12,762601289891228060354668077062),(17,1892406),(18,1892404),(21,132506520715452),(22,59243416400319521383055493),(25,905324141086974097),(26,636339869397874247795791536157),(27,767541564773422860563711721493),(28,108210298305266000912113671),(31,1040450819390709832),(32,42540184500305487750577540594218360992),(33,869294244153696401),(34,549711270910478348705445650567),(36,15100870713),(38,14564270176),(39,71947061660467853988331844798110695445),(43,9408879914666494271576),(44,21270224078383295563128695628044443665),(47,8412530541509596340249),(52,140202699505852),(53,125349224849433),(54,2656511299395967303684),(55,869299194036658336),(56,127556301619224),(57,8412530502474181976089),(58,92919001399433),(61,84122438606985),(63,86865109786647),(66,70126147051758943091368069),(68,127555630333976),(71,594283460698131706226125734056),(76,5760432131980570209328342092644369),(78,56825896815999337094086801),(80,594277716566278400133328773268),(81,92362802389017),(82,15101075639),(83,132504104075336),(86,77379554481080115515334801),(87,132504104640665),(89,515045321926098099812703469702),(93,140203236270249),(94,53171695977220067513141403911197204512),(97,123159865532441),(99,77380144776875079649108136),(102,1427420574925749921816597570141858573003726868),(104,125357747675161),(106,100067639189659),(107,6752224489640178122899),(109,8215069162499987843028356983627782),(113,2109620689266143653959465319997445),(118,127008962617508),(119,99516339626118),(123,824246153117745284),(124,74357830281905344559308969),(125,98966516703367),(127,250090486369952386949323104264),(130,38690312196094552646787110),(133,77380107919437169994195101),(134,1153051262079959197),(135,55616491376532992417734791),(137,1427389266289273473156112912156570300736249873),(140,174245675406717136977711030421155255361556),(141,1013429226996031622),(143,815249949449183366),(151,11437274089915827929119),(152,95790472191080382220821955977610126367584637893910552),(154,348480382694562621376095249317130332700680),(155,1052280469190377747631539822630),(160,135255098351771),(167,23576857594774246954082331),(169,36557502265924354590227583238545743902),(171,76773873955536453938405523),(172,314470925711982440145861468177),(173,869297544366383251),(174,106115154214964),(176,4624946527939042754042178812747929),(178,97019691495217125602312212),(180,1153045214564933848),(184,17113538623),(186,432397796265000990),(190,1153061708850118846),(191,70126110225834137407783044),(194,869295345141883030),(195,1026930677478785077),(196,1148524020133839007),(198,127008090103977),(199,67405731727066671241920652),(201,732933045004696419356306096136),(202,7637807818416556556438),(211,18777455028960228797934673253017763857),(213,314470925933356879830466158617),(214,4624926710318246852643865066020881),(219,711654512695975969),(239,2596462899286431431996622913388576),(240,477902588161269455430951698565),(242,1026941674273022120),(245,12952928328),(246,17114300525),(255,1000363149977910632395877711876),(256,62870599701049876713406600),(264,21269940085032647230330816801142145041),(266,851279296895164548),(274,732891939128536606404528775175),(279,9445813955008950657228),(284,8412152182513028374553),(286,398655380674476102399354658838),(288,140204243140828),(290,4848070368971887026478075889385639),(291,8620910540316525224013882689249327),(294,316941969755170287462490808340),(296,84630747904712650510475289),(298,103366375415941),(304,792320314347832161333569462289),(305,126455716831369),(306,9408708773487305965721),(309,596755411546369240252766691497),(314,70126147164342885991891080),(315,92363339276343),(318,1000352270494138369670474276896),(319,762601289743627087817367420934),(320,1396151622303997977),(322,792320313167227029817276096551),(326,108209781791927237838544937),(327,61147084269006323537666786193780097100),(329,12544240884268300181509),(330,42540285907390561996526975170991505576),(333,32521533676514632144861792813042581035324780257300),(337,515044718533180521813973803150),(338,1031430430359216309),(339,131957302001805),(342,11363649243757330726917),(343,8620969961438447919338016695836719),(344,8892371100949498200232),(348,1612345848116011055),(349,3925393985485978400215127352269458593145888788),(350,74357387370870549771624601),(352,23386813964687612459445085288064676348489248407584),(357,8191345248066774179987),(358,5172623587973174814054949842059421),(360,9445602261634590695569),(365,792320313167199999972167909405),(372,9445602261633785389213),(373,515045020764603900274077311121),(374,132503634845865),(376,8892402627798036652240),(380,316951037178365184154731413545),(382,132504104681649),(383,132503634845841),(384,70125113998062017867710609),(386,77380144848956865694212241),(388,77380366173832761182691496),(389,8855301950424768430248),(390,7379152523836067749908),(400,1318510146938183532983522861252628),(423,18776826209884495138927025204444209174),(425,1108013066178961561),(430,855785096552431766),(434,21269615559049534883906320337264082952),(438,633900861778324791906854674473),(443,2596405951324541210371061373804580),(447,10367525063777015111700),(448,1031427681043259561),(450,85766269542453),(451,594266836123167352035870515293),(452,9445602263833748168857),(458,77379554463060219179303071),(460,1031434827734524057),(463,77379259211559602268479641),(474,2105440),(475,12416524340),(476,140753059111093),(478,846777347407683732),(488,1013416031178530976),(494,8458398696517618137959638455722009),(497,5192871321050516035929486205886600),(500,72845455265538925143466129),(507,7416352313389977116822),(512,6247616056071058836743342417944596),(518,855785096552194183),(520,477899867229372849007731376153),(521,68914970287944181003755540),(522,132504104468606),(523,3984960646211910934569),(526,106115691282591),(527,1148524020201087136),(528,767599900499239659656599379993),(529,105015642783903),(530,140200551833772),(531,140200551743647),(536,864796144030818462),(537,27447574532),(538,628942455813065196065067876502),(539,1144019320927789214),(552,1153061708514500833),(553,9445858998149767872564),(555,3800484176835083935785),(557,14093884491595690663998),(558,1148524019999645844),(560,58337607596429223683891348),(568,59157785537553327587255174784510140448),(571,102762089264512695468720134),(574,3689673111849104621572),(582,21269757558202401678696264630700376096),(584,108202919607636518568034376),(587,72846340853387245947003015),(594,7261974186584418533846203960516640),(595,7261914758208940902806700914057220),(603,55616823417928518548504709),(607,70126110248360382553465030),(608,160950945523577515915241299988),(613,224306882388046),(618,69292662168161399360862834138191822852),(619,38690312137562603112636447),(622,71281879742734044661912053722359504921),(631,1013416031379955871),(632,17114439868),(633,693273020434118518765669982216),(638,140203907653820),(639,11437445232199427612719),(640,140203236532431),(642,8892344075504450142413),(652,9445818460258449293481),(657,4169396557355313340444),(660,127008962543780),(661,9224480046620138176667),(667,77380144830928721678827695),(670,77379554490089513927573649),(671,72845418376549429549342860),(672,132503500562558),(673,1148550411500200117),(674,140751985369257),(676,9445818460806594298001),(678,4807386692408058821700975837905028),(682,18777130473263230261707875452178300945),(684,4685909879624235917343),(696,3457034750764152295843755440085467422118846484),(697,106691098178248142907187205),(701,871548477452536439868466921501),(705,123709890871453),(708,18777576763039185704515063686598361120),(730,574473093752453553245775782020),(732,16118796223202414764269302631855554589),(734,15101305038),(740,56497869145639643542606725825205313556),(747,1085491220154228896),(762,1130533264211607716),(768,108202919607636518232317959),(771,2596309380212937400788363063328790),(772,609132090638499676136462819465),(775,140203907653816),(778,140202833862860),(790,21269940085032042213951131631590236185),(793,693273021061321342364328034311),(800,257522055762161382530610438152),(801,77380144817418472820965545),(804,1112515015532159109),(807,8194885800190729488078246437527584),(813,140753059111081),(814,4021840609816753848364),(816,316951037510577737357691641897),(817,74356022284786947610296468),(827,1612350795918467145),(830,8194407950800876022631160120516640),(831,4685972950910813814828),(839,294037365605427143857903262970095983927351),(847,77380661402831324217589934),(851,9445818460806795600017),(853,9261094287950489133206),(854,316951037621258201802096492582),(860,140200082071733),(861,1085494519159038152),(865,1148541610709196950),(882,9408708773481533743129),(897,140204578291884),(899,1153056759906836681),(900,12415664182),(913,71780887918211005427820056093351346208),(914,945824880326195115322514087980),(919,77380661402831324217852123),(924,125355601207437),(925,9408965512752537133215),(932,77380144655275689076056221),(938,1153056759906762953),(943,1080982670778236980),(948,871548477969045276132096204873),(949,92363339276341),(950,5984004106098304096394159342166022),(951,693273020434118520414937350149),(953,1265544484398473236),(955,27179139076),(956,3318039),(957,1878060425221546052),(958,314466089934835922396606816260),(959,693306871537672866496394764308),(960,279803768724218858952743911441),(961,12416393268),(962,3514653),(963,1153040264816033844),(964,105564391022645),(965,9076667379610442653865),(966,841829755485601125530463272966),(968,3514641),(972,316951035850154568803049275417),(975,12953559214),(977,3514649),(978,3547417),(980,1085473625350602905),(982,351322556269445164),(983,3547421),(984,3547423),(985,767561209891778574583377207302),(988,17531416839961858464342022),(989,29411765773067625274468170581344960532),(992,3449129),(993,1603338648727134244),(995,3547433),(998,1085498367650955440),(999,26374422604),(1000,222105241501740),(1001,911162558709727164258098880589),(1004,2531609),(1005,3449141),(1008,3547445),(1009,65288783422203759506407569),(1011,62870636635070971340005509),(1014,3547447),(1021,3547457),(1022,77077876473522019921764502),(1023,68915560935102388437680260),(1025,27179728972),(1030,3481929),(1031,1337629569448730662),(1034,11363649243757330898964),(1037,11363649245956555579433),(1041,140753059504344),(1043,3514709),(1045,1080966726785761424),(1046,132506252288184),(1047,62871005569952444725706888),(1052,3514721),(1056,381157128444737973078116958102556808257544),(1057,3449189),(1058,3481957),(1061,65289410679057909577621637),(1063,3449191),(1064,3481959),(1068,6287802010311601287231926847086596),(1071,9445858997602831007948),(1076,3481969),(1077,8855301951524280041616),(1081,17282012686471875147927888374372941832),(1082,67102393593621030745907342),(1083,21269940117223320082491742647799644192),(1085,3137893),(1086,2596462900193605457090606491222064),(1097,17114710238),(1099,2576145827361938038853907807453232),(1103,1013409433303359641),(1105,316951037252282768137499631663),(1110,4685909879623765975069),(1113,1589806406348218397),(1117,1148524019194265753),(1123,21269432945554116374103402128552935444),(1126,855784546461016217),(1147,1144046261780881473),(1151,316932297389292599456018178073),(1153,792320313167218020418930860061),(1154,9076653869361651949718),(1155,6936804533563372576901),(1156,140200686117036),(1158,732894658104826098746225115161),(1159,3416421),(1160,3023205),(1161,1387141674270367769),(1162,869294245831483545),(1163,3383607),(1164,17115595451297405072822095441796710408),(1166,217896187330714006963292913684),(1167,26598655675514100539138070),(1168,77379554359465331444252831),(1169,11437553313092724973609),(1171,14093889002892973367358),(1172,14093884491596093202494),(1173,544759509646406076895413289100),(1174,17114693852),(1175,99516071190662),(1176,3383679),(1177,84122774044702),(1178,7969822190145161576581),(1179,1387144422915022873),(1180,140754066178268),(1181,68010047175517984443801735),(1183,140202498072764),(1184,1153040265353035945),(1188,17114562748),(1190,3137889),(1191,1878034033720860697),(1192,17114661080),(1194,9408668240539762811030),(1195,3416405),(1197,7674638256168252850309),(1200,2596398512802607891338066435317792),(1202,140754603049148),(1204,1153040265353011369),(1205,3137857),(1206,140202833576093),(1208,1445689569004937254),(1209,316932297389274585057173225504),(1212,1112492474403037332),(1213,106115355779241),(1219,2023550),(1220,314470925933374897526839713823),(1221,1661888742619406374),(1222,118760746180777),(1224,74355727132375419045724295),(1225,1013416031379857567),(1226,101167217746067),(1227,135253420482713),(1228,1153058958325850293),(1229,633902378211913122306214772894),(1230,855784545856987271),(1231,824258248953725061),(1232,1153058958325751965),(1234,140203907678424),(1235,106115020095636),(1236,3416373),(1237,1153054009516851357),(1239,2793781),(1240,14563876936),(1241,2924885),(1242,316941969902780275446457303060),(1244,100617461932185),(1245,1603340847951945801),(1246,2596428234244067602451461721817108),(1247,17114661048),(1248,1153056760107802793),(1249,88520954478656),(1251,140750105714781),(1252,3383655),(1256,121509860966557),(1257,140202229637304),(1258,77380624486820780614983845),(1259,89464680070542517336350758),(1260,9408663730893022765206),(1261,4503205024969452805069417403883670),(1263,100615582834820),(1265,9445602261634255134873),(1266,1153022671824756909),(1267,316951035850177091200373538848),(1268,72845455265533977341075592),(1269,14093889002892973367390),(1270,85772108734599),(1271,141291338244125),(1272,1445688469493293076),(1275,53198639728292136364343429),(1276,2531625),(1278,11437553318590484504614),(1279,65288783422205409042309253),(1280,2629929),(1283,3449161),(1285,1153061708849987804),(1286,42886053806084),(1288,12685058222),(1289,21269940112270350741091513161824280593),(1291,127008962560166),(1292,2596428236361089923998442238582816),(1293,100617461989524),(1294,1044961022799618249),(1295,1044961022799618212),(1296,86871620378757),(1297,12685000861),(1298,14832746653),(1299,9445881518898898518175),(1301,77380661420849020926410911),(1302,1148543261587447976),(1305,74356059178275094559817878),(1306,11437553318590417379366),(1307,1108011416911683768),(1308,1085473625350578329),(1311,316932297389292600005774016532),(1312,871548175221081538409928065049),(1313,16175128792),(1314,104465887043719),(1316,3514697),(1318,6896289166698756080589257440280580),(1319,9445602261634255151261),(1320,2576145827361938038853908814110737),(1321,3449113),(1325,21269940062743378814000690716452487185),(1328,1153027619761234080),(1329,846777897297813668),(1330,130870057148278909912268808),(1333,11437553318590417256473),(1335,1387138925356941337),(1337,14497095863),(1338,17282012708762655939184297887190515744),(1339,217707194990636),(1341,26575749196),(1342,316946806270231605805735870502),(1343,21269940112270350741253668589885849632),(1345,316946805938140666283980013600),(1346,9445818460806795747517),(1347,65288783476258500376731781),(1349,38386641647448567889256473),(1351,316946806270231605255845838884),(1354,1387139475112755225),(1355,9445602263833815277713),(1356,77378373727311667630702749),(1358,762648444676085548750465310761),(1359,99437395542479395497345032),(1360,103366375415972),(1361,1153034217032368285),(1363,104465887043734),(1364,1044961022799356068),(1365,93695551328666361425813529),(1368,227807566105550905620778090504),(1370,2023478),(1371,3481897),(1373,12953559092),(1374,38690312196115996344827942),(1376,127008962707640),(1378,828761848245624985),(1380,106393626163482031922216992),(1381,1860096054491144230),(1382,106389641527147772022104089),(1383,69219120564584353117757597),(1385,846777897163235461),(1386,1153058959735431356),(1390,1022420481855627428),(1392,633900866833304714877219831968),(1394,812120101421584147895967621137),(1397,911162559226249511320005509161),(1398,711652314142908550),(1399,13208440776058035019846),(1401,9076874545743393079471),(1402,140203571650717),(1403,9076626847213997645974),(1404,2596462899286320620911296640319520),(1405,2576145825245948775514051426197536),(1406,9261094287951093137558),(1407,100066162565253),(1409,792320315454636805755605614623),(1410,9445602261084432228505),(1411,1085493417768132796),(1415,77380661402825276568019103),(1417,1112492474403037317),(1418,123708011618457),(1420,12544240884267293581337),(1421,812122821762973238486863740936),(1423,38387453493345594139607071),(1424,135255031480504),(1425,1603372184033337412),(1426,8458230325794783761826883509616708),(1427,77380366227897947212153013),(1428,1878034033720860692),(1429,1878036782499930141),(1430,3800290512154562715652),(1431,1153061708849987774),(1433,106115355779217),(1434,13208364209366676987945),(1435,140202833543321),(1436,224307956162641),(1438,77380144799410672119259281),(1439,153824911779835880272710558003357758464008),(1440,792320314938127971692275114016),(1441,3023129),(1443,243210874095976452),(1444,126458804101254),(1446,65289410679069454651039877),(1447,1153061708312797356),(1448,1126032413833306332),(1449,15100993689),(1451,316951037030921854098539528224),(1452,1153058959735431388),(1453,15237582597774652137494),(1455,1026929028479910053),(1457,1148553161084772559),(1458,725166955476254736),(1459,115457138711697588155244575),(1460,1148553161084510392),(1461,1148553160883183806),(1462,8032705751524030533157043776856096),(1464,1148553159809441982),(1465,6383334645262242160775),(1466,106390195001530327132381216),(1468,1787959290313760772),(1469,869283249304879120),(1470,1720445434922934319),(1472,123708011643037),(1473,911162558709727164257830248496),(1475,140202833535135),(1477,135254427312312),(1478,135256105222328),(1479,841829755485601125530127613956),(1480,911162558709718157058575302673),(1481,1153054009248383129),(1485,106115154485412),(1487,129357461054751069939564576),(1488,14093889002892771729467),(1489,140754266464349),(1490,279807093712985204193801805841),(1491,17281748935912820717339926705188536328),(1492,11437233557518174904345),(1493,1603343596529492041),(1494,7969822189595405721735),(1496,72846340826361249599316113),(1499,115457138711699237825658942),(1502,115457101755155197662339103),(1503,633895424932924320242417828000),(1505,21269432945554720984623190829835665428),(1506,824257149979140241),(1507,21269940117222110898395189689482346528),(1509,316951037510582242058978181158),(1511,255046175978743031858834210824),(1512,732891635790277066021579030553),(1514,945862058669541000096066052190),(1515,1153054011127464123),(1516,9076883578782177681577),(1518,21269940117222110898404196888737087520),(1520,631416519219016725654298501142),(1521,1616826354845016102),(1522,1824027674583752780),(1523,1783495277937418316),(1524,1860057023371919422),(1525,7969822190145161560199),(1527,17114693820),(1529,15385733078739818684484),(1532,316932297389292600005908234262),(1533,1153044662191464600),(1535,21270224056100978138143382098443239432),(1536,633902378359595187678180262094),(1537,2596309378399511746347576529772566),(1538,316951037510550711913650257952),(1539,119310434631777),(1542,62870636662092569238446220),(1543,77380661420849022000029855),(1544,132506655170724),(1545,1153056760712175800),(1546,1085493419043094696),(1547,55616491367525793297211525),(1548,129757876101316),(1549,67103463518288104782012558),(1550,135256105328824),(1551,38387564029689350561570836),(1552,9445602261633114284177),(1553,130857387728993),(1554,140752992379064),(1555,1153054011127726248),(1556,77378373745327715944472721),(1557,17114579134),(1559,812122821762932697843544301585),(1560,314470925933374897526504087590),(1561,911162558709727162606952128529),(1562,12544240887017348079636),(1564,137454457495730),(1565,693275741697858329887904022548),(1566,1531277204183556121),(1568,1148524020200874137),(1569,68009715161149554038136982),(1570,9445777926762090168493),(1571,1589803657569148957),(1572,140203102052543),(1574,1148553161084362911),(1575,140202833469599),(1576,4990047224107304998504239606145160),(1577,31435797858558812415623188),(1578,1013416029299327124),(1579,846776247694598292),(1580,140203907547337),(1582,11437260579116945711126),(1583,11437553313092724842521),(1584,55616823417926319323906193),(1585,140752992272585),(1586,1445708811263516697),(1587,792320314347832162433081090065),(1590,140752992379096),(1591,9445746397715736289437),(1592,140751985451191),(1593,1148549861811404974),(1594,792320315454780923692930375697),(1596,792320313167227029817275949081),(1597,792320315454636805756142477337),(1598,14093889002892771680311),(1599,77380144848956315602854045),(1600,1819489987679658030),(1601,11437553318590417379350),(1602,1387212592770359321),(1604,911162558709727164256689332265),(1605,128453091209504457738551344),(1606,2596462899286431431994423353262112),(1607,1112508417590075540),(1610,9445818459157461016733),(1611,9445863501752281194665),(1612,792320314347832162433349648413),(1616,89466672332408328712167432),(1617,72846340934460285912645768),(1618,38387564200847577683779625),(1619,17114529976),(1620,135256105353400),(1623,16175128760),(1624,125907571761305),(1625,792301272474878625566232412177),(1626,70126110225834137407889544),(1628,130871274849564955372757030),(1630,71637415128356456089854150),(1632,8560320675683117637768),(1633,123708548587689),(1635,125359158239381),(1636,224307687694414),(1637,945824880326226631723812577324),(1638,887308094182588581),(1640,1112521614481064104),(1641,1603336997580480553),(1644,123709689569425),(1645,1153058958325833902),(1646,131957436235919),(1648,84628054292737532555853841),(1650,9445881516151058956471),(1652,1153027618821628057),(1654,140203907285161),(1659,871548476862218111511356252177),(1660,31133566403655155121987604),(1662,824253301151490198),(1664,1153049063056547993),(1666,1153047413789368504),(1667,137454054506653),(1669,9445746396616225054880),(1670,5192915901098432129683747402875040),(1671,135254427312281),(1673,9445602261633180606513),(1674,135256104960169),(1675,140751247286460),(1676,140751985369269),(1678,132506520715448),(1679,132504104657065),(1680,8449437544858776813732),(1681,11437256077716543168550),(1682,240186966387719751873025220630),(1684,905320293467455641),(1685,8560113505701406646407),(1687,139648580722783),(1689,316943179012963733176548925469),(1690,115457138711697587953999927),(1691,18777313066952817363997812859194384416),(1692,1008928926910234782),(1693,125908578394281),(1694,1085493419378811056),(1695,16174735529),(1696,3763342978612457422852),(1697,8560118009301034123397),(1699,38688024583653881635143705),(1701,125355600289829),(1703,6789163017631221293095),(1704,140753327849651),(1705,38386641647448567822131225),(1710,855784546058444950),(1711,586853704731351957705168593062),(1712,1387144423116546077),(1714,132505648169143),(1716,71335183677961895713243333),(1717,9076870068535266394151),(1720,732891031327367257607949852680),(1721,9076870068535266394247),(1722,7969822190145161552008),(1723,93997819650032720083730440),(1724,11437445230550093045801),(1725,1148555359906439358),(1727,71335183677961894102401192),(1731,7464243685181435978719089910161456),(1732,1842007985816510510),(1733,2596462899286431404968425864560671),(1734,21269757543339866656112722941657268249),(1735,792320314347832162433081147417),(1737,9445881521098324369567),(1738,1112492474403037348),(1740,49183545469673846654589233726350458884),(1741,126457663250599),(1743,272377942209133270787797884966),(1744,316951037510550711913649799193),(1745,11437733496661043765301),(1746,93089354384378223936118804),(1749,11400542751697301381145),(1750,17531453733450004876681220),(1752,4169401054356327219244),(1754,792320314938127972792055300137),(1755,1153047413185323177),(1756,106390194929467784553898016),(1757,30829748429675369062522886),(1758,1819524072808636460),(1761,9445818439364708130973),(1762,693273020434064473370916978695),(1763,792320314938127971692274982929),(1764,8892362075607764795556),(1766,111225861386506744799698991),(1767,31133566367626358237339689),(1770,106115691372716),(1771,1085493419378933944),(1774,2596462899285250687233724747325465),(1775,60487033815750567526978445582319091756),(1777,1130536013192274116),(1778,1148544913673781407),(1780,70126147164355531113824388),(1781,7010591510957722427527),(1782,911162558709718157057434591273),(1783,1819489987813892140),(1784,9445602264933326913585),(1786,69519950026403262925840521),(1788,67103463518287554891948182),(1789,9445881521098123042988),(1790,1085493417432391844),(1791,633902377990552182424838856854),(1792,68010047175517984041107601),(1795,8117351106189076889745),(1796,140203303280809),(1798,77380034145972776033026208),(1799,8892344074404334141599),(1801,55616823422433217687486599),(1802,9445723863772801990816),(1803,55617081744409742328144007),(1804,6789226074075533926550),(1805,96718234970215894479208465),(1806,9445602264933327028384),(1809,628947897750361596845895303334),(1810,1153045213155360937),(1811,1153056759033831476),(1812,21269940117222110898395189687334731793),(1813,76775866172376166591283348),(1814,824244503850426503),(1815,1044961022799356073),(1817,487342838059026652943549941654047511085088),(1820,1126032413363544284),(1821,107603843525401647168331844),(1822,1153047413453602973),(1824,96718751551107551914565649),(1825,140752723869884),(1826,132506252026009),(1828,77681490625927014222430344),(1829,12416639028),(1830,70126110225837436143992964),(1831,135255031218329),(1832,3023169),(1833,1148549861677170860),(1834,945862058669541020986854334526),(1836,132505648169129),(1837,1153047412111483049),(1838,1400679964231917606),(1840,13208377720715449131055),(1841,123708548513961),(1842,9445881518899301171359),(1843,1008928926910218396),(1844,628947897750361596845895565510),(1845,9408848393872518611096),(1846,140750978621593),(1847,1112515014995386537),(1849,633900866427318698925270237343),(1851,1950091627691679769),(1852,1148550408815698077),(1854,1535763210819772445),(1855,574473698252265855907775185030),(1859,1108011416911544489),(1860,871548477452536442068228317201),(1861,855784545185898643),(1863,693273020766173423990835691540),(1864,140752857784489),(1866,3246919721188786954265),(1867,1153056759906500777),(1868,11474338740137988890665),(1869,140752589349017),(1870,272377942209133271887645114409),(1872,102266461036689),(1873,316951035850177090650483589140),(1874,693273020766173422891324047368),(1877,1153061707708858541),(1878,633898146602654633872724402333),(1881,8855504633851429617821),(1882,1153061708849864894),(1883,1153047412178616473),(1885,693275741697817789794676277265),(1886,92362802372633),(1887,569521333779792990280233484440),(1890,8301967165713808564359),(1891,9445602261634724913297),(1893,12581134352622161305620),(1894,135256105099448),(1895,1878058225996734500),(1896,135255031292057),(1898,1085493419445952713),(1900,77379554490089513994674321),(1903,1108018014853800120),(1904,15237587135462965567582),(1907,1785000614852978234564148115701768),(1909,8191210140077751648279),(1910,1153054010523369629),(1911,9408924972659376513169),(1913,9445818463007429484711),(1914,1112490275178258585),(1915,13134568225872583925796),(1916,77380144848956864553672879),(1919,140751985369241),(1920,21269940117223319971626608078147100692),(1924,1153058958929928349),(1925,9445858997602831007953),(1926,9445746396615687774361),(1927,7084410015749225414812),(1931,59848063818106017361830023),(1932,1153047413789147293),(1937,3387479350616099174390046891974697),(1939,732894659211671279963491057700),(1940,316951037621262706501235490854),(1941,1080990367828746281),(1942,6490688019974324958245132823814169),(1943,693273021061361875310730182673),(1944,137454054252605),(1947,11400551763843150684201),(1948,31133566349611409837727764),(1950,124521757776292553240739872),(1951,51512290811308670691255920481228218421),(1953,2292184661340426184624100681785376),(1954,693273020766173422891324063764),(1956,1085498915728867500),(1957,1026923531727184040),(1958,828761848916811924),(1959,77379369892027893688828049),(1960,1153056759906574505),(1961,12819341489),(1962,15503728809),(1964,1819489987679600669),(1969,9445723863772533358749),(1970,6003850752647250827762087063887880),(1971,140203907473567),(1972,123160269267102),(1973,7674732831760427630725),(1974,732891938021731965830582026257),(1976,51083240913905368058355783),(1978,2408730955851024605776088851593680351941435428),(1980,9445602261634255216800),(1981,9408668240539762811033),(1982,92362802389045),(1984,77378373727303970311102609),(1986,94000955637065344941948960),(1990,132504104706225),(1991,871548476862200091065532547101),(1996,693273020434118525363209576453),(1997,122415102885224961269727238),(2000,8560262142083443753095),(2001,140754603049021),(2003,14093889002891697938487),(2006,3726571096452010156052),(2007,84628386293605060221018134),(2008,911162558709727160407928733737),(2010,15237582624166085402686),(2011,21103786600415720059617100974355103776),(2013,1144046262788145343),(2014,792320315454636803006826545177),(2016,57733181584613656612864136),(2017,85772107948053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1797628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc026c04d11c5 0x6d42bc82ba807f 0x24c469a88d882ab 0x29bc6f487d71eaa) (w 0x14a418d81ef000a 0x1a8439f84af050e 0xd1437088f31cd2 0x19cc01f87210046)) (q (w 0x134c37e8c390b22 0x28740268c230a2e 0x3c47186390bb6 0x2d620b7c025063a) (w 0x1bf42b7816f0eae 0x134611851709a6 0x238c31c85db143a 0x9742578a1682df))) (q (q (w 0xac432f8c111832 0x5de012831d195e 0x22e40cd8251032d 0x1f7c48b87a318be) (w 0x14a40f78a6f0fae 0x1a847dd84af059e 0x134c37e852b1cd2 0x8c1b783450dc2)) (q (w 0x134611803f0e42 0x5bc31c85db143a 0xc7400788e302ee 0x15e40094181804a) (w 0x6640ce841116ea 0x22e446c83f301fa 0x317c51a8349069a 0x245c3d188271072)))) (q (q (q (w 0xdbc1a287d70fbe 0x3baa0c5c73f01ca 0xd241a688b907e6 0x332a0cbc36f18be) (w 0x255c443855b0aee 0x5040cb87e50fda 0x14a4554846d0512 0x244c54a829103de)) (q (w 0x1a6450b821b0316 0x60427b84950a36 0x5bc0bb88f30e7e 0x1b842ed8c230ce6) (w 0xfc072855d06de 0x238c31c804d0046 0x29da0a0c025001e 0x40c5bc806d05ae))) (q (q (w 0x30ec7de83c1025a 0x3d5446c81bf0e86 0x205415682911a96 0x1e8c3f88913152a) (w 0x1f943f589171352 0x23bc072802306de 0xaea0b7c00f004a 0x255c52988390996)) (q (w 0x1fcc3fa87f90b26 0xaac15a8fbd15f2 0x29ac0818d410866 0x6fc3a183ff1906) (w 0xab46a58f5511b2 0xdbc2fc8a95102a 0x94477802301ca 0x93c6dd4177801e))))) (q (q (q (q (w 0x3ef409683c716fa 0xffc53584430782 0x6061b781bf0e86 0x1c6c38c828b1d65) (w 0x2f9c7d38bd514ee 0xf9c23d847916f2 0x189c49188b118a6 0x1cfc4618d4b02aa)) (q (w 0x7ac7aa875b0d4a 0x17e4081818111b2 0x18e401180e506de 0x1f5c49888ef11c6) (w 0x1f7c41c88270f46 0x5bc0bb89a90fe6 0x9401f804d0282 0x388a0aac55d001e))) (q (q (w 0x119c1778b330216 0x22543ad83e71762 0xfcc46c821b1162 0xd340ce81b5037a) (w 0x5547d78c5d1906 0x22e40bb87df0f46 0x18e40a0816f18be 0xfc39088e3009a)) (q (w 0x94011836f0dc2 0x23fa01fc55d001e 0x128c603404d8792 0x42e0078121007e) (w 0x1c6c78582eb10bd 0x21fc7208e55112a 0x162c0e483dd0fe6 0x18943a0804d1162)))) (q (q (q (w 0x11d4251818711e6 0x5061ff812111de 0xaac3ce876d0459 0xdbc0d984c11656) (w 0x166c4ed415581ca 0x383c3328bd909a6 0x162c0e48c7f1dda 0x86c0a081551162)) (q (w 0x320c53580fd0206 0x18ec7aa88d907fe 0xed4476818700d6 0x17e462f88b90216) (w 0xfc251855d0dc2 0x8c012800f0242 0x23cc07c8eec8217 0x390c45883dd0c4a))) (q (q (w 0xefc46c89370aea 0x253c31d8f550ab6 0xed40c380e508ea 0x1574011836f0dc2) (w 0x94477803f0946 0x255c4d4800f0242 0x42c3f28c0701f3 0x3c090803f0946)) (q (w 0x128c05d81868217 0x3c0908025007e 0x3a3a05dc10b11ea 0x1e746f288b900fe) (w 0x16bc28080f90b7a 0x2ec46c856d01ca 0x8c1b7810b11ea 0x9401f84a30aba)))))) (q (q (q (q (q (w 0x185205dc00f0242 0x1d644968a0b0cd2 0xebc003831a81f3 0x38e438d8c391cd2) (w 0x383428b84d30dfa 0x176c01183450b8e 0x15b407c87590c5e 0xc7405d803f0946)) (q (w 0x1b840078121004a 0x245c62f88b8800f 0x11c3eb8fbb0336 0x46c489804b1ae6) (w 0x14ac38d8e69077e 0xd1426986fd1c72 0x1d6431785db0046 0x128c2b680f911ea))) (q (q (w 0x9418e80bb007e 0x1c370800f0242 0x144c6b58196808f 0x146c0cb404b8a2a) (w 0x12c50b860b0436 0xefc48987d7122e 0xd14370852b0e36 0xc7431785db0046)) (q (w 0x22e2085c00f004a 0x6741d38a8b03aa 0x1a643068e0d046a 0x11c08586ff0512) (w 0x15740118345000e 0x176c3ac8c45184a 0x15b407c88f50c5e 0xc7405d803f0946)))) (q (q (q (w 0x1b840078121004a 0x1d0443f8e54800f 0x23644798b2907fe 0x3d5428c825d077e) (w 0x3b46bf871f0e2e 0x3e447a80070cd2 0x8c1b786e1188a 0xc74072862f0bb6)) (q (w 0x15b43ac8c25004a 0xfc251800f0242 0x35a460c40078176 0x23a023c62f0bb6) (w 0x12c50b860b04ba 0x7bc53787d7122e 0x18bc2ed80230dc2 0x12e0078025063a))) (q (q (w 0xc6c1d981951171 0x4743f68c3918be 0x156c00280031052 0x12c294846d090a) (w 0x23d4023870d0a56 0x1aec2de85c30a02 0x1c2ba85870b9a 0x15b40728759184a)) (q (w 0xc7401183450dc2 0x15740078121004a 0x2ec2ed803f0946 0x1dbc3ec82ac800f) (w 0x2eac506403f80ba 0x14843418c8c808f 0x2de45f38a7b14ee 0x247c08c803f0aee))))) (q (q (q (q (w 0xdbc51f83c70782 0xfe0df80e507fe 0xe9a025c7450099 0x1b8441186f50c76) (w 0x3c0908023068a 0x23e0038025063a 0x317a05dc36f1239 0x388a076c8870fda)) (q (w 0x17e410d8dbb0552 0x247c1e08103020a 0x6fc1ff8c1f1a8e 0xe9c12488f311b2) (w 0x1cf43ad867311ea 0x2b046368c2312a2 0xd1437085db0c5e 0x290c090831d0046))) (q (q (w 0x158401280e5000e 0x1fcc0c04105801e 0x1f7c4d489310f46 0x5bc08181770fae) (w 0x6fc1ff803f123e 0x23bc2b080e50bf2 0x23cc39f8023020a 0x1c521800f004a)) (q (w 0x1d6c63181868047 0x3c0908025031a 0x8c47a4025800e 0x23cc01288d900ae) (w 0x3c2b080071486 0x31b4012400f820a 0x23a003c0070eb6 0x1e0078007076a)))) (q (q (q (w 0x3e0e387650e91 0x22a2011c59308ed 0x4040318b7b16ca 0x10e40ce8127025a) (w 0x25442b388e2804b 0x15c32888e280af 0x23e1b98ddc80af 0xe52082c37318f1)) (q (w 0x225445c81d30b3e 0x1fec3f68e4118be 0xffc33a872b110e 0x229447888d10e82) (w 0x164446c88f311ea 0x26344b48e6d1192 0x1d644718cc30ace 0x1222085c057000e))) (q (q (w 0x2d445ac8ca30cca 0x12842e2800300f2 0x1b4c13585110082 0x193400386f10da2) (w 0x42c3b18567105a 0x2e843dc404191c6 0x1d6468088a480f3 0x4661738b028217)) (q (w 0x42e47186510215 0x5a202bc05711e9 0xb4c260411b8eb2 0x162c28988b10d9a) (w 0x9ac0ce85d109a6 0x398c2eb854b0a0a 0x1d6437886d30236 0x8f208dc5670ca2))))))) (q (q (q (q (q (q (w 0x341c2e9807f077e 0x134458858b18de 0xffc08d88f30e82 0x263437886d111a2) (w 0x159c32880410eb2 0x42c072805711c6 0x10466188d88083 0xe6c731404191c6)) (q (w 0x10647180411192 0x28fa02bc7590de1 0xda4731411b87fe 0x2502020c8e30082) (w 0x50646c83a10eb6 0x32320aac00711e1 0x19d43a188a31b62 0x7ec547416987fe))) (q (q (w 0x12420b7c2df0cb2 0x21a40bbc45b0fa6 0x1f5c3ee89c91262 0x28d20c0c6190cea) (w 0xe94347418b9cba 0x22940728f9a831b 0xdac0c58229031a 0x263446886190cea)) (q (w 0x32d47268d9a832b 0x22c4bc8b1304f2 0x110c1698895077e 0x6fc1b98d8f1c82) (w 0x5fa0cbc3ff0e86 0x9e41048e4d1b36 0xe6c32880071a52 0x220c5db417f811a)))) (q (q (q (w 0x2bbc32b885117ca 0x32d40f7848b151e 0x11141df8c571b2a 0x22c40dc817f05a6) (w 0x65c452808d1dea 0x23241cd86f70daa 0x1d0c3288007032a 0x23441ff86750bbe)) (q (w 0x34ba0cac7fb131a 0xa5c1878c31175a 0x36541548227125e 0x11141df8f5918ae) (w 0x5fc45882d30372 0x1b540cb88a51dea 0x1944003839b0dee 0x177c3a184390e42))) (q (q (w 0x263446883ff0d4a 0x6340df88a482ff 0x5fc464836b04fa 0x23443a187fb032a) (w 0x221c0bb417f931a 0x6040bf885510de 0x26343a188d107fe 0x50630c86750282)) (q (w 0x305a0bbc2231e4d 0x5e20bfc1c50222 0x2a4055830b0b06 0xa40108f6b0192) (w 0x37fa010c09b038a 0x1a743818dfb023a 0x14744ad82c305f6 0xa600180050156))))) (q (q (q (q (w 0x232208ec3df1191 0x27542f84181872e 0x304c31f86d31afe 0x133c117418d800e) (w 0x1b7c2cc872e832b 0x20f47194197800e 0x19d43cd87a51392 0x7f462941998e7e)) (q (w 0x3b45b3419b88f6 0x19d439f8d8a81db 0x11a47c684648343 0x3ce07988c88393) (w 0x23220eacaa71191 0x95446441f3862a 0x80e10188c883f3 0x232210ec9151191))) (q (q (w 0xcfc46442218676 0x8be48288c8845b 0x232211ac33d1191 0xd0c464423b8682) (w 0x8fe48388c8847b 0x232207ac0f51191 0x82446442438726 0x92e1c188c88413)) (q (w 0xfc2127c3111191 0xcc44644251863a 0x97619988c884ab 0x2322135c3131191) (w 0x82c464426d87b2 0x83e10788c88417 0xe9a109c2131191 0xc7410c429f863a)))) (q (q (q (w 0xaae19a88c88433 0x2322156c3391191 0xfac46442b187da 0xb1e4d088c8856b) (w 0x232216ac9c11191 0x2a8446442d794c6 0xbee50d88c885d7 0x232206ac31d01a9)) (q (w 0xd4c464430b8772 0xc4656988c8861f 0x2322189c9e51191 0x2bdc46443159422) (w 0xc7e54388c88637 0x2322196cadd1191 0x2c94464432f964e 0x47e08f88c88663))) (q (q (w 0x2322199cb9b1191 0xb44464407380e6 0xcd652288c885a3 0x232219bc4351191) (w 0x28b446443098612 0xcee5a688c88673 0x232219ec9991191 0xc7460a433f934e)) (q (w 0xd0e64788c88683 0x33321a9c3bd1191 0xc7407d4355863a 0xdc66ca88c881f7) (w 0x23221bacafd1191 0x38ac464437b9372 0xe061c088c88707 0x23221c9c3d11191)))))) (q (q (q (q (q (w 0x2844644395913e 0xe5e4bc88c88143 0x23221cdc45d1191 0x2b1446443998732) (w 0xe9e66088c8873b 0x23221d6ce091191 0x2c5446443af9cb6 0xece58788c88763)) (q (w 0x23221dacebf1191 0x265446443b99dea 0xef67a588c88777 0x23221e7c31d19a1) (w 0x150c46443d19cde 0xf6618e8f0e87af 0x357a1efcf4d1191 0x210446443e1863a))) (q (q (w 0xfb635c88c887d7 0x15321f8cd191191 0xc7410a43f9863a 0x10463ff88c8842b) (w 0x2322152c2a51191 0x198c464443389de 0x3be07788c8886b 0x23220d6c1ad1191)) (q (w 0x18244644445933e 0xaf615e88c88897 0x2322057c0af1191 0x10c464444d925e) (w 0x1be03788c88087 0x2322063c0c71191 0xc742da416182c2 0xe1e1c388c8889f)))) (q (q (q (w 0x23220f2c1e51191 0xc740c6405f80be 0xc760088a94831b 0xe361c689df0285) (w 0x51c0a580770899 0x3ac03b800888ab 0x1de42581470296 0x371207dc0fb17d5)) (q (w 0x102c3e8445b8206 0x1ddc3cb8107080e 0x45c07b40018002 0x41e03184f281ef) (w 0x10e40c089130e11 0x17f473b8854822f 0x119c6bd83bf0ce6 0x24340f782d30bea))) (q (q (w 0xda4624862117a2 0x10e438482230302 0x1d4c4c38f511186 0x101e00388f111ea) (w 0x101a205cc8512c9 0x23cc47185fd0cea 0x17dc30b863f0c8a 0x230c21c87090446)) (q (w 0x272400388f10742 0x101e3ee8ab70fae 0x60421c8c850e11 0x117e54f8b1a88bb) (w 0xa2233c1b50aca 0x22e444a859f19b2 0x6740cf81b1093e 0x12142b18ab10006))))) (q (q (q (q (w 0x119c47685bd0b02 0x188c033802b11e6 0x1c47881210946 0x15d41d088c306d2) (w 0xa63ad8d1708da 0x216447a82a918e5 0xd2422d83f30f66 0x156c41487ed0f4a)) (q (w 0x7d400388f10446 0xd344918dac8363 0x261c33a8e5d08b7 0x7d40d8855d0eaa) (w 0x188408b8a6f078a 0xa447181eb160e 0x1c478822308da 0x22c46d2875b0aea))) (q (q (w 0x4847e1881511de 0x230c0c084390e12 0xa622e83690742 0x18840d8c6750bf9) (w 0x7bc6e4846791e6 0x230c21c87090446 0x214400388f10742 0x205447783270fd2)) (q (w 0xda41d088c30302 0x3ad403487348903 0x23d44c386fb1892 0x203c12b44838eb6) (w 0xc9a248c6210cea 0xe84461818103ea 0x378c56a432786d2 0x120422d44938c7e)))) (q (q (q (w 0x1c4788223078a 0x205447784831b4a 0x230c0c084390e12 0x120619383690742) (w 0x3f0c22e80291226 0x1c240c081211162 0x348c22d40298872 0x188433a8e5d08bb)) (q (w 0x352c6e4848311e6 0x29bc148832703de 0x6041b4811701ca 0x230c21c87090446) (w 0xf9c00388f10742 0x23b439f8a12822f 0x1ecc7a78c43112a 0x22e407e8103038e))) (q (q (w 0x2ea41a683f30812 0x195449f88f50692 0x602148c3e70e3e 0xd04233432781ca) (w 0x2144461800711e2 0x15842ad44958fd2 0x12542ba858b11da 0x88c0c083e70906)) (q (w 0xe8446184390e12 0xc9c236800711e2 0x120a24cc7e512ae 0x12640148223092a) (w 0xda41938cf911de 0x230c21c87090302 0x1c478846d0742 0xc9224ac7e51352)))))))) (q (q (q (q (q (q (q (w 0x26a424a8499877e 0x6041b483270fca 0x289c27684d2892b 0x261c49686fb0e76) (w 0x16c22d449b91ea 0x1276129825705ba 0x1ecc19587dd156e 0xefc3cf849b0812)) (q (w 0x22e41a483f30eb6 0x12541a681031752 0xd0447986210446 0xda41938cf911de) (w 0x11b421c87090302 0xe84461800711e2 0x1f5c4e485fc8937 0x124224fc2230656))) (q (q (w 0x127c1e6845d00b6 0xa2426982911162 0x1ecc33586fd0dfe 0x1c7c38d86750812) (w 0x188424d8d170906 0x23bc3ad834111e6 0xd24236832719f2 0x60424a834d0206)) (q (w 0xe84461822306d2 0x10e4384800711e2 0x1c2453781808523 0x48c2ad43418872) (w 0x2f440f5862104ae 0x1f743ef8ab7104e 0xd3423683270682 0x1c241118369092a)))) (q (q (q (w 0x23c41d088c30872 0x48e1488575000e 0x134a193c4090f65 0x23d44c38a271d6a) (w 0xa442758123064e 0xd341f988b90206 0xda424a83491752 0x10e438482230302)) (q (w 0x1c47883a11186 0x101c20541238eb6 0x142ee82150cd2 0x64406a815f0dba) (w 0xf9c3cf83d5059e 0x289c26984f108b2 0x22e407e8eb502fa 0xda45d4834d0842))) (q (q (w 0x1c2411181810716 0x23c41d088c30872 0x261c091875b000e 0x126206ac8f50df6) (w 0x23bc08b84831f86 0x3543f28e991352 0x1c240c083690242 0x23c41d088c30872)) (q (w 0x120206ac123000e 0x1004233415f877e 0x23bc08b8fc30052 0x1fa474c89a910a2) (w 0x6041b481210fca 0x230c21c87090446 0x1d6c00388f10742 0xcaa014c0d50246))))) (q (q (q (q (w 0x45c4588fc302be 0x10243d981230242 0xd3408180d50692 0x88c1b481810052) (w 0x1c47883a11186 0x127208bc4390e12 0x2adc5e881eb0c42 0x40c3d981170fba)) (q (w 0xa41a4834d0812 0x88c0c0836901aa 0xe8446184390e12 0xc92014c00711e2) (w 0x3561df83e71f86 0x1d6c014812108ca 0xd24204845a822f 0x48e0fa81f106de))) (q (q (w 0x261c0afc6751cba 0x1c47886210446 0x1fc5278fc28323 0x2434095812d05a6) (w 0x1fa43f58ab70f46 0x4ae033836f0242 0x7447e185551129 0x4ac5d488b9038e)) (q (w 0x1bd4322855d11c6 0xdbc01481210de6 0x67400388f10446 0x57a0fac75b0257) (w 0x1c47886210446 0x23d4624811682bf 0xdbc0c881f502be 0x3b7a08bc2491a96)))) (q (q (q (w 0x352c08b88f3079e 0x45e53782490052 0x15d44dd89b31631 0x57e38c871b0caa) (w 0xe433b8a4d0bc5 0x1f944268845104e 0x35459487dd0fbe 0x11d40cd815f077e)) (q (w 0x158c30f836f0242 0x264c6a988b88323 0x23bc6db856d03eb 0x23c409085630322) (w 0x238c3ad8029000e 0x2f4210ac9870da2 0x1f7448b8ab70246 0x23c411181170fae))) (q (q (w 0x6c2148c36f000e 0x23c44e488e30c3e 0x6c64c387d7000e 0x15740e881071129) (w 0x3c37c84691162 0x23cc3b2864d0606 0xa41a483f30362 0x238c14888c306de)) (q (w 0x317c45c87df0f46 0x3e4c387d7122e 0x41c1398f811129 0x1f7c00787a30436) (w 0x1be42ae830306de 0x230c32680290eca 0x6c647189870522 0x3b9c10c83bf15a9)))))) (q (q (q (q (q (w 0x350c02881ef13aa 0x118a167c27904e6 0x245c1a483f301aa 0x74444a81070f36) (w 0x6d4167821b1ef2 0x1c0d8899311da 0xc0c36f86d106de 0xa43b286f90aba)) (q (w 0x261c14888c30c9a 0x4847e188b111c6 0x103c0cf80ba8363 0x3f0c0d888b900fe) (w 0x1be42ae81211162 0x230c32680290eca 0x2ee47189870522 0x4a4012805107c5))) (q (q (w 0x1fac3d180e502c6 0x1fc37c8c5f0aba 0x370c32683031172 0x128c14880bb1186) (w 0xa447981eb0eca 0x23ba012c98706de 0x1d6c17440bb9a0a 0x158c47141298052)) (q (w 0x6c6014855d1282 0x22c40128cc30429 0x4840148b811f86 0x3ce405d800e83d7) (w 0x7ac4618223022e 0x23c40908b811f86 0x3e1b78029000e 0x95c16e805b10b1)))) (q (q (q (w 0x91c0918c7d04a6 0x245c4e48931156e 0x45c31087d70fba 0x9433a836f0446) (w 0x2ee4c3800711e2 0x4a47e182151161 0x3b445c80bb1186 0x23c401286750e7e)) (q (w 0x48e0908987000e 0x21620f5cf810601 0xf141e682158ae6 0x311c3f68931055e) (w 0x3a2441e8831106e 0x19442bc81eb112a 0x1d6c0d881b50052 0x230c1b781291162))) (q (q (w 0x1cfc07688b90176 0x9400388f10cea 0x3a012c123130e 0x9601288ed0ece) (w 0x22c414881f51185 0x16f205dc0291702 0x23bc62480f91d6a 0x2da437d88f30322)) (q (w 0x159c47180bb11ea 0x2e045c588b10aba 0x1d9c072800711e2 0x4ac6f840bb8052) (w 0x2adc3a98421121a 0x1f5c3ee88f5122e 0x23c411181170522 0x3b7c479836f000e))))) (q (q (q (q (w 0x1bd2091c029004a 0x9405d80290186 0x191407284128187 0x1bcc06188e30ca2) (w 0x1e62061c029004a 0x2dd2094c22705b2 0x164c5f284cb0ae6 0xf046c4877702d2)) (q (w 0x351c0818c1f1902 0x24e2095c91f01ca 0x2f20b4c6eb07c2 0x31f442c41918ff6) (w 0x162c1ee87e510fe 0xfc23a819b11da 0x89c1b780e50ac6 0xffc02688b10316))) (q (q (w 0xfe33a861f02de 0x442ad85230959 0x29bc13f801910b2 0x1fb43f08957140e) (w 0x21fc44082230452 0xaa44948abd110e 0x307c458858b1c7a 0x23bc0728563009a)) (q (w 0xdbc33a861f007e 0x1d6447688d907fe 0x11cc22f401991da 0x21643d680e100ba) (w 0x187c48b893118fa 0x15942978c8d0b26 0x3624664404d8cea 0x110c56686af0363)))) (q (q (q (w 0x1343f8883110c6 0x162464682df0b26 0x187c0df85650252 0xdac29783ff0cea) (w 0x110c0d885c0809b 0x7ae06c83248363 0x289449980ab13ed 0x22e40f5815318c2)) (q (w 0x6e40d7843d1162 0x54e04382d3033a 0x54c64685930361 0x225416c88c3074a) (w 0x386c5c18c890d5e 0x1fc43eb883110c6 0x24a40aa41b18a5e 0x23b20f5c93107fe))) (q (q (w 0x2e0445841f5814a 0xc8417188f2848f 0x9fe1e481b303ee 0xb8c4588f310641) (w 0x22e4479827f0352 0x1bec02481f701ca 0xcaa13fc0411186 0x3bdc42487e101ca)) (q (w 0x161c478892d0caa 0x3ad403484d3077e 0x7dc13f83f3165e 0x364c46c88c311de) (w 0x1c1c0038c7107e2 0x1040248751032e 0x1bec2b386df0946 0x16747c28068832f))))))) (q (q (q (q (q (q (w 0x23c41718be11556 0x7de1fe800711e6 0x9fe1118be31669 0x8ba148cd770699) (w 0x111c1e483f30496 0x15a117c2e31682 0xcba02bc3cf0c7e 0x1d6c32882d507a2)) (q (w 0x8b2121cabb0486 0xe4000424b8daa 0x8b2000c34d0692 0x3ac03d42cf81b2) (w 0x156a16ec1470296 0x1dcc09342df904e 0x9ec6fa82728603 0x46e1b5811a8643))) (q (q (w 0x143c0548a251c0d 0x26c3f3807d017e 0xfbc04e407d838a 0x2407b815119fa) (w 0x1e6a03ec1c500fa 0x3642b08c3b16b6 0xe8c452409d86e6 0x1d5c37840bf8052)) (q (w 0x5d60ba872482a3 0x741df858b02f1 0x389a00dc1db0036 0x1b0a0bcc7830496) (w 0x22c447a88b901fa 0x358451a812f069a 0x1ef44d4891702f2 0x234411182590f7e)))) (q (q (q (w 0x23c42b4875916a6 0x230c02882e1000e 0xb9414843278092 0x375c07e822311e6) (w 0x7d405f8c5511a2 0x2254311832711b2 0x1ec461804911c6 0x7400f80810106)) (q (w 0x23c4476856900a2 0x39ca148c005000e 0x1f944d48325077e 0x230c3688223069a) (w 0x23c405f8db70dea 0x264c4614327800e 0x23c419388ef1e72 0x1d9c05f8569000e))) (q (q (w 0xc9e2d781f511a2 0x113419389931ef9 0x53407e8aff01b2 0x7d405f893511a2) (w 0x15a42d788d91386 0x73c08f43278006 0x824116814d0292 0xda4001856901ea)) (q (w 0x2d4c468411f8092 0xc9c08f836b045b 0x3a8c6a7818a823f 0x234447a87410cea) (w 0x22c41e48b53194e 0x3640788027089a 0xe9419380030ad2 0x42c72288f30c3e))))) (q (q (q (q (w 0xd0600388f10242 0x5240e78b5315fd 0xe941a0814d829a 0x15a40a641cf8ad2) (w 0xf2408688b0829b 0x195440d810d877e 0x1d641a0c4171e6e 0x5341c8878311a2)) (q (w 0x47c193800711e2 0x63a0a6c1cf1186 0x2bfc2cd84d309d2 0x5142e98d0b1e1a) (w 0x1d642b481db0b16 0x399445c414596a6 0x4bc1f988f5130e 0x1f5c48b8d79146a))) (q (q (w 0x23c411187591ac2 0x84c0bc412f800e 0x23440a288b1025e 0xc9c2b4875916a6) (w 0x23bc0e788c3023e 0x3a8c1164145829a 0x23cc47a82e30e82 0xf242b48dd7166e)) (q (w 0xe4409788d0829b 0x53645880d9029a 0x5344778f390459 0x51406c80f1089a) (w 0xc9c08f81cf1186 0x47e001800711e2 0x245c59b89fd11e9 0x14417082590f7a)))) (q (q (q (w 0x1403d88950092 0x88c04188e30c46 0x2044618b5311a2 0x51600388f1023e) (w 0x5e46a58475179d 0x23440a288d90ece 0x15a400388f116a6 0x230c00f801d00a2)) (q (w 0x20c47180810092 0x16bc08f829111de 0xc8c00d8384803f 0x23644688d4b1e6e) (w 0x7c05f83910f06 0xa44461804911de 0x1c478811f0102 0xd04116401b8b5e))) (q (q (w 0x1c47888c30eb2 0x66c506401f91de 0x16f445884f701ce 0x195432b87170b16) (w 0x26ec0f5883e8107 0x19d40c582290106 0x1d6459086d1130e 0x186c4798b5311a2)) (q (w 0x7c0858e45074a 0x23c447785690242 0x3ed441f401f800e 0x2c82041c61b1376) (w 0x15a41df8759065e 0x1f0a08fce450f06 0x22540f78c331222 0x186c2b48e0102f2)))))) (q (q (q (q (q (w 0x23c433a81210216 0x39144798741000e 0x5163c18b3711ea 0x240c0a781a302c9) (w 0x364226893b1172 0x16f415484f7028a 0x24e445883150aea 0x1d645908395065e)) (q (w 0x20c32a86570cb2 0x23bc2b4800711e2 0x23cc3a081210216 0x23d41ff811f1c8a) (w 0x23ca0a6c783166e 0x9fc3b1814f8cea 0x1c47886d51c4e 0x1e0c59b88f50ad2))) (q (q (w 0x1d8c0a7866082cb 0x53e00388f10e7a 0xffc33a87410cc1 0x62e1ff827e82f3) (w 0x67444a87fb1965 0x26ec2ec8b3d1092 0x187432a86c50e2a 0x68c79e418f877e)) (q (w 0x1b2c45c891705a6 0x16f429d8ec513fa 0xc241df818f0e2e 0x23cc458822307fe) (w 0x1b440c5867302f2 0x20b447188ef1186 0x1be437a817911e6 0x584208844d029e)))) (q (q (q (w 0xffc0a688c302ca 0x6c2b4800711e2 0x1e0c59b88f511de 0x46200fc01f045a) (w 0x22540d18c331ca2 0x385c49d8ea11172 0xc5413682ad089a 0xe5419781451162)) (q (w 0x1d0408f87591642 0xdac59b88f50cea 0x39144798b5311a2 0x7c1b480490216) (w 0x15a400388f10242 0x344c00b401f91de 0x46646180491b9e 0xca45d581fd1419))) (q (q (w 0x27243ed88430c02 0x13dc04c87a70f56 0xaa457085750b7a 0x225423583bf0f3e) (w 0x39c6ba808704de 0x91c36888b90012 0x3b445c0899301f6 0x42c72288f30cea)) (q (w 0x1c47883b10232 0x270c477801b0ad2 0x7d44688767017e 0x7c46c80710c2e) (w 0x23d2085c1210b5e 0x236405f810b194e 0x248200fc569003e 0x2a5c0ad83e51666))))) (q (q (q (q (w 0xc9468982588217 0x1f943f489a9156e 0x42c45c840f1af2 0x246ba80510122) (w 0x2e0412380fb01ce 0x23d411186d50762 0x234468286f50c2e 0x2fc3b3807113a6)) (q (w 0x23c409081f503ce 0x6c2b485af000e 0x6e02488c3003e 0x1d04038c3ff1579) (w 0x3cac47a80918cea 0x375c59b8d0511e6 0x3a6c46882230ad2 0x22c207dc00711e2))) (q (q (w 0x261c07c858b025e 0x23cc310809111ea 0x230c111804900ae 0x3ec3c1800711e2) (w 0x230c2b48e9b11a2 0x88c038405791b2 0x6c3ac805680e3 0x1d6437c401b803e)) (q (w 0x7c00d83a50c8e 0x14473f401b8ad2 0x179c70984d503de 0x21243f281c30ed2) (w 0xdc4588811107a 0x36407380e9009e 0x1d0c1a283a50242 0x1c478861b07fe)))) (q (q (q (w 0x156445c836b08ea 0x30d200fc01b11da 0x23b400f8325135e 0x28d200fc36b0036) (w 0x5a4424821b0fda 0xf6c32a82ed1376 0x15e438d87171162 0x1b4432687570aea)) (q (w 0x23c4477861b130e 0xe423b404f800e 0x213427b8827006e 0x134c42384d70fca) (w 0x19942c289bb0ef6 0x1c6438d88b10caa 0x13c00f83bf0792 0x19343ab812106d6))) (q (q (w 0x23b43a1855d0da2 0x34544c383ff0036 0x11d400388f10c36 0x26c42b58d1d11de) (w 0x26ea00fc3a51cb2 0x36432a8c351366 0x186c36883430e32 0x147c1f48d2e806f)) (q (w 0x33dc2e085bb112a 0x7bc06c824a8073 0x20cc4ab8ecf0ab6 0x6e401b83150072) (w 0x7c1dc88b10af2 0x3474477861b08ea 0x15744d8856b0e86 0x39646768757130e))))))))) (q (q (q (q (q (q (q (w 0x23b400388f11a2a 0x3eda00fc3a50036 0x54506403787fe 0x30d433b8bab091e) (w 0x191c4778a831d9e 0x272401b88f5137e 0x20cc4188957121e 0x14bc3a281b90b82)) (q (w 0x5600388f10c3e 0x2254697819d021d 0x23d402c8377006e 0x80c1058e5311de) (w 0x3cc11f800903de 0x22c41dd839d0562 0x26c4297861f002a 0xe9400388f10aba))) (q (q (w 0x23b400f88f30e8a 0x24cc0a340398036 0x6bc15880f3047e 0x5401b88b1033a) (w 0x23b400388f10abe 0x23d400f88f30036 0x13e1d28039194e 0x238c0a0839911dd)) (q (w 0xe465388f5009e 0x6c476800711e2 0xe600f88f3074a 0x22e4697855f02b1) (w 0x23d40e188e307fe 0xee44a480a1132e 0x22c444a82b101e6 0xe42ba8579070e)))) (q (q (q (w 0x23cc1d2801b11da 0x2fa40d84039803e 0xdac3a283ff0cea 0x6c476855f009f) (w 0x15e00388f10c3e 0x70c44a80870401 0xa9c2c88f690422 0x217c78583bf1446)) (q (w 0x25244968a0b0c8e 0x261c4df86fb0e8e 0x157c297805711ea 0x7c4798745074a) (w 0x22c42ba803906d6 0x15e00d88ed0af2 0x28645c893307ed 0x1fb438e8da307f1))) (q (q (w 0x2c7c44383bf05a6 0x19240508b670ab2 0x19d40a088ef1c5e 0x23436886d3130e) (w 0x238c4d88651132e 0x15d42bc88b100ae 0x1d141d2800711e2 0x6c476801f11e6)) (q (w 0x3cfa02bc03906d6 0x2c7c44382d30fda 0x22c432480a116ce 0x19d40a0803511de) (w 0x2504046898707fe 0x238c4d88651132e 0x1d141d2800711e2 0xd61b5801b11da))))) (q (q (q (q (w 0x1c478861f009d 0x23cc01c80350abe 0x13e00d88ed003e 0x1c64512873b1445) (w 0x1ada046c6fb0e2e 0x21943f085c102a6 0x1dec42488951066 0x1d141d289bb174a)) (q (w 0x6c476852f0abe 0x1c47888f30c3e 0x164409840a188ea 0xf6c45c899b07fa) (w 0x28432a8719011a 0x1bec3a3864711de 0x13c47a8987137e 0x14bc30f80151162))) (q (q (w 0xdac02b80350abe 0x7c47987450072 0xe9400d88ed0242 0x1c478834511b2) (w 0xb9c0e08588802b 0x1b8c4cb88e2803f 0x277a01ac01511a2 0xe63f181d713fe)) (q (w 0x4440e180750295 0x29442c88d2f0596 0x15e44588039112a 0x932027c8f50aea) (w 0x225401c88b101ce 0x157c23a804f00b2 0x23d447b852f0cea 0x186c69f8ca711e6)))) (q (q (q (w 0x1c4788d3b11de 0x23641d2801b11da 0xe601a801511a2 0x26fc33b828f11e9) (w 0x272443488ef0c8e 0x20c441b847508de 0x14bc30f85c1136a 0x15e400388f10e8a)) (q (w 0x23ca027c0e70372 0x3452027c04f1a2a 0xe9400a88d10dc6 0xd8c5e2827080af) (w 0xe340758009046e 0x1660eb808713be 0x22e4050c1af1369 0x3c4016817f08da))) (q (q (w 0x282016c08700b2 0x5fc47788b908ea 0x2fbc69740a1841a 0xddc1f782a116e6) (w 0x34ac32388ef0432 0x8dc1b183171d42 0x277c1c680eb0012 0x75c01681ef0142)) (q (w 0x1574043804f1162 0x5446886e30072 0x14bc46c8745074a 0x23cc30f801b11da) (w 0x1c478803500ae 0x12342478046805b 0x191c47784751506 0x24c45de88f5137e)))))) (q (q (q (q (q (w 0x17044198831121e 0xe340bf88b9035e 0x75c01680d901d2 0x1574043804f1162) (w 0x5446886e30072 0x14bc46c8745074a 0x23cc30f801b11da 0x1c478803500ae)) (q (w 0x133c2a980b2805b 0x5fc04d892b09a2 0x75c002800301e2 0x8641418cda800b) (w 0x3a8469586470dda 0x26741b186d9062e 0x1640758009046e 0x15d400289df071a))) (q (q (w 0x22c40eb8057005a 0x6c4768087009e 0x234437188d9074a 0x157401a84a3002a) (w 0x3d4c1fc40058072 0x217c38b871b0cde 0x34fc1d2844f0dda 0x34aa016c99d046e)) (q (w 0xb4323827510d6 0x26741b186d90db6 0x3ac004802d846e 0x277c37183a50276) (w 0xe9401640479a7e 0x3232016cd3f0dc6 0x252447a8d2f0cea 0xd8411883f31446)))) (q (q (q (w 0xb4004831906c6 0x1c478838d0386 0x7042ae86e3074a 0x277c01a88950a62) (w 0x236469f88f30e8a 0x15d400d88ed008e 0x544688039000a 0x26fc0ab8172805b)) (q (w 0xd8411882671446 0x1d409e831906c6 0xe942ba8047005a 0x277c00280390dc6) (w 0x2762016c01511a2 0x195433a88f515ea 0x187c1738ba5178e 0x23c469f88f30e8a))) (q (q (w 0x70401c855d000e 0x1444a853111b2 0x277c00d88ed006a 0xb6016801511a2) (w 0x1d1c5f783ef169d 0x1954339867511ea 0x1c4788ba5178e 0x11e17387450382)) (q (w 0x195447785911431 0x1d1c49686471416 0x15e00388f1137e 0x29446978111096d) (w 0x15d402b88f50cea 0x23cc3a2861f008e 0x1c478802d1a7e 0x5446886e3074a))))) (q (q (q (q (w 0x23640e080390aba 0xd400288950a62 0x22c2002c01b11da 0xe42ae8005009e) (w 0x23641d2801b11da 0xd400a88d10dc6 0x11344ef8990800b 0x10d2016c24f01ea)) (q (w 0x14016844513be 0xe9400a88d10dc6 0xb63ad8462800b 0x3b844318b8305a6) (w 0x23d469786750e7e 0x23b41ac835b04ca 0x23cc30f83a50036 0x23c447180051a3e))) (q (q (w 0x25ec0164035800e 0xd40f0835f062e 0x265c1d289df0102 0x3232016c00508c2) (w 0x5240a1855d033a 0xd7418c83f300ea 0x814724403586c6 0x1d400484630292)) (q (w 0xbd41d2831906ae 0xfcc5e54039846e 0xd410d803906c2 0x23d469786750e7e) (w 0xb40c287fd1466 0x23b429783a508c2 0x347c479861f0036 0x23c44cb88e3000a)))) (q (q (q (w 0x6143cf402d800e 0xe7a01ac02d000a 0x8141448d0f0eb6 0xc5c1ac897b04e2) (w 0x1e7a01cc081074a 0xd44ef80390f16 0x2982016c005005a 0xb4687875b0272)) (q (w 0x2efc190402d800a 0x22c40ec8f62806b 0x1eb201cc5750af2 0x2640fd8657078a) (w 0x19dc73087c31376 0x20943d789c9108a 0x39c2ad88291042 0x22c444a88f50736))) (q (q (w 0x7640f181390342 0x157401688d1033a 0x23cc29786f30c2e 0x23c467488b91a2a) (w 0x3a5c4778475000e 0x1d6c68780391362 0x6c47683a5000a 0x16dc4a68b66808f)) (q (w 0x23d469786750e7e 0x22e401c80471176 0x26c467488f30a5e 0x343c3ad8d150aba) (w 0x1c478802d11a2 0x141d2801b11da 0x6945648716805b 0x278c35788b10caa))))))) (q (q (q (q (q (q (w 0x221416988691072 0x14bc5db887d1106 0x23c430f86750e7e 0x238c36883a5000e) (w 0x23b436f8d2f1cda 0x33a445c840f0036 0x1b8c46880050eb6 0x862023c02d130e)) (q (w 0x10dc7bc80351a86 0x724181864d1a3a 0x33a402388f3015e 0xe94003875b1cda) (w 0xb436f86e3000a 0x7bc30d8a74806b 0x4f413d88ef0072 0x193468e85310aba))) (q (q (w 0x23cc0538e590606 0x34bc3ad80471cda 0x6740f181cd112a 0x1401686df006a) (w 0x23b400388f1074a 0x197c0c640058036 0x2bc6bc8e9911de 0x14461800711e2)) (q (w 0x21f2016c75b017e 0x19d439f853505ca 0x9dc4b840358c42 0xb446c874318ea) (w 0x6c476803511e6 0x1446182230e42 0x20ca01ac00711e2 0x157c23a85bb0662)))) (q (q (q (w 0x34742ba862311de 0xefc5c980c711c6 0x23cc4f387830eae 0x1d0c6528277115a) (w 0x78c0eb88d91162 0x88c2078035112a 0x14461800711e2 0x6c4768595033a)) (q (w 0x236445688b0806b 0x2b9444a81e303ae 0xe0c66988471492 0x4cc30b88ef08ea) (w 0x30742ae89b10272 0x6c4768d651952 0xe4439080051186 0xe601a88d10dc6))) (q (q (w 0x7e465889df066d 0x2be444b878911c6 0x101457d82e3077e 0x1654390817b11b2) (w 0x19d400288c30c42 0x23b439f800711e2 0xb945ee40478036 0x22542ae89b10a62)) (q (w 0x1cfc02381e314e6 0xe447986210cea 0x23c42ca803511a2 0x230c00d88ed000e) (w 0x16e201ac19d000a 0x2aec5978f7d0b22 0x120c62488d1077e 0x194c2bc85310ffa))))) (q (q (q (q (w 0x15744d8856b0266 0x343c4df88b1112a 0x1c05f81d903c6 0x674002801b11da) (w 0xe647a8747130e 0x88c1fe827712e5 0x2fba027c2e30e8a 0x16443358d37077e)) (q (w 0x15e3a38893169e 0x19cc5e38ba30581 0x1e242ae865300ae 0xe441f68eff137e) (w 0x128c297804f11a2 0x188447a87470df6 0x23b43a2800711e2 0x230c46c82e30036))) (q (q (w 0xdb2027c8f3000a 0x3bfc47788d107fa 0x238c4d887551c4e 0x23c401c88d9009e) (w 0x67400288c3000e 0x23d43a386fb130e 0x26c462c4039806a 0xdb4477405991c6)) (q (w 0x2694468863f07fa 0x1c4788e271dfe 0x1d1c37d80051186 0x24b41588e6680eb) (w 0x1fb41a4408197de 0x20432a89bb1092 0xef44cd80819ed2 0x88c1fe827706da)))) (q (q (q (w 0x1d1c37d817b11a2 0x1c47888c30c46 0x128c68e88ef11b2 0x75c5728894810f) (w 0x39c42388b11492 0xfb43c4830d19a6 0x34744778475010e 0x236403a855d027e)) (q (w 0x128c4c3801b11da 0x23d401c80590c46 0x23c400288c3006a 0x2fc5b44075800e) (w 0x23d44c3803900ea 0x3db44714035806a 0x1d1c4a887550c2e 0x23d44c388ef0f82))) (q (q (w 0x9844f38d330fea 0x23c411183c905c2 0x19044774039800e 0x16430b863f00ca) (w 0x23cc47a898702a2 0xf2401c87450e86 0xe443c1813f11a2 0x67400d88ed06d2)) (q (w 0x225417081c31162 0x236400288c30396 0x1d601a88b9039a 0x243c5f98cd30629) (w 0x157423a8ae51012 0x164653861711de 0x261c6548c1d189a 0x1d143a188f311ea)))))) (q (q (q (q (q (w 0x14461801b11da 0x72c44a81cd11b2 0x21e03a80351172 0x194a04cc5790359) (w 0x26e003830f171a 0x23d404d8bff1569 0x6c4768099194e 0xb840e188b1033a)) (q (w 0x21c03a81cd11b2 0x1c47886230946 0x22e40e5889500ca 0x26e00288c3006a) (w 0xf246b88a0104c1 0x23b4477809b0ed6 0xb840e188b10036 0x19404381cd11b2))) (q (q (w 0xd445c81cb112a 0x23d204dc0051186 0x88c33a88d11ef6 0x21a40c98c890436) (w 0x9843fa87f70f82 0x73446c876b0792 0x188c04381c31162 0x230c032800711e2)) (q (w 0x72c44a8531000a 0x6c47680351172 0x1d404d8d1d11e6 0xfb447a40a18946) (w 0x3224111867511a2 0x1fdc3e088690326 0x230c00388f10fea 0xb5c46840b391e6)))) (q (q (q (w 0x96c0c981ef0446 0xadc32e40c79186 0x2e405b86b709c2 0x1f143e3879110de) (w 0xb6c1d583bf018e 0x23c40598c670892 0x23cc46182e1000e 0x15e42af8fb68167)) (q (w 0xaf447a80b787e6 0x9dc46886e307da 0x347447980a10166 0x194298809b0bbe) (w 0x1c47884a30c46 0x14461801b11da 0x22c40e688d9033a 0x22e40e588950386))) (q (q (w 0x26e0438075006a 0x185c29a86751e45 0x93c04488f306c6 0x4843718d650222) (w 0x14461801b11da 0x72c44a81cd11b2 0x23d404380351172 0x1d404d89b1194e)) (q (w 0x27f2050c00711e2 0x9dc63a87f1122e 0x23c405088d10446 0x225400d88ed000e) (w 0x236400288c30396 0x21c01a88b9039a 0x26c4d88ca711ea 0x19d464440a180ea))))) (q (q (q (q (w 0x21a447986170a6a 0x23443fb8d650112 0x1dac1e480390892 0x26c465388f50142) (w 0xb8403a80870136 0x72c46c88b1112a 0xd445c81cd0386 0x1c4788121033a)) (q (w 0x14461801b11da 0x1dc1c28f74806b 0x23cc02388b90222 0x26c46588ecd1a96) (w 0x10e401a88c311c6 0x1b8c1c880050ed6 0x1f1c650835c8073 0x7c088886f07e6))) (q (q (w 0x11c33a88b91912 0xe4421c800711e2 0x14c400288c300ca 0x44a00fc01b11da) (w 0x23bc2ae830d08ea 0x7c4798c1d171a 0x1dac461801b11da 0x128c3718391000a)) (q (w 0x1f1c6cc401f8072 0x3a44b08849078e 0x352c18682f919a6 0x1c4788c1d11de) (w 0xe44002876b1186 0x1d601c84a30dc6 0x3c46fc80450011 0x1ec45885910286)))) (q (q (q (w 0xd7411789eb062e 0x1fec49883611d16 0x444437886307e6 0x19d445c8c890b12) (w 0x1d447980470a5e 0x23c401c801f112a 0x230c00d88ed000e 0x143b58439006a)) (q (w 0x200a00fc6e30722 0x20e432784a51b72 0x20fc42387fb1392 0x238c2ae8cd31092) (w 0x30747668b8d11de 0x23b400f82e311e6 0x143b588c30036 0x1c47886e30722))) (w 0x43c06b8008803f 0xe440bf8111006a 0x73 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,59489240615874777407774021902491910148),(2,1384601),(3,231),(7,77380366160324702421557273),(9,56497869123355513540706377574400598036),(10,105564458917943),(11,38387195256937462955900969),(12,31904068361738174296858002677716918297),(13,1843353),(15,453132300513987937380300398624),(16,39881403930750900836600231248417398917),(17,6896333731331502852140201245048838),(18,1112495214524014617),(20,12953526297),(21,132506520715452),(22,9372031463067788754999),(25,905324141086974097),(26,1319065),(27,21103786600415720059617100974355046432),(28,6752224489640379449489),(31,348470413951119370486669124884624444923929),(32,15100878920),(33,869278850722439220),(35,58035191538953747641401375),(36,15100870713),(37,279803767727977579883954151449),(38,21270224078383900025952921904119980057),(39,72542633415722072069636127),(43,2843668999678826524067474906525352951114178592),(44,140203907031112),(47,8412471955678959140889),(52,140202699505852),(53,125349224849433),(54,2656511299395967303684),(55,869299194036486196),(56,316951037510582242057031966761),(57,8412152177565226049561),(60,519972726879264916945444812857944553349126),(62,453139253350227879872942973062),(63,86865109786647),(64,2843649942868850872153030426339785721535430694),(65,314470926117851349311681994814),(66,70126147051758943091368069),(70,9445881518900039114909),(71,316951037510406578031393218585),(72,38387564205356125113475110),(76,4624926694298835900480278589841425),(78,45037172690524560657948694),(81,92362802389017),(82,15101075639),(83,132504104075336),(86,77379554481080115515334801),(87,132504104411188),(91,3874254705223402407845508117954589),(93,9076811500287821258777),(94,53171695977220067513141403911197204512),(95,1581241),(97,77378373362450270704279577),(102,1427420574925749921816597570141858573003726868),(104,125357747675161),(106,11364063648047216132149),(109,8215069162499987843028356983627782),(113,2109620689266143653959465319997445),(118,316951037510550690470555803673),(119,86321663098932),(123,100615985488004),(124,1148553160279466204),(127,250090486369952386949323104264),(130,792320313167227029817208840217),(131,693273021061321341265084882961),(134,9445795938950770565173),(139,11364063574373293170713),(141,316951035850177090650483458068),(142,106115556941876),(145,69218123944942985063768089),(148,2596462900193347027011746398470169),(149,95792573233496683860136026977140831758027855919054873),(151,68004475682284292578549789),(154,348480382694562621376095249317130332700680),(155,1052280469190377747631539822630),(168,135256105353432),(170,102),(174,106115154214964),(175,633900864914284816678045065241),(183,316946806270209086155781480493),(184,17113538623),(186,63473233261626903705438903611150401566),(187,732894659211671279964430606372),(190,1153061708850118846),(191,55617339926762582415908997),(192,12953526324),(194,869295345141883030),(195,1026930677478785077),(196,1148524020133839007),(200,71947041417682004217907678637657071648),(202,1153053461304803547),(203,9408920465210988748825),(204,5699671569552089666523701600387104),(205,3837377661683833667589),(211,18777455028960228797934673253017763857),(213,314470925933356879830466158617),(219,711654512695975969),(228,9445818439365110988960),(234,104465886789684),(239,2596462899286431431996622913388576),(242,1026941674272915508),(246,17114300525),(249,12013690932),(251,2843671721271484617240588761418746664631607318),(252,103366375022644),(255,1000363149977910632395877711876),(257,95119098552372),(260,92919806599220),(261,125905424130100),(263,125905692565556),(266,3936503494791313593485055081845570278590251033),(268,1026915284114505781),(270,869292595154722868),(272,846777896962129972),(274,732891939128536606404528775175),(282,846777896961998900),(284,8412152182513028374553),(285,846774597487591476),(286,846777896022474804),(287,6936804526965497307188),(288,140204243140828),(289,1080974424440905780),(290,4848070368971887026478075889385639),(295,12282388532),(296,7084401006900166230069),(298,103915862663220),(302,103915862532148),(305,126455716831369),(309,12550823988),(310,12685107252),(315,92363339276343),(318,1000352270494138369670474276896),(319,33249260523579137455480873),(320,1396151622303997977),(322,792320313167227029817276096551),(326,108209781791927237838544937),(329,12544240884268300181509),(330,42540285907390561996526975170991505576),(333,32521533676514632144861792813042581035324780257300),(335,7084382990302365024309),(337,515044718533180521813973803150),(338,1031430430359216180),(339,131957302001805),(341,103916265316404),(343,8620969961438447919338016695836719),(344,12684861492),(346,12684992564),(348,1612345848116011055),(349,3925393985485978400215127352269458593145888788),(355,1153058958325555252),(358,5172623587973174814054949842059421),(359,828760198977323029),(360,9445602261633114185780),(362,1153056760107704372),(363,846777897297674292),(366,65288783381671362860073105),(367,1932094823582957588),(372,9445602261633785389213),(373,103366375276596),(374,132503634845865),(376,8892402627798036652240),(380,316951037178365184154731413545),(381,100616321007668),(382,132504104681649),(383,132503634845841),(384,217895582867795192449450819604),(386,77380144848956865694212241),(388,77380366173832761182584884),(389,140753059110964),(390,7379152523836067749908),(392,846777894210412596),(393,1153022671556288564),(394,12685000756),(397,9076626847213594787892),(398,11363446580122952474629),(399,65288783462737805420044340),(406,1022420481855488052),(407,77380366227897947212152884),(408,8458230325791942949723785285632052),(409,106115154346036),(410,104465886666804),(412,1148543261587341364),(413,65289410679057909309022260),(414,1153058958325850164),(415,106113610711092),(423,18776826209884495138927025204444209174),(425,846777346602205236),(426,887303695867617333),(430,855785096552431766),(434,21269615559049534883906320337264082952),(438,633900861778324791906854674473),(440,1112492474402897972),(442,9261094287950488977460),(445,100615851286580),(447,10367525063777015111700),(448,1031427681043161140),(452,9445602263833748168857),(457,1013416030373150772),(459,1112492474402766900),(462,828752501926993972),(467,8560320675682312060980),(470,140203303182388),(471,1153047412111384628),(473,77380661402825276567838772),(474,569521333779792983132602564660),(475,12416524340),(476,1112490273567612980),(477,101165607051316),(478,1026923531727077428),(487,1112521614480965685),(491,1148550411500199988),(492,7084410015748688412725),(494,8458398696517618137959638455722009),(495,828758000290398260),(501,381157128444737966426405368446242491932680),(502,140200082071604),(504,140751985369140),(508,4807386691198985414621306823934005),(518,855785096552194183),(520,68915560921586090655121460),(522,132504104468606),(523,3984960646211910934569),(526,106115691282591),(527,1148524020201087136),(529,105015642783903),(530,140200551833772),(531,140200551743647),(536,864796144030818462),(537,1013416031379775540),(549,609132090638499676134583640116),(552,1153061708514500833),(553,9445858998149767872564),(554,65289410679057909309161524),(555,3800484176835083935785),(568,59157785537553327587255174784510140448),(571,102762089264512695468720134),(574,3689673111849104621572),(577,125907034931326),(582,21269757558202401678696264630700376096),(585,1153054011127529660),(587,72846340853387245947003015),(595,7261914758208940902806700914057220),(607,70126110248360382553465030),(613,224306882388046),(619,38690312137562603112636447),(622,71281879742734044661912053722359504921),(638,140203907653820),(639,11437445232199427612719),(667,77380144830928721678827695),(670,77379554490089513927573649),(671,72845418376549429549342860),(672,132503500562558),(674,140751985369257),(676,9445818460806594298001),(684,4685909879624235917343),(696,3457034750764152295843755440085467422118846484),(701,871548477452536439868466921501),(734,15101305038),(740,56497869145639643542606725825205313556),(771,2596309380212937400788363063328790),(775,140203907653816),(778,140202833862860),(790,21269940085032042213951131631590236185),(793,693273021061321342364328034311),(801,77380144817418472820965545),(807,8194885800190729488078246437527584),(813,140753059111081),(827,1612350795918467145),(830,8194407950800876022631160120516640),(831,4685972950910813814828),(847,77380661402831324217589934),(851,9445818460806795600017),(853,9261094287950489133206),(854,316951037621258201802096492582),(882,9408708773481533743129),(899,1153056759906836681),(913,71780887918211005427820056093351346208),(924,125355601207437),(938,1153056759906762953),(943,1080982670778236980),(949,92363339276341),(955,27179139076),(956,3318039),(958,314466089934835922396606816260),(959,693306871537672866496394764308),(960,279803768724218858952743911441),(961,12416393268),(962,3514653),(963,1153040264816033844),(966,841829755485601125530463272966),(975,12953559214),(977,3514649),(978,3547417),(980,1085473625350602905),(983,3547421),(984,3547423),(988,17531416839961858464342022),(989,29411765773067625274468170581344960532),(993,1603338648727134244),(995,3547433),(998,1085498367650955440),(999,26374422604),(1000,222105241501740),(1001,911162558709727164258098880589),(1004,2531609),(1008,3547445),(1014,3547447),(1021,3547457),(1025,27179728972),(1030,3481929),(1043,3514709),(1045,1080966726785761424),(1047,62871005569952444725706888),(1052,3514721),(1058,3481957),(1063,3449191),(1064,3481959),(1068,6287802010311601287231926847086596),(1076,3481969),(1081,17282012686471875147927888374372941832),(1082,67102393593621030745907342),(1083,21269940117223320082491742647799644192),(1085,3137893),(1097,17114710238),(1099,2576145827361938038853907807453232),(1113,1589806406348218397),(1123,21269432945554116374103402128552935444),(1126,855784546461016217),(1156,140200686117036),(1159,3416421),(1161,1387141674270367769),(1163,3383607),(1164,17115595451297405072822095441796710408),(1167,26598655675514100539138070),(1171,14093889002892973367358),(1172,14093884491596093202494),(1174,17114693852),(1176,3383679),(1177,84122774044702),(1183,140202498072764),(1188,17114562748),(1191,1878034033720860697),(1192,17114661080),(1194,9408668240539762811030),(1195,3416405),(1202,140754603049148),(1205,3137857),(1206,140202833576093),(1213,106115355779241),(1219,2023550),(1220,314470925933374897526839713823),(1221,1661888742619406374),(1222,118760746180777),(1236,3416373),(1237,1153054009516851357),(1240,14563876936),(1242,316941969902780275446457303060),(1245,1603340847951945801),(1246,2596428234244067602451461721817108),(1247,17114661048),(1251,140750105714781),(1252,3383655),(1256,121509860966557),(1258,77380624486820780614983845),(1259,89464680070542517336350758),(1263,100615582834820),(1265,9445602261634255134873),(1267,316951035850177091200373538848),(1268,72845455265533977341075592),(1269,14093889002892973367390),(1270,85772108734599),(1271,141291338244125),(1272,1445688469493293076),(1276,2531625),(1278,11437553318590484504614),(1285,1153061708849987804),(1295,1044961022799618212),(1296,86871620378757),(1297,12685000861),(1298,14832746653),(1299,9445881518898898518175),(1301,77380661420849020926410911),(1306,11437553318590417379366),(1307,1108011416911683768),(1308,1085473625350578329),(1311,316932297389292600005774016532),(1312,871548175221081538409928065049),(1316,3514697),(1319,9445602261634255151261),(1321,3449113),(1325,21269940062743378814000690716452487185),(1330,130870057148278909912268808),(1337,14497095863),(1339,217707194990636),(1342,316946806270231605805735870502),(1343,21269940112270350741253668589885849632),(1346,9445818460806795747517),(1351,316946806270231605255845838884),(1355,9445602263833815277713),(1356,77378373727311667630702749),(1358,762648444676085548750465310761),(1361,1153034217032368285),(1371,3481897),(1373,12953559092),(1374,38690312196115996344827942),(1381,1860096054491144230),(1382,106389641527147772022104089),(1383,69219120564584353117757597),(1386,1153058959735431356),(1397,911162559226249511320005509161),(1398,711652314142908550),(1399,13208440776058035019846),(1401,9076874545743393079471),(1404,2596462899286320620911296640319520),(1410,9445602261084432228505),(1420,12544240884267293581337),(1423,38387453493345594139607071),(1424,135255031480504),(1425,1603372184033337412),(1428,1878034033720860692),(1430,3800290512154562715652),(1433,106115355779217),(1436,224307956162641),(1439,153824911779835880272710558003357758464008),(1440,792320314938127971692275114016),(1441,3023129),(1443,243210874095976452),(1444,126458804101254),(1447,1153061708312797356),(1451,316951037030921854098539528224),(1452,1153058959735431388),(1455,1026929028479910053),(1457,1148553161084772559),(1461,1148553160883183806),(1462,8032705751524030533157043776856096),(1464,1148553159809441982),(1466,106390195001530327132381216),(1468,1787959290313760772),(1472,123708011643037),(1473,911162558709727164257830248496),(1475,140202833535135),(1479,841829755485601125530127613956),(1480,911162558709718157058575302673),(1481,1153054009248383129),(1487,129357461054751069939564576),(1488,14093889002892771729467),(1491,17281748935912820717339926705188536328),(1502,115457101755155197662339103),(1505,21269432945554720984623190829835665428),(1507,21269940117222110898395189689482346528),(1512,732891635790277066021579030553),(1515,1153054011127464123),(1518,21269940117222110898404196888737087520),(1522,1824027674583752780),(1523,1783495277937418316),(1527,17114693820),(1532,316932297389292600005908234262),(1533,1153044662191464600),(1536,633902378359595187678180262094),(1537,2596309378399511746347576529772566),(1538,316951037510550711913650257952),(1542,62870636662092569238446220),(1543,77380661420849022000029855),(1549,67103463518288104782012558),(1550,135256105328824),(1552,9445602261633114284177),(1555,1153054011127726248),(1556,77378373745327715944472721),(1557,17114579134),(1559,812122821762932697843544301585),(1562,12544240887017348079636),(1566,1531277204183556121),(1568,1148524020200874137),(1574,1148553161084362911),(1575,140202833469599),(1576,4990047224107304998504239606145160),(1577,31435797858558812415623188),(1582,11437260579116945711126),(1586,1445708811263516697),(1593,1148549861811404974),(1594,792320315454780923692930375697),(1597,792320315454636805756142477337),(1600,1819489987679658030),(1604,911162558709727164256689332265),(1605,128453091209504457738551344),(1606,2596462899286431431994423353262112),(1610,9445818459157461016733),(1611,9445863501752281194665),(1612,792320314347832162433349648413),(1617,72846340934460285912645768),(1619,17114529976),(1628,130871274849564955372757030),(1630,71637415128356456089854150),(1635,125359158239381),(1644,123709689569425),(1645,1153058958325833902),(1646,131957436235919),(1648,84628054292737532555853841),(1650,9445881516151058956471),(1662,824253301151490198),(1666,1153047413789368504),(1667,137454054506653),(1670,5192915901098432129683747402875040),(1671,135254427312281),(1674,135256104960169),(1678,132506520715448),(1680,8449437544858776813732),(1682,240186966387719751873025220630),(1687,139648580722783),(1692,1008928926910234782),(1693,125908578394281),(1694,1085493419378811056),(1695,16174735529),(1697,8560118009301034123397),(1699,38688024583653881635143705),(1701,125355600289829),(1704,140753327849651),(1710,855784546058444950),(1712,1387144423116546077),(1714,132505648169143),(1724,11437445230550093045801),(1731,7464243685181435978719089910161456),(1732,1842007985816510510),(1734,21269757543339866656112722941657268249),(1743,272377942209133270787797884966),(1744,316951037510550711913649799193),(1749,11400542751697301381145),(1754,792320314938127972792055300137),(1758,1819524072808636460),(1763,792320314938127971692274982929),(1766,111225861386506744799698991),(1770,106115691372716),(1775,60487033815750567526978445582319091756),(1781,7010591510957722427527),(1782,911162558709718157057434591273),(1783,1819489987813892140),(1790,1085493417432391844),(1799,8892344074404334141599),(1802,9445723863772801990816),(1804,6789226074075533926550),(1805,96718234970215894479208465),(1806,9445602264933327028384),(1810,1153045213155360937),(1811,1153056759033831476),(1812,21269940117222110898395189687334731793),(1814,824244503850426503),(1817,487342838059026652943549941654047511085088),(1821,107603843525401647168331844),(1824,96718751551107551914565649),(1826,132506252026009),(1829,12416639028),(1831,135255031218329),(1833,1148549861677170860),(1836,132505648169129),(1842,9445881518899301171359),(1845,9408848393872518611096),(1849,633900866427318698925270237343),(1852,1148550408815698077),(1854,1535763210819772445),(1859,1108011416911544489),(1864,140752857784489),(1866,3246919721188786954265),(1867,1153056759906500777),(1870,272377942209133271887645114409),(1872,102266461036689),(1874,693273020766173422891324047368),(1877,1153061707708858541),(1878,633898146602654633872724402333),(1882,1153061708849864894),(1883,1153047412178616473),(1885,693275741697817789794676277265),(1886,92362802372633),(1891,9445602261634724913297),(1893,12581134352622161305620),(1895,1878058225996734500),(1898,1085493419445952713),(1900,77379554490089513994674321),(1904,15237587135462965567582),(1907,1785000614852978234564148115701768),(1910,1153054010523369629),(1911,9408924972659376513169),(1913,9445818463007429484711),(1915,13134568225872583925796),(1916,77380144848956864553672879),(1920,21269940117223319971626608078147100692),(1924,1153058958929928349),(1925,9445858997602831007953),(1931,59848063818106017361830023),(1932,1153047413789147293),(1940,316951037621262706501235490854),(1942,6490688019974324958245132823814169),(1943,693273021061361875310730182673),(1947,11400551763843150684201),(1948,31133566349611409837727764),(1953,2292184661340426184624100681785376),(1954,693273020766173422891324063764),(1956,1085498915728867500),(1961,12819341489),(1970,6003850752647250827762087063887880),(1971,140203907473567),(1976,51083240913905368058355783),(1982,92362802389045),(1984,77378373727303970311102609),(1991,871548476862200091065532547101),(1996,693273020434118525363209576453),(2000,8560262142083443753095),(2001,140754603049021),(2006,3726571096452010156052),(2007,84628386293605060221018134),(2008,911162558709727160407928733737),(2010,15237582624166085402686),(2011,21103786600415720059617100974355103776),(2016,57733181584613656612864136),(2017,85772107948053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1797628 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c44f585b30045 0x3224432886312ae 0x3474479852f0cea 0xc3400488ef005e) (w 0x157401c80d901d6 0x4440bf88e305ba 0x22c444a88b90066 0x7c0dc81c1035e)) (q (w 0x6c476800711e2 0x143b580351186 0x39e4672401f8722 0x23bc7d680e71162) (w 0x26fc3a386e3183a 0x6bc21688b88047 0x1d1c371805702fa 0x25541648c72805f))) (q (q (w 0xe440038111085a 0x22e40d7804e8067 0x23cc329802f0066 0x15744d8856b0046) (w 0x7c47a8ca7137e 0x6c47680070722 0x143b584391186 0x238c4d88754803f)) (q (w 0xbc4c58fb0805f 0x6c4768e9d11de 0x1c47882230ed6 0x1d1c4c3801f11a2) (w 0x230c47982e311ea 0x7b435b4033800a 0xbc6da852f077e 0x245c47788690fe2)))) (q (q (q (w 0xfcc6bc836d0fd2 0xb8c019867302fa 0x23b400388f111e6 0x143b588c30036) (w 0x1bec4c3801f11a2 0x1b22017c8f50e8e 0x28fa019c17d1ea6 0x22cc07385bb02e2)) (q (w 0x1a4451188b10372 0x25442ba855d0066 0x18fc613865f077e 0x1d1c37d876b15aa) (w 0x23bc79b8a9c8073 0x1bec3a3802f0072 0x1c47888f5130e 0x14461801b11da))) (q (q (w 0x134a017c01f11a2 0x5b445c82d30a7e 0x15642208f090b0a 0x35841df870f1162) (w 0xf3c0a8856b0056 0xa34477863f184e 0x1fc43ab8c75112a 0x23cc4d48ab710a2)) (q (w 0x2443f287e9122e 0x88c01783ff146a 0x1c478801f11a2 0xd4461801b11da) (w 0x17f200fc0050ed6 0x22c40738b29109a 0x19cc34882231446 0xe441df803311a2))))) (q (q (q (q (w 0x183c31f865f15aa 0x1dac461800711e2 0x1d14479873d000a 0x1d0c47a86fb130e) (w 0xbe00d88ed003e 0x2a7421d81370fb9 0xce39e822306da 0xcc46883910045)) (q (w 0x16437d802f11de 0x1d143a188f311ea 0x23b400388f1003e 0x143b588c30036) (w 0x23bc1e78150803f 0x188c30e88f31362 0x23c400f86170c42 0x7e00288c3000e))) (q (q (w 0x3643f989571869 0xefc20885791932 0x9dc1ff831f1162 0x234436a83b90612) (w 0x1401a8d651c4e 0x2e4c68e88ef11c6 0x1d0c00f87830eae 0x279a011c01b11da)) (q (w 0xefc11182770372 0xee418488d11162 0x230c00388f10dc6 0x1d0c002801f0f06) (w 0x279a017c01b11da 0x6e43a1822304ee 0x30d40f782ce8067 0xb5a01cc9571d9e)))) (q (q (q (w 0x27a439c8045862a 0x16ec28f8d2f0192 0x112c01c88330b82 0xbfc01988d1049e) (w 0x6e42bc8099112a 0x188c2af8439006a 0x23bc00388f11186 0x23b43a18005077a)) (q (w 0x347447a802f0036 0x7c3c18b9311c6 0x1f944fe402f8eae 0x7bc11182771d9e) (w 0x1e0c1bd839d11a2 0x144618623003e 0xce477800711e2 0x200c33f8dbd0e4d))) (q (q (w 0xcc4419887f1f1e 0x12341df83cb0786 0x22c40dc8579005e 0x23d43a180230066) (w 0x188c00d88ed0abe 0x11d400388f11186 0x238c0028d1d11de 0x1e0c47987571726)) (q (w 0xfcc0404023803e 0x88c13b817d1126 0x114c4688691181e 0x8c36f86fb0672) (w 0x347431188ef077a 0x23c43ab8b9311c6 0x14461801b000e 0x8e479801f0f06)))))) (q (q (q (q (q (w 0xff411182770c0d 0x277c49988d1035e 0x26c422a833b01fa 0xd400388f111c6) (w 0x23b43a2801f0f06 0x230c01182e30036 0x2dc466402f800a 0x22c40dc80471172)) (q (w 0xfb41bd824f11ea 0x6c476800711e2 0x8c00f87830872 0x10bc18a4033805e) (w 0x1d1c45c817d17de 0x261c02786730caa 0xdc5e38a7f11ea 0x1884352801f0872))) (q (q (w 0xb8c3a2800711e2 0x8c29780051186 0x23b42af803311a2 0x6e42bc802f0036) (w 0x23d201bc01b11da 0x21bc4fe8ded03da 0x5dc3de87c7122e 0x1e0c158839d03de)) (q (w 0x14bc3a28621003e 0x6c4768023005e 0x1c47888c30446 0x1401988d104ee) (w 0x7c01b88b0803f 0xafc4158288803f 0x2aec021846b0626 0xcfc3ad806f015e)))) (q (q (q (w 0x236405f8035000a 0x88c55e4023803e 0x3ec45948864805f 0x11a423282d3077e) (w 0x19d439f80bf0eb6 0x3ada019c00711e2 0xd401988e30eb6 0x23b400f88d9017e)) (q (w 0x3df479c88ef0036 0x14461802301ce 0x2019c00711e2 0x964129801103e2) (w 0x2ca43f287bf109a 0x11a423282d3077e 0x48401988f50ea6 0x7c46c80bf006a))) (q (q (w 0x39c7be82230c42 0x23c400288c30046 0x1cfc6c34001800e 0x3adc169848311c6) (w 0xc941df89ef08d6 0x1f943f489a910d2 0x23bc00083f31af2 0x6c4768f7d1e72)) (q (w 0x7c46c80bf006a 0x230c310802301ce 0x600388f1000a 0x19d40ef855d14e5) (w 0x34bc47a81a50e7e 0xfcc20c841b1172 0x2f72008c00711e2 0xbbc697852f036e))))) (q (q (q (q (w 0x2c142ae89b105a6 0x1d6c53984691c3a 0x7c46c80bf006a 0x1c8400288c30c42) (w 0x19d400d88ed0e7e 0x440b1800711e2 0x23642bc800111a2 0xce00d88ed003e)) (q (w 0x2344019841f11e9 0x236405f80350002 0xfcc0164001803e 0x1c843d481c911a2) (w 0x44798765082a 0x7c46c80bf006a 0x9ac17e846a8003 0xb63b2821d023a))) (q (q (w 0xfcc3de89171af1 0xf4c032846504b2 0xb4c18382fd112a 0x3df44f182230c46) (w 0x1d9451c88d1005a 0x1c47888f3014e 0x2fc01a80051186 0x4458801f11b2)) (q (w 0x236405f89e2805b 0xce00088b1003e 0x2254437806514c9 0x22e44718c211706) (w 0xbc477840f1d6e 0x23b439f8675002e 0x7c46c80bf0036 0xb431080011162)))) (q (q (q (w 0x1c47888c30446 0xcc16980051efa 0x5c62088f4802f 0x22c400f88d9017e) (w 0x7c46c875b0002 0xbe37182cc802f 0x26c469783f3112d 0x343c1c4846505a6)) (q (w 0x19d43ad83e713c6 0x23b4371802f11ea 0x236405f80350036 0x1a9400088b1003e) (w 0x14461802d0c42 0x8a000c00711e2 0x600088d1002e 0xd9a002c07f11a1))) (q (q (w 0x10943994017807a 0x1c4c77c8314803f 0xb636f82408047 0x3b62017c757184d) (w 0x39479740338aa2 0xde1ff8c98806b 0x1fcc05e403998ca 0x272441c8e328087)) (q (w 0x243c5918220808f 0x157c07280cc809f 0x11dc27b84d280b3 0x1962ba85870b02) (w 0x2ea03ac01b1149 0x3e03a8761001e 0x1d8402085670f0e 0x167c29e40758946))))))) (q (q (q (q (q (q (w 0x103c033891880ef 0xebc24188c30092 0x238c2b18abb0ec2 0x1400388f100ea) (w 0x2e04458819f068a 0x10cc45c801b114a 0x21ca03dc00f0302 0x7a40f7889500c6)) (q (w 0x230c36c83930442 0x1ac23a861b02be 0x14458807b11de 0x23c42198b811172) (w 0x238c2b180070302 0x3c55d801b114a 0x3e1a2876100ea 0x3d1436c804f0f39))) (q (q (w 0x11d430d80df02be 0x345404188f2809f 0x1c7c36888f50caa 0x22c42c582c712da) (w 0x4041b983b7009e 0x23c400788d907fa 0x261c732404f800e 0x1d61f983ff11ea)) (q (w 0x25b403dc15f1161 0x1ea03fc61b0df6 0x1c478861b1a0e 0x24a443d87c280f7) (w 0x345411088f303de 0x23d403d86d10db2 0x13c45c807500fe 0x23c430d800f11b2)))) (q (q (q (w 0x393a027c007076e 0x13c4528e45065e 0xcc2027c3b711de 0x1d648784751c76) (w 0x5d2027c759009d 0xa0447a86770e82 0x24b448b89c91262 0x2c6414d85750f36)) (q (w 0x37c23a81b306e6 0x26ec32b86590caa 0x20600388f10c36 0x4b402e80db03fd) (w 0x20441487a50c66 0x23c430d81b306e6 0x20606f8475000e 0x2c6402e857d094d))) (q (q (w 0x27245248827025a 0x212441f88470f4a 0x21e06f84750c36 0xbb43268ef304e5) (w 0x20432a81ef11e6 0x186c04389bb0f86 0x1c3ac83b711e2 0x6cc1b982490b5e)) (q (w 0x229418a800f11b2 0xac413688ef1162 0x13e0078015009e 0x22c201fc741007d) (w 0x288c48985751b56 0x168462783bf1416 0x23d44c388b900fe 0x23cc452803f1d2a))))) (q (q (q (q (w 0x23c43ac800f002a 0x16f4505403f800e 0x23d44c38b630b42 0x166c269407f8eb2) (w 0x74c01985491c1e 0xd41d4889505da 0x1f943ce84ff10b2 0x3a5445c819b07ba)) (q (w 0xdac23a8c5303f6 0x22c2019c0e50c36 0x15d42c5855b1cfa 0x229423a80e50066) (w 0x23c401f8e450c9a 0xdac47780070eb2 0xce027800f11b2 0x562b180151149))) (q (q (w 0x2292019c00f0066 0xcc461803f80d6 0x1a5434f401b8036 0x2d3c37384250d36) (w 0x3e643bb864e8103 0x3f041af408786fa 0x23bc30e81548113 0x18407f80728123)) (q (w 0x2a62039c561037a 0x85c14b83b502d6 0x1c0ae8333004e 0x9e0f2875b1576) (w 0x236401380a311a1 0x1cc1b4837d1d7a 0x9e090824911de 0x2aec152875b0529)))) (q (q (q (w 0x1ce12780070dc6 0xdf475e88d111b2 0x26612483690146 0x22039ce4b00e5) (w 0xdd42c580cb1c5a 0x17b42b687190e3e 0x7e418583f10c8a 0xb5c107824f046a)) (q (w 0x108c1b0409b9c96 0x23b458f88b901ee 0x7e4107809b0eb2 0x23d433a824f05ae) (w 0x1b8c60e88f307da 0x26e00388f11c96 0x15742b08b2111d9 0x6cc06f80fd118e))) (q (q (w 0xac418a88b10636 0x1d04171809b077e 0x23d4479807311b2 0x1b8c72583ed183a) (w 0x26604c81210492 0x230c47a86470759 0xd341a5822307fe 0x37c7a2879b122e)) (q (w 0x225204dc56106e6 0xbb475088f30f02 0xd1c461820b1a42 0xdcc136821b0446) (w 0x236404d85790ac2 0x229415888b11576 0x26e00388f10002 0x6fc1b983bf13cd)))))) (q (q (q (q (q (w 0x3ed43de40a18e86 0x1472057c3ff02ee 0x12e42c886930162 0x2d5c26988b9095e) (w 0xa2423f84d70eaa 0x124c2ba86d10dfa 0x1d5c0178ad517ae 0x83c05788f30056)) (q (w 0xdcc00388f103de 0x445281bf0ac2 0x2be124874307fe 0x1d5c2f886d70e31) (w 0x284058c65f0c7e 0x341468e40b380be 0xd1422b829f11de 0x2de3ac82490872))) (q (q (w 0xbc2de853b0045 0x2e632f80b10c7e 0x2ee38a80230b79 0x2d2400184891f41) (w 0x1c5c2e88665197a 0x1bc4368854b000e 0xe3ac864b0ace 0x21541698cb90991)) (q (w 0x8ec2ff87cd198e 0x12fc05d848b0a26 0x1bc436a80030b7a 0x238c32585670a96) (w 0x2dc05c801b0122 0x22941b9800711e2 0x2463ac82490002 0x188433a874100e1)))) (q (q (q (w 0x1c600388f111e6 0x152c3538b5f1945 0x225432585671a7a 0xb4c170805111c6) (w 0x23c4129825717a2 0x44528373000e 0x2e60f787570492 0x18fc325801b11c5)) (q (w 0x12fc56587bc8177 0x2ec04880030172 0x1874111800f11b2 0x159c00388f111de) (w 0xe00d88e30a96 0x27541788bd71e91 0x2dc048853b0046 0xc32f802f0b7a))) (q (q (w 0x1d5c000872107fe 0x92400788d90176 0x8e00388f10446 0x114445c83fd0005) (w 0x1d5c01188f500fe 0x2252001c00f11b2 0x1f7c3d18035060a 0xebc00a810d1226)) (q (w 0x10425180330cbe 0x23641b980031186 0x4452800f0176 0x1e7475240038eae) (w 0xefc2c58b291162 0x238c015802f00ce 0x15742b380e5030e 0x4452830b0de2))))) (q (q (q (q (w 0x12446186e30eae 0x234405288d91a7e 0x192c06840158006 0x34fc46180150c7e) (w 0x4452800311a2 0x192c0c382388007 0x92400188ed0c7e 0xfa00ac001114a)) (q (w 0x2292011c5df0002 0xa7a01ac00101ca 0xfe37886f90dc6 0x1bf4179853709a5) (w 0x1264d5871b1dda 0x134c27b8ecb0b91 0x225402485750b0a 0x238c4d5855d19c2))) (q (q (w 0x92400a803f006a 0x22c401187570872 0x6fc1be83bf0792 0xc4768001114a) (w 0x22941be803506fe 0x27541aa40238002 0x1c27e80b10926 0x8c47740498eae)) (q (w 0x92400a83bf0092 0x38402d8ee68047 0x1d0c4b288f480b7 0x20e477b82bb0caa) (w 0x1f7c42287a3104e 0x1c478832b0fba 0xdf400188ed037e 0x10e401f855d114a)))) (q (q (q (w 0x352c01180010eae 0x92400a804911de 0x4452857501ca 0x193c112877680ff) (w 0x179442487fb0f8e 0x1c7c47a86550e86 0x187402d807f1292 0x23c402488ef1a96)) (q (w 0xc47681bf000e 0xfc2ae88a506fa 0x1d5c21c8249002a 0x21a024c0230002) (w 0x1fcc77380530e86 0xcac3ef87a31352 0x91202dc1bf06fa 0xc5c61e836708da))) (q (q (w 0xa7c51182891162 0x261c4df8eef02fa 0x2a14353805b11ea 0x238c093854f01fa) (w 0x19c3d18827112a 0xcac77387df00c2 0xc47681bf000e 0xfc2ae88a506fa)) (q (w 0x1d5c21c8249002a 0xd402480230002 0x20a43f083248093 0x17dc2ba846d0ab6) (w 0x7bc6a5865f005e 0x157401180350092 0x92421c8757007e 0x5400088a506fa)))))))) (q (q (q (q (q (q (q (w 0x2cc1eb88f48047 0x17c436986f10ada 0x445282390cbe 0x88c124800311da) (w 0x1d5c011830b11a2 0xbe00388f1002a 0xf5c47a80a1015d 0x23b400088a50472)) (q (w 0xc2c46882230006 0x23c400a87570046 0x347200ac02f000e 0xbc00a802b0556) (w 0x445280230472 0x2db200ac00311da 0x49c7c7805d16f2 0x8e3d18839025a))) (q (q (w 0x3d9c47a8743006d 0x245c3f982811172 0xc47687d71352 0x230c69f88d106e6) (w 0xbe00088a5002a 0x134c14485370ad9 0x199433386f105da 0x1c7c36886fd0dfe)) (q (w 0xc3ab80010e36 0xd600a88c30c9a 0x1f8449882af0ae1 0x20a441088250fda) (w 0xffc48f81030f1a 0x13dc7b388f50e86 0x22c42c6858509a6 0xf241e083c71172)))) (q (q (q (w 0x23c40df80e51d2a 0x34fc4688373000e 0x22942b080151186 0x15d400188ed0002) (w 0x17a201bc3bf006a 0x20945f3884508f2 0x164c2b08b8f16f2 0x21142f4403f8206)) (q (w 0x126149847b104a 0x1954024803f0139 0xffc5ab871903de 0x1b441b880d90e86) (w 0xedc16a83970a82 0x19340df8757006e 0x544618d3f11a2 0x23b400088a50ac2))) (q (q (w 0xefc01a85750006 0x325c76a84d2806f 0x2b5401586d70dfa 0x1d5c1df803711de) (w 0x15b2015c0151186 0x1bc42f784d308fe 0x1b4436b86fd192e 0xde32f864d0eae)) (q (w 0x190c36982691a29 0x13ac2728dfd0bde 0xfe32f864d0eae 0x59c61e800d08f9) (w 0x128c3c28827025a 0x15b43ef879d0206 0x1bc44898b291a4a 0x15841b981bf05aa))))) (q (q (q (q (w 0x11b401c400d81be 0x1b4c4c385ef0e86 0x22941b988ed001a 0x2742006c5df0002) (w 0xfc00688b1192a 0x197c01b8b590aea 0x193400187570002 0x544618d3f11a2)) (q (w 0xffc6a3400d8056 0x23d416a8743006f 0x3ab438c89650da2 0x445281bf0eae) (w 0x2344326800311da 0xac00a88c31a7e 0x1e7441385c8807f 0x3944898b290fbe))) (q (q (w 0x2424b856c8093 0x8fc1dd86f9198e 0x1241db82d5072e 0x134c27b803f0e2a) (w 0x6fc3ab858d0b0a 0x34fc46883730c9a 0x22942b080151186 0xac00188ed0002)) (q (w 0xfe2ba800d11de 0x12626684d10b1d 0x2f0c23c847b0ef9 0x1d0c1ff803916ae) (w 0x37c2b08373037e 0x25c6f7843e8073 0xa4c3bb806d016a 0x1e14413812d02ce)))) (q (q (q (w 0x1fcc3ce81030946 0x2ca4692856d0fbe 0x23d41d689511226 0xfc45880df0072) (w 0xdcc32681bf0aea 0x544618d3f11a2 0x23b400088a50ac2 0x34477802b0006)) (q (w 0xbc2d184d2807f 0x3a5448986651172 0x23d41d6892d005a 0x234432685790072) (w 0x158400a88c31a7e 0xc4768001114a 0xfc00688ef0056 0x23d44c38c4c801b))) (q (q (w 0x3a5445c87571dda 0xd400688b10562 0x44528561007e 0x34fc468800311da) (w 0x46a017c0151186 0xac4072802f0e86 0xfc01a800d1162 0x230c69f88d10056)) (q (w 0x445281bf002a 0x2342006c00311da 0x15b472c4015804a 0x445280290006) (w 0x3446c80a70946 0x347403540038d4a 0x29c25180031186 0x1a9400688d90052)))))) (q (q (q (q (q (w 0x2342001c001114a 0x1ac53987870246 0x445288e30ada 0x3ca2006c75b1186) (w 0x1bc73983f31a5e 0x88c012839702d6 0x1cfc36886e311a2 0x191424186f3137e)) (q (w 0x23cc3108001114a 0x1d6c00388f10006 0x2fc5c088ed07ce 0x30a437f8d0c8053) (w 0xa4013889503ba 0x4452858d001a 0xf9c3ad88c30006 0x3605f8b8111da))) (q (q (w 0x22e42ae85350355 0x7740e386f5112a 0x1c6c70a88f50da2 0x2e04476800d127e) (w 0x229400388f107ce 0x1d6c00188f30002 0x15e45e3400d817e 0x6d431082e50a6a)) (q (w 0xa62ae873f0cea 0x34bc015c5791809 0x15740148895152e 0x1b4433a873f0dea) (w 0x23c449f871b11ea 0x1d6c00188f3000e 0x445281b5017e 0x15740da802a8053)))) (q (q (q (w 0x744234402b8e7e 0x2d0c35a402f9666 0x225417285351d76 0xac697841d005e) (w 0x23d42ae86750e7e 0x229436886fb0dea 0xc47986210002 0x2fc3ad800711e2)) (q (w 0x3aec5a18b90806b 0x34bc015403f85ca 0x157401f8895005e 0x30c4688a731baa) (w 0x188447a86750e7e 0x1c478800311e6 0x445280bf0eb6 0x191437288e28057))) (q (q (w 0xfe05f8001114a 0x16a402ec18911a1 0xfc4778195082e 0xb45b58eb50592) (w 0xac4df86df1212 0x3af401a87170caa 0x2aec1ea879f1f86 0x23c4476802907ca)) (q (w 0xc00088a5000e 0x22c405f875b1186 0x2944684029801a 0x1914471400f801e) (w 0x4b479b806711de 0x1bd43ef855d0f46 0x3f0c01281170de6 0x4452800711e2))))) (q (q (q (q (w 0x103c0ef4025817e 0xae39088b91a5e 0xb4444a82e51c51 0x120c33a873f0056) (w 0x2aec3c3805f0aba 0x230c31080a3004a 0x1c478800311e6 0x23b40da80bf0eb6)) (q (w 0x4452800d1162 0x9600780290aea 0x23d43d2883d1481 0x238c03386e5025a) (w 0x1cc3228fc31d7a 0x6d4461800311e6 0x229400688b111da 0x3c01485750002))) (q (q (w 0x1d6c05f86e30de6 0x944688a730aba 0x19d439f8da08057 0x34e45b888f51a5e) (w 0x9c44a80111d8e 0x2344371802b0092 0xa40da8575004a 0x34458800f11da)) (q (w 0x1c478875b017e 0xc4798001114a 0x2c596400d9186 0x2be41f9835d01ee) (w 0x87c32b87d117ca 0x367c54788b90436 0x19d458f82f902de 0x6fc3a2837d05c6)))) (q (q (q (w 0x13dc7658b8e8017 0x25244588575144a 0x2e9c1df83c900a6 0x157407180e5137a) (w 0x352c00588f5194e 0x23c431088ef0472 0x230c1be82e3000e 0x6fc00188f30e8a)) (q (w 0x3446c8001114a 0x16442ba802c8017 0x14bc3398bdd178e 0x19142ae88e300ae) (w 0x23c431089bf194e 0x230c1be82e3000e 0x6fc00188f30e8a 0x3446c8001114a))) (q (q (w 0x3d941f540118016 0x1e943e38b41025a 0x19c7a187230ff6 0xdf417185650a5e) (w 0x21ba012c1bf0e8a 0xb8c6448bdd0322 0x7c402d40278e8a 0x200c57c8dbd0cfa)) (q (w 0x15dc01385250b62 0x1d141be82e30c42 0x9e0728675037e 0x1fd44ab8a530025) (w 0x4e60280bd0fe6 0x9c5e3852d0a4a 0x28dc2ae809901ca 0x2c7c45c802511c6))))))) (q (q (q (q (q (q (w 0x2c00888f50cea 0xb8c00388f10c42 0x1d1437188c306fa 0x22940df800311e6) (w 0x2e00688d90002 0x6fc3a280e50025 0x18845e3852d0a4a 0x1d14461837d05c6)) (q (w 0x236400088a5037e 0xc4798675001a 0x230c013800711e2 0x3446c8001114a) (w 0x1c478800311e6 0x4600088a50ac2 0x4e00085611149 0x22c44a48eb51449))) (q (q (w 0x111c6b083bf07e6 0x21bc3fd87e11682 0x1d14461837d05c6 0x22940df800311e6) (w 0x1d1c00688d90002 0x9e4f88b40804b 0xa63a38965077e 0x19ac1a885dd0db9)) (q (w 0x1ac4339801f02fa 0x39401280290caa 0x4447a86fb0e8e 0x1d140df800b1c96) (w 0xb8c00388f10c42 0x23641be800311e6 0x230c00088a5001a 0x19ac040400b8dc6)))) (q (q (q (w 0x61c07c80290b7a 0xdf400188f3032e 0x1b8c461800d11b2 0x39400588ed0eb2) (w 0x1dfa008c001114a 0x21bc47787a50e0e 0x44528aeb1e02 0x7e00388f10cea)) (q (w 0x2294072837d004d 0x1c1c47140258002 0x7c4778563004f 0x9408686551e02) (w 0x39400888f50cea 0x23cc171800711e2 0x3446c837d0006 0x1b8c4618001114a))) (q (q (w 0x4600588ed0eb2 0xfc42b380990ca5 0x445280070616 0x23b43ac88c30006) (w 0x65c0c3401f8016 0x23b40018001114a 0x2e7a012c01f0016 0x158c1e484dd07e6)) (q (w 0x16f447188b11d6a 0x3e438385750b16 0x1d0447a80250bbe 0xc47982e30022) (w 0x229400688d906fa 0x1d6437188c30002 0x4600f800b11da 0x2a42ea8c1b19b1))))) (q (q (q (q (w 0x5c04940258852 0x304062802104c6 0x27c2a38d5109ea 0x942cd84d30cd2) (w 0x1c1c78c80a90852 0x1dc3718003000e 0x22e40d988b10b16 0x22940dd88950352)) (q (w 0x67400688d90002 0x2c47687590022 0x159c0108486802f 0x2b42a3865509ea) (w 0x6542698a8f013e 0x1dc00b88ef1a96 0x2e1c47a86750e82 0x225445888b90b16))) (q (q (w 0x6740dd81b30352 0x23b43ac801f0022 0x229400388f10016 0x3446c82e30002) (w 0x2e00188f31186 0x22e400281a903ed 0xb407c85a111de 0x23d400088a506fa)) (q (w 0x230c0018071130e 0x2c468800d11b2 0x394c1a780268023 0x23cc1718431000a) (w 0x1a6c18a8eb507e6 0x261c2c386150e62 0x1c447a86fb0e8e 0xc00388f10446)))) (q (q (q (w 0x162c458812f0b7a 0xdf400588d10022 0x4452800d11b2 0x9fc47740179186) (w 0xfcc33980170766 0x22c475a812f0e62 0x161c2c585bd0c2a 0x4452837d0022)) (q (w 0x23d43a386fb130e 0xc00388f100e2 0x234400688d91186 0x27e44eb40118016) (w 0x22944778239153a 0x1d1c37d88f30002 0x23c4111807111ea 0x23644618003000e))) (q (q (w 0x23b400588d1001a 0x5c459f40178022 0x7e29780671b1a 0x4c379864511c6) (w 0x188400088a5053e 0x23d43a3898705c6 0x1c478822300e2 0x1d1400588d11186)) (q (w 0xc479801111da 0x4e00b800d11b2 0x1d141718565003d 0x11fc15585f6803f) (w 0x289c26980690cd2 0x19143798eb51856 0xc5475540218e8e 0x1d1c010842f084e)))))) (q (q (q (q (q (w 0x22e40028c028043 0x4c00f88e30042 0x23b43a281bf002e 0x1c447a89870022) (w 0xdf400588d10446 0x188400688d905c6 0x229400388f11186 0x2e00188f30002)) (q (w 0x1a42698f0904a1 0x30ac5138283050e 0x1bec0038c731d6a 0x3e8a006c7470dbe) (w 0xfcc2138d470cd6 0x29f2006c747001a 0x195433c822705b2 0xf041e3808d14ee))) (q (q (w 0x12c6a38b791162 0x39430c819b123e 0x3a5445c800d11de 0x1d140df89510aba) (w 0x128c02088ed11e6 0x2fc46c865b11a2 0x44528003075a 0x1bcc1b4800711e2)) (q (w 0x1d1c36f800b0ca2 0x29dc5bc83008023 0x19cc034816f077e 0xfec75a87331856) (w 0x66c00883f307ea 0x22e400688ef0c32 0x23643a281bf1d2a 0x2fc2ae88d101ca)))) (q (q (q (w 0xeb432d88ed06d2 0x194402086f312a2 0x229400388f10946 0x2c00188f30002) (w 0x363a386df0df6 0x94443b86550119 0x4621c8745037e 0xdbc19287d9020d)) (q (w 0x3f0c02e8001114a 0xbc52788951162 0x14bc00888d9017e 0x229451588ed0aca) (w 0x34471861f0002 0xa1c14188f311e2 0x1ccc16482c30ce6 0x16440038c730df6))) (q (q (w 0xc6158069077e 0x463a386df1d6a 0x405f800f1cd5 0xfe200bc00d0027) (w 0x28840698009081a 0x24b46ae838f15e6 0x9441fe8a2511a2 0x4445c801711b2)) (q (w 0xa1c16182c900d2 0x3ad43998c2b0506 0x400383f318e6 0x1b7c37d800b0006) (w 0x3f40d340178e8e 0x3146ae889508ea 0x16a400d85c711a2 0x23bc0ca8f0b054e))))) (q (q (q (q (w 0x229437a8e970aba 0x238c30f800b0002 0x22e447988f1001a 0x33741418c2b1d6a) (w 0x1b7c37d87330586 0xc0038c730e8e 0x3e400d401f925a 0x2fe4010c74511da)) (q (w 0x7c1c788d1000a 0x1a412883bf144a 0x3ad46158283050e 0xc479800718e6) (w 0x238c3a386df0016 0xde421c8017001a 0x445288b90352 0x2fe45128020803f))) (q (q (w 0x23cc03483bf07b2 0x3447186df0006 0x22e40d48379002e 0x10c400088a5000a) (w 0x864688439003e 0x159429787450b7d 0x1644010859d11da 0x34471800311e6)) (q (w 0x1fac41c88b90352 0x229400b800518ba 0x22c2010c8d10002 0x2b34476858b1ac2) (w 0x20e4010802d0aea 0x31743f287eb1352 0xc47988d1000a 0xde400b800d11c6)))) (q (q (q (w 0x2252010c001114a 0xa644048c2f0546 0xf240af894f08ea 0x187c2c585cd1162) (w 0x23cc478800d11c6 0x109400088a506f2 0x15142ae8e9111de 0x842158cdb0016)) (q (w 0x1cc42868cdd003e 0xc36f8c01099a 0x9637d80070e8e 0x92013c00117f5) (w 0x10ac66d80270b86 0x2c00f80210a8a 0x1f7a00fc7470df6 0x158c489846d05be))) (q (q (w 0x81c7e1810d0bee 0x6c2c586470cd6 0x238c0058001114a 0x10b44688427001a) (w 0x1d1c2178cdb0aea 0x6e37d801f0022 0xf043f684ff0429 0x6fc566862d107a)) (q (w 0x6c47685650e8a 0x234466d828b0aea 0x44216842f084e 0x1c4788379003e) (w 0xc4798001114a 0x3447187470df6 0x4c46c4011802e 0x15b2008c00d0022))))))))) (q (q (q (q (q (q (q (w 0xfb474b88d10066 0x238c00883b70dea 0x436f8747001a 0x6fc7db400d8016) (w 0x238c2b6875f11b2 0xc479800711e2 0x2c1db800d11ea 0x445288ed0ac2)) (q (w 0xc5416282788023 0x22c1d3832f1ea6 0x23641b98781112a 0x4432882430de6) (w 0x23b45fd856111a2 0xc4798001114a 0xfcc2ba800b076e 0x1b8c12786dc8023))) (q (q (w 0xebc2ee803311a2 0x1c0088e250082 0x23ba008c00b076e 0x389402083af0106) (w 0x4e1db800711e2 0xe4050809b11dd 0x23b45fd857911a2 0x23cc00088a50026)) (q (w 0xedc00688f50006 0x195445883bf0016 0x1c5c38d82c711b2 0x461f98011067a) (w 0x1aac17d89ed15d9 0xad415881ef0846 0x21fc48780750f86 0xcc46c88d11252)))) (q (q (q (w 0x1574471856d001e 0x1bd430b865111de 0x4436882d51d2e 0x400388f107e6) (w 0x3447a800311e6 0x112008c00b076e 0x93c1af823104be 0x4e1db865b0dc6)) (q (w 0x1574471804f0ad9 0xb5474b86f50ca2 0x4c46883b70002 0xdc200bc00b0022) (w 0x23a00dc32f0416 0xac446c88b10e82 0x5c00d83bf1576 0x23d433a8001114a))) (q (q (w 0x23c400188f3001a 0x4c46883b7000e 0x3da008c00b0022 0x234445c81d503f2) (w 0x4e1f983ff080a 0x754004811515d9 0x1f3c3db4017866a 0x60c15985030456)) (q (w 0x21a41b187d301fa 0x220c10d803b0f62 0x2ef44c486ad110e 0x5c21188b91a5e) (w 0xd4c47782030c32 0xe0412782eb03f2 0x19d412488d10dc6 0xedc00388f111e6))))) (q (q (q (q (w 0x4c00088a5037e 0x221c393401b91ea 0x23cc33a834b0fda 0x23d4009800711e2) (w 0x1d64476801b06e6 0xc005800d0e7a 0x1d6c46c8001114a 0x3dc444a401f8022)) (q (w 0x1fec4278e4115de 0x15840118e328043 0x122c78b80ef1162 0x17f457788950436) (w 0x1fec42788391c82 0x19d44438881110a 0x186406c8373037e 0x8e33a872711e6))) (q (q (w 0xc4474384bb0909 0xdc41968a1f0be6 0xedc323820b074e 0x22940098022804b) (w 0x23cc00388f10002 0x220411980208047 0x7cc4938009110e 0xf7c11e82350412)) (q (w 0x1401288ef0046 0x6c1a2801f01fa 0x229400388f10026 0x23d400188f30002) (w 0x1cf400583b7001a 0x1d64476875b11b2 0x25ac49340138022 0x1b7200dc3ff020a)))) (q (q (q (w 0x177400d88d10dc6 0x1c478820b04aa 0x445288d911ea 0x234200fc8b1077e) (w 0x19d417d8021811e 0x4452800711e2 0x108c01e8aec8047 0x8c400b831b0112)) (q (w 0x5e12e83b70dc6 0x2294003801b11e1 0xefc15888b10002 0x1cf43ad88d90026) (w 0x23cc00688f50022 0x74044401b8006 0x23443718231002e 0x7c011825d0036))) (q (q (w 0xad418a82b11162 0x236400983bf0e16 0xedc008873d0eb6 0x2c00188f30002) (w 0x2f2008c00d11ea 0x4e3fc883d1f1e 0x1e6c3d187a51dc2 0xde467e80fd024e)) (q (w 0x5e2b280dd037e 0x9f42388be50b7d 0x214c3fd890f1072 0x23bc2fe8855109a) (w 0x9c413d821b0c8e 0x187c0df83790cea 0x22942b2800711e2 0x4a00dc52f0002)))))) (q (q (q (q (q (w 0xd9409687a30f4a 0x5c17b801b00a2 0x15942978a5b112a 0x6fc1bc800711e2) (w 0x3741df85591172 0x4e1c78001114a 0x2ca4602857b0085 0x26342ae85791166)) (q (w 0xde400388f10cea 0x445280dd037e 0x5c14e80128037 0x1c478801b11c6) (w 0x156445c8001114a 0x44528021077e 0x1c47888f30cea 0xdc47a4013877e))) (q (q (w 0x22940df8011001a 0x3943dd40178002 0x19444c68d430aba 0x4452801106f2) (w 0xc0200ec00b071e 0x74471856501ca 0x8c470c80fd01ee 0x288c00b88d1071e)) (q (w 0x156445c80131162 0x44528379037e 0x3447a800b0006 0x352009c3bf0022) (w 0x2364008879d1352 0xba00bc0010026 0x3f40c28005083a 0x5c0838127112a)))) (q (q (q (w 0xf9405f875b0016 0x447e1879f07aa 0x23641f388b1036a 0x445285650026) (w 0x8647c08a20800b 0x1440318271112a 0x17843574017914a 0x20344348329095a)) (q (w 0x4943ce87a11352 0x3a4407e88ef002e 0xdbc46881850462 0x187c2b2852f000a) (w 0x23cc00688f50cea 0xefc00388f10006 0x1e7c1f280bf0eb6 0x3f0c00583d512f6))) (q (q (w 0xf9c45881b50022 0x4452801311b2 0x1bcc32d8014800b 0x1400ac8e30ca2) (w 0x4c46c875b017e 0x440058001114a 0x1ee415c8284800b 0x17f45778ba10076)) (q (w 0x253c3f9884d10fe 0x234474888ef02de 0x236400c861f06f2 0x23b43ac800f0082) (w 0x92400088a5000a 0x3447a86750016 0x1c478800311e6 0x23b2002c3bf0022))))) (q (q (q (q (w 0x1d0439f88d9001e 0x3447a800311e6 0x1abc4e38a408027 0x1e843d28869107a) (w 0x2fec00540178a5e 0x7600780010eb6 0x22540da8017020d 0x22e41748a971162)) (q (w 0x74468836f01da 0x4452861f0aca 0x3447a86750016 0x1c478800311e6) (w 0x1d6c00980050022 0x5400788ed017e 0x4452875b017e 0x4aa007c0110016))) (q (q (w 0x6fc09483ff06f2 0x4452804111da 0x23b42b0800711e2 0x236400088a50082) (w 0x23d40088013001e 0xc479800b001a 0x2f9443187d2802b 0x32043dc86ad1f6a)) (q (w 0x5e1e086190cea 0x19d43f880470ff1 0x3cb400b401d8c32 0x1014084401786f2) (w 0x9f43bc8031002e 0x42200bc1bf06f2 0x9f43bc801718f6 0x3ebc0968031003a)))) (q (q (q (w 0x19d430c816f0332 0x5e07281bf06f2 0x2403e80cf06c1 0x22540428deb01ee) (w 0xfcc16988b91162 0x11242ac801b1b8e 0x6fc32883790886 0x5c477838f0dc6)) (q (w 0x238c468898d0aba 0x236402088ed002a 0x23d40088013001e 0x23cc0058249001a) (w 0x23c400088a50006 0x21d44174009800e 0x301429c80ab0b22 0x8c45678575144a))) (q (q (w 0xe3c371865118a2 0x714045898d0aba 0x81c17b827a8037 0x74211801a803b) (w 0x6e328838f0116 0x323416c8d891671 0x22e46978405163e 0x377c2df401d91ea)) (q (w 0x136c645401f980a 0x132c5ba89b5106e 0x217400f8593017a 0xb9c70d84031b12) (w 0x7400d88950a6a 0x241e483c71162 0x3940df83790cea 0x26342ae801711de))))))) (q (q (q (q (w 0x23b400a88e311a2 0x4c00788d90082 0x92400688f50022 0x229400188f30016) (w 0x2600388f10002 0x4b4018831d168d 0x26a45298bbd1f5e 0x1fc43f987f51262)) (q (w 0x26342ae80e50012 0x23b40df801511a2 0x1c47888e30082 0x23d4005800311e6) (w 0x3c46c8379001a 0x2600088a50022 0x1642b68d3b11dd 0x23442d784a306f2))) (q (q (w 0x23c400088a5009a 0x3447a800b000e 0x2364009800311e6 0x560048011001e) (w 0x4343d7809502cd 0x1c3445888290192 0x162c03285cb0b9a 0x3a8402a80510aea)) (q (w 0x39409a8063112a 0x187c46c83790aba 0x151403d86ff08ea 0x1d6474888ef000a) (w 0x5400c88d111da 0x2294008800d11ea 0x2400780130002 0xc479800711e2)))) (q (q (q (w 0x1e42fe40178016 0x2134432887f1b9a 0x5c38f83dd0caa 0x14124813500aa) (w 0x5bc2ae861f06f2 0x11d4072867511b2 0x1d6474888ef0a8a 0x64468800b11da)) (q (w 0x4400688f5002a 0x3c0098001114a 0x23cc00388f10012 0x139c60640178006) (w 0x1c7c26982a71546 0x22e4750858b00ee 0x6cc0d488951162 0x1bfc00b819d0376))) (q (w 0x3a44477807b0dfa 0x23b400c875911a2 0x3c46c8009002a 0x23d40088013000a) (w 0xc479800b001a 0x1c4788001114a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h41 h42 h62 h107 h122 h124
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u41 Z2917 41) 57)
  have u59 := (R u57 (R u41 Z2921 41) 57)
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have u43 := (R u57 (R u42 (R u41 Z2067 41) 42) 57)
  have u45 := (R u57 (R u42 (R u41 Z2070 41) 42) 57)
  have u9 := (R u57 (R u42 (R u41 Z2074 41) 42) 57)
  have u17 := (R (R Z3997 u43 43) u107 107)
  have u81 := (R (R Z3998 u43 43) u107 107)
  have u97 := (R (R Z4084 u43 43) u107 107)
  have u53 := (R (R Z4127 u43 43) u107 107)
  have u117 := (R (R Z4128 u43 43) u107 107)
  have u126 := (R (R (R Z4131 u43 43) u62 62) u107 107)
  have good : Claims4 f s1797628 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3644,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,(R Z906 u17 17),Z1561,(R Z2619 u59 59)⟩,⟨⟨Z181,Z3883,Z181,Z181⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1754,Z2824⟩,⟨⟨Z518,Z4164,Z518,Z518⟩,Z1225,(R u37 Z1970 37),(R u121 Z3143 121)⟩,⟨Z743,Z1422,(R u126 Z2358 126),Z3333⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,Z944,Z1589,Z2654⟩,⟨⟨(R Z296 u69 69),Z3925,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1109 85),(R (R Z1817 u97 97) u107 107),(R Z2856 u117 117)⟩,⟨Z565,(R Z1309 u25 25),Z2016,Z3211⟩,⟨Z779,(R u124 Z1438 124),Z2418,Z3436⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3776,(R u65 Z118 65),(R u65 Z118 65)⟩,Z982,Z1628,Z2685⟩,⟨⟨Z401,Z4022,Z401,Z401⟩,(R u85 Z1158 85),Z1866,Z2894⟩,⟨Z611,(R Z1339 u122 122),Z2048,Z3273⟩,⟨Z797,Z1501,Z2461,Z3510⟩⟩,⟨⟨⟨Z158,Z3824,Z158,Z158⟩,Z1020,Z1653,Z2791⟩,⟨⟨Z473,Z4078,Z473,Z473⟩,Z1199,(R u37 Z1915 37),(R u124 (R u121 Z3027 121) 124)⟩,⟨(R Z670 u69 69),Z1390,(R u42 Z2236 42),(R u126 Z3306 126)⟩,⟨Z819,(R u126 Z1539 126),Z2560,Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3653,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z923,Z1566,Z2639⟩,⟨⟨Z185,Z3895,Z185,Z185⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z1763 u97 97) u106 106),Z2837⟩,⟨(R (R Z538 u9 9) u43 43),Z1229,(R u101 Z1985 101),(R u126 Z3187 126)⟩,⟨Z757,Z1426,Z2370,Z3341⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,Z956,Z1596,Z2663⟩,⟨⟨Z334,Z3940,Z334,Z334⟩,Z1129,Z1842,Z2869⟩,⟨Z589,(R (R Z1313 u25 25) u58 58),Z2023,(R (R Z3234 u59 59) u61 61)⟩,⟨Z783,Z1447,(R Z2430 u107 107),Z3452⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3783,(R u65 Z128 65),(R u65 Z128 65)⟩,Z989,Z1632,Z2689⟩,⟨⟨Z405,(R (R Z4040 u43 43) u107 107),Z405,Z405⟩,(R u85 Z1168 85),Z1870,Z2907⟩,⟨Z615,(R (R Z1363 u25 25) u59 59),Z2053,(R u126 Z3292 126)⟩,⟨Z807,Z1512,Z2471,Z3517⟩⟩,⟨⟨⟨Z162,Z3829,Z162,Z162⟩,Z1026,Z1657,(R u126 Z2796 126)⟩,⟨⟨(R u42 Z479 42),Z4110,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1213,(R u101 Z1935 101),(R u121 Z3040 121)⟩,⟨Z700,Z1394,(R u124 Z2268 124),Z3317⟩,⟨Z823,Z1543,(R (R Z2566 u49 49) u58 58),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3660,(R u1 Z38 1),(R u1 Z38 1)⟩,Z928,Z1580,Z2644⟩,⟨⟨Z190,Z3903,Z190,Z190⟩,(R u21 Z1081 21),(R (R Z1787 u33 33) u43 43),Z2841⟩,⟨Z544,(R u121 Z1265 121),(R u101 Z1995 101),(R u126 Z3198 126)⟩,⟨Z771,(R u124 Z1430 124),Z2382,Z3397⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R u1 Z90 1),(R u1 Z90 1)⟩,Z967,Z1600,Z2676⟩,⟨⟨Z346,(R (R Z3951 u43 43) u107 107),Z346,Z346⟩,(R u21 Z1140 21),Z1848,Z2881⟩,⟨Z595,Z1319,Z2029,Z3258⟩,⟨Z788,(R u85 Z1481 85),Z2437,Z3467⟩⟩,⟨⟨⟨Z141,Z3789,Z141,Z141⟩,Z1010,Z1636,(R u124 Z2693 124)⟩,⟨⟨(R u65 Z443 65),(R (R Z4055 u43 43) u107 107),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1180,(R u101 Z1895 101),(R u121 Z2935 121)⟩,⟨Z645,Z1368,Z2057,(R u124 Z3296 124)⟩,⟨Z811,Z1527,Z2482,Z3524⟩⟩,⟨⟨⟨Z173,Z3854,Z173,Z173⟩,Z1036,Z1724,(R Z2802 u117 117)⟩,⟨⟨Z496,(R (R Z4126 u43 43) u107 107),Z496,Z496⟩,Z1217,(R u101 Z1939 101),(R u124 (R Z3099 u122 122) 124)⟩,⟨Z719,Z1399,(R u101 Z2317 101),Z3321⟩,⟨Z894,Z1547,(R Z2589 u122 122),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3666,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z934 u81 81),Z1585,Z2648⟩,⟨⟨Z262,Z3917,Z262,Z262⟩,(R u85 Z1104 85),Z1801,Z2851⟩,⟨(R Z560 u107 107),(R u121 Z1277 121),(R u101 Z1999 101),(R u126 (R Z3206 u122 122) 126)⟩,⟨Z775,Z1434,Z2411,Z3428⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,Z971,Z1606,(R u124 Z2681 124)⟩,⟨⟨Z379,(R (R Z3971 u43 43) u107 107),Z379,Z379⟩,(R u21 Z1144 21),Z1855,Z2886⟩,⟨Z604,Z1331,Z2044,Z3262⟩,⟨Z793,(R u85 Z1490 85),Z2457,Z3501⟩⟩,⟨⟨⟨Z154,Z3813,Z154,Z154⟩,Z1014,Z1644,Z2766⟩,⟨⟨Z459,(R (R Z4069 u43 43) u107 107),Z459,Z459⟩,Z1191,(R u37 Z1908 37),(R u121 Z2941 121)⟩,⟨Z651,Z1381,(R u42 Z2135 42),(R u126 (R u124 Z3302 124) 126)⟩,⟨Z815,(R u126 Z1533 126),Z2487,Z3564⟩⟩,⟨⟨⟨Z177,Z3875,Z177,Z177⟩,Z1040,(R u42 Z1729 42),Z2813⟩,⟨⟨(R Z507 u106 106),Z4140,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1221,(R u37 Z1959 37),(R u124 (R Z3104 u122 122) 124)⟩,⟨Z723,Z1406,(R u42 Z2342 42),Z3326⟩,⟨Z899,Z1557,Z2594,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R u65 Z19 65),(R u65 Z19 65)⟩,Z920,Z1562,Z2627⟩,⟨⟨Z182,Z3884,Z182,Z182⟩,(R u85 Z1060 85),(R (R Z1759 u97 97) u106 106),Z2826⟩,⟨Z520,Z1226,(R u37 Z1971 37),(R u121 Z3144 121)⟩,⟨Z749,Z1423,Z2359,Z3335⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R u65 Z67 65),(R u65 Z67 65)⟩,Z945,Z1591,Z2657⟩,⟨⟨(R Z298 u69 69),Z3928,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1110 85),Z1818,(R Z2858 u117 117)⟩,⟨Z574,(R (R Z1310 u25 25) u58 58),Z2017,Z3231⟩,⟨Z780,(R u124 Z1439 124),Z2424,Z3437⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3778,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z983 u81 81),Z1629,Z2686⟩,⟨⟨Z402,(R (R Z4024 u43 43) u107 107),Z402,Z402⟩,(R u85 Z1159 85),Z1867,Z2896⟩,⟨Z612,(R Z1340 u122 122),Z2049,Z3274⟩,⟨Z804,Z1503,Z2462,Z3512⟩⟩,⟨⟨⟨Z159,Z3826,Z159,Z159⟩,Z1021,Z1654,Z2792⟩,⟨⟨(R u42 Z474 42),(R (R Z4104 u43 43) u107 107),(R u42 Z474 42),(R u42 Z474 42)⟩,Z1200,(R u101 Z1932 101),(R u124 (R u121 Z3029 121) 124)⟩,⟨Z671,Z1391,(R u42 Z2238 42),(R u124 Z3307 124)⟩,⟨Z820,Z1540,(R (R Z2562 u49 49) u58 58),Z3572⟩⟩⟩,⟨⟨⟨⟨Z35,Z3654,Z35,Z35⟩,Z924,Z1570,Z2641⟩,⟨⟨Z186,Z3896,Z186,Z186⟩,Z1076,Z1765,Z2838⟩,⟨Z539,Z1230,(R u101 Z1986 101),(R u126 Z3188 126)⟩,⟨Z761,(R u124 Z1427 124),(R u126 Z2371 126),Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z957 u17 17),Z1597,Z2666⟩,⟨⟨Z335,Z3943,Z335,Z335⟩,(R u21 Z1130 21),Z1843,Z2875⟩,⟨Z590,(R Z1314 u58 58),Z2024,(R Z3236 u59 59)⟩,⟨Z784,(R u21 Z1449 21),(R Z2431 u107 107),Z3454⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3784,(R u65 Z129 65),(R u65 Z129 65)⟩,Z990,Z1633,(R u124 Z2690 124)⟩,⟨⟨(R u65 Z434 65),Z4042,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1169 85),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u45 45) u53 53),Z2909⟩,⟨Z616,(R (R Z1364 u25 25) u59 59),Z2054,(R u126 Z3293 126)⟩,⟨Z808,Z1514,Z2472,Z3519⟩⟩,⟨⟨⟨Z163,Z3830,Z163,Z163⟩,Z1029,Z1658,(R u126 Z2797 126)⟩,⟨⟨Z486,Z4113,Z486,Z486⟩,Z1214,(R u101 Z1936 101),(R u124 Z3088 124)⟩,⟨Z710,Z1395,(R u124 Z2269 124),Z3318⟩,⟨Z825,(R u126 Z1544 126),(R Z2567 u58 58),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3661,(R u1 Z39 1),(R u1 Z39 1)⟩,Z929,Z1582,Z2645⟩,⟨⟨Z191,Z3906,Z191,Z191⟩,(R u21 Z1083 21),(R (R Z1791 u33 33) u43 43),Z2842⟩,⟨Z546,(R u121 Z1268 121),(R u101 Z1996 101),(R u126 Z3200 126)⟩,⟨Z772,Z1431,Z2390,Z3424⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,Z968,Z1601,Z2677⟩,⟨⟨(R Z352 u69 69),Z3952,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1141 21),Z1849,Z2883⟩,⟨Z598,Z1320,Z2030,Z3259⟩,⟨Z789,(R u85 Z1484 85),Z2439,Z3488⟩⟩,⟨⟨⟨Z149,Z3791,Z149,Z149⟩,Z1011,Z1641,Z2696⟩,⟨⟨(R u65 Z446 65),Z4061,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1182,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2936 121)⟩,⟨Z647,Z1372,Z2058,(R u124 Z3297 124)⟩,⟨Z812,Z1529,Z2484,Z3525⟩⟩,⟨⟨⟨Z174,Z3861,Z174,Z174⟩,Z1037,Z1725,Z2806⟩,⟨⟨Z497,(R (R Z4129 u43 43) u107 107),Z497,Z497⟩,Z1218,(R u101 Z1941 101),(R u124 (R Z3100 u122 122) 124)⟩,⟨Z720,Z1400,(R Z2325 u105 105),Z3322⟩,⟨Z896,Z1553,(R Z2591 u122 122),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3668,(R u65 Z62 65),(R u65 Z62 65)⟩,Z936,Z1586,Z2650⟩,⟨⟨Z284,Z3918,Z284,Z284⟩,(R u85 Z1106 85),Z1810,Z2852⟩,⟨(R Z561 u107 107),(R Z1282 u81 81),(R u101 Z2000 101),(R u126 (R Z3207 u122 122) 126)⟩,⟨Z776,(R u124 Z1435 124),Z2412,Z3432⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,Z972,Z1615,(R u124 Z2682 124)⟩,⟨⟨Z391,Z3972,Z391,Z391⟩,Z1154,Z1859,Z2887⟩,⟨Z606,(R Z1336 u122 122),Z2045,Z3263⟩,⟨Z794,(R u85 Z1493 85),Z2458,Z3505⟩⟩,⟨⟨⟨Z155,Z3816,Z155,Z155⟩,Z1015,Z1646,(R (R Z2777 u53 53) u62 62)⟩,⟨⟨Z470,Z4070,Z470,Z470⟩,Z1193,(R u37 Z1911 37),(R u121 Z2943 121)⟩,⟨Z656,Z1384,(R (R u42 Z2143 42) u58 58),(R u126 (R u124 Z3303 124) 126)⟩,⟨Z816,(R u126 Z1536 126),(R u121 Z2516 121),Z3566⟩⟩,⟨⟨⟨Z178,Z3880,Z178,Z178⟩,Z1041,(R u42 Z1732 42),Z2814⟩,⟨⟨(R Z510 u106 106),Z4144,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1222,(R u37 Z1960 37),(R u126 (R u121 Z3132 121) 126)⟩,⟨Z724,Z1408,Z2344,Z3327⟩,⟨Z901,Z1558,(R (R Z2615 u49 49) u59 59),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,Z1563,Z2630⟩,⟨⟨Z183,Z3885,Z183,Z183⟩,(R u85 Z1062 85),(R (R Z1760 u97 97) u106 106),(R Z2829 u53 53)⟩,⟨Z529,Z1227,(R u37 Z1972 37),(R u121 Z3150 121)⟩,⟨Z751,(R u124 Z1424 124),(R u126 Z2365 126),Z3337⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R u65 Z68 65),(R u65 Z68 65)⟩,Z946,Z1592,Z2659⟩,⟨⟨Z305,(R (R Z3930 u43 43) u107 107),Z305,Z305⟩,(R u85 Z1111 85),Z1831,Z2859⟩,⟨Z587,(R (R Z1311 u25 25) u58 58),Z2019,(R (R Z3232 u59 59) u61 61)⟩,⟨Z781,(R u124 Z1440 124),Z2428,Z3439⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3780,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z985 u81 81),Z1630,(R u124 Z2687 124)⟩,⟨⟨Z403,Z4030,Z403,Z403⟩,(R u85 Z1166 85),Z1868,Z2897⟩,⟨Z613,Z1341,Z2051,Z3284⟩,⟨Z805,Z1506,Z2465,Z3514⟩⟩,⟨⟨⟨Z160,Z3827,Z160,Z160⟩,Z1022,Z1655,(R u126 Z2793 126)⟩,⟨⟨(R u42 Z475 42),Z4106,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1201,(R u101 Z1933 101),(R u121 Z3036 121)⟩,⟨Z694,Z1392,Z2241,(R u124 Z3308 124)⟩,⟨Z821,(R u126 Z1541 126),(R (R Z2563 u49 49) u58 58),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3656,(R u1 Z36 1),(R u1 Z36 1)⟩,Z925,Z1571,Z2642⟩,⟨⟨Z187,Z3897,Z187,Z187⟩,(R u21 Z1078 21),Z1771,Z2839⟩,⟨Z541,Z1231,(R u101 Z1987 101),(R u126 Z3192 126)⟩,⟨Z762,Z1428,(R u126 Z2375 126),Z3357⟩⟩,⟨⟨⟨Z87,Z3752,Z87,Z87⟩,(R Z959 u17 17),Z1598,Z2674⟩,⟨⟨Z343,Z3944,Z343,Z343⟩,(R u21 Z1131 21),Z1844,Z2878⟩,⟨Z591,Z1316,Z2025,Z3246⟩,⟨Z786,(R u85 Z1475 85),(R Z2433 u107 107),Z3456⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3786,(R u65 Z130 65),(R u65 Z130 65)⟩,Z993,Z1634,(R u124 Z2691 124)⟩,⟨⟨(R u65 Z437 65),Z4050,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1170 85),(R u101 Z1889 101),Z2910⟩,⟨Z617,(R (R Z1365 u25 25) u59 59),Z2055,(R u126 Z3294 126)⟩,⟨Z809,Z1517,Z2474,Z3521⟩⟩,⟨⟨⟨Z164,Z3831,Z164,Z164⟩,Z1032,Z1712,Z2798⟩,⟨⟨Z488,(R (R Z4124 u43 43) u107 107),Z488,Z488⟩,Z1215,(R u101 Z1937 101),(R u124 Z3095 124)⟩,⟨Z717,Z1396,(R (R Z2271 u106 106) u107 107),Z3319⟩,⟨Z826,(R u126 Z1545 126),Z2580,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3663,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z930 u81 81),Z1583,Z2646⟩,⟨⟨Z247,(R (R Z3908 u43 43) u107 107),Z247,Z247⟩,(R u21 Z1085 21),Z1797,Z2849⟩,⟨Z550,(R u121 Z1271 121),(R u101 Z1997 101),(R u126 Z3204 126)⟩,⟨Z773,Z1432,Z2392,Z3425⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R u1 Z92 1),(R u1 Z92 1)⟩,Z969,Z1603,(R u124 Z2678 124)⟩,⟨⟨Z365,Z3953,Z365,Z365⟩,(R u21 Z1142 21),Z1853,Z2884⟩,⟨Z600,Z1325,Z2031,Z3260⟩,⟨Z790,(R u85 Z1487 85),Z2442,Z3495⟩⟩,⟨⟨⟨Z150,Z3792,Z150,Z150⟩,Z1012,Z1642,Z2753⟩,⟨⟨(R u65 Z449 65),Z4064,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1187,(R u37 Z1906 37),(R u121 Z2938 121)⟩,⟨Z648,Z1373,Z2060,Z3299⟩,⟨Z813,(R u126 Z1530 126),Z2485,Z3540⟩⟩,⟨⟨⟨Z175,Z3866,Z175,Z175⟩,Z1038,(R u42 Z1726 42),Z2811⟩,⟨⟨Z499,(R (R Z4132 u43 43) u107 107),Z499,Z499⟩,Z1219,Z1957,(R u124 (R Z3101 u122 122) 124)⟩,⟨Z721,Z1402,Z2329,Z3323⟩,⟨Z897,Z1554,(R Z2592 u122 122),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3670,(R u65 Z63 65),(R u65 Z63 65)⟩,Z941,Z1587,Z2651⟩,⟨⟨Z287,Z3919,Z287,Z287⟩,(R u85 Z1107 85),(R (R Z1813 u97 97) u107 107),(R Z2854 u117 117)⟩,⟨(R Z562 u107 107),Z1288,Z2009,(R u126 (R Z3209 u122 122) 126)⟩,⟨Z777,(R u124 Z1436 124),Z2416,Z3433⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R u65 Z116 65),(R u65 Z116 65)⟩,Z980,Z1620,Z2683⟩,⟨⟨Z396,Z4018,Z396,Z396⟩,(R u85 Z1156 85),Z1862,Z2889⟩,⟨Z609,(R Z1337 u122 122),Z2046,Z3264⟩,⟨Z795,Z1496,Z2459,Z3508⟩⟩,⟨⟨⟨Z156,Z3817,Z156,Z156⟩,Z1017,Z1647,(R (R Z2778 u53 53) u62 62)⟩,⟨⟨Z471,Z4071,Z471,Z471⟩,Z1195,(R u37 Z1912 37),(R (R u121 (R Z2945 u105 105) 121) u122 122)⟩,⟨(R Z665 u69 69),Z1388,Z2223,(R u126 Z3304 126)⟩,⟨Z817,Z1537,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3568⟩⟩,⟨⟨⟨Z179,Z3881,Z179,Z179⟩,(R u21 Z1044 21),(R Z1735 u33 33),Z2815⟩,⟨⟨Z512,Z4150,Z512,Z512⟩,Z1223,(R u37 Z1961 37),(R u126 (R u121 Z3137 121) 126)⟩,⟨Z741,Z1411,(R u42 Z2347 42),Z3328⟩,⟨Z903,Z1559,(R (R Z2616 u49 49) u59 59),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,Z1565,Z2636⟩,⟨⟨Z184,Z3886,Z184,Z184⟩,(R u85 Z1066 85),(R (R Z1762 u97 97) u106 106),(R Z2832 u53 53)⟩,⟨(R (R Z534 u9 9) u43 43),Z1228,Z1983,(R u126 Z3186 126)⟩,⟨Z756,Z1425,(R u126 Z2369 126),Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,Z954,Z1595,Z2660⟩,⟨⟨Z331,Z3932,Z331,Z331⟩,(R u85 Z1112 85),Z1839,Z2863⟩,⟨Z588,(R (R Z1312 u25 25) u58 58),Z2022,(R (R Z3233 u59 59) u61 61)⟩,⟨Z782,Z1441,(R Z2429 u107 107),Z3451⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3782,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z988 u81 81),Z1631,(R u124 Z2688 124)⟩,⟨⟨Z404,Z4033,Z404,Z404⟩,(R u85 Z1167 85),Z1869,Z2906⟩,⟨Z614,Z1358,Z2052,(R u126 (R u124 Z3291 124) 126)⟩,⟨Z806,Z1511,Z2468,Z3515⟩⟩,⟨⟨⟨Z161,Z3828,Z161,Z161⟩,Z1025,Z1656,(R u126 Z2794 126)⟩,⟨⟨(R u42 Z478 42),Z4107,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1202,(R u101 Z1934 101),(R u121 Z3038 121)⟩,⟨Z697,Z1393,(R u124 Z2266 124),(R u124 Z3309 124)⟩,⟨Z822,(R u126 Z1542 126),(R (R Z2565 u49 49) u58 58),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3658,(R u1 Z37 1),(R u1 Z37 1)⟩,Z927,Z1572,Z2643⟩,⟨⟨Z189,Z3900,Z189,Z189⟩,(R u21 Z1080 21),Z1775,Z2840⟩,⟨Z543,Z1232,(R u101 Z1988 101),(R u126 Z3194 126)⟩,⟨Z763,(R u124 Z1429 124),(R Z2377 u106 106),Z3395⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,(R Z962 u17 17),Z1599,(R u124 Z2675 124)⟩,⟨⟨Z344,Z3946,Z344,Z344⟩,(R u21 Z1133 21),Z1846,Z2880⟩,⟨Z594,Z1317,Z2028,Z3252⟩,⟨Z787,(R u85 Z1478 85),Z2435,Z3458⟩⟩,⟨⟨⟨Z139,Z3787,Z139,Z139⟩,Z995,Z1635,Z2692⟩,⟨⟨(R u65 Z440 65),Z4053,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1171 85),(R u101 Z1891 101),Z2911⟩,⟨Z621,(R Z1366 u59 59),Z2056,(R u124 Z3295 124)⟩,⟨Z810,(R Z1525 u62 62),Z2480,Z3522⟩⟩,⟨⟨⟨Z172,Z3832,Z172,Z172⟩,Z1034,(R u42 Z1723 42),(R u126 Z2799 126)⟩,⟨⟨Z491,(R (R Z4125 u43 43) u107 107),Z491,Z491⟩,Z1216,(R u101 Z1938 101),(R u124 Z3097 124)⟩,⟨Z718,Z1397,(R u101 Z2304 101),Z3320⟩,⟨Z883,(R u126 Z1546 126),(R Z2588 u122 122),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z932 u81 81),Z1584,Z2647⟩,⟨⟨Z261,Z3914,Z261,Z261⟩,(R u85 Z1103 85),Z1798,Z2850⟩,⟨Z555,(R u121 Z1274 121),(R u101 Z1998 101),(R u126 (R Z3205 u122 122) 126)⟩,⟨Z774,(R u124 Z1433 124),(R (R Z2404 u43 43) u45 45),Z3427⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,Z1605,Z2680⟩,⟨⟨Z378,Z3957,Z378,Z378⟩,(R u21 Z1143 21),Z1854,Z2885⟩,⟨Z603,Z1328,Z2043,Z3261⟩,⟨Z792,(R u85 Z1488 85),Z2456,Z3500⟩⟩,⟨⟨⟨Z151,Z3810,Z151,Z151⟩,Z1013,Z1643,Z2765⟩,⟨⟨(R Z455 u105 105),Z4067,(R Z455 u105 105),(R Z455 u105 105)⟩,Z1190,(R u37 Z1907 37),(R u121 Z2939 121)⟩,⟨Z650,Z1378,Z2061,(R u126 (R u124 Z3301 124) 126)⟩,⟨Z814,Z1532,Z2486,Z3563⟩⟩,⟨⟨⟨Z176,Z3868,Z176,Z176⟩,Z1039,(R u42 Z1727 42),Z2812⟩,⟨⟨Z502,Z4137,Z502,Z502⟩,Z1220,Z1958,(R u124 (R Z3102 u122 122) 124)⟩,⟨Z722,Z1405,(R u42 Z2340 42),Z3325⟩,⟨Z898,Z1556,(R Z2593 u122 122),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3680,(R u65 Z64 65),(R u65 Z64 65)⟩,Z943,Z1588,Z2653⟩,⟨⟨Z288,Z3923,Z288,Z288⟩,(R u85 Z1108 85),(R (R Z1815 u97 97) u107 107),(R Z2855 u117 117)⟩,⟨(R Z564 u107 107),Z1305,Z2011,(R u126 (R Z3210 u122 122) 126)⟩,⟨Z778,Z1437,Z2417,Z3434⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3775,(R u65 Z117 65),(R u65 Z117 65)⟩,Z981,Z1627,(R u124 Z2684 124)⟩,⟨⟨Z400,Z4019,Z400,Z400⟩,(R u85 Z1157 85),Z1865,Z2893⟩,⟨Z610,(R Z1338 u122 122),Z2047,Z3272⟩,⟨Z796,Z1500,Z2460,Z3509⟩⟩,⟨⟨⟨Z157,Z3823,Z157,Z157⟩,Z1019,Z1650,(R u126 Z2790 126)⟩,⟨⟨(R u42 Z472 42),Z4075,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1197,(R u37 Z1913 37),(R u124 (R u121 Z3026 121) 124)⟩,⟨(R Z669 u69 69),Z1389,(R u42 Z2234 42),(R u126 Z3305 126)⟩,⟨Z818,Z1538,Z2541,Z3569⟩⟩,⟨⟨⟨Z180,Z3882,Z180,Z180⟩,(R u21 Z1046 21),Z1750,Z2823⟩,⟨⟨Z517,Z4153,Z517,Z517⟩,Z1224,(R u37 Z1969 37),(R u126 (R u121 Z3138 121) 126)⟩,⟨Z742,Z1421,(R (R Z2353 u45 45) u62 62),Z3331⟩,⟨(R Z904 u17 17),Z1560,(R (R Z2618 u49 49) u59 59),Z3632⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
