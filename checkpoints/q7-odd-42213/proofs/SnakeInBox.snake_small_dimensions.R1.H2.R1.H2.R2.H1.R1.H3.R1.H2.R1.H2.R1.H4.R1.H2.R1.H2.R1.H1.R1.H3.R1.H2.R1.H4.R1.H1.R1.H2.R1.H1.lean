import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2301296 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440941) (lf 155653) (lf 155653)) (lf 123705863954589) (lf 9371810785588751483038) (lf 122610245099679)) (node (node (lf 92918464454789) (lf 3490145) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123428) (lf 99135754527523827993837576) (lf 7047274537)) (node (node (lf 85772108734610) (lf 131951596797976) (lf 85772108734610) (lf 85772108734610)) (lf 91880723694654925561987088) (lf 53331750395977) (lf 9445818464106941382832)) (node (lf 32437673631771) (lf 106115288719513) (lf 53332287348809) (lf 3260675))) (node (node (node (lf 11074084997) (lf 3277117) (lf 11074084997) (lf 11074084997)) (lf 123708011454609) (lf 141300197728433) (lf 12986944728738600517664)) (node (node (lf 918828891648401540) (lf 3244397) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288702989) (lf 181425459019852) (lf 15638012073)) (node (node (lf 30238650327047) (lf 1294366) (lf 30238650327047) (lf 30238650327047)) (lf 132504104607889) (lf 114912724066449) (lf 7986798679)) (node (lf 121508719730837) (lf 12819325083) (lf 14564270233) (lf 3326217))) (node (node (node (lf 79187223900077411688054791) (lf 3457353) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 30239321546759) (lf 13423386756) (lf 9445746397715736690848)) (node (node (lf 114908697059465) (lf 3252619) (lf 114908697059465) (lf 114908697059465)) (lf 4228259887) (lf 14832771277) (lf 69826438291535)) (node (node (lf 118209782161559) (lf 126456722931776) (lf 118209782161559) (lf 118209782161559)) (lf 1387141674337452052) (lf 6241853509) (lf 69826438225983)) (node (lf 105014032031895) (lf 69823350956091) (lf 12839366271999406604316) (lf 3522841))) (node (node (node (lf 22541666164741) (lf 3473749) (lf 22541666164741) (lf 22541666164741)) (lf 1035927981531660455) (lf 127007083520135) (lf 108203214755541699262988326)) (node (node (lf 84672462880915) (lf 105562780467216) (lf 84672462880915) (lf 84672462880915)) (lf 16040452239) (lf 7449731087) (lf 62129856913489)) (node (node (lf 84626873552489231146975240) (lf 1884262) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 104465954168998) (lf 103367511405016791359471638) (lf 17249067249)) (node (lf 53330676293663) (lf 106115691372719) (lf 69825364451359) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 1204359) (lf 1204359)) (lf 106113677910161) (lf 35738356260897) (lf 140202699579551)) (node (node (lf 110512261111941) (lf 3391845) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034107016) (lf 119310502125705) (lf 7584161865)) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (lf 132503030849705) (lf 53331750363153) (lf 974931)) (node (lf 87421711769747) (lf 12416639129) (lf 6510288921) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3375425) (lf 11074183301) (lf 11074183301)) (lf 3020234789) (lf 9445602264933595545776) (lf 123710025212113)) (node (node (lf 9961593105863934074886) (lf 3285391) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315365933) (lf 14631420108) (lf 7584194605)) (node (node (lf 84022336846697872777953286) (lf 126455112319016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 450611) (lf 123709085524113) (lf 2105561)) (node (lf 8117414157133615939724) (lf 4094124061) (lf 6376087635) (lf 3457297))) (node (node (node (lf 13355786375) (lf 3195211) (lf 13355786375) (lf 13355786375)) (lf 56628540137479) (lf 56630151028807) (lf 7046996005)) (node (node (lf 7674638256168252850316) (lf 3309947) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449468967) (lf 15906611405) (lf 140203907735783)) (node (node (lf 100615985488007) (lf 123158724870216) (lf 100615985488007) (lf 100615985488007)) (lf 1499191) (lf 1531274456747098180) (lf 14093884496544365527102)) (node (lf 8191075032088930599054) (lf 35738356146207) (lf 121510666272924) (lf 3326235))) (node (node (node (lf 40134926016521) (lf 3408215) (lf 40134926016521) (lf 40134926016521)) (lf 22542605918217) (lf 963883583378350214) (lf 131407277777063)) (node (node (lf 1946329107) (lf 131951059927056) (lf 1946329107) (lf 1946329107)) (lf 62125695688745) (lf 16040730831) (lf 62129454063665)) (node (node (lf 84628054252200188107210760) (lf 2080894) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1515577) (lf 122610110881943) (lf 141304358904001)) (node (lf 35736342732817) (lf 140200686117039) (lf 105785658228184424664121374) (lf 3375401)))) (node (node (node (node (lf 1409359877) (lf 3522869) (lf 1409359877) (lf 1409359877)) (lf 106113677893785) (lf 11806208975238779568160) (lf 9371954918370892693662)) (node (node (lf 110512261243017) (lf 3539301) (lf 110512261243017) (lf 110512261243017)) (lf 163831125229612) (lf 8560262142083443769540) (lf 16175145191)) (node (node (lf 17044108140551) (lf 131951865233436) (lf 17044108140551) (lf 17044108140551)) (lf 106114751766697) (lf 123709085573321) (lf 1007667)) (node (lf 120407194820755) (lf 12416524441) (lf 15101272279) (lf 3514795))) (node (node (node (lf 1543577607) (lf 3506497) (lf 1543577607) (lf 1543577607)) (lf 368677) (lf 1613893) (lf 141302345490593)) (node (node (lf 96217938911367) (lf 3441009) (lf 96217938911367) (lf 96217938911367)) (lf 11879686285) (lf 7315529805) (lf 15906472108)) (node (node (lf 87421443301523) (lf 123157516910646) (lf 87421443301523) (lf 87421443301523)) (lf 3691405331) (lf 8265082710607389065360) (lf 17248887001)) (node (lf 52231030431767) (lf 11658630518499585654812) (lf 14832853147) (lf 3277079))) (node (node (node (lf 13355901063) (lf 3342667) (lf 13355901063) (lf 13355901063)) (lf 100617059377319) (lf 56630687948871) (lf 1603338648525766692)) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 5436465223) (lf 140203907735727)) (node (node (lf 6715326495144419672198) (lf 139651399532616) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 93696104730989123407855638) (lf 1531274456344330260) (lf 141304358887615)) (node (lf 18144022470681) (lf 69823216672815) (lf 53332690034719) (lf 3522845))) (node (node (node (lf 79791760605864921497911300) (lf 3539287) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 89464347826477860678582308) (lf 57729259987013) (lf 130857454854310)) (node (node (lf 1677893637) (lf 86871619387416) (lf 1677893637) (lf 1677893637)) (lf 26941055115281) (lf 13893165199) (lf 13577312604388730732592)) (node (lf 6789122479188201341064) (lf 35737953558569) (lf 999917878962077846) (lf 17248821441)) (node (lf 53328528744465) (lf 140200551866527) (lf 123710025195679) (lf 3506473)))) (node (node (node (node (lf 4630683653) (lf 3473719) (lf 4630683653) (lf 4630683653)) (lf 123708011454621) (lf 106115691421873) (lf 53332690051105)) (node (node (lf 86321394720901) (lf 3457383) (lf 86321394720901) (lf 86321394720901)) (lf 12483674284) (lf 8560262142083443769480) (lf 128108608430249)) (node (node (lf 47830433718279) (lf 105563719991326) (lf 47830433718279) (lf 47830433718279)) (lf 132503030833297) (lf 123709085573265) (lf 13651140118577370775602)) (node (lf 51129237069845) (lf 4094124083) (lf 14564384921) (lf 3178761))) (node (node (node (lf 2617368583) (lf 3342663) (lf 2617368583) (lf 2617368583)) (lf 11544076420) (lf 4899512325) (lf 9445746397716005191888)) (node (node (lf 26940249612297) (lf 3539313) (lf 26940249612297) (lf 26940249612297)) (lf 15906349229) (lf 5167947789) (lf 62129856897071)) (node (node (lf 100615985504407) (lf 139650191573046) (lf 100615985504407) (lf 100615985504407)) (lf 4094107669) (lf 745555) (lf 8523833403)) (node (lf 88521357615255) (lf 103916332482716) (lf 6510321755) (lf 3408153))) (node (node (node (lf 22541666164743) (lf 3211601) (lf 22541666164743) (lf 22541666164743)) (lf 127004935774343) (lf 118211393167559) (lf 61029942616103)) (node (node (lf 82814444134824463330082835) (lf 3539327) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11745419407) (lf 6375989319) (lf 1144045712428351662)) (node (node (lf 7896026205551489900678) (lf 131956428636256) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015777091751) (lf 52232641372183) (lf 140754603065534)) (node (lf 35736342749209) (lf 96114251522628260181950494) (lf 69825498701903) (lf 3490079))) (node (node (node (lf 92919001325703) (lf 3375457) (lf 92919001325703) (lf 92919001325703)) (lf 101716705222823) (lf 57729796874309) (lf 130857387475110)) (node (node (lf 237589) (lf 109961363914776) (lf 237589) (lf 237589)) (lf 35737416572945) (lf 53331750412361) (lf 141303419117745)) (node (lf 7969822190145161576584) (lf 4362543129) (lf 1777753) (lf 3187075)) (node (lf 87046200935750735069642768) (lf 140200551768223) (lf 140202833862863) (lf 3244331))))) (node (node (node (node (node (lf 141838207991812) (lf 3178801) (lf 141838207991812) (lf 141838207991812)) (lf 88521357598865) (lf 9371810785588483047582) (lf 140202699612319)) (node (node (lf 110510650499205) (lf 3514795) (lf 110510650499205) (lf 110510650499205)) (lf 8560081976655523119240) (lf 99135754527527676485877768) (lf 62129454243913)) (node (node (lf 83572884127876) (lf 1245208) (lf 83572884127876) (lf 83572884127876)) (lf 91882494582086001678942224) (lf 62128917192781) (lf 9445818463007429755056)) (node (lf 10404369013426501156891) (lf 12953526455) (lf 53332287348761) (lf 3293443))) (node (node (node (lf 13221568645) (lf 3211583) (lf 13221568645) (lf 13221568645)) (lf 7084274890716363292816) (lf 106115288670369) (lf 12986944728738600452128)) (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (lf 7315267629) (lf 1695949) (lf 1080992019110232232)) (node (node (lf 47830836371463) (lf 139648580960286) (lf 47830836371463) (lf 47830836371463)) (lf 8855301943827497320616) (lf 132506252353741) (lf 7986798647)) (node (lf 6936696433977169445004) (lf 104466222637210) (lf 1008925627905540248) (lf 3178765))) (node (node (node (lf 9597689991) (lf 3490121) (lf 9597689991) (lf 9597689991)) (lf 56628540153895) (lf 13691822212) (lf 9445746396616225063072)) (node (node (lf 97317584773257) (lf 3449251) (lf 97317584773257) (lf 97317584773257)) (lf 3288719375) (lf 15906513101) (lf 69826438291503)) (node (node (lf 100615985488019) (lf 131954281152576) (lf 100615985488019) (lf 100615985488019)) (lf 1387139474911428628) (lf 6241853461) (lf 14093884496544902529118)) (node (lf 105014032031887) (lf 35738356211759) (lf 123709890977949) (lf 3244315))) (node (node (node (lf 40133852209157) (lf 3490133) (lf 40133852209157) (lf 40133852209157)) (lf 1035923583082487942) (lf 127008023109831) (lf 108203214782563847118569510)) (node (node (lf 1220629) (lf 109960827043856) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 100949364644900102929432590) (lf 62129856913457)) (node (node (lf 84628054144109948558278664) (lf 139653412798566) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 104465954168982) (lf 103367511432038939215052822) (lf 17249067233)) (node (lf 18143888220177) (lf 106115691372703) (lf 69825364418639) (lf 3227943)))) (node (node (node (node (lf 9798992004) (lf 3424565) (lf 9798992004) (lf 9798992004)) (lf 123705863954577) (lf 35738221944865) (lf 140202699514015)) (node (node (lf 92919001391241) (lf 3424613) (lf 92919001391241) (lf 92919001391241)) (lf 385069) (lf 128106595147913) (lf 7584161833)) (node (node (lf 17044108140563) (lf 105563585773596) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783057) (lf 62127843385361) (lf 974899)) (node (lf 102815008792731) (lf 106115288604825) (lf 5973286937) (lf 3416479))) (node (node (node (lf 13221666949) (lf 3408193) (lf 13221666949) (lf 13221666949)) (lf 2751766533) (lf 9445602264933595545760) (lf 141302345490653)) (node (node (lf 87420906365063) (lf 3342703) (lf 87420906365063) (lf 87420906365063)) (lf 90673421238059478307602444) (lf 1679437) (lf 1639371844329504812)) (node (node (lf 84023517438318590189256710) (lf 1376296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 483379) (lf 132505178546321) (lf 2105529)) (node (lf 8117414157133615890572) (lf 4362575917) (lf 6376087579) (lf 3358995))) (node (node (node (lf 11208351879) (lf 3244363) (lf 11208351879) (lf 11208351879)) (lf 10846928735012546469894) (lf 56630687899719) (lf 7315431461)) (node (node (lf 7674638256168252850312) (lf 3416479) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449600047) (lf 15906480269) (lf 132507192058063)) (node (node (lf 118208171532423) (lf 126457259802696) (lf 118208171532423) (lf 118208171532423)) (lf 34638307581975) (lf 12544200349672228290580) (lf 14093884494345342271550)) (node (lf 8191210140627843104918) (lf 69823350956079) (lf 1826911) (lf 3375389))) (node (node (node (lf 40134926082057) (lf 3424599) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663433) (lf 1035941177416278150) (lf 128108608413863)) (node (node (lf 172051) (lf 1179664) (lf 172051) (lf 172051)) (lf 35737416622097) (lf 14027448463) (lf 13577312605488510992464)) (node (lf 84628054252200188107194376) (lf 4362543159) (lf 119311441649815) (lf 141304358772929)) (node (lf 53328528777233) (lf 140200686117023) (lf 105785658223678075989245982) (lf 3408169)))) (node (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (lf 123705863938201) (lf 11806208975238779502624) (lf 9371950412022486253726)) (node (node (lf 7379454313395251101828) (lf 3359079) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433773) (lf 7969930299079227113608) (lf 132506789404873)) (node (node (lf 30238650343447) (lf 1277980) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833321) (lf 132505178595529) (lf 811091)) (node (lf 837756402579759250) (lf 864792845495894168) (lf 123709622509721) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (lf 3020201989) (lf 5167980613) (lf 141302345474257)) (node (node (lf 927837190414786694) (lf 3457393) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906250925) (lf 5436448781) (lf 1957999)) (node (node (lf 100615582834835) (lf 126456051843126) (lf 100615582834835) (lf 100615582834835)) (lf 4094058533) (lf 8855378520966094717072) (lf 17248755897)) (node (lf 86441664369572614550798358) (lf 106115557187741) (lf 14967070875) (lf 3293463))) (node (node (node (lf 13356032135) (lf 3391821) (lf 13356032135) (lf 13356032135)) (lf 127005338443943) (lf 56630687883271) (lf 1603340847549022244)) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (lf 11879702671) (lf 6376005711) (lf 140203773452463)) (node (node (lf 7895918115861830975622) (lf 126458199326806) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 93696104703966975552176150) (lf 1531274456746983444) (lf 141304358756543)) (node (lf 18144022470673) (lf 69823216672799) (lf 53332690001999) (lf 3359007))) (node (node (node (lf 84122371432583) (lf 3277149) (lf 84122371432583) (lf 84122371432583)) (lf 89464347826474012186542088) (lf 40136939708425) (lf 1071984270166769830)) (node (node (lf 1677893637) (lf 92369177608216) (lf 1677893637) (lf 1677893637)) (lf 62125695672361) (lf 16040845519) (lf 132507192074449)) (node (lf 7969714099905612644488) (lf 35737953558553) (lf 122060287959190) (lf 141303419248833)) (node (lf 53330676293657) (lf 105015642808479) (lf 123710025162959) (lf 3522857)))) (node (node (node (node (lf 4630814725) (lf 3506487) (lf 4630814725) (lf 4630814725)) (lf 106113677861009) (lf 106115691389105) (lf 53332689952801)) (node (node (lf 112709673787525) (lf 3506535) (lf 112709673787525) (lf 112709673787525)) (lf 1417261) (lf 8560262142083443753096) (lf 16175145161)) (node (node (lf 47832447000599) (lf 123155906297886) (lf 47832447000599) (lf 47832447000599)) (lf 106114751733905) (lf 132505178595473) (lf 8523800679)) (node (lf 85837127537679366701088780) (lf 8254873627) (lf 15101272265) (lf 3211529))) (node (node (node (lf 2617434119) (lf 3375433) (lf 2617434119) (lf 2617434119)) (lf 1368103) (lf 630853) (lf 8302034753247350751392)) (node (node (lf 44533509398537) (lf 3359091) (lf 44533509398537) (lf 44533509398537)) (lf 15906218125) (lf 7315628109) (lf 69826572574799)) (node (node (lf 118208171548823) (lf 109964048269376) (lf 118208171548823) (lf 118208171548823)) (lf 3825508373) (lf 679955) (lf 8255135803)) (node (lf 105014166282391) (lf 1564735) (lf 6241869853) (lf 3424537))) (node (node (node (lf 40133852209159) (lf 3375445) (lf 40133852209159) (lf 40133852209159)) (lf 127005875364007) (lf 127007486189767) (lf 61029808136231)) (node (node (lf 10134659219) (lf 85771570872336) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 7449731143) (lf 1974385)) (node (node (lf 7896026205551422750854) (lf 1835104) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015777091735) (lf 103367511432038939215151174) (lf 140754602934462)) (node (lf 53328528793625) (lf 106115691405495) (lf 53332689936415) (lf 3522847))) (node (node (node (lf 110511187370119) (lf 3408225) (lf 110511187370119) (lf 110511187370119)) (lf 101716168335497) (lf 57729796874249) (lf 1908841)) (node (node (lf 172037) (lf 117657945423896) (lf 172037) (lf 172037)) (lf 62126769446953) (lf 62127843434569) (lf 9445818464107210014928)) (node (lf 7969822190145161560200) (lf 3825541145) (lf 6510288983) (lf 3195139)) (node (lf 88521357631641) (lf 7084410014100092207262) (lf 123710025097375) (lf 3260715))))) (node (node (node (node (node (lf 1106053) (lf 3309873) (lf 1106053) (lf 1106053)) (lf 106113677910169) (lf 1581121) (lf 140202699579599)) (node (node (lf 92919001325701) (lf 3539297) (lf 92919001325701) (lf 92919001325701)) (lf 8560118005452542083208) (lf 99135754527527676485861384) (lf 62129454243881)) (node (node (lf 85771907383428) (lf 139648178307096) (lf 85771907383428) (lf 85771907383428)) (lf 91882494649641645491191824) (lf 53331750395921) (lf 1007735)) (node (lf 10404369013426366930962) (lf 101717107875993) (lf 48934106505241) (lf 3318163))) (node (node (node (lf 10000375941) (lf 3277119) (lf 10000375941) (lf 10000375941)) (lf 1351717) (lf 141300197630113) (lf 12986944728738332016672)) (node (node (lf 17043571204103) (lf 3211631) (lf 17043571204103) (lf 17043571204103)) (lf 4094009381) (lf 1794253) (lf 1941613)) (node (node (lf 47832447049751) (lf 105564391079976) (lf 47832447049751) (lf 47832447049751)) (lf 8855234388183685070992) (lf 123709085556881) (lf 7986667575)) (node (lf 8117288054694580748428) (lf 1548349) (lf 6376104027) (lf 3244301))) (node (node (node (lf 10134560903) (lf 3539273) (lf 10134560903) (lf 10134560903)) (lf 56627600613383) (lf 1630279) (lf 843875)) (node (node (lf 6493974569610265067656) (lf 3187075) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449485359) (lf 14832738501) (lf 69826438094895)) (node (node (lf 118208171532435) (lf 1572928) (lf 118208171532435) (lf 118208171532435)) (lf 1387141673934684180) (lf 5973254165) (lf 14093884496544902529086)) (node (lf 122608365592719) (lf 35738356211743) (lf 123709890863261) (lf 3277083))) (node (node (node (lf 22541666230281) (lf 3539285) (lf 22541666230281) (lf 22541666230281)) (lf 1035927981531652230) (lf 118211393151111) (lf 108203214782563297027211302)) (node (node (lf 1677893651) (lf 123154966773776) (lf 1677893651) (lf 1677893651)) (lf 35737416622121) (lf 14027448519) (lf 62129856716849)) (node (node (lf 84628054252200188107210772) (lf 1966192) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101167352037526) (lf 103367511432038389123694614) (lf 17249067201)) (node (lf 35736342732825) (lf 140200686117047) (lf 69825364418591) (lf 3309863)))) (node (node (node (node (lf 1089541) (lf 3473717) (lf 1089541) (lf 1089541)) (lf 123708011454623) (lf 96716463925156082222497824) (lf 9371954918371161194702)) (node (node (lf 110511187435657) (lf 3457381) (lf 110511187435657) (lf 110511187435657)) (lf 483373) (lf 119311039013001) (lf 7047028777)) (node (node (lf 30238247673875) (lf 123155772080156) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607919) (lf 62128917192721) (lf 1007715)) (node (lf 120407194837147) (lf 12953526441) (lf 53332287234073) (lf 3449251))) (node (node (node (lf 13221798021) (lf 3440961) (lf 13221798021) (lf 13221798021)) (lf 335909) (lf 9445602264933327044768) (lf 123710025212065)) (node (node (lf 96217938927759) (lf 3375473) (lf 96217938927759) (lf 96217938927759)) (lf 11879686309) (lf 5436448837) (lf 132507057627309)) (node (node (lf 84023517546404981246148614) (lf 105565330604086) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 417811) (lf 132506252353681) (lf 1908953)) (node (lf 1302559) (lf 4362575901) (lf 8255135771) (lf 3424531))) (node (node (node (lf 13355835527) (lf 3260747) (lf 13355835527) (lf 13355835527)) (lf 10847144907794660253702) (lf 47833655336967) (lf 1603340847951921220)) (node (node (lf 7674638256168252833928) (lf 3359103) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468943) (lf 8707854109071898083468) (lf 132507192058031)) (node (node (lf 118209782210711) (lf 131954818023496) (lf 118209782210711) (lf 118209782210711)) (lf 93694038668630720082395158) (lf 1531274456747098132) (lf 115457101795695841518534718)) (node (lf 8191210140627843072142) (lf 69823350956063) (lf 53332690034775) (lf 3440925))) (node (node (node (lf 79790579942186610048679940) (lf 3473751) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 31338833174537) (lf 1035945575865442438) (lf 131407143297191)) (node (node (lf 1946361877) (lf 139647641436176) (lf 1946361877) (lf 1946361877)) (lf 62126769446959) (lf 14966972615) (lf 13577312605488510992432)) (node (lf 84122774184073) (lf 3825655849) (lf 122609976533143) (lf 17248952545)) (node (lf 53330676293661) (lf 105015911309471) (lf 123710025195735) (lf 3424553)))) (node (node (node (node (lf 4630585349) (lf 3408183) (lf 4630585349) (lf 4630585349)) (lf 106113677893777) (lf 11806208975238511067168) (lf 1843297)) (node (node (lf 24740957921293) (lf 3408231) (lf 24740957921293) (lf 24740957921293)) (lf 1532077) (lf 8560226109437932765320) (lf 15638257865)) (node (node (lf 47830836387863) (lf 139648446742556) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 114912858284177) (lf 811059)) (node (lf 981886983952621714) (lf 1531963) (lf 14564384969) (lf 3383707))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (lf 303109) (lf 5167980613) (lf 123709890896033)) (node (node (lf 927837191354310790) (lf 3482023) (lf 927837191354310790) (lf 927837191354310790)) (lf 12684992677) (lf 6241755205) (lf 69826572574823)) (node (node (lf 118207768879251) (lf 131953610063926) (lf 118207768879251) (lf 118207768879251)) (lf 3422855189) (lf 8855446076609906966672) (lf 140753059381432)) (node (lf 86441664369572614550798350) (lf 106115557073053) (lf 122060556427418) (lf 3326231))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100616656707719) (lf 12027664488512367419398) (lf 1603340847951675428)) (node (node (lf 1812127763) (lf 3473791) (lf 1812127763) (lf 1812127763)) (lf 16040468655) (lf 7449747535) (lf 1080995317645164718)) (node (node (lf 7896026205551489900690) (lf 1753174) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 93696104730989123407757334) (lf 1761367) (lf 140203773386943)) (node (lf 35736342749213) (lf 69823216607263) (lf 69825498701911) (lf 3408159))) (node (node (node (lf 92918464454791) (lf 3211615) (lf 92918464454791) (lf 92918464454791)) (lf 89464347826477860678582280) (lf 57729796874311) (lf 127558852591782)) (node (node (lf 204821) (lf 100065759117336) (lf 204821) (lf 204821)) (lf 35737416605713) (lf 16040714383) (lf 141303419363537)) (node (lf 7969822190145161576596) (lf 31339772715033) (lf 118761685827734) (lf 1157564758318907584)) (node (lf 53330676293649) (lf 140200551833775) (lf 140202833862871) (lf 3162411)))) (node (node (node (node (lf 9463472261) (lf 3522871) (lf 9463472261) (lf 9463472261)) (lf 123705863905425) (lf 106115691389089) (lf 12986944728738600517712)) (node (node (lf 95118293082253) (lf 3539303) (lf 95118293082253) (lf 95118293082253)) (lf 3288703013) (lf 745549) (lf 16175145129)) (node (node (lf 30238650327059) (lf 126454441230366) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607913) (lf 123709085556937) (lf 8523800663)) (node (lf 85837127663781805736280084) (lf 12819341499) (lf 123709622395033) (lf 3227913))) (node (node (node (lf 4764917767) (lf 3408201) (lf 4764917767) (lf 4764917767)) (lf 30239724216359) (lf 565253) (lf 9445746397716005191840)) (node (node (lf 82209907429036952849072140) (lf 3391859) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1433647) (lf 100344827939109294114897932) (lf 69826572574767)) (node (node (lf 100615582834823) (lf 117660629778496) (lf 100615582834823) (lf 100615582834823)) (lf 4093943829) (lf 6107619411) (lf 1702429936633724986)) (node (lf 122608365609119) (lf 35738356244535) (lf 6510321741) (lf 3473689))) (node (node (node (lf 40134925950983) (lf 3391829) (lf 40134925950983) (lf 40134925950983)) (lf 127005875298439) (lf 127008023060679) (lf 108203214782563847118798918)) (node (node (lf 10403094675) (lf 86871082516496) (lf 10403094675) (lf 10403094675)) (lf 12819226767) (lf 5302181903) (lf 62129856946257)) (node (node (lf 1253401) (lf 139653010145376) (lf 1253401) (lf 1253401)) (lf 101717107859607) (lf 103366625961301253300994070) (lf 1153061708313116862)) (node (lf 35736342749201) (lf 106115691405471) (lf 69825498701855) (lf 3244321))) (node (node (node (lf 110512261111943) (lf 3440993) (lf 110512261111943) (lf 110512261111943)) (lf 101716705222793) (lf 99135754527527676485877828) (lf 7584161895)) (node (node (lf 86321931657363) (lf 123155503644696) (lf 86321931657363) (lf 86321931657363)) (lf 62125695639569) (lf 62128917192783) (lf 9445818464107210014896)) (node (lf 1269787) (lf 35737953443865) (lf 5973401673) (lf 3227907)) (node (lf 88521357631633) (lf 9371810785588751548590) (lf 140202833862815) (lf 3309867))))) (node (node (node (node (node (lf 1204357) (lf 3375413) (lf 1204357) (lf 1204357)) (lf 123705863954585) (lf 35738356260913) (lf 122609976598687)) (node (node (lf 110511187370117) (lf 3375461) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034123400) (lf 128107132035271) (lf 57731273269289)) (node (node (lf 85772108734596) (lf 86871887822876) (lf 85772108734596) (lf 85772108734596)) (lf 106114751783081) (lf 62128917192777) (lf 974947)) (node (lf 10404369013426501148690) (lf 12416639145) (lf 6510288969) (lf 3326211))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (lf 3020234789) (lf 7121298999747529801888) (lf 12986944727638820388896)) (node (node (lf 25840603766799) (lf 3244399) (lf 25840603766799) (lf 25840603766799)) (lf 7315234853) (lf 1794255) (lf 7584194637)) (node (node (lf 47832446984199) (lf 109962437656616) (lf 47832446984199) (lf 47832446984199)) (lf 8855301943827497320592) (lf 132506252353737) (lf 2105577)) (node (lf 8117414157133615939732) (lf 4362575931) (lf 8255152219) (lf 3244303))) (node (node (node (lf 11208302727) (lf 3162443) (lf 11208302727) (lf 11208302727)) (lf 56628540203047) (lf 47834058006599) (lf 7315677221)) (node (node (lf 7674566190327676371080) (lf 3219847) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228243495) (lf 15906480325) (lf 13503521126143398363182)) (node (node (lf 118209782145171) (lf 139650862661696) (lf 118209782145171) (lf 118209782145171)) (lf 1387141674337337364) (lf 6241689621) (lf 14093884496544902398014)) (node (lf 7010483411371519295630) (lf 69823350956087) (lf 123160135155916) (lf 3293467))) (node (node (node (lf 40133852274697) (lf 3359063) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 127008023044231) (lf 131407277777095)) (node (node (lf 1677893651) (lf 126453501706256) (lf 1677893651) (lf 1677893651)) (lf 26941189333009) (lf 14966989007) (lf 62129722499121)) (node (node (lf 84628054252196339615170568) (lf 139654083887216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 104465886920854) (lf 122610110881991) (lf 141304358904033)) (node (lf 53328528777241) (lf 106115691307167) (lf 69825364353055) (lf 3326247)))) (node (node (node (node (lf 872488965) (lf 3506485) (lf 872488965) (lf 872488965)) (lf 88521223381137) (lf 11806208975238779568176) (lf 9371954918371161129118)) (node (node (lf 110512261177481) (lf 3506533) (lf 110512261177481) (lf 110512261177481)) (lf 483375) (lf 128107132035209) (lf 62129453998121)) (node (node (lf 47830433718291) (lf 126454307012636) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849681) (lf 101553901283135817486237712) (lf 1007699)) (node (lf 120407060603027) (lf 12953526425) (lf 123709622509769) (lf 3482023))) (node (node (node (lf 1105927) (lf 3473729) (lf 1105927) (lf 1105927)) (lf 2751766533) (lf 9445602263833815416992) (lf 141302345490641)) (node (node (lf 113810124972175) (lf 3408241) (lf 113810124972175) (lf 113810124972175)) (lf 12685025453) (lf 6241787981) (lf 131957301805228)) (node (node (lf 84023517546408279781031942) (lf 109963377180726) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959873587) (lf 8855446076609906966728) (lf 1908921)) (node (lf 52228882882575) (lf 4094009373) (lf 14967087323) (lf 3211543))) (node (node (node (lf 11208417415) (lf 3293515) (lf 11208417415) (lf 11208417415)) (lf 10847144912193109417990) (lf 56629748359175) (lf 1603340847951921188)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 1695823) (lf 140203907735759)) (node (node (lf 118209782145159) (lf 1638472) (lf 118209782145159) (lf 118209782145159)) (lf 93696104730989123407855654) (lf 1531272257321074708) (lf 141304358887647)) (node (lf 1318945) (lf 69823216705591) (lf 69825498701915) (lf 3490077))) (node (node (node (lf 79791760533807327459983364) (lf 3490135) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 57727649128457) (lf 1646665) (lf 130857454854342)) (node (node (lf 1946361877) (lf 85772107743256) (lf 1946361877) (lf 1946361877)) (lf 35737416605737) (lf 16040714439) (lf 13577312605488242360368)) (node (lf 101715631349911) (lf 3825655833) (lf 122060287959238) (lf 17248952513)) (node (lf 35736342700049) (lf 140200551866551) (lf 140202833862875) (lf 3457321)))) (node (node (node (node (lf 2483200005) (lf 3424567) (lf 2483200005) (lf 2483200005)) (lf 123705863938193) (lf 11806208974138999439392) (lf 53332690051161)) (node (node (lf 9887797121270329483268) (lf 3424615) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1532079) (lf 8560262138234951729288) (lf 15638257833)) (node (node (lf 30238247673863) (lf 100066161770526) (lf 30238247673863) (lf 30238247673863)) (lf 132504104607917) (lf 132506252353743) (lf 679987)) (node (lf 1286173) (lf 4228358203) (lf 119311441666201) (lf 3457287))) (node (node (node (lf 1543626759) (lf 3227975) (lf 1543626759) (lf 1543626759)) (lf 95119098552453) (lf 598085) (lf 141302345375905)) (node (node (lf 44531361882121) (lf 3506545) (lf 44531361882121) (lf 44531361882121)) (lf 15906218149) (lf 7315497029) (lf 62129856897103)) (node (node (lf 87421443301511) (lf 1490998) (lf 87421443301511) (lf 87421443301511)) (lf 4094107685) (lf 712787) (lf 8523833435)) (node (lf 86441664369572614550765582) (lf 105565801365676) (lf 1810525) (lf 3375385))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 12027736546106405347334) (lf 1892455)) (node (node (lf 5570224147) (lf 3506559) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 5436465167) (lf 1144046262788145326)) (node (node (lf 7896026202252887867526) (lf 126458870415456) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 93696104730988573316399126) (lf 65427317907527) (lf 140754603065566)) (node (lf 53328528793629) (lf 96114251527134608856825886) (lf 53332690001951) (lf 3440927))) (node (node (node (lf 110510650499207) (lf 3318163) (lf 110510650499207) (lf 110510650499207)) (lf 89464347826477860678565896) (lf 44535120453641) (lf 1071984270166769830)) (node (node (lf 1946329093) (lf 105563317338136) (lf 1946329093) (lf 1946329093)) (lf 62126769446957) (lf 1712209) (lf 141303419363505)) (node (lf 7969822186296669536392) (lf 4362543145) (lf 999917878962077846) (lf 3162371)) (node (lf 87045020344130017658339344) (lf 140200551833759) (lf 123710025162911) (lf 3195179)))) (node (node (node (node (lf 10000343173) (lf 3178813) (lf 10000343173) (lf 10000343173)) (lf 123708011454617) (lf 141300197744801) (lf 106389051217826615441096736)) (node (node (lf 112710479126669) (lf 3178861) (lf 112710479126669) (lf 112710479126669)) (lf 4094042157) (lf 745551) (lf 132506789159081)) (node (node (lf 47832446984211) (lf 131951999451166) (lf 47832446984211) (lf 47832446984211)) (lf 132503030800529) (lf 132505178579145) (lf 8523800631)) (node (lf 85837127663781805736230924) (lf 12685107355) (lf 15101272217) (lf 3293449))) (node (node (node (lf 4765048839) (lf 3424585) (lf 4765048839) (lf 4765048839)) (lf 56628003282983) (lf 112713432342661) (lf 9445746397716005126304)) (node (node (lf 82209907429036952849072136) (lf 3539315) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288719399) (lf 14027432133) (lf 62129856700463)) (node (node (lf 118207768879239) (lf 123158187999296) (lf 118207768879239) (lf 118207768879239)) (lf 1387141674337452068) (lf 5839151123) (lf 2089087)) (node (lf 87421577519247) (lf 35738356244511) (lf 6510321693) (lf 3490073))) (node (node (node (lf 40133315338245) (lf 3424597) (lf 40133315338245) (lf 40133315338245)) (lf 819750800968704134) (lf 118210990497927) (lf 108203214782563847118798886)) (node (node (lf 10403111059) (lf 100065222246416) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 7449862223) (lf 62129856946225)) (node (node (lf 18143619768329) (lf 131956831289446) (lf 18143619768329) (lf 18143619768329)) (lf 855785096552431766) (lf 103367511432038939215151126) (lf 140203706269886)) (node (lf 53328528793617) (lf 140200686117051) (lf 69825364451415) (lf 3326241))) (node (node (node (lf 84122371432581) (lf 3473761) (lf 84122371432581) (lf 84122371432581)) (lf 6789194545579406164104) (lf 99135164195684672269221896) (lf 7047274569)) (node (node (lf 86321931657349) (lf 126454038577176) (lf 86321931657349) (lf 86321931657349)) (lf 62126769446929) (lf 53331750412305) (lf 8892402629997261095088)) (node (lf 17044376608787) (lf 106115288719529) (lf 5973401625) (lf 3252619)) (node (lf 106113677910173) (lf 9371810785588751548574) (lf 140202699612375) (lf 3326251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25ae0ea83c50821 0x25b622585810ab5 0x25be22885d30ab5 0x25c608f81270005) (w 0x25ce039807f0015 0x1eec4bac8c310f9 0x25e629b855e92ef 0xf7e1ef83e90531)) (q (w 0x25ee384870f0e8d 0x2a4bec6990929 0x22224bfc07b010e 0x260e45789819196) (w 0x15762b187090ab9 0x158e3db879510ce 0x160e2eb85830ab9 0xca44c2c0f50681))) (q (q (w 0x2626302856e930f 0x20ec4c5c8cf10cd 0x263e4678812931b 0x5941a889918f6e) (w 0x265607a89938652 0x265e08d857f02c9 0x6524ccc6b50e89 0x266e0d281ab073e)) (q (w 0x157c4cec98b0f6d 0x1d1c3888350933f 0x1e44469881b1343 0x268e435886f0f1a) (w 0x269638587170abd 0x269e092832906a1 0x26a629b857d0a99 0x23324d5c13b0ae5)))) (q (q (q (w 0x4dc00549ad919e 0x4942b049af8262 0x26c629b87250afa 0x26ce0f280ef02c1) (w 0x24922c1c1150b05 0x1dc44a249258722 0x83449049b592b6 0x5e24dbc95b128a)) (q (w 0xf9c14c49b9840e 0x8140bc43dd87ba 0x26ee322865c87cf 0x26f62d0859f1291) (w 0x26f447c859b11f9 0x26fe467885a937b 0x270e2ad89c190ce 0x271640588c30f99))) (q (q (w 0x24924e3c8cb1055 0x1d944a24925871e 0x1cd24e5c9691393 0xe3439a49cd924a) (w 0x27464638848939f 0x23344e9c8cf10f1 0x153a4ebc62513ab 0x22ec38c49d99382)) (q (w 0x230c40548bb8f2a 0x276e1f5875a9017 0x22d443649dd8c12 0x263c40349df9132) (w 0x278e350873493c3 0xd8a4f2c7130ca1 0x232c42e49e787ee 0x152c4f5c87b13d3))))) (q (q (q (q (w 0x152e29b857b0c3e 0x187c4e9c9d310cd 0x67c4e2834493db 0x27c612b867493df) (w 0x20c4440c8831101 0x104c4fac62513e7 0x271e4e3880893ef 0x27e646b88810c45)) (q (w 0xe6e2d6839b030d 0x16b64a389e71259 0x23da4fdc45d0ae9 0x23ce49288f3071a) (w 0x1f3442fc8c310bd 0x15ca492c19f0aa2 0x1c3c3a149fd8bee 0x207a500c55b13ff))) (q (q (w 0x27ac30f481f918a 0x281622f85769407 0xf1c3a34a078c12 0x282e12c80549413) (w 0x4a2506c8cf1051 0x263c41441298f5e 0x20b44058346941f 0x1a6c39a4a11881a)) (q (w 0x285618882989427 0xd3a50bc1fb0391 0x1d0c1ec4a199026 0x22b21ecc7110656) (w 0x1e143d94a1b919e 0x1ece50784148f0b 0x18923e7c7910f9d 0x21dc4274a1d90f2)))) (q (q (q (w 0x287e14884a10ffa 0x2802510c25506c9 0x2a26ec4dd09c2 0xeec1b14a0188be) (w 0x8141f5842c9447 0xa443c487fe944b 0x289e22f85748fff 0xd7a514c97b0ab5)) (q (w 0x1942515c3e304aa 0x18244d54a2d8e2a 0x125c25f8498945f 0x1ed63c487b4897f) (w 0x2022518c2ad0531 0x1c6c3324a339196 0x28de441880e946b 0x153c1a18a3990c6))) (q (q (w 0x28f6194836b1477 0x28fe44688b510c1 0x189a520c6510a9e 0xfbc14c4a4393d6) (w 0x283650688cc948b 0x154a523c9c7082d 0x220c4314a499486 0x293618e82889497)) (q (w 0x293e10981fb1235 0x224a528c5f70ae1 0x1cdc3a34a53919e 0x295e102817094ab) (w 0xa4252cc7170a9d 0x16dc32147fd8ffa 0x81c2fe864094b7 0x286e50d88cc94bb)))))) (q (q (q (q (q (w 0xa1a2d8c5b10c79 0x1b6252fc69904b2 0x13142544a6189de 0x190432184ed0b5e) (w 0x29960c785b494c7 0x157a533c31d0859 0x4d40054a6992f6 0x1e2c40a4a6b827e)) (q (w 0x1bf2536c80906a2 0x29be34f8289056e 0x29c609e81330015 0x29ce34f831d050d) (w 0xd1a53aca0f0821 0x29de11682fb148e 0x5ca53cc9c70681 0x15c0bd4a7b811a))) (q (q (w 0x7ac3114a7d839e 0x2a0622e895494ff 0x25ca541c587129d 0x161c4974a858312) (w 0x2a262c388f8950f 0x2a545c3c7069d 0x2a3e07f8a8d81fa 0x2a045414a9182ea)) (q (w 0xf1c53a834e9503 0x161c4934a758e3e 0x2a4e46587ea924f 0xcfc1388a959012) (w 0x2a5e11682fb0d16 0x42454cc0e302ed 0x2a7607f817a9537 0x2a7e0998a7112fe)))) (q (q (q (w 0x5e40ba80fd12fd 0x2a86108897f953e 0x2a8e3f688c31059 0x1832540c57b1501) (w 0x7340e384ed0b66 0xeb40f68a748c1b 0x2a9e38b8340954b 0x28a2478c1e111e1)) (q (w 0x1e343c888d310de 0x17541a788171036 0x21aa514c725078e 0x2aae4698aa99186) (w 0x1c5c5048aad8ab6 0x1c7c2ea8a290e22 0x2abe1e684149453 0x230c41f4ab183c2))) (q (q (w 0x120c55ac87d1567 0x205a55cc625156f 0xd3c55dc8d31186 0x23043be4abd8e8e) (w 0x2b0600187f9157f 0x22c4561c8c30fd9 0xc55f884a958b 0xca419f4abf8942)) (q (w 0x2b262ea855a958f 0x232c41e4acb8e3a 0x2b3e23e8acd90ba 0xd3a568c0810511) (w 0x2b561b58ad38652 0x8b43284ad78e3e 0x2b6e4ea874695b3 0x2b761e685dd0c4a))))) (q (q (q (q (w 0x7340e483a107f9 0x2b864c7883a95bf 0x29223c3c7890f0d 0x19323c4c0e3039e) (w 0x217444485490e26 0x220c4374ae38f16 0x9c2573c81b15cb 0x2bae3458ae9845a)) (q (w 0x153256bc3c715ad 0x1942576c5bf01f2 0x10aa577c22d0d1a 0x10dc49d4af187b6) (w 0x2bd64f5862095e7 0x2bde29b87250ab5 0xd0457cc9c70821 0x2bf6283862695f7))) (q (q (w 0x1bf427286ad0951 0xd643ac4aff8e02 0x1c0415986fa9603 0x2c0e4e986208567) (w 0x159e39a85670ead 0x97a4d3c725134d 0xd4a582c2cf04f2 0xca42ae8b0795ce)) (q (w 0x220c4214b098236 0x120c586c7f11617 0xbec347850704ea 0x1f063c987c0961f) (w 0x18042b94b1182d6 0x10b41da83dc9627 0x10aa58ac1ff085e 0xc4414c83dd0766)))) (q (q (q (w 0x2c662868624962f 0x11fa58bc1ff162d 0x10dc2a44b1b886e 0x1dfc3be8002963b) (w 0x28663ca8a188eff 0x203c58fc22d0685 0x2c862a688630f22 0x2c8e2a98acd08fd)) (q (w 0x2b22592c7b902d5 0x14dc38e854d1382 0x2a4e549885c964f 0x2ca616b82cf0851) (w 0x21741a187170a99 0x13dc37d4b2b9012 0x1c0426186b0965b 0x13dc3804b2f8dfa))) (q (q (w 0x2cce0c581ca9663 0x1fb259ac437125d 0x1e4c3f9497592ea 0x20763c9881c8fe7) (w 0xdcc5454b37869e 0x141c34784829673 0x2c7a59ec06b1677 0x6a259fc54d0e2e)) (q (w 0xca41a14b418316 0x20425a1c0f506de 0x176455e47938f26 0x211c14884a107a2) (w 0xa42408c71f0fea 0x2ad43134ac19582 0x2d1e1be8b0e968b 0xa425a4c50708f9))))))) (q (q (q (q (q (q (w 0x1c541a747f98ff2 0x2d3642584a09697 0x21fc459c8b51165 0x2d4631386f1169f) (w 0x189c5a9cab508f9 0x141c21b868916ab 0x10dc07a8a4896af 0x10dc344847c96b3)) (q (w 0x2d763b0896496b7 0x2d5c4a74b5f92d2 0x2d864e581f316be 0x2d5c5ac8b3112c9) (w 0xe3413c894503e6 0x1d641ac82d704be 0x25a402984450ace 0x2cc62228b61129e))) (q (q (w 0x21741a787090a9d 0x20f43ca878b1026 0x6342da4b599076 0xfec5b1c60316c3) (w 0x2bfe597829515fe 0x25945b2c50716b5 0x3d41948b5915fe 0x97c21b838d04f2)) (q (w 0xb5c1ac89371226 0x159c3ac83690776 0x8ec222894f12d2 0x2a04336866b00a6) (w 0x9e62df85b708ba 0x5aa57fc0f502c9 0x38c0628b6780ae 0x2740d481ab0386)))) (q (q (q (w 0xbfc1d288eb03fa 0x1054208829905c6 0x20b41dd82d707e2 0x1e3c3de883f0f1a) (w 0x44c490875f1082 0x21f431285cb06e6 0x7cc5ad883f0f1a 0x1ac5a341c38a0e)) (q (w 0xdcc0e18afe968f 0x244c4958257126e 0x1e3c3de866d12d2 0x141c0f98b5b1082) (w 0x2a044e58b5f168e 0x9e44a784450476 0x19ac59885b70b7e 0x70e22e8a810cda))) (q (q (w 0x202413cc8cb0f71 0x2cc64c0883c8f1f 0xd0a5a3c2fb15d5 0x202442e8b6994b2) (w 0x2db64c087ea96d7 0x26525b7c0f50685 0x2dc638f811307a6 0x1c7c1e387b31671)) (q (w 0x210645a88408f67 0x2dd60b58b738f7a 0x28225bbcacd0a9d 0x204c4668b390e22) (w 0x7cc31288790f2a 0x2640d54b798e3e 0x2df629780cc96f7 0x2dd60358b751675))))) (q (q (q (q (w 0x2dfe0b589770c4d 0x3d456a899102d5 0x7cc0f3890a9703 0x2e1638887469707) (w 0x153c5c3c9e90f71 0x2e2e2de85489713 0x8ec5c6c81315a9 0x2e3e49b83c70e3e)) (q (w 0x1dde3bc87770005 0x15ca3bcc437129d 0x24ac2e582890e66 0x1ac084822512f6) (w 0x26545b7854f00ae 0x234c3bc80f51702 0x8ec59c88170f1a 0xdcc38f81f3129e))) (q (q (w 0xb8c1948937078e 0x201c414885b082a 0x2a043358b8f0f2a 0xf1c1b981f308ba) (w 0x244a59cc1c3126e 0x16dc2df892116c2 0x189c25485cb0bba 0x1c0427b84c316f2)) (q (w 0x21e420a82e30dfa 0xf1c1b981f31052 0x130c3ca8b8c8987 0x24dc38f83c71672) (w 0x2a04336866b0476 0x130e0e1896508c6 0x8b40b5827916d5 0x9e603580f5086e)))) (q (q (q (w 0x130c12b892b06fa 0x11744a78a8103e6 0x76c1f189208987 0x1cd413c856b06c6) (w 0x19ac12b83831256 0x1dbc22e894f1502 0x2ce64b284c3128a 0x2c54149838d04bd)) (q (w 0x24844758321165e 0x79c0ed81f11226 0x8242984b618ede 0x2cbc15c86ad085e) (w 0xe3418e86fd0e02 0x9e45b8892b1242 0x1dbc4a7861516c2 0x19ac0298b39126e))) (q (q (w 0x118c22e8a810cda 0x259426189450386 0x24dc12b892a84f3 0x9e4261c36f06f6) (w 0xec440f881084f3 0x1c3c29c85bf0b7a 0x261c2a785530462 0xf3c404885d16d6)) (q (w 0x20f45ac878b078e 0x3d4194843716b6 0x2a0411d8445126e 0x253c13c85070386) (w 0x9ca0e1c4c308ba 0x210c3c887f1045a 0x24ac347806b1676 0x9e426181c304ae)))))) (q (q (q (q (q (w 0x8ec222845d129e 0x15320e1c9031502 0x105a13cc78b10ba 0x262c40345319056) (w 0x46c5a185610f23 0x1fba408c5370e4a 0x2ce63de881f916a 0x2b242e5875f12d1)) (q (w 0x2a0433684450ab6 0x2d1c5ae87589593 0x25a4404878b0fd6 0x2d86385871d16de) (w 0xa6435884cb1681 0x126c39982b30df6 0x7f45a389650a56 0x244c4a788eb1242))) (q (q (w 0x1ac0328115074a 0x2bb42db843100ae 0x2dac0b58165068e 0x1fa4403885b1656) (w 0x21a43ca878b0f6e 0x7cc5b08ac910ce 0xe0c1ac892b128a 0x204449b825704b6)) (q (w 0x19b4335823b088a 0xace07a85371502 0x46c4cb899d0ac1 0x2b221acc5370e4a) (w 0x2b2c4b483f716c2 0x19b411d85831242 0x24dc12b892b0a6e 0x2a0407a81f306b2)))) (q (q (q (w 0x2c1c2b04583888a 0x1c9408d83290e67 0xb8c57589648f17 0xf8c21584270ede) (w 0x7cc0ed89451242 0x17543a34811839e 0x24841dd83f712d2 0x594084811506c6)) (q (w 0x1c2c38883a51022 0x201c4698b6f068e 0x1e543c687b70fd2 0x1e3607a886710d6) (w 0x2514408c3e50eb1 0x2b2c2c189691396 0x24ac11682b30f1a 0x130c3c5893704ae))) (q (q (w 0x8ec22289550a6e 0x70c4818a810cda 0xace084855c8387 0x592261c79316dd) (w 0x109a2c1c54d170e 0x230c3dd478b8412 0x5943ddc82d0f1b 0x2b2a595c4151593)) (q (w 0x2b2a581c5d51606 0x1c2c1a64b418a6e 0x1c94584434d86aa 0x2c26395836286ab) (w 0x9ca5b0c0f102d5 0xd4a5bcc22d0d1a 0x69a3cac7951026 0x20ac2084b818312))))) (q (q (q (q (w 0x1efc51b8340971b 0x2e3e4e98624946f 0x2e4e2eb8b918aba 0x22125cac3190191) (w 0x27c2974b119622 0x14be10780c50196 0x25924f9c9f30c4d 0x16fc5934b978ede)) (q (w 0x1a9437d89649733 0x221c23e86550a0e 0x2d0443388cf1076 0x25a411684370d1a) (w 0x1d5c4aa894f1256 0x20ec5ad4b9b8e52 0x219c4b288cf0a0e 0x272c4a28b410ede))) (q (q (w 0x25544a7892b06ee 0x13b42728b9b0e6a 0xe24029844508d2 0x2e7e2df8912973b) (w 0x15c0718a8f1646 0x25940bc81750a0e 0x25145d0c76f083e 0x253c4958377086e)) (q (w 0x16640a087351612 0xe240298445173a 0x2de40718a7c973b 0x21f43f88b6b0c4a) (w 0x20f446188831196 0x10dc23e883f1086 0x83c4894ba38d1a 0x2e9607180f902ea)))) (q (q (q (w 0x1a94441888f0ca9 0xb8c2a786ff10c6 0x1fac468827112f6 0x23ac5d28b6b1196) (w 0x1dd45d184f70a12 0x10dc34689691742 0x24ac2e58753045a 0x2c241dd8573129e)) (q (w 0x111411d85990282 0x1854336866b00a6 0x70c1c482571502 0x2d042838b5e9743) (w 0x2e9641e886908fa 0x2e8c58785d51395 0x1aac001850700ba 0x2314460889f0efa))) (q (q (w 0xcfc423884b0552 0x16e42de87150942 0x2bbc32a80eb01f6 0x21744448b6b0a92) (w 0x1a345d288cb1012 0x24ac29b822d086e 0x20263948955129e 0x2022587c0f91731)) (q (w 0x8ec5d08469099e 0x2e741c48053088a 0x19b454081c304ae 0x13945cd48098cd6) (w 0x1cd42cc846909da 0x19ac02984451012 0xe2412b8a810cda 0x78449048098386)))))))) (q (q (q (q (q (q (q (w 0xeec1fb882d082a 0x1dd43f6875f1186 0x185420282fb168e 0x83c4bf47ed8db6) (w 0x2bb417e891311d6 0x233c3f4885b15d6 0x1fb44e58b4110ce 0x14dc2d083890476)) (q (w 0x248417c8aae8fdb 0x73c10781fb11d6 0x216c576891312fe 0x251443388cf1052) (w 0x25945af876f1682 0x14dc2d083890fda 0x2bb455089128fdb 0x2d0443388cf10b6))) (q (q (w 0xe2422289cb128a 0x244a550c5370b42 0x2c0c30885bf03f6 0x255429b86150e7e) (w 0x21b42ae4611839e 0xd8c3f78109116a 0x25a45af8753168e 0x2bb2581c5cb06ee)) (q (w 0x25fc467891310b6 0x2c0c5a0861110ce 0x14dc55083770fda 0x168439a89551256) (w 0x111411d845d08b6 0xe2412b8a810cda 0x1846404866b0386 0x210c56b8b65125d)))) (q (q (q (w 0x1fc445a88831032 0x1fa23f6cb470fde 0x202640987ef919e 0x5ca065c08b0195) (w 0x71e09d81c7150a 0x7840fa892111d6 0x189426a86c6950b 0x71c49085dd0e96)) (q (w 0xa443fb88c7114a 0xbe417783a711d6 0x2a3c542841514ea 0xf1c38f832900a6) (w 0x11141b58a2912aa 0x204c46788791052 0x2b5c40b88c311a6 0xca455241c78476))) (q (q (w 0x1c94399481786d6 0x16fc5218aec8e67 0x18344904a298a6e 0x1d643998109024a) (w 0x24ac16c82d706da 0x14c222823b04be 0x18364aa89370652 0xf4c2168b171241)) (q (w 0x1df44b883570776 0x2514250884b1182 0x244c2dc85bd01f6 0x2bb42a4854f15ae) (w 0x233c441885b1036 0x25a45a0886710de 0x10dc26784ed0eae 0x1cd42d0894f08d2))))) (q (q (q (q (w 0x8ec306839104a6 0x19b43358053088a 0xca40e18a810c2a 0x14dc30889370e4a) (w 0x8444a2425392aa 0x206c5768ad71226 0x21bc467888310b6 0x133e29b8b4110ce)) (q (w 0x97c2d083910e69 0x1d6427682d708d2 0x94c26789690eae 0x14c222823b12aa) (w 0x70c540866d0cd6 0x25a2129c611126e 0x2cbc3ac89650fda 0x24ac4a2829305ae))) (q (q (w 0xe441c78b0504be 0x11742cc873506d2 0x14c222823b04a6 0x70c540866d0cd6) (w 0x2ec47542538c22 0x83c20a8b7908fa 0x20a43f4883b039e 0x204c48988cf038e)) (q (w 0x1fb41e38ad7102e 0xaf421b84450476 0x14c12f82d705b2 0x24ac346893706da) (w 0x4ec49040bb929e 0x71e2e585dd0ae6 0x2ec2838b971289 0x8ec133822d1746)))) (q (q (q (w 0x253c394872b088a 0x244c10780cc8177 0x205c15b8239004e 0x1bfc04589450512) (w 0x2594475876f063e 0x8ec27b85070a12 0x11fc53e8624857b 0x233c547883b10f2)) (q (w 0x2b5c40b88131226 0x11fe02984450476 0x16fc0848a911225 0x189430e8353039e) (w 0x230c441887d1036 0x25945ad883f1086 0xaf423f89450ede 0x111411d80bb1256))) (q (q (w 0x1ca4395832900a6 0x24dc38f894f086e 0x5d40428a6a8177 0x16fc4898a8f02f6) (w 0x21f4312861d039e 0x25945ad883f1186 0x2514495876f057a 0x71c05d836b06da)) (q (w 0x1cac49b8053088a 0x194205dc94f0e52 0x104456a833d0e0e 0x2d64416881b111e) (w 0xf140f088c31106 0x2d6c490883f1086 0x28bc1b586890a0e 0x2ec4b489cb16be)))))) (q (q (q (q (q (w 0x8ec22e894f086e 0x19b433584450cae 0x24dc19481c31502 0x2ee12987290c22) (w 0xeec441881b069d 0x13b423e875f1086 0x11a421b86890a0e 0x25543928445129e)) (q (w 0x244547817a838f 0x18944958913039e 0x216c43c8b4715da 0x2bdc43388cf0fd2) (w 0x14dc02984450476 0x2bb448942bd86d6 0x233c0bb885b151e 0xd3c12f88130122))) (q (q (w 0x14c11d83bb05ae 0x5e223fc9370652 0x1434475808d0406 0x11fc3af85cb057a) (w 0x4240928921038e 0x27245ae836b0e66 0xca402984450476 0x255429b89370e4a)) (q (w 0x248404289ae838f 0xd5c1b683d31256 0x5d40bd810906a6 0x206c5768913151e) (w 0x21bc467888310b6 0x25a45a084cf10ce 0x25543928537038e 0x94c39587290176)))) (q (q (q (w 0x8ec30889370652 0x2a043368053088a 0x38c0ba40bb8386 0x71e06e81c88387) (w 0xcfa129c3c515a9 0x274c30e42bd95f2 0x133e1c4897e88ff 0x17ac25089d110e9)) (q (w 0xe7e1cf83b68bd7 0xe441dbc09102f5 0x1684267460d8b42 0x232c42e8b1c899f) (w 0x105a3bec87b0c23 0x5042b947ed85f2 0x32e18f80ca9027 0x16843ab84ed08d1))) (q (q (w 0x97a40bc7350ace 0xb5c40b83890722 0x205e02989690eb2 0x14c12f82d70eb1) (w 0x24dc1aa89549087 0x27841a043559206 0x1054507834c9097 0x240c2bf895490df)) (q (w 0x172c222823b06aa 0xd5633683690eae 0x17d447e858b1291 0x26440b249498eae) (w 0x44c0ec80f5069a 0x17d448d8931127e 0xeec11d87570c12 0x17d43ab49718eb2))))) (q (q (q (q (w 0x11744a4897111fa 0x19b4421838d06aa 0x19b458083690176 0x11a42cd895a86ab) (w 0x1cd42b3875709da 0x19b4335805306aa 0x19b440b89690176 0x2b1413a43558cd6)) (q (w 0x205e3f982708acf 0x221a421cac9082d 0x7ec3064949919e 0x25a43b1895a92e3) (w 0x1d1a1aac0bb06aa 0xd8a4bfc5e5079a 0x193a4e8c3890272 0x5aa53ac3430e2a))) (q (q (w 0x1ac34782751672 0xd662bf835894fb 0x2a0632e870d0e99 0x161422585e50ab9) (w 0x2a4635a8742950b 0x234a50dca1b0ddd 0xa542004aa19186 0x140a944018526)) (q (w 0xabc1924aa5800e 0xc96216842b05aa 0x15ba562cacd0909 0x17b42b74acd8be6) (w 0x2be60a3857495ab 0x2c0621b89e50a9d 0x27064bc89c10a99 0xa62581c1151241)))) (q (q (q (w 0x1d6a582c3b3076a 0x170c0ca4b178bfa 0x10bc15881a30356 0x16b448c4b598432) (w 0x58a2d6c109022a 0x2dae2418b6596e6 0x2e5e028805306c9 0x287a5ccc4ef0dad)) (q (w 0x19825cdc6c10d86 0x26342404b9d8e26 0x2e8e46188b09743 0x98a5d2c8970dda) (w 0x8ec1b24ba785ae 0x2e965d2865e9753 0x5e22bbc13b0aed 0x5042ba4bab808e))) (q (q (w 0xd8c5cb8ba6975b 0x2e9e0a0857506ca 0x5e40bb82130209 0x98c0048005008e) (w 0x2ebe1b2836305ae 0xd5a5d8c6b50e99 0x234c40c874d0e22 0x225c44c88c3116a)) (q (w 0x2ece4c186ec86af 0x2254240826d0cc1 0x2bbc44488cb107a 0x1c84322843704db) (w 0x26f447d86870896 0x1cd42bc859f0b22 0x22263b883690c2a 0x191421b857d04d9))))))) (q (q (q (q (q (q (w 0xf84582426d8e42 0x2bc247dc42d085e 0xc5c1868299160a 0x1c3432e49bd91f6) (w 0xd5e1ab865e95e3 0x1bba445c8c31115 0x28fc326447788ee 0x2a865508896947f)) (q (w 0x23325dac5cb0c81 0xc5c1ee48cd937e 0x22624dfc42b085e 0x17dc3204899916a) (w 0x9b6225826c976f 0x2ee62f685c30c79 0x24dc5d3826d12a9 0x19ec1b6836904ce))) (q (q (w 0x1fbc449426d8b3e 0x240c13688888fdf 0x253a136c37b128a 0x98a449c9650d36) (w 0xd841b182cf027a 0x124c2b6846c9777 0x414251843f000a 0x16bc06d81a10b92)) (q (w 0x1904321817902f6 0x2a720d0c529011a 0xdb449b4bbd810e 0x99c2168bbb177f) (w 0x2eee1b48771043e 0x5fc05280a71581 0x74c0d981b70302 0x220c46b874a814b)))) (q (q (q (w 0x3447580a50fb2 0x29c414d83151226 0x1c842f286b50212 0x25a45d78299099e) (w 0xf941ed89551242 0xb445df8ba707c6 0xda42cf821f04ce 0x1d320c0cbbb0776)) (q (w 0x201c46b83450e22 0x1f4c3ec88cf1106 0x3e42f286b5014a 0x25a4390800d0536) (w 0x29c41dc89131242 0xf8c1f289550212 0x23ac5d38baf11f6 0x167c133822d177e))) (q (q (w 0x10bc1ce83a50776 0x68410f877106d2 0x1dc410f8181085e 0x1a8c5dd83690b3e) (w 0x240c13688930db6 0x25141bd82671112 0x111433c418192c2 0xd820d0c23b0d66)) (q (w 0x74e1f287590cd2 0x244c2af80f913b1 0x10dc29b857d0e3a 0x253c4aa8969160a) (w 0x25a42f2892084db 0x50413684cf92aa 0xd841b1825b0212 0x1a5410f842b13a2))))) (q (q (q (q (w 0x167c39a8bbf03a6 0xd92136c3690ee2 0x504334c5750cd6 0x8ec08483648cd7) (w 0xa645828b588cf3 0x230c3eb80a49113 0x3443588eb1226 0x29c44bc89731112)) (q (w 0x5ec0ba81090266 0xa6414d8921043e 0x2226386874690d7 0x220c468888f15de) (w 0x153c42e88631196 0x1c7429b886b01c6 0x25a426784370afa 0x74c34a894f12aa))) (q (q (w 0xf841ed83e30776 0x1cd45df866b04da 0x9b61b4859f0ee2 0x251242ec8b51119) (w 0x5d20c0c18104da 0x1cd2136c179003e 0x21ae3b688638d22 0x10b241fcba3107d)) (q (w 0xc541ee488d859e 0xa62449c42b085e 0x10bc1ed83e1062e 0x111433a4b598856) (w 0xd825ddc23b1747 0x604481425b84b6 0xf6c14c418186f6 0x2aae55589789783)))) (q (q (q (w 0x219a5e1c3e506c1 0x10dc2b086511292 0x28c2433c6450896 0x12433a494985a2) (w 0x2f1628584849463 0x12123c3c7870005 0xeec2154bc780d2 0x22341b04bc9874a)) (q (w 0x9741b24bcb87c2 0x25fe38e897e979b 0xd82522c3f51489 0x28343a54bcf85b6) (w 0x120a5e8c6b50826 0x142c35a86ef107e 0x2f56322865e97a7 0x56a5ebc5f50ae5))) (q (q (w 0x12020adc007000a 0xeec1af4b7796ee 0x20d44194bd98476 0xd7c16c81cc9067) (w 0x191433042d987e6 0x25925edc7210896 0x3125eec8eb05fa 0x552062c0470096)) (q (w 0x25e20aac1590012 0x230c44b41598afa 0xa4c14b83b8912f 0x270629b89c08773) (w 0x1f6a5efc44b0ab5 0x4e40ba47db906a 0x19ae3358ba697c3 0x2f8e2b786670ead)))))) (q (q (q (q (q (w 0x602509c59b1425 0x1114249418186ee 0xeec3ad4be58ac2 0x2484092893697cf) (w 0xa641f8875a97d3 0x284e3b68a1287e3 0x28aa4c3c36f130d 0x52c5034a2b8292)) (q (w 0x297e03e8a5e940f 0x2f6a5a0c57b1681 0x1c844b64bdb8cfe 0x266638d899892db) (w 0x28224b7c72112dd 0x16545134a098e3e 0x2a2e38f8a8a97d7 0x2cf25a3c377168d))) (q (q (w 0x4545424b3d8b1a 0x268e38f89a2950b 0x2c9a537c31314dd 0xdbc5b84b278af6) (w 0x16b608d85ac96e3 0x224a514c57b1451 0xdbc4ca48938412 0x13762f184dc932b)) (q (w 0x29da3d9c3730f65 0xddc54b4a7786ee 0x2d5e2c38b56952f 0x2a0255ec71f1579) (w 0x1c6c5e84a818e36 0xd5e391835697a3 0xf625e9c68317a5 0x1c8443343d98652)))) (q (q (q (w 0x1e0e3c1800290cf 0xa3bdc77b0005 0x1e5c02040038f02 0x1e063d580d88083) (w 0xa4206cc7ad01b1 0x1fdc14847978fea 0xa463fd82908f57 0x1282155c8010555)) (q (w 0x212425047ad908e 0x1fde42684a08feb 0x12823fdc84f0941 0x214c25e44a190a2) (w 0x138e42a84e2897b 0x1c62400c8bd0e31 0x232439e4719917e 0x1f4e46787d28e7b))) (q (q (w 0x138a3c0c8cf0f01 0x232c25e44e3919e 0x20064658800897b 0x1023d4c8b50f51) (w 0x230c06c4041916a 0x1efe44187be81b3 0x1f423ecc8830fb1 0x23143cb47d1906a)) (q (w 0x1eb646287ac8f2f 0x1eaa3bdc8c70ef5 0x231c3fa47ab918e 0x1e76460879c8feb) (w 0x20da3f1c8c10fc5 0x22a400148359182 0xa4645482908007 0x1e7a3fbc8a90fed))))) (q (q (q (q (w 0x21dc3e3479f90ee 0x1e0e43b87828f8f 0x1f223fdc8770ff5 0x209c3f347c9904e) (w 0x1e8641387a08fcf 0x28aa3efc8270fbd 0x15ec587482786fe 0x137638e84dc906f)) (q (w 0xf62423c1e115b9 0x19fc43343d98e16 0x21361168a749093 0xf144d38a0f0819) (w 0x21461168654909f 0x214e1168a2d067d 0x2b0242ac3ad1225 0x214a433c32d0656))) (q (q (w 0x9da429ca331302 0x21de116894f00d2 0x220e1e2812506a1 0x8e2454c81d06a1) (w 0x1a6452f8285055a 0x29141b148b584b2 0xa8c25b8a1e917b 0x1dfa45fc64f0ca2)) (q (w 0x157c2ae853f089a 0xeb41b5884e9183 0xca442589a6909f 0x25e2425c3c506d6) (w 0xbfc47148c39346 0x217432748c5929a 0xfa421648c7901a 0x232e523833e9193)))) (q (q (q (w 0x10ac18583151781 0x163457e48cf885e 0x14ec29c8abe91c7 0x28b607785529457) (w 0x2922523c5070909 0x154a52fc5bf01de 0x2b760b58a75970e 0x121257ec5bf01de)) (q (w 0x140c5a84b0f968a 0x27a452c8340968b 0x9145604b519466 0x8ec1384bc1847e) (w 0xc54185829897db 0x2fc6086877e97df 0x197a5f9c3bb084d 0x2fd632286b50486))) (q (q (w 0x128252ac5cf14a9 0x1baa5fbc4fd0a06 0x90c5ea4bf98d4e 0x2ff62e8862097f7) (w 0x2ffe35985cb0ead 0x1d0637787410c49 0x1d02600c2fb082d 0x1ec23a0c8851172)) (q (w 0x300e09787b18006 0x173c52a89d50c41 0xcc41a84c058b72 0xd8a604c10d180f) (w 0x16e42a44c0b87c6 0x16e42e78620981b 0x24e41f58916981f 0xf8c1f289229823))))))))) (q (q (q (q (q (q (q (q (w 0x16e45fe4c119822 0x39c085816497fb 0x26b44bd854c9827 0x188443d887913d2) (w 0x1c5c3848350982b 0x1edc4f4898f0a9a 0x305e08981650f72 0x198260cc6b30ddd)) (q (w 0x17743a54c1b8486 0x1c7c5fa4c1d87a6 0x307e22c898897eb 0x1212610c711069d) (w 0xd4a611c06b086e 0x20c0664c258482 0x1ad432e4c278132 0x140c3134c298c8a))) (q (q (w 0x16408881689857 0x2fc608b8bf0985b 0x2682502c14b1409 0x221443c881d135a) (w 0xf5c14888249343 0x52c51343d7872e 0xb041628744904b 0x1eb444f86aa944f)) (q (w 0x200a618c2a3185f 0xc1618288038f2e 0x1eb628787ad10ad 0x1aaa42bc3cf069d) (w 0xcbc42b4c338546 0x1ed63da84a090af 0x30d60a781470015 0x198261bc2c1069d)))) (q (q (q (w 0xafc5ea4c39807a 0x1845b04c3b858a 0x154c21d8a2a987b 0x137c32e4c3f8a9a) (w 0xec61c4c4189b2 0x25a430489209873 0x3116322864c9887 0x195625a84bb0ca9)) (q (w 0x311e5a680e70efd 0x228a624c4bb1861 0x6da625cc330ffe 0x1932626c2c10586) (w 0xfdc4904c4f8976 0x189426a874298a3 0xb40054c538bb2 0x315e284848498ab))) (q (q (w 0x35e07380d70a99 0x2ce60b58b3904ed 0xd9a62cc70d18a5 0x172c2b84c5b829a) (w 0x12b42588ae298bb 0x31762228c5c95c7 0x25a44908c4313b5 0x24d419088de98bf)) (q (w 0x318645386c68643 0x1d12631c3c90829 0x44c1a94c658e72 0xb9417787fc98cf) (w 0x189455a848498d3 0x1d2438d86c6956b 0x2a8c13a4c6b8e8e 0x15d2551c41504eb))))) (q (q (q (q (w 0x189a636c45f029e 0x1ce46354ab7956e 0x1fd450f88a50782 0x1e344168410914b) (w 0x1eee3dd816a98d7 0x1d263a587050e91 0x28343a4474b935a 0x1f0461e4c6f882a)) (q (w 0x31ce550874898e3 0x282263ac71f17f6 0x263c4d683510e22 0x31de3918bfa9413) (w 0x31e63b483df0eb5 0x31ee3de88410909 0x90c3288b6d04e5 0x90c1394b6d8c8a))) (q (q (w 0x2fec26d866098fb 0x90c39186450d02 0x31fe222857097f7 0x32063b086c90ead) (w 0x25a2641c4d30c41 0x1052642c9210bba 0x30f43bf47bb8f76 0x2272616cc2d1826)) (q (w 0xfe43ad4c87903a 0x17642e787fa9913 0x5a44c8834c9917 0x17642e78b4c991b) (w 0x303629c8c0c991f 0x21e250cca190fd1 0x23643a4474b8e96 0x324e3df81609923)))) (q (q (q (w 0x189264ac14d13cd 0x24da64bc16b12ee 0x21ec30f4c998226 0x327622c84a89937) (w 0x306a64fc2b70d61 0x263c1a84c1b8e46 0x1c7c5044ca19052 0x268638f89a09413)) (q (w 0x1484651c43f0935 0x1164303856e994b 0x145628a8498994f 0x32a625f8443092d) (w 0x97a504c3c71411 0x97e33a866f05b6 0x154a652c0831949 0x8c2484cab93d6))) (q (q (w 0x110c2484cad8932 0x32c64f5854c995f 0xb7c36a4cb38c42 0x10fc2908492996b) (w 0x321c1a640838106 0x117c0a78570996f 0x18844ea87429973 0xc3c05680c89977)) (q (w 0x1b441fc8758815b 0x96e1f9825a8193 0xc3e2ee83cd18dd 0x315a65ec8971059) (w 0x13643124c5780ce 0x318a65fc4f908fa 0x30ec20a4c6385d6 0x310662086249983)))))) (q (q (q (q (q (w 0x189a22ac03f08a9 0x91c1a74c839906 0xd4a661c7230786 0x1fe43c18bf10492) (w 0x134432e4cc58ffa 0x31066208cc789aa 0xa1a664c5db0c49 0xd82665c08f0476)) (q (w 0x17fc2b74ccd84a2 0x10f40798552999f 0x33163918cc499a3 0x1cfc33783550ce1) (w 0x199c277846a99a7 0x1846308886899ab 0x1a6c66bc76f0e69 0x336e282862299b3))) (q (q (w 0x33762fd85110c81 0x72c0e482dd0165 0x337e25385f105bb 0x100a06cc17f01b1) (w 0x11b214bc3ff052e 0x117457c43ff89da 0x172c2ad4403974e 0x414004809299c3)) (q (w 0x3396525855099c7 0x27f2673c04908d5 0x12a2674c5930276 0x11c5184ceb8a46) (w 0xd9402381769463 0x18844e9855e99db 0xb6c336826299df 0xb6c1314cf180a6)))) (q (q (q (w 0xd8c1b081d3027a 0xd92679c8110e6a 0x1d8439a4cf58176 0x276e3b289da99ef) (w 0x15d267cc50d0de1 0x13b42354cfb8916 0x5e267ec5750ae6 0x33fe0398203026e)) (q (w 0x340635b84490cb9 0x1774681c6b50e91 0x2d3c3134d05879a 0x10dc5244d078dde) (w 0x1af439c8a1e9a13 0x156c3a4874709b6 0x1872685c98b135a 0xed4213477d8efa))) (q (q (w 0x2e765ce896c9a1b 0x10aa687c7650eb5 0xcec3284d1187d6 0x2ec3384d138a9e) (w 0x26046894d158cde 0x175c3124d1393d2 0xfcc4e84d1783c2 0x346e2228b409a33)) (q (w 0x157a308c61112d9 0x1fc0b84d1d9316 0xb7c5e74d1f81fe 0x34863908978979f) (w 0x211c43c870f1a39 0x1b52423c71d0c4a 0x10dc5164d1d89e6 0x348e0278262945b))))) (q (q (q (q (w 0x2fbe1d98bef1629 0x30ba56dcadb0c41 0x13742714d25854e 0x26b44c586bb088e) (w 0x138e2d1873489bb 0x1574693c9df0cb9 0x2a4638d8a909a53 0x224a695c9df0cc1)) (q (w 0xb545824bef97de 0x7fc1f5842b0eba 0x29143ad4d2d962a 0x19fc21b8a409a5f) (w 0x5341b14d318c8a 0x34d60338bc49a67 0x1d1269bc5270e05 0x28fc2a74d399542))) (q (q (w 0x28b62c58a2c9a77 0x34f62c384370aa5 0x34fe322867d0c9d 0x15326a0c5270c81) (w 0x15822d4c5a50b52 0x1dc431e4d438236 0x2bf60f38afc9a8b 0x162453aca7502c9)) (q (w 0x351e07781e70b7e 0x11aa54ec0851539 0x5926a4c6a10d2e 0x7cc0b24d4b81da) (w 0x16fc2a94d4d86e6 0x7b43104d4f81de 0x35462bd85d50b7e 0x7326a9ca390681)))) (q (q (q (w 0x18fa6aac75d05c2 0x13ac0e64d578a5a 0x356e07c83409ab3 0x125a6aec20502e9) (w 0x182c3ae4d5f88ba 0x32b4657460b8d9e 0x22a645488708d9f 0x190240bc8171121)) (q (w 0x1e4c4484caf8a32 0x15cc27685749ac3 0x167c10f81749ac7 0x80c53d4d65871e) (w 0x359e2c889fc94f7 0x44c6b4c36f06a1 0x22c0b84d6b8652 0x16246a74d6d8406))) (q (q (w 0x35be65084109a9f 0x35c61c7821102e9 0x18826b9c1e10c41 0xbe420a4d7583b6) (w 0x117434a84be9aef 0xe861d0875a9af3 0x167c1c787710e69 0x35ae1e98d6a9af7)) (q (w 0x15ca6bec20b0c81 0x15c26bfc56f00a2 0x1052232c14b08ca 0x206a6c0c3c503c2) (w 0x1242ba47d98fb2 0x361623386749b07 0x361e02785950ae9 0x19d402785910ae9))))))) (q (q (q (q (q (q (w 0x13c2ba4d8988ce 0x3636109863c9b17 0x260e32689830dd5 0x1a542308a311951) (w 0x80431e4d8f800a 0x1d5c65a875a9b23 0x36560f88b189b27 0xd42670cce10c79)) (q (w 0x16c23ecc1b30fb2 0x76420845b18b66 0x1abe15d86ae8b67 0x153a6cbc5fb0c75) (w 0x17bc2da4d539aa6 0x139c274875c9b33 0x13ac06082dc9b37 0x10e0e481730086))) (q (q (w 0x35f216ec3c706a1 0xbec37744eb8bfa 0x367652986609afb 0x19d2648c81d1921) (w 0x1a5422e825f1b0e 0x367e4eb87489b0f 0x268e2ea83c71345 0x5ca6d0c1ed0821)) (q (w 0xeec1b34da380f6 0x369e293849a9b4b 0x5e26d4c2570509 0x36b609e8dab80f6) (w 0x2002676c13d19d9 0x24424d4335866a 0x36c612b83649b5f 0x8e011802b02ed)))) (q (q (q (w 0x5e25d6c0491759 0x36d62ce8db38122 0x3826dbc1cf02f1 0x15f44aa418f831e) (w 0x131c2214db9929e 0x265a6ddc491195a 0x26941a94dbd81ea 0x282e0558a0a9b7f)) (q (w 0x2d0216ac2d50dad 0xc1c50a4dc188a2 0x370e0158442942b 0x16fc57681d715e9) (w 0x19de36486769b8b 0x371e1e783d1143d 0x197433082c90495 0x372e1c389e29b93))) (q (q (w 0x23c2680c6831a01 0x3ec3c348f183e6 0x36c0e34dcd81d6 0x144428e84a8838f) (w 0x352e0e88d4a9b9f 0x3746014801f04fd 0x1892433c8670681 0x15c26e9c50903be)) (q (w 0x1b526eac1410b26 0x562170c2e109ea 0x269c092881b15ca 0x1fec39e44f58e4a) (w 0x212629b88488e7b 0x5926ebc25706c1 0xf846664c6b98d6 0x19417c87ba999b))))) (q (q (q (q (w 0x53c51047bb86fa 0x376621b86509443 0x376e12a813d06c9 0x54a6eec0570511) (w 0x10420a9c25501be 0x27fc2af4ddf83aa 0x3786032816a93ff 0x10aa6f1cbad02f1)) (q (w 0x31cc32f4de5840a 0x379e2e58a9098e7 0x299a6f4c5090c4d 0x13bc2344a6787ca) (w 0xf941b14deb8ce2 0x37be3648cd29bdb 0x10aa6f8c59f0e69 0xe941a24df38422))) (q (q (w 0xede2ce83b69beb 0x2272615c5bd1855 0xe2c6f24df78f26 0x139e27386429bcb) (w 0x314c268870f1595 0x37be3488dee9bf3 0x5ea6fdc445092d 0x37fe1c58dfd810a)) (q (w 0x1b62700c13513f5 0x380e37e870309d2 0x1aba702c59713f5 0x13146e144cb8996) (w 0x370e2cb8e008d5f 0x30726bcc5951af1 0x1a145fa4c1d8e3e 0x30a633e8c2897eb)))) (q (q (q (w 0x220a57ec58915f9 0x75442748838e4a 0x315e2c68c56909f 0x318a67ec00919f9) (w 0x1c946a14c6383ba 0x36f61b78dbc9a87 0x22d2424c57d1091 0x1a3461148b5800a)) (q (w 0x33ae28b8cea9847 0x1eea187c1e1061d 0x79c52f47bb83de 0x31d63408c7494bf) (w 0x13725b6c68116d9 0x1c946df44dd8bc6 0x27fe38e89fe9b7f 0x41a423c5d5108d))) (q (q (w 0x31da080c101000e 0x1c6c61441078d02 0x22d603e88b49853 0x2b8a611c58b1845) (w 0x162452f4ae3895e 0x137627d84dc94bf 0x13ee24b802b1951 0x1282639c71b18e5)) (q (w 0x2b6263bc5b90b7a 0xcd42a74ad98c8a 0x19745ff855a866b 0x2ffe44a88690896) (w 0xe5c0688c391581 0x9c41a1833f0582 0x1fcc3c98ad306a6 0x90c3918329103a)))))) (q (q (q (q (q (w 0x9c414f833e8583 0xca43f987930582 0x2864138429f8486 0x1c8c3408c3b0596) (w 0x1e0a160c1070486 0xd4c00c8c3901a2 0x26044c783430ca2 0xca43f587e91466)) (q (w 0x1a0411687230c8a 0x441a140198486 0xa7e1948793053e 0x193c25b86df1865) (w 0x9c414f88910ca2 0x1e5c44f801904e6 0x191412186810ffa 0x41c11683290582))) (q (q (w 0xb0625b8c2e8033 0xb0439d85390e31 0x193c36f82a30032 0x2fec14f88910ca2) (w 0x1a041398271020e 0xb0632287230486 0x152238cc2350685 0x15f421b873b958a)) (q (w 0x1d9c6ab47978a6e 0x227e51c83468ecf 0x36fa50cc24306a5 0x31da5fdc98f1316) (w 0x2c742a78c339b9a 0xd0c6b086509877 0x5944ce89789aaf 0xe5c1cc834e9ac3)))) (q (q (q (w 0x2d2e5a5865e9b7f 0x1914700c44b0cb9 0x382608d81669c0f 0x382e00480050209) (w 0x156c0878451157d 0x21d42f44e0d9a42 0x112c2b045e98fea 0x1a9c32648758e42)) (q (w 0x10d638984351c1f 0xcc608f833106a5 0x384628685091299 0x1aaa709c3851b61) (w 0x1c4c328864d054e 0x139e273863c854f 0x385615f82c90ddd 0x385e1bf82571785))) (q (q (w 0x2a4270cc9811099 0x328420749d793ae 0x386e1e3871f0652 0xd441a7803b0255) (w 0x13c02985708257 0x11402485709c3b 0x38860a285729c3f 0x1d0a50dca1b0e91)) (q (w 0x115a711c7370bbe 0xcac4c248399072 0x149428c84a8930b 0x189425786209c4b) (w 0x38a627b87029c4f 0x2e122d9c3cd0b65 0x38ae1a08b858e16 0x11bc716c7790a9d))))) (q (q (q (q (w 0x216417a850f1c5f 0x1b9426a87f5143e 0x143e16286251c4e 0x1aec3ff8c770c45) (w 0x1fd616282f70dca 0x188c50f84b50c99 0x1b8c37286bb0dbe 0x1c3452a81e105ee)) (q (w 0x1d2416287470e72 0x258236fc5dd079a 0x100411c46e39a2a 0x5040bb8b090052) (w 0x2442bd828912aa 0x1cd448189371506 0x1a744b244018af2 0x143c36f88598802))) (q (q (w 0x2204415841305c6 0x203c519885d1496 0x6b439f8405101a 0x29543a4897b03c2) (w 0xf342ee87470e72 0x259468289608a1f 0x3416200869d0d2e 0xb8c0d6873f080a)) (q (w 0x1d2435986e29c63 0x31dc60a4e338bba 0x78471986c11c6b 0x1ce43a482c50ffe) (w 0x38ce1e685dd0e8e 0x38de35d86c112bd 0x38cc34e86971c6a 0xb1414e87ff1c62)))) (q (q (q (w 0x143c1a287390e92 0xdac1bc83771256 0x2e140f08afb06d2 0x38c61e685dd0e8e) (w 0x287c63b843b0aa1 0x1b0436182310ffe 0x1d24359897b0dc6 0x27a43a3873914aa)) (q (w 0x252a2a8c4131056 0x2e6a719cbd10a0e 0x389c719895f0462 0x104c418888113ee) (w 0x25345e8894a9c67 0x1a5c3508e330b0e 0x1d2471885510d3a 0x143c1a2873914aa))) (q (q (w 0xdac1bc83771256 0x2e140f08afb06d2 0x143e1e685dd0e8e 0x15463c187e50499) (w 0x2f464818385126d 0x38c6048814102ed 0xde42d989c7067d 0x6d401b87868b67)) (q (w 0x3dc0cc80e90366 0x6cc01b81b481d3 0x37340ccc185006f 0x1f2407480eb1c67) (w 0x189471384d50942 0x220441487d30c42 0xddc49540e99062 0x4841648ac09c6b)))))))) (q (q (q (q (q (q (q (w 0x17745048ad701a2 0xe447184e39931e 0x8b471c892b126e 0x5c19d80e30462) (w 0x240c541857b12aa 0x15e42ee83cd0e92 0x1e0c3f2824a9c63 0x38e60688c390fcb)) (q (w 0x6dc06980390fc9 0xe632c8e390366 0x34e06880d30365 0x196625087c91c65) (w 0x1d1c39c80f51c61 0x104441483cd0bba 0x143c1e681e10676 0x1fdc25886528fcb))) (q (q (w 0x15143e2862309aa 0x3e4258c1850a86 0x22042ee80d3006e 0x4b40d945439062) (w 0x1dec25887af025b 0x150c07c857b01f6 0x29543a488311102 0xdac2d987390e1a)) (q (w 0x2e143a387e5057a 0x17740f0850f01a6 0x61409640d3879a 0x1dfc3bd87c30f5e) (w 0x10043508a82825b 0x104c17181ad080a 0xda42d9873f01a6 0x1f9415e8e3506d6)))) (q (q (q (w 0x17740f087d3170a 0xb8c68240d3879a 0x101444888330826 0xf340f081ad0e7e) (w 0x1b7c17188588367 0x34c41488790826 0xda41b58e350366 0x10143f285b3057a)) (q (w 0x2e140f081ad0e7e 0x1982069c3cd0bba 0x292c01c8c3b089e 0x221c44787db14a6) (w 0x253445f84371122 0x1a5c350895f1c6e 0xb142ee867b0d3a 0x135432c403981f6))) (q (q (w 0x1f6c43c86251c4e 0x3ac07c88711316 0x1b1c3bf88a68367 0x25b456584db089a) (w 0x189426a8c768963 0x4b43e988790c42 0x3ec07580f91b9a 0x6dc0188b1a825b)) (q (w 0x221443e87db1566 0x136c27084d50c4a 0x12f443d44e18bba 0xa8471385010866) (w 0xa443fb8c770546 0x194a25ec7c50f92 0x21e431085471892 0xdc3ea87d31302))))) (q (q (q (q (w 0x4b427084bd030a 0x3e4162897b0962 0x1d240d980fb01d6 0xbd450f44b18bba) (w 0x189471384bd8f5a 0x150e21d854889c3 0x1f143e487f718ee 0x1f6c4f48037030a)) (q (w 0x784270888510f6 0x1b043714037858a 0x3ac07c812d006e 0x78452a87470e72) (w 0x17744bd87490d66 0x2a40da4037879a 0x1fe43ed818505ea 0x1dfc44287a70f86))) (q (q (w 0x157c26d803d09c2 0xe425880371596 0x3e4162870d12f6 0x1ce40d980fb01d6) (w 0x7843a48a550e8e 0x1e0a01bc3cd0bba 0x1ff43ed87c70332 0xdc3fa82f7110a)) (q (w 0x78407c80eb01f6 0xb143a3873914aa 0x104c2ee83cd0e92 0xdac1bb8e3501d2) (w 0x2e140f085b3057a 0x1d1c39c8a550e92 0x34c28783cd0bba 0xcec0748410806f)))) (q (q (q (w 0x1ce428780d3006e 0x1d240f08a550e8e 0xd9201bc5dd079a 0x1a5c68a40398282) (w 0xde407a8afa8153 0x21467e800a81a7 0x4b62cc80790122 0x257c70882ff13ed)) (q (w 0x239c371845f0d3a 0x3f410785750016 0x4b40bb817901fe 0x243c47f85990282) (w 0x1acc1c380a912a6 0x371438d871d0e92 0x2e1401b80d312f6 0x4b61e681e10bba))) (q (q (w 0x1acc09680a91265 0xdc38f871b0e92 0x1932096c3cd0bba 0xa3c45286e10dba) (w 0x151c26a80e9051a 0x2ff431086251c4e 0x20ac41889811102 0x4b471a841115f6)) (q (w 0x2e1401b87070e92 0x3a61e681e10bba 0x161c4a586a10dc5 0xdc38d80e90152) (w 0xf342ee87490d66 0x6661168928825b 0x34520d9c22d124d 0xaf40cc81b30d2a)))))) (q (q (q (q (q (w 0x1c6c074812d1c6a 0x1d245c286b3006e 0xde0f085dd079a 0x3a635080910511) (w 0x1044096c36b126d 0xf3401b88d91066 0x30c4326419983c2 0x6ce3228bfd086e)) (q (w 0x389c27c850712be 0x26042ee85870c4a 0x104c46b888111a2 0x38d434b869d0cf6) (w 0xdc46c88330822 0xd12147c1e1079a 0x1b9c19586230a8e 0x1f8432786510f56))) (q (q (w 0xfc13f824b044a 0x1ad40458bd50476 0x191461482ed05ee 0x252c4a688c50e36) (w 0x26043c985dd051e 0x2204469889711a2 0xda420982e311ae 0x1a7433d837706d6)) (q (w 0x104471a86a10d2e 0xf3401b88d91066 0x2a24312428f83c2 0xa3c47c89010a0e) (w 0x22042ee869d0d42 0x104471a837911ae 0xf3401b88d91066 0xde4481428f83c2)))) (q (q (q (w 0xf3446c88330822 0x1bfa162c1e1006e 0xb42218a61098e 0x12643ba825704a2) (w 0x3a439a82870936 0x31ca074c5a10122 0x1b94374894b0c8a 0x19fc0d942f58a0e)) (q (w 0xbd44a7896109f2 0x2604143823b04ae 0x13dc0748e2711a2 0x177446b88810c4a) (w 0x38d40cc828f058a 0x104c171841106d2 0xf3401b88d91066 0x101439f861503c2))) (q (q (w 0x253c28488ea8367 0x3a40d9808b05eb 0x235c440862509ee 0x66414782c50bba) (w 0xb8c20883691c6a 0xdc46c88330826 0x1cfc30a81e1079a 0x10141478401080a)) (q (w 0x104c17181ad0e7e 0x38d41bc836b06d2 0xdc46c88330822 0x128201bc1e1079a) (w 0x31ca074c54f1b9a 0x66632286b50cfa 0x1c40d9c7770f31 0x83c0458178851f))))) (q (q (q (q (w 0x1fe43f1824a858b 0xcee2838a1a8497 0x2252200c5070ddd 0x191470384371a26) (w 0x169c39e44138e42 0x117e4f48801187e 0x12c62e685b91965 0x5e2270c5d50e91)) (q (w 0x46c6b0450f80f2 0xef463445458e4a 0x13e4223847c8b4f 0x194e0a385728b67) (w 0x8614380210501 0xaee15d82b90355 0x14ca32cc57f12f1 0x14ce272846b0d92))) (q (q (w 0x3582094c77b0251 0x361236fc1d9022a 0x17345a646e184b2 0x1c7452a46e38ba6) (w 0x1b9e1c383628dcb 0xf141a88a0f12d5 0x1c1e1d68d5a8dd3 0xd4239ec433157d)) (q (w 0xca4392836f0236 0x1e9e11682768f33 0x115e5a6883508ad 0x1ebe0bc80db02f5) (w 0x1f1e1a889e10685 0x59a3eac24315a5 0x31fc33147e581ea 0x1fd63b287588cc7)))) (q (q (q (w 0xcfc1e782a90031 0x28cc38d83290faa 0x193c3f48a53131e 0x191411687eb1302) (w 0x348c1b148018d02 0x205c327485986c2 0x21f64008270902f 0x11f2453c5a5143d)) (q (w 0x2a5419f48bf8896 0x2316116832904ee 0x20e247cc11b17f5 0x111415948398f0e) (w 0x3fc0b842b386ce 0x24a608f855e924f 0x2eaa4a9c1811255 0x5040bc496b809e))) (q (q (w 0x167409c89b893c3 0x14423649f78122 0x2eae1e18a1e9637 0x1ffa5fdcb511129) (w 0x103a618c3a70756 0x8b443e4c49938e 0x126243ec6810486 0xcb45e04c7f811a)) (q (w 0x1dfc6474d058656 0x356e21b8ad89a47 0x1ba5cec44b1739 0x7cc20a4d858366) (w 0x3f40988d6c9c23 0x38c61dd83609c4f 0x5ca719c3f7162d 0x9c271bc57519ce))))))) (q (q (q (q (q (q (w 0x14c6c54e399782 0x262c5298b9c9b17 0x14e029846a973b 0x105a71dc6b9143d) (w 0x1fbc5ea4e3d867a 0x10f47064e3f95d2 0x1d4c2b94e418a9e 0x894144475386c6)) (q (w 0x39162ea861c9c87 0x11f2723c5070b02 0x287a326c64d1662 0x2a42598c6a90d4e) (w 0x3802556c71b155a 0x2ab44698713112e 0x112c35a871b1522 0x392603981789c03))) (q (q (w 0x238a725c22d067d 0x13423548e39622 0x2c461dd8798809b 0x592726cbf10ff1) (w 0x15c7214e4f821a 0x2d42728c4850ca2 0x1982729c0f5086e 0xbbc13b4e559782)) (q (w 0x10f43284e578452 0x178c2504e59845e 0x39761e08c649cb7 0x2fda72fc0d71805) (w 0x9043bf4e618ffe 0xbec2074e638ff2 0x43c08c87869ccb 0x39a6030877e9ccf)))) (q (q (q (w 0x103a735cdb108d5 0xa8c3754e6d85ee 0x1e743fc4e6f8dde 0x39c61bf842c8f3b) (w 0x1bc2739c5bd0c4d 0xf043fe4e75895e 0xf8c7384e778796 0x39e657889989ce3)) (q (w 0x30ba5c0c0fd1701 0x1c3432f4e7b981e 0x39fe35a8a911cfb 0x249a740c0991335) (w 0x49c3bf4927810a 0xb1c165865e9d07 0x4ae3d8812a9d0b 0x287a3d8c2410f05))) (q (q (w 0x9ca743cc6309fe 0xa7e1168645053e 0x2792744c5971b65 0x7d46bb49e5886e) (w 0x3a3607d877e9d17 0x134e26f84d30ddd 0x158226fc1270f0d 0x399c3c38e8f88a6)) (q (w 0x10ec62785489d23 0x1fdc43985c0989f 0x31dc2a184a08b83 0x9dc15f824e8a87) (w 0x171425447f784e6 0x9da749c5c310e7 0x399c63b4e9580ca 0x3a6601f82729d2f))))) (q (q (q (q (w 0x2d1a74dc23b0ce9 0xeb41a34e9d9782 0xa444104e9f845a 0x8c41a342918762) (w 0x111c55f43b18756 0xe046f648218872 0x39fc5ec8d02957f 0x3a8612e86749bdb)) (q (w 0xf861ed83e10531 0x5c13b4ea386c6 0xb9c3fc40118022 0x89c1d58346802f) (w 0x3a9e39b84a09d4b 0x3aa63a4874709b6 0x189202ac0ab00a9 0xba43fc4eab89a2))) (q (q (w 0xbc400b42f385e6 0xeac1d38e38802f 0xefc1e487f885e3 0x3ab61a5840e9c73) (w 0x3abe219844d1041 0x3a62758c207120d 0xc41394e99806a 0x3a6674c85610076)) (q (w 0x1bc2759c5d71241 0x12ec73a4eb5896e 0x134e26985a50b82 0x39d65fb8eb50941) (w 0xd1a199c3331175 0x158245dc227075e 0xbf40fb4eb5823e 0x3ae61f2875a9d6f)))) (q (q (q (w 0x3aee226805d0901 0x301a75ec13d0015 0x215c00b4c07823e 0x5e3bf8d8504d6) (w 0x2a068c0d10251 0x1bc2094c1750262 0xf0c3fe46f185f6 0x39c618e8e7090af)) (q (w 0x10ac217831107bd 0xf7450a84269d7f 0xf7c50a842c9d83 0x10ac1ed8a149d87) (w 0x19143274ec5885e 0xd840dc81529d8f 0x54e45e82990746 0x3b261d383ab0ff9))) (q (q (w 0x1942765c44d0ac1 0x14a43204ecd8c8a 0x1d7417081cc9d9f 0xfe61fc8d549da3) (w 0x23ba6aac0f51201 0x3b2a477c0f501f2 0x3ac44864ecb824e 0x80c46d4a4f949e)) (q (w 0x83c46e48db83f6 0x3062758c8db120e 0x8433984f705c6 0x25f612b869912fa) (w 0x306618f869f050d 0x3b4e048859d02ed 0x3afc1d983b51d85 0x27a45ff43b38ed6)))))) (q (q (q (q (q (w 0xc2418982989d87 0xd041d3845e9dab 0x10f4322877f065a 0x287a22fc9e90a9e) (w 0x37342a74ed78792 0x25143b58eb89db3 0xfcc1f682988ed7 0x2b3e567854e9db7)) (q (w 0x343276ece170da9 0xc440a94d0d8622 0x54e1f28429060e 0x1d5a068c0fb01a1) (w 0x16744dc4edf89de 0x3b8e75e89369dc3 0x3b961d58231067d 0x4242d68c1106c5))) (q (q (w 0x3b743ac45ad822a 0x299c3b583b90bf2 0xee649b8ebf07ca 0x253a3b5c5250951) (w 0x2f460ae8bd11b6a 0x932608c6b90ddd 0x62c760424d858e 0x109c18881a70317)) (q (w 0x1e409b81709d83 0x10bc18883dc9dbb 0x16746d64de59bca 0x368e2ce8da29dcf) (w 0x2a39ec4390e79 0x1e1a774c1430292 0x2f42775c0e701e6 0x3b825e8c95b040e)))) (q (q (q (w 0x2f444904ee18122 0x27a43228c4e97a3 0x27411c4eed9302 0x3b6c59982989ddf) (w 0x1dce3b989449667 0x1bb2513ca27081d 0x2e842ad4ef18d7a 0x1dcc7384ef38896)) (q (w 0x18544b28921136e 0x8411c82808ee7 0x3bd61838b049ce3 0x84477bcec511f6) (w 0x3bee2cf81749df3 0x3bf609c820702e9 0x3bfe43a89df17b5 0x37ae34b8deb0ce9))) (q (q (w 0x3c066f58b970ce9 0x3bea781c59b13c5 0x2d3c3774efb8426 0x3b0e7618b1c9e0b) (w 0x14dc6a885bf1961 0x35463b18f029963 0x27026d9c5a11b65 0x23c60c4f078b7e)) (q (w 0x3c265508bd49833 0x265a785c0570901 0x3c3629b854f170e 0x350a6f4c1f51bd1) (w 0x7846774d2b9a56 0x3c460928f0f8bae 0x337a789c52d0c85 0x141c52141918322))))) (q (q (q (q (w 0x268c4bc4a43963a 0x2aac4bf4f158baa 0x4942f288c29557 0x2bc635a8af09e2f) (w 0x1cf278cc2d10399 0x8542134f1b823e 0x1a743b687349e3b 0x81c76e81289e3f)) (q (w 0x1a5c3698cd28253 0x3b7603c800a8da7 0x1dfc3714f21810a 0x1394221849a9e47) (w 0x37aa792cca90946 0x1b7423e4f2780f2 0x11f42e68f1a8dbb 0x112c4b6896f10ea))) (q (q (w 0x3c6e29b87251d96 0xa12794c8331171 0x3cb602b8f2b8476 0x2cb2797c9df1c0d) (w 0x112c703847d0d66 0x20e601f8838965b 0x3bc1b981e51e19 0x3cce14e86ec9e63)) (q (w 0x372279ac98b1a85 0x31dc24a87e7088a 0x1894620843109ee 0x27a444c88790a9e) (w 0x1f9e434886d1316 0x8cc6178e771a15 0x153c5208d3b10b6 0x370470687fb087a)))) (q (q (q (w 0x175438e85bd0fce 0x19140f985370962 0x1ae4123865e8467 0x37ac00282388fcf) (w 0x8947954d0b855a 0x370629b88491dfe 0x342e1428d0b050d 0x105251fca3f0a91)) (q (w 0x16cc63b4dc99e52 0x3bfe41d85b29c1b 0xb243a24f2b89ba 0x102e20584d29e6f) (w 0x1c94765844d1741 0x2e865d08d429e73 0x120a63dcc7b02d1 0x32241f844839082))) (q (q (w 0x226446b8a8087e3 0x1b042ad886d15ca 0x3b0a540c4510bc6 0x3c7a644c6450a6e) (w 0x86477b4ec38b3e 0x26ee52989ba9e77 0x191459686a5147d 0x210442d8a53086e)) (q (w 0x28fe29b8b1d10c2 0x370276aced51a6d 0x210422587791e16 0x14dc4a7887510da) (w 0x3c2e2d089e29b83 0x2cba780c2571e01 0x3cf658283b50da2 0x212443489e90669)))))))))) (q (q (q (q (w 0x10dc2be853710ea 0xd422b43358c8a 0x59c32c85610bc6 0x3cfe29b87b910d2) (w 0x8d443383cb144d 0x21943c983470762 0x153c5a8882b11a2 0x3bc61768ef0944f)) (q (w 0x4647a0c05b02cd 0x10dc7298a270f72 0x396a7a1c3790a6e 0x14dc79f86591d22) (w 0x2a745388efa9cb7 0x38c07c89130426 0x3c9c6854e918b3e 0x258434b82571a17))) (q (q (w 0x3c9e2aa846f066a 0x27dc49084cf1555 0x1c742aa8f27129e 0x11145564aab92d2) (w 0x24476985e509f6 0x3b4e4a78bd10d42 0x384c4b086b50826 0xdac49b8aab0212)) (q (w 0x167c4b486150a6e 0x10dc5fd8e069e4f 0x384c4b086b51da6 0x24dc7488aab0212) (w 0x25a438e86150a6e 0x4a2555cf270b3e 0x1542094c2071bfa 0x103c01d82bf087a)))) (q (q (q (w 0xd4460389990a9e 0x26b4525882b1516 0x201c4078a33131e 0x248409480e30682) (w 0x2aac19483c71e2e 0x1c7413385371e4e 0x384a555c59f12d2 0x21d426789610272)) (q (w 0x10dc689886912f2 0x25a438e85370aaa 0x8946d4896097f7 0x1e4c46b83451a06) (w 0xf344bc887115ca 0x27dc0488921099e 0x15545fd894f0d42 0x24dc74889690e3a))) (w 0xbfb86d6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(8,89464347826477860678443013),(11,28318010481231592109362026169226212608950256320516),(12,108202661146028063708250153),(16,8560118009301034123397),(17,7969880750134456926341),(27,572010483352567839),(28,968375087236694169),(32,128450951049373550557331463),(33,4503229785279919867520021058207892),(38,1035941177416278159),(41,1035941177416278183),(42,59847953106111429574983815),(65,7969916788280344584325),(82,5801001898111737049873366395265028),(84,130857387237473),(86,72845455265533977341075596),(93,127006949040225),(98,6494006103054195196039),(100,1153061708514058399),(101,72845455238512379174199438),(104,1992383481145135898630),(105,2398355985747843219481),(107,12544200349668402716691),(108,1042370297902406326266942881811),(116,841826430791996211116215140358),(128,10470228117),(131,1612349146650828841),(148,68010047175517984443801748),(149,3456776133339891872641972057149234950594150404),(150,12214345785),(169,42540468409462913530623630655437938840),(170,963870386419859607),(172,12618104422856248598550),(173,963870386419851397),(192,15099961385),(197,3914970574576477838235788318580891),(199,986374640124461203),(200,557139212270719283052967755910),(204,4685981958111276548134),(208,127001042673703),(217,145686498689028),(225,7969822190145161576469),(227,8191075032088595030158),(233,77380661344279578776371383),(281,11651533049071419511972054100295242632721779839886805377908742),(293,17531416839961858464342022),(294,10847144917140509089798),(297,11437512786193770922015),(301,1040432681274695839),(303,8560329690579020873862),(310,7969822190145161576581),(314,97020134199069293020495880),(316,1878051628054626324),(327,21762140573662811898560516),(328,2361457992901016780828),(331,1144019871287656606),(335,8783169812913649663997429730844710),(339,110025384171172074539810884),(341,126941195826498353548787724),(345,846811137941312933839655075927),(349,8744747577974843482260),(350,19647332235249631396921376),(352,886454532439265270389927125028),(354,65288783422203759506407569),(362,1144046262788145329),(364,67102172214685994126139542),(366,767561212105432901075004178454),(368,131957436235919),(376,402911604487585484466397438447975877722116),(377,1783487578738401321),(378,109960827248721),(386,33852284393686771224117264),(391,38387453493345594139607071),(400,7121262964898364047376),(402,5192891141994123632034088530215056),(408,93696104843579114092019731),(409,124826092412243085021913125),(410,4501537035371848212502),(413,2576145827361938038853907807453232),(422,11437260579666835849238),(426,127006949040254),(427,21103725755664602793293956060455157782),(428,26296719373020321737285652),(461,1270082716897075218),(463,105565801250971),(464,1153061707239088283),(472,1387144423116480532),(473,77077322904561673680715933),(475,68009493773195773224362132),(476,42540468436697594247260477473874772022),(491,38083524784862568542208030),(492,945882303675396962261433434142),(494,106115691282591),(495,140200686117036),(496,106115691372716),(499,65289115531152180200521864),(504,1153061707238965407),(508,77380661294709194334920854),(511,1035950524204638342),(512,111225344864159682557190192),(513,534855084150508445653827526803),(517,61146779975911888688663123599884034076),(521,272378244514519284621985259577),(538,13134590744419268927561),(554,12027664488512367419431),(555,30830929165428868883472390),(559,312072712520559652171663816155173236339272512182583302),(562,8191327264457945768071),(571,911158025127196106314228301833),(575,12654903335411828588624),(577,128452205653182433972502536),(592,224306412503116),(600,29319808829440774092619796),(606,18611017558423014092934938014148599854),(607,8560262140434176327816),(609,1950089428332740633),(613,16108069005),(615,139652339318879),(617,911158024905799160728799019036),(622,124826276857160326758129737),(623,15089828495700107870212),(624,14093884489946423287870),(625,77379812753510446111588504),(627,9445746396616225054880),(629,77380661308242536426627217),(634,28412966823209472484630559),(637,8560262138234951344264),(647,65288783422205408773849223),(650,70125667463443971732283528),(663,39881383643390443131807643919503704200),(664,15347983836291233349664),(665,631421661064923781390836826246),(673,123322977823560946099568718),(674,232759326963668714166191071252),(677,240188780772717483831203201044),(680,30829305680793252013326340),(686,12617996333166656798742),(689,10367493556174091501590),(691,111527244034444843116969992),(699,8191327264457341788313),(705,227807566622059739684645552148),(723,14905261980171404451881),(724,1531276106215915540),(726,455617247462238665378004934679),(728,9445746396066468855963),(729,812120101421584155593287475268),(736,3542193746400837730332),(756,38084705520614419095715870),(757,38084668604606074516504606),(773,9445881516149314142367),(774,905316444572688532),(776,255044968012316256794170769481),(806,267426484172910318936398544964),(809,999917878961954963),(810,1603338648190296100),(812,12618104422856248205334),(817,59487456041162078251922754660907933734),(820,70428452361209932601024662),(821,70427898954367079189643417),(827,9408924972660920205478),(828,101167350997015),(855,14832672917),(871,8560262142083645120710),(873,140203236122793),(878,6652910157998339747933598561910852),(879,2393557092557860819272888177860628),(880,1044962121572753543),(881,1783478785128718412),(882,14093884482799195054142),(883,104465886945430),(884,2393485283571957786742675004956694),(888,111225344855152482161532969),(899,1387144423116521501),(908,1387139474911297541),(921,1785067471473744751977227037753366),(925,257519336712206529777726160904),(926,3320765254175459262470),(928,71780887918211005427820056093351346208),(932,1720444884026638398),(933,1589840494832894014),(937,77682892722613245707739286),(947,77077913344508114605703313),(949,1013429776953229457),(953,68009198620786991022211102),(955,213856219611140),(956,1638469),(957,216055242866692),(958,29319919527920164615618633),(959,218254266122244),(960,124824616366432827151122451),(961,222652312633348),(962,3318039),(963,224851335888900),(964,48664761806122537024356420),(965,58337681405931764137058449),(966,3449113),(967,2531609),(968,2810165),(969,3547445),(970,124825944559043676800860182),(971,3837337146331429937160),(972,1396163717401862169),(974,145689183371308),(975,3318025),(976,3350793),(979,10920940896786848227336),(980,3481873),(981,216057927548972),(982,33853243727977340482420752),(983,7969822190145161552008),(984,14942110420226847948804),(985,314456417052422382028715196441),(986,153387912511564),(989,26598766387497142648471569),(991,3514649),(992,3547417),(995,292172589687836833353583214612),(996,3350811),(999,3514653),(1000,3547421),(1001,3383583),(1002,93696104915640006732079145),(1004,19608019637851744244579809760379093014),(1005,3547423),(1007,3350817),(1009,3252519),(1010,10330573028832560988168),(1011,886400735609443500039457923119),(1014,96716463916146682937737233),(1015,2941225),(1017,3547433),(1018,140203706032318),(1019,49187399129987718734583325122975825926),(1020,217707194990636),(1021,222657145061452),(1022,222105241501740),(1023,224854020571180),(1024,10957937993564757090345),(1025,167679415926828),(1028,2548009),(1029,3449141),(1032,1153061708312879287),(1033,999917878961954969),(1035,267426484172766186153988898852),(1038,3547447),(1039,3481897),(1040,222855504012178968680335556614),(1042,972895730502197383),(1043,869295344739147911),(1049,3547457),(1050,3252551),(1051,572010484829044765),(1052,30830486416546751095914500),(1055,3023177),(1056,3481929),(1057,1785012995462407642489164067422228),(1059,2576106206630961632929005114220566),(1060,463918595274211350),(1061,3210026235790281138196),(1062,107605761626497339751735316),(1063,3210026233041032306717),(1064,1603340847951675433),(1065,15385052969222434914345),(1066,10469515325),(1067,14905261980171605827628),(1068,8486358059002946240680),(1070,3481957),(1071,3449173),(1073,1153054011261911224),(1075,762589200153330994804407975940),(1077,1085494518890561720),(1079,160950945523586523114898718742),(1081,1013431426824650909),(1082,103366958002694580072947734),(1083,89467889817517193542574097),(1086,4685936896273862230057),(1088,3514721),(1089,93694961046367352297766943),(1092,14093884494344604074046),(1093,3449189),(1094,77378373754333815083688096),(1097,9445602263833815277713),(1099,3449191),(1100,3481959),(1103,1535760462040563732),(1106,63473212942076378570752009616767696940),(1107,28715419661567709145317420),(1108,103669742742809814099181590),(1113,3481969),(1114,1040442027190591623),(1117,11363446575725979869204),(1118,1148519072331563158),(1119,812120101642945084477869203524),(1120,8052963399303364421297108674592772),(1121,2576158201926037273334191793561622),(1122,31434285171501022612627464),(1123,1391671665465507876),(1124,77380661164109754017374368),(1125,19647258430255639380131872),(1126,3137877),(1127,77378373745326616365760657),(1133,725166961448943632),(1137,18777313062001057206815743967708217352),(1143,10470227989),(1144,711652310518341665),(1145,101709120864280),(1148,1022566885453503851782761398297),(1149,77378373727311667630702749),(1170,227805752716839498075793948684),(1171,55616823422432118175875205),(1172,846786653651262990050518294547),(1188,105015844151461),(1193,15100870713),(1205,7969822193993922060423),(1206,103366958043230825345597513),(1207,103366958043227526810714191),(1208,7416352313389977116820),(1209,84122438606985),(1210,2892073),(1211,2892057),(1212,12618104422856315822102),(1213,1720444882952806462),(1214,4103651570837539401708459397597514209157849192),(1215,14093884496542821785631),(1216,3416421),(1217,34156213174255431224787012),(1218,1387141674538827801),(1219,169328817659929),(1220,1148536666665377990),(1221,3383639),(1222,2810185),(1223,3383607),(1224,2547993),(1225,2393542229418227824032738944663572),(1226,35666558584841949149339670),(1227,84628017358724685541613588),(1228,14093884496544566927422),(1229,544759509646406076895413289100),(1230,2810137),(1231,84931392682915844300881942),(1232,106692389477358200485765142),(1233,849265253923603832262216835094),(1234,12617996333166656643094),(1235,11437373172956122243103),(1236,1531274456679915540),(1237,999917878961758361),(1238,3383679),(1239,87421443301508),(1240,12617964799721787023391),(1241,84627205701971148200394760),(1242,17247764544),(1243,88517129011230),(1244,68010047175512486482985096),(1245,15237542090120239046726),(1246,77380144655275690619568285),(1247,77380144655277889709932703),(1248,35666780080896968117895188),(1249,103065279977135281921474630),(1250,2531613),(1251,2629941),(1252,17249067072),(1253,17248010304),(1254,9445777919610364362792),(1255,1153049062452764841),(1256,104465886863513),(1257,2892119),(1258,3137889),(1259,2576168111189302646921681460396064),(1260,1544783056203186196),(1261,140202632290463),(1262,1153061706769375391),(1263,2941271),(1264,65289927187904618030112904),(1265,1153040265353035945),(1266,1603338647519174692),(1267,1148519072331456662),(1268,3416405),(1269,2892117),(1270,103668968123693699798007840),(1271,227799102960640744570732314636),(1272,1044962120432017577),(1273,11843246595068828188704),(1274,11843246596168339816480),(1275,68009493773203470409785497),(1276,14130642861308592652320),(1277,1040450275608436886),(1278,1013428677843869846),(1279,945889557857576023181557948438),(1280,968384434159108228),(1281,103064505213886385210654752),(1282,8191327264457543114887),(1283,9408812373322373521543),(1284,124826276771579287373799446),(1285,571988146213632262875227684999),(1286,3137857),(1287,2629943),(1288,160950945671164979304068284436),(1289,132506252288184),(1290,106115355779241),(1291,67101249760377172994998414),(1292,767558491468895913001336774678),(1293,314470926191642825358326612016),(1294,15200554017583478210592),(1295,3320765255823988736044),(1296,968375087236718727),(1297,101167351906367),(1298,77380661164109754017243289),(1299,172883715516314694869755772648052890959878),(1300,436896997979717661),(1301,373841655125557252),(1302,1531274455740031001),(1303,1148536666664984729),(1304,127558852092039),(1305,3416373),(1306,108203546823956623799140390),(1307,1265544484398448660),(1308,2793781),(1309,26599393603825494552510484),(1310,26599393603830442690379796),(1311,42540184500271633362975765007025496137),(1312,31435687268180657363517460),(1313,34155733486843123571695648),(1314,140200551833772),(1315,812122821762973238486863740936),(1316,29319845722925072281501716),(1317,3514709),(1318,72846340790327503502999688),(1319,725163659088871452),(1320,8302007728899599098006),(1321,3383655),(1322,14093884494344469831742),(1323,58337459914381446253543560),(1324,1531272256381411348),(1325,9445746394416664543325),(1326,77380661308242536426627225),(1327,436893148883689497),(1328,1144045712428294318),(1329,77379554463061318557016224),(1330,999920078253432979),(1331,633902378027315072781677568160),(1332,7748727257969557929808502066757654),(1333,118207768879236),(1334,93393873276085466114179094),(1335,633898146676301985933656662152),(1336,100615582834820),(1337,72845197092194933510815880),(1338,227807566105550905620778106900),(1339,4169256927622238306324),(1340,1445688469493268500),(1341,65289410566464070132859025),(1342,18777130473263230519975806581998821396),(1343,106389051217826614903808017),(1344,2576158204948905229210321284620350),(1345,13422567513),(1346,103367843513964111937658905),(1347,900819987542515766),(1348,900803494868099096),(1349,93696436785893249061896230),(1350,707149264137011332),(1351,86321931657350),(1352,14093884496544566927454),(1353,2793769),(1354,2531625),(1355,4169256927622842359846),(1356,7969822186296669437973),(1357,7969822186295728988181),(1358,65288783422205409042309253),(1359,534850852282945979700842012823),(1360,3137895),(1361,2109531549725297279084583350173704),(1362,963857191877664901),(1363,1387154318989656084),(1364,3449175),(1365,2832500924919289992714763895119433687481458748),(1366,2576168111189302633407583976308806),(1367,96718751334929821528752159),(1368,96718751479049957943935007),(1369,3449161),(1370,2109610787560398836092709978243080),(1371,2109610786955935926285395525107720),(1372,2109610787560398836092710112460808),(1373,3137847),(1374,314473645684251975838515740710),(1375,1148524020133732502),(1376,2140029502323630850052),(1377,3449129),(1378,103064763441275221303656456),(1379,1387141674337493028),(1380,97019543903250137147949076),(1381,103367843486943064869191750),(1382,1013428677844263110),(1383,257518127565016975216290070548),(1384,70124486732194071404748933),(1385,11437512784544570728486),(1386,1013430327178879174),(1387,1396185707835744294),(1388,1603338648861311017),(1389,2576168112700238546999185020272672),(1390,227807566105550905620778090504),(1391,5152281742740121736583994464714894),(1392,2695479),(1393,1878058225124384845),(1394,3514711),(1395,2810167),(1396,10920940896786848227366),(1397,10920981429183494561830),(1398,1531277205526167581),(1399,1603335348313161769),(1400,886403456061535570322036416582),(1401,109964048244800),(1402,12581116359116990382112),(1403,12617996333166656798775),(1404,972895730301067411),(1405,19647332235249631396888596),(1406,3578974625862586146824),(1407,10330573028833030774806),(1408,107606942200094863701344276),(1409,86867257270295),(1410,106115557081245),(1411,103669742715787666243502102),(1412,141299996352662),(1413,3514697),(1414,2695465),(1415,2109610786955935926285395390889992),(1416,1396220893684228121),(1417,986407080079646870),(1418,9445602261634255151261),(1419,1153061707440439455),(1420,106389641527148872540094481),(1421,1035945575865442455),(1422,1531274456747098185),(1423,1387139474911469588),(1424,27808540847419403025063956),(1425,227807566548349345477079236616),(1426,125731532119097580047204360),(1427,4685909894469454970900),(1428,9445602263833815408807),(1429,1785012996066870552296478654775316),(1430,32704756805980703324639773474162073911052772909124),(1431,9445818464106941120684),(1432,4169455102501000265774),(1433,549700692219197856098387468438),(1434,109963377156150),(1435,130870573684138970530070566),(1436,17281748935912820717339926705188536328),(1437,812122821504678280811744927752),(1438,99136086609449551411879961),(1439,102770058275972432921960468),(1440,1540300898059345990),(1441,169328481959961),(1442,2292179711696774792755625199009824),(1443,1333127616471048230),(1444,812122821762973238486863757380),(1445,59489240650539215899052608955766726694),(1446,217709342736460),(1447,3023201),(1448,15384980911628396986388),(1449,106691540900119108827791428),(1450,2109610786955935926285395525402656),(1451,4169401060404648001568),(1452,77380144655277889710121120),(1453,12101573067495239655494),(1454,17249067120),(1455,17248010352),(1456,84628054252200188107096069),(1457,1148538865956675741),(1458,99437395434389155948429320),(1459,84629862177247794328444948),(1460,102770058257947039296159764),(1461,17281748995341499459303909360840900616),(1462,31132348864502544201973768),(1463,1387139474911428633),(1464,4685869341728152215577),(1465,2695449),(1466,18777313052093003310028687415124893716),(1467,257518127564985448369496424456),(1468,10920801285197929955336),(1469,66497856775238581375606917),(1470,39881383643391652943156546327947608200),(1471,1967621539120760303886273182072840),(1472,66497856775239681491280019),(1473,864776896871931929),(1474,1720444882952634419),(1475,2793753),(1476,1265559879306215444),(1477,12544222867670365216836),(1478,15347983837391013478432),(1479,12654903335411560087584),(1480,240188780625143531241661005846),(1481,240186967199489090452979965974),(1482,72845455256526777146785932),(1483,109413756493959),(1484,1144046262788087982),(1485,38387490413869084560539692),(1486,8376927351593283010995480424947750),(1487,10469777501),(1488,17281749012675380203244990994883747848),(1489,127558852329543),(1490,2393604140929220610521119093817382),(1491,69521204589656107308613785),(1492,101167351906343),(1493,222852783929048802568889098284),(1494,7969961814377993674887),(1495,569520428118450452135226318998),(1496,945824577910340335369708093502),(1497,13171484235866900856880),(1498,9445746394416664543327),(1499,77379554463065167451390111),(1500,77379554476576516559077533),(1501,127558851551271),(1502,65289410679057909577621637),(1503,12214280233),(1504,31131979875570177766735876),(1505,1148524020201087142),(1506,812122821762932697843544236040),(1507,812120101089506725772176728081),(1508,9445602261633180622909),(1509,9445602261634725044384),(1510,1040432681274491015),(1511,131403989049519),(1512,51082761257997363250118686),(1513,2576145825245727450618361171550216),(1514,13208400242012188368934),(1515,1148541614534877334),(1516,828762946816958503),(1517,1612345297286537254),(1518,131951059410985),(1519,846786653983331405525146026057),(1520,65288783485255803959713940),(1521,77380661344279580722790615),(1522,465542171322968919444188243786843137130518),(1523,140754602934335),(1524,100066162040855),(1525,118210990096519),(1526,89466672332408328712167460),(1527,9445602261633114284177),(1528,1787959290313760772),(1529,7121289990348714803263),(1530,13208440776058034642985),(1531,1837530776884428881),(1532,13577312605488242360397),(1533,1557183851317517050654503051743341594133539229153196654614),(1534,12986944727089064181791),(1535,566272399024613354727307357104507089207369),(1536,96718234826097957221507104),(1537,25993897505195122300600324),(1538,38387748641265069291192352),(1539,93696104843582412694151187),(1540,93696104730989123407650835),(1541,869295895434485910),(1542,1531277205727543364),(1543,12987079838376621965344),(1544,111225344837137533896097839),(1545,84628054252200188509888531),(1546,314466089898014509987650600980),(1547,1866199579723284393010110813904916),(1548,8892235968219517862033),(1549,108202698242201285109932073),(1550,14093884489946423025695),(1551,1148536666665377993),(1552,93696289450634738238152742),(1553,1477224663141916697),(1554,767558489734897463723628347399),(1555,62871559003799854209179781),(1556,1612358493171146822),(1557,12987016787981637361696),(1558,983009019246844143406284005401),(1559,4132561614353581309996),(1560,224854490456110),(1561,436900296380293126),(1562,118209782145156),(1563,767558489734897463724165423142),(1564,108203214755541699262603271),(1565,841828546412180536717069549574),(1566,84628054252205136379322373),(1567,102762089264512691911835652),(1568,59490092511740755843565005894603890720),(1569,122609975935006),(1570,1603340847951962180),(1571,27203708975691972105781252),(1572,11400380605617169432624),(1573,33853944681723146380099628),(1574,86441664311034065799340054),(1575,107606942200100362266493005),(1576,140200551833630),(1577,7748752016770491319457928652120096),(1578,108312969494662),(1579,99135754568056224505602065),(1580,7748752016770343659936946055667744),(1581,968378385771577503),(1582,972895727079120967),(1583,1153039715059875870),(1584,14610325770565971460142),(1585,11806208971939372064785),(1586,14093884494345342009403),(1587,767558489734897463723427094553),(1588,1819489987478298665),(1589,1785012996067018162277865350152212),(1590,972895730502393991),(1591,314470018906806646048475709472),(1592,130869466852464702311833605),(1593,314470019275912684102266372134),(1594,38387453520383135225143337),(1595,224306882388046),(1596,1148550411030372524),(1597,17281748995341499385625023305551626248),(1598,732891939128536614101445804040),(1599,70125667467947571359719569),(1600,140203907670238),(1601,12986944727638820380704),(1602,139648580722783),(1603,2941239),(1604,5192928243622012237790932183474249),(1605,1824027674583752780),(1606,1785005566613209172068741805162504),(1607,1783495277937418316),(1608,1400689310483333182),(1609,129659360333134167904780296),(1610,1148536114828992671),(1611,1967626490880917445407372778569736),(1612,100057638707223),(1613,125731864331660682236395552),(1614,981902929958609095),(1615,15906472101),(1616,97020650734929353638297622),(1617,70125667467949770584162437),(1618,8560262140434175893637),(1619,972895730905194655),(1620,8560262138234951237764),(1621,1589821251902799892),(1622,8560262142083443769477),(1623,77379554490087314904318097),(1624,38386973837479376276660244),(1625,29319919527920164615225364),(1626,1080995317645164735),(1627,13245041498890371907606),(1628,8191327264457543311495),(1629,2576168112700718175857000131002400),(1630,2941249),(1631,7140220300586809573380627290947616),(1632,59489443474633438989962801551258279968),(1633,93695551342177711003418671),(1634,421967249968927848407219898209318868238340),(1635,108203214755541699263078479),(1636,106389051190798420002734111),(1637,70125113957525223174709287),(1638,869295895434617001),(1639,1148538315999994054),(1640,1531274456746631173),(1641,140203706351847),(1642,1076488417469587590),(1643,1085495068042207416),(1644,1085486270942552248),(1645,106389051217826614702506001),(1646,77379554463060768935116959),(1647,557139212270719285252192338054),(1648,465548817807795855052638546268377909444678),(1649,60452489789383690295517316),(1650,1932094823180304404),(1651,1035941177416278153),(1652,123709487833241),(1653,132506252427473),(1654,7969822202789545279623),(1655,2393564522011669832017055712542742),(1656,131404995559591),(1657,5192928273243978730658218756079769),(1658,8523292079547011481697),(1659,1148550411701649592),(1660,111225344855152483302244369),(1661,8597155634079153176713),(1662,8486475169636828758163),(1663,7969822189595405721735),(1664,108203214796074095909396553),(1665,14093884491596093440062),(1666,3800258986957171122180),(1667,2292184663456931934276724996833312),(1668,29319845722925072617046036),(1669,574474001590606477027607625881),(1670,58337681387911317843869853),(1671,140202632290494),(1672,77380661164111953577377951),(1673,126034354058993570547269689),(1674,130857454854241),(1675,106389051190802268360810527),(1676,100617059295385),(1677,1540340482491293783),(1678,1080995317645303982),(1679,55616491367525793297211525),(1680,12618036868861905264662),(1681,38386973868998523199995908),(1682,4132561614353581309989),(1683,103669742959008987713650758),(1684,19608344260406572436277187413438677014),(1685,160630559239959010684460686724348699263001),(1686,77380661294719091550183581),(1687,1153061707239055532),(1688,3800425641036252217364),(1689,968378385838825631),(1690,812122821762932697843544301585),(1691,77380144848956865694474416),(1692,13245334269154263154750),(1693,32644834493763466801217556),(1694,1531277205794529300),(1695,1603343596999467044),(1696,77380144799411771631280288),(1697,103366404595866019574505497),(1698,8302034753247350628512),(1699,3578974625862586146838),(1700,1049451976231035014),(1701,84628054252199638619856918),(1702,693275741697858329887904022548),(1703,1531277204183556121),(1704,1148541613527990441),(1705,26599393603827693978533908),(1706,131951596797973),(1707,31435687178094369956986900),(1708,67103094659984316997820566),(1709,1603338648861351977),(1710,65289115531152180200521876),(1711,70126220906306276448305288),(1712,2393557092557860778727296989315092),(1713,118761685901462),(1714,1013416029299327124),(1715,123709487833238),(1716,93696104730988573316292630),(1717,11437553347727475335193),(1718,55616823417926319323906193),(1719,2393485284176568275008928950255638),(1720,7969862720892540469396),(1721,106389051217826615440973855),(1722,106389051217826615440695321),(1723,96716463925153882192478225),(1724,1040449725181534344),(1725,127558449897625),(1726,111225344864159681416273961),(1727,122060287959175),(1728,96717644530285399425548319),(1729,972895727079465095),(1730,21761550277852453192908804),(1731,1040449724912943272),(1732,1044962122244219015),(1733,118761685573767),(1734,77379554490089514531528857),(1735,127008090169479),(1736,77379554490089514531545245),(1737,9445881515601102094542),(1738,106389641527148872540037137),(1739,68010194893607205894095007),(1740,1148541614803345562),(1741,1153061706366836926),(1742,124825944775242850415198246),(1743,314470019017617729175188652064),(1744,96717644530288698296041501),(1745,68009493665100585403318407),(1746,100616455241791),(1747,72846340934460285912645768),(1748,70126220762173494038659208),(1749,65289410679057909309161607),(1750,65289410679070554162667655),(1751,70125667467947571225632921),(1752,1040432681274646678),(1753,7416419872882147139734),(1754,68009493773195773224362134),(1755,7969822186296669437985),(1756,14362935385),(1757,8744801644813093511366),(1758,1261055728110796825),(1759,93696104726487173115076646),(1760,4706014259679724860666569814630422),(1761,1040449724912705683),(1762,3579091737048640643101),(1763,38386715538020300621275180),(1764,13613989894462047125536),(1765,1153040265353027753),(1766,27447697414),(1767,123709689569481),(1768,6789194545579406041221),(1769,106389051217824415410806801),(1770,8302034750497363517593),(1771,1040435979876753577),(1772,1603338648525807652),(1773,828762948092764295),(1774,8560118009301034106889),(1775,96716463925156082222358557),(1776,693273020434064477219409002513),(1777,534855083523314630902685024391),(1778,633883637721715633571730022553),(1779,14094316844858177626215),(1780,106389051208817216156344337),(1781,8523359642336575668358),(1782,520010943340421845623038892738798383063134),(1783,17114734823),(1784,1153049063056670873),(1785,77378373754336014710841497),(1786,1387212592434675732),(1787,2941237),(1788,520009949623907065356184682592640187359264),(1789,8560262138234817019975),(1791,65289115463598735545761925),(1792,2576168111189339567431426643779657),(1793,633902075796053850299794063534),(1794,1040449724912705686),(1795,108203214782563847118708809),(1796,693273021577830176428195479560),(1797,10470203527),(1798,8276035238391303139644620241707076),(1799,13134590744420275560516),(1800,96717644530288698027540505),(1801,1040432130579177622),(1802,13577312602188096593959),(1803,1148544911525994665),(1804,126041880375620434666004500),(1805,38385793119740826197819414),(1806,999917878961823879),(1807,999917878961578119),(1808,999917878961758355),(1809,14093884494345342246999),(1810,123709689569425),(1811,55616823417928518548480145),(1812,9445818463007429492817),(1813,945879281988037223645469671444),(1814,1531333830374998036),(1815,1531272257321115668),(1816,101167352037439),(1817,1153061707440382111),(1818,11274821689),(1819,4665489063924219245439207366377620),(1820,1783461190794838047),(1821,279808000370424894123485380652),(1822,96716463898127886113308693),(1823,292187098568775816061250773030),(1824,31243388785262192986435868467899873618440612904966),(1825,8560118009301033877541),(1826,106390158035981836896362576),(1827,106390158108042179981795401),(1828,65288783381669163635449991),(1829,1387141674337452073),(1830,17531453733450004876681220),(1831,693273020434127527614192189459),(1832,3969979134355195467393028803281513196397600836),(1833,15384980914377176055833),(1834,487303957653347351237809667385279079661572),(1835,89464347867014655639887880),(1836,1603338648525545477),(1837,2550328506385527363529909175463466488441444693535774359556),(1838,14093884494345342033979),(1839,56494056020445901363822927813426593796),(1840,34155733477832074415423532),(1841,143617668984422448746939432964),(1842,96718234826099057001693225),(1843,1842020078028251140),(1844,14646899455855209553926),(1845,510091749819190309001668771974),(1846,96718234826099057001693229),(1847,13577312605488242360365),(1848,8560118009301235474598),(1849,12986944725439260237856),(1850,8276134276314787336632057165553712),(1851,1819524072808636460),(1852,63477898215840277688793395428265082942),(1853,58488607957887477777485742128578789408),(1854,108203399286036679835312166),(1855,7748766872050815147554488925798438),(1856,4462669903023358581927225664348293),(1857,14647106637931078631428),(1858,108203214755541699262930991),(1859,435577548373867558925081936580159710945297),(1860,64987179224159200287596694),(1861,96717644530288698027483153),(1862,218254467547142),(1863,846786653983304383377289953287),(1864,8301863596117390991381),(1865,123709890871453),(1866,732891937394506634678811959313),(1867,29319882611908517675851780),(1868,465555461777269711263840507267469782843399),(1869,127558852591655),(1870,6003873048262011134469767468040196),(1871,11363487114169940156436),(1872,1044962120432017543),(1873,869295895434592406),(1874,11363487114170208690196),(1875,1837538475210555468),(1876,1010274529158647972564272996414),(1877,106389051217824415813787680),(1878,792301272401073634323598729239),(1879,3320805786572240232466),(1880,725163654659670032),(1881,86867928932439),(1882,846786653429897554816791928851),(1883,5841613759645180657457954581348376),(1884,1153061707239137463),(1885,812120101089538250969568321543),(1886,824242854582960260),(1887,77380661164111953577451680),(1888,36557684859612732508375923443828498580),(1889,1085491217603829913),(1890,77378373745326616365834400),(1891,1603340847951962148),(1892,222105711386670),(1893,846786653429897554816993255431),(1894,1603338648861311012),(1895,77379554490087314501664913),(1896,5192928280498898851525933378298006),(1898,633898146602654643769134497961),(1899,222852783929048802568889008159),(1900,15090967924551734296582),(1901,105015642783903),(1902,761192459464155268),(1903,1153061707239252167),(1904,68009493773195773157253270),(1905,689133765914558518),(1906,1387144423116521517),(1907,68009493773203469805756551),(1908,100615985488004),(1909,224851805773830),(1910,15385052988465767661645),(1911,743180259910852740),(1912,111225861386506744799698991),(1913,19608222563470349995623340293432573960),(1914,869298643810984093),(1915,77378373727311667160940701),(1916,77378373727311667160916121),(1917,8301863581822666064020),(1918,68010047175525681025196180),(1919,1020094028021528041776340344900),(1920,70126220897290829715398825),(1921,1153045213155360937),(1922,13023910283276955811888),(1923,292183169190859650088986394644),(1924,14130737445697665949734),(1925,1153032017874854041),(1926,217903743559812972409144942612),(1927,2393564521407059343750801901477910),(1928,2393564521407059343750801901674527),(1929,77380144799410672119316625),(1930,2576158202832731638046812942032918),(1931,314472436537184025614112710687),(1932,67101913924231918769062030),(1933,56831149707677812904815695306659799095),(1934,58337681405931764137042065),(1935,1085491219751436457),(1936,92919001399433),(1937,29319956398883712532529156),(1938,8560262141533687447684),(1939,2832500924919289992714763895119433687481458745),(1940,3023169),(1941,2576145825548291014478687577382980),(1942,8560118005452406841353),(1943,103669742959008987713560649),(1944,26599578071271179785838617),(1945,111225344864161882049978405),(1946,124824837894025687425540121),(1947,115457101795695838296924199),(1948,2109588502523850122465329180377095),(1949,77379554359465331913990301),(1950,633902378027490718115350053021),(1952,693273021061321325871452291079),(1953,21103969179237633835583192701058883604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2301296,get4 s2301296 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2301296 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17941e68ba90331 0x258435a841317a2 0x24dc5fd81091c26 0x25a430a853706d6) (w 0x125c222855a8827 0x1a844fb8091099e 0x292c2a784310ef2 0xd04403880f1316)) (q (w 0x1c7429b85551d22 0x2b025e8c59f12d2 0xec15f843d05ee 0xd44603854f081e) (w 0x263c525882b1516 0xd04403880f1466 0x3c5c490812901c6 0x104c5e88937078e))) (q (q (w 0x2aac388870d0e72 0x167c4b4871d0a6e 0x29046da87788827 0x3c9c49b870d14e2) (w 0x14dc1b583370672 0x2154109859f153a 0x3bec07e8f20866f 0x2aae109859f02f2)) (q (w 0xf1c78b89af1241 0xcdc5558a71126e 0x104c42a8213153a 0xcde4b4871d0b3e) (w 0x96c338845b0dad 0x3a3a12dc25713e2 0x14dc5a88a2710d2 0x104e1bc80f50e3a)))) (q (q (q (w 0x125c24d84e508d9 0x104c560c431144f 0x2c044825b12c2 0x253c2aa81430292) (w 0x25a438e80f51e86 0x248426786de8827 0x2f464b4871d0aaa 0xeec11d8f091331)) (q (w 0x266635a8b0906ca 0x25844cc81090825 0x253c350859b04b6 0x1c743b689651e86) (w 0x3d41bc8bd112d2 0x399c4d944138ec6 0x125c25085c100ae 0x2584614844508a2))) (q (q (w 0x10f4350859b04b6 0x153c62784310ef2 0x21743df8a4b0a9a 0x201c406880f14a6) (w 0x1c4438687370682 0x25a430a85370826 0x240c07a837917a2 0x1d8c3b68965066e)) (q (w 0x95c35986728827 0x111420489610e8a 0x14dc2b081651b82 0x1f044c589ad0e3a) (w 0x2584432885b0d2e 0x253c3bc83350a9e 0xde407a871d0a6e 0x2904199885a866b))))) (q (q (q (q (w 0x22456083338a9e 0x26640a181490016 0x1a8412d89610c8a 0x1db44b285370aaa) (w 0x26663b189690e3a 0x191c3bf8ef10ff1 0x1e4c45983430e32 0x46443288610e2a)) (q (w 0xcd42a78333021e 0x14dc39489990ef2 0xde45e889690e3a 0x259419b890301ea) (w 0xe9c1d587630eda 0x1af423b43338826 0x287c0b3856105da 0x1f044c584dd1166))) (q (q (w 0x219442d88610d4e 0x253c3bc854f1a76 0x2f5219ac71d0a6e 0x1f0452981671e5a) (w 0x355c432885b044a 0x1c3438880f50a9e 0x178c2288d2888ef 0x262c72d44518e3a)) (q (w 0x60c42d89e90f02 0x12842e087c90a9a 0x11dc21e843b08a2 0x1a8412d89610d6a) (w 0x185429b833508de 0xde45e881ad0e3a 0x259419b890301ea 0x25a439b870d0e22)))) (q (q (q (w 0x96e73384a08307 0x27a477685c10a99 0x8ec5408bd5112a 0x25841b283bb0d6a) (w 0x60c0848db11612 0xeac1d383330e6e 0x185429b8413075a 0x240c07a89690e3a)) (q (w 0x1d8c3b68965066e 0x261c205854c8307 0x79451989e91166 0x265446188151032) (w 0xf1c08d83338f32 0x3d41bc8183126e 0x185429b83371206 0x25a438e876d12ca))) (q (q (w 0x3d419941838ec6 0x24dc48183c70236 0x60c1b483870722 0x14dc4b489650e3a) (w 0x60e3b687630c2a 0x116c33882d5050d 0x37ea199c9f104ae 0x30a409e813318aa)) (q (w 0x8ec44b8365050a 0x1ad46818c7311a6 0x258219ac0910c8a 0x133c1e683350666) (w 0x25944b489f71242 0xd02199c0910d42 0x3b84071810914da 0x183219ac3290252)))))) (q (q (q (q (q (w 0x1ba407189130426 0xcd44908be91096 0xcd649b832906d6 0x32a419bc0510015) (w 0x2aac1098a9d0f5e 0x24dc1e3833510aa 0x1c7435080910666 0x15544b48db91206)) (q (w 0x15fc2bc876d0ec6 0xcd61c889028667 0x60e0c1857f0666 0xb860e682e10ebd) (w 0x1b9a199c2571bd5 0x2a74005440b9db6 0x167c09b81310827 0x20e2228c2010722))) (q (q (w 0x15844bc835309b2 0x175c6b944778a6e 0x1b9e107860c8c8f 0x287a374c78f02c9) (w 0x6dc3a484d5059a 0xe9c2de85b9108e 0xf343ed88d70756 0x2b9401b8f0f03c2)) (q (w 0x4e44bc892110e2 0xb362ea85370212 0xc468980d116a1 0x25b46e08ef310d2) (w 0x191429b846f086e 0x1d7e6d9894e89ab 0xdc49081fb09aa 0x13562ea839102ba)))) (q (q (q (w 0x2a3c0cf2f12d9 0x3fc07e8839972e 0x1684048817709f6 0xe9c5cd8781129e) (w 0x16e448984d50756 0xe4429b85bf0b7a 0x32c226ac5d50692 0x14dc308478181f2)) (q (w 0x13ec2228b268c23 0x1684048817701c6 0x258426a8611129e 0x1a742ea82cd1b62) (w 0x256c202877512d2 0x23aa4ccc3910306 0x141c286894f0dce 0x262c07f88790c4a))) (q (q (w 0x7846e289791226 0x4cc4908ee30bae 0xd2429b81090272 0x30e468b80d08dcf) (w 0x294c43f854f0ac2 0x20ec42089e91316 0x141c2258b5b107a 0x21fe3228537086e)) (q (w 0x3c9427280230935 0x5dc27d8b9708da 0x253c35085a10122 0x1b9c6d8896110fe) (w 0x15541a4899916ba 0xe440ae818312b6 0x111c0fa8ab88047 0x31dc17a88eb00ae))))) (q (q (q (q (w 0x38c6e68d6d02e2 0x3aa45a046e788de 0x235c4c589998f0e 0x28f4525885b046a) (w 0x14dc2de86e70a9e 0x47c08483c70baa 0x7ec1b58f15024e 0x26ce21b87811226)) (q (w 0x187416485011149 0x3b943a486e50b66 0x26b4420887b1516 0x21844f4881d0f26) (w 0x26cc58e886510b6 0xca41b58537086e 0x1d7c372c3c70baa 0x4245f4891303f6))) (q (q (w 0x25a436d8f150f02 0x60c4ad84050eea 0x8c49b836b0722 0x3ce401987328ebf) (w 0x26344bc4781889a 0x1dfc63b86e30b66 0x16f407580fb1b9a 0x16cc1de8baa914b)) (q (w 0x8c440e884106a2 0x153c51e886510c2 0x1e042de85b9114a 0x14dc1b58329086e) (w 0xf0c3ce806c914b 0xd44772800d077a 0x4c440e87930016 0x248443281f5026e)))) (q (q (q (w 0x3c3c58e8a430e76 0x10dc2838781114a 0xdac0ae82670a6e 0x2e423c0c1090652) (w 0x175c47584450a1a 0x24840e7820f1952 0x15544b8860d02b6 0x2442d086a10212)) (q (w 0x13ec07f833682b7 0x1684350815b01b6 0x28e4383415b8122 0x1e76194836b15da) (w 0x1e040adc15b129d 0x14dc49b879d1226 0x3ec79186e692e3 0x1e1c70646e78b7a))) (q (q (w 0x28f443082351082 0x49c0fd86e70a9e 0x244c4528be9023e 0x10dc29b89370f3a) (w 0x2584505800a8dcf 0x11f478d8e27088a 0x262c420892711d6 0x73c0fa892100ae)) (q (w 0x3c4439d885b10c2 0x141c3738b1d1486 0x24dc3ce8913086e 0x2fa45c9473b8a6e) (w 0x7ec222850d1242 0x5e427d88eb039e 0x16840488177058a 0x25c439d894f0d42))))))) (q (q (q (q (q (q (w 0x1d7c5ae879d1226 0x256c29b8023126e 0xd82011c3910306 0x36a411b82c5948a) (w 0x36c40998f211dc6 0x258449b869704ae 0x1c74390872512d2 0x117a011c3910046)) (q (w 0x2244be896108a6 0x10c43bc84450016 0x153c2b081430292 0x262c459892116be) (w 0x174c5a68a3313d2 0x1edc3de85d70baa 0x5946b085bd0f72 0x12c41bc81090b06))) (q (q (w 0x240c0f9853701ea 0xe1c0c1895b0046 0x10dc4ec896c88bf 0x262c720475f8a6e) (w 0x5ac3dc87b713d2 0x99c2de823300ae 0x358408c85370962 0x7cc07a83790baa)) (q (w 0x1d7c4a782339966 0x36c434e85d512c2 0x101429b877512d2 0x8c48181f301ea) (w 0xe1c1a4818312b6 0x112c567479d88be 0x229629b84370a0e 0x175c4b8c9e71241)))) (q (q (q (w 0x25f436f897092fb 0x117c3ce80f506f2 0x256c0118903070e 0xec450f445f8306) (w 0x1e761de83c31466 0x160c3dc84b509b2 0x3c341ac8545132a 0x117c49b811b1b7a)) (q (w 0x14dc07a84b106f2 0x256c011890303e6 0x33e4475445f8306 0x36a4140808f05c6) (w 0x153c112864b0ef2 0x28cc4f488b316de 0x4240b287b90f7a 0x1a5c12b83871b62))) (q (q (w 0x1c945af8961126e 0x117c385871d0e42 0x240c07a837903e6 0x60c29b895b0046) (w 0x117e0fd89268047 0xa2414282cf04c9 0x26361d58b9a896b 0x175c27ac3c509e9)) (q (w 0x15ec4ad49b386d6 0x69a011c1830046 0x287a0c1cec10382 0x62c0d441c18d76) (w 0x1e620c5c3110842 0x94401049f7903a 0x62a505c421160a 0x282c0c18427004a))))) (q (q (q (q (w 0xf8c686840a804b 0x8c4da4183871a 0x141c23f896c8317 0x290e011894488ff) (w 0x2c22522c5070ef9 0x2dec475441f883e 0x253c7238dd30b6e 0x3fc39885a11416)) (q (w 0x4e47718921153a 0x25941c683490266 0x282e10885d50ede 0x291c23e80351875) (w 0x27a429b87791e56 0x11bc436884110d2 0x56c4b280358a0e 0x21e457689131416))) (q (q (w 0x25e4434898b13d2 0x1dbc4b285370212 0x272c2ea89031486 0x349a0adc18b0046) (w 0x112c4b68a0b8e1a 0x29b635a85d51c02 0x29b44a7841f1b65 0x25941c68db112c2)) (q (w 0x17c0fb4a8b8ede 0x210443d8a470c4a 0x1e1c2a7886113d2 0x31dc41087df1b9a) (w 0x14dc2df85bd0b72 0x4943be84470a0e 0x25e42ad8ecb023e 0x175429b8507006a)))) (q (q (q (w 0x24846e2891280bf 0x2446d983e70422 0x24dc02f894f0b42 0x240c2ea815b1516) (w 0x8c29b89cb12ca 0x290c3b7838d0316 0x7c4286862682b7 0x7fc012800a8fbf)) (q (w 0x9641383e30286 0x8540668eef0511 0x15c27b88eb0636 0x76c0b186251632) (w 0x1a840128921154a 0x1f0443c894f1226 0x262c01a85b70b7e 0x42432c89c110e2))) (q (q (w 0x3d40ae838d0aaa 0x56c4e585d512ca 0x62c0118a430ede 0x60e0ff8182804b) (w 0x2b9444c88d71bd9 0x79c57a482190da 0x25e2413caed0b7e 0x25844908821022a)) (q (w 0xe340128db10306 0x1754413891312ca 0x1dbc0ad85371396 0x96011818b1486) (w 0xd4c350831b1995 0x7c440e894f11d6 0x19642a28871006a 0x24dc194811b06de)))))) (q (q (q (q (q (w 0x272c4b285d5004a 0xe343b7815b01ea 0x960c580231486 0x8c012871d1395) (w 0x942bd89b4804b 0x1dfc71c40238046 0xd620c875a804b 0x56e2a689eb0c39)) (q (w 0x1c0a0c1c1eb1451 0xdfc79d418b8a3e 0x95c0a48dea8833 0xe4476148219b62) (w 0x290e572865893d7 0x3502545c4371aa5 0x14dc5454ab98b36 0x592545c32901ea))) (q (q (w 0x172c4d24ac183b2 0x20861c38820959f 0x191459686a51a75 0x294c420882112c2) (w 0x1de42a7885b10c2 0x15541c38f03129e 0x25a438e869d0a6e 0x15c22284949043)) (q (w 0x350c29684310ef2 0x2b94475854f02ce 0x206c0f789e90f7e 0xf1c3cc8995102a) (w 0x1c7441089370236 0x8c29b896917a2 0x240c07a83790d3a 0x16dc13c452d93d6)))) (q (q (q (w 0x23ac3cc8767102a 0x3d429b81ef0812 0x10cc22388a684f3 0xd642a285830786) (w 0xe9c13c89951e1a 0x2ae44a78a8b0756 0x1c9407a83790a6e 0x28cc38342798236)) (q (w 0x59448987b90ecf 0x46c13c81cf0402 0x17f471989370652 0x27ac48180f506f2) (w 0xe1c781877884f3 0x24dc19488829043 0x27a44c7854f1042 0x7640b287b90f6e))) (q (q (w 0x14b413c8921022a 0x2514481837901ea 0x9e6011853713d6 0x25a2296c6970e69) (w 0x27a45298bff1852 0x14dc748854f10b6 0x253c22587210ef2 0x1a5c4b086451e06)) (q (w 0x20861c8859f0e6a 0x220e4d88ae71105 0x354c42a84511555 0x220c490812901c6) (w 0x208449b836b0652 0x1a5c4b087790896 0x167c7818735129e 0x25144b289030722))))) (q (q (q (q (w 0x4a613c80230a6e 0x114634b83871e01 0x20864c78b11162d 0x350a441c5fd1b21) (w 0x229e4c583531776 0x26c638e86b51c0d 0x112c70386dd1a75 0x11444b087210c8a)) (q (w 0x216c4308a531082 0x3c0c3bc894f0a9e 0x1b7629b8555070e 0x3c34432840913ed) (w 0x14dc21b8a8b0a9e 0x23aa4fbc37901ea 0x73c0f785cb1d9e 0xde41e389951186))) (q (q (w 0x2482545c11b0e4a 0x261c42588071042 0xf144ca482181ea 0x170c6e74aab83b2) (w 0x17f410088830c82 0x2a2c4b4882110aa 0x46c55589210b36 0x27dc4a748218e4a)) (q (w 0x259436e89371042 0x9e409480f5128a 0xfdc4e841298046 0x34844ef8bd484f3) (w 0x4242e586b30476 0x279c3ad875906c2 0x3c2a410c72107ee 0x1a7426a48838722)))) (q (q (q (w 0x29b4166861112ca 0x4a44ad85370baa 0x2584390894f128a 0x1554011888308a2) (w 0x30ec5ce8efe859b 0x27a411d85d70246 0x2ffc08483651242 0x14dc34e8dc11042)) (q (w 0x253c1c8812912b6 0x258432287210ef2 0x8c2aa888308a2 0x2592166c2cd12d2) (w 0x258439082cd10fe 0x256c2aa834908a2 0x220c4a789450252 0x1b9a166c0231206))) (q (q (w 0x1a746e08a3f0212 0xe444a2812912b6 0x8c4818883129e 0x135616689370e4a) (w 0x1b9e4b287810e75 0x2514094895b09aa 0x240c441894f0722 0xb3449b87250046)) (q (w 0x1b94084873a89ab 0xdac39283911e2a 0xb3449b89b31242 0x220c4a7812912b6) (w 0x1b964a280231206 0x1b944b48def0dcd 0xe444a2812912b6 0x8c4818883129e)))))))) (q (q (q (q (q (q (q (w 0x258416689370e4a 0x22944b242cd89aa 0x114427189610d3a 0x11bc4fb8937070e) (w 0x4a44ad80230aaa 0xb3407a815d128a 0x14dc2ea823289ab 0x8ce39081f301ea)) (q (w 0x25a2271c5d70dbd 0x138c49088210466 0x3d4094895b0e42 0xd244a282cd06f2) (w 0x253c3508023070e 0xfb45e8423389aa 0x36a4143894907de 0x95c4f883610912))) (q (q (w 0xe1c6e5823312c2 0xb341bc80f50046 0x13544a786a1128a 0x13642e6879c8467) (w 0x15144ca87b90876 0x46c6de8f0d06b2 0x8cc49b83ef8e4a 0xb340f9837901ea)) (q (w 0x4a6094895b128a 0xeca119cef51629 0x2c1475f42cd8432 0x38c02b8b768767) (w 0x167c10f8d6502f2 0x844582842e89ab 0x1b7e3528e2889c7 0x10b21d9c2110765)))) (q (q (q (w 0xece1d983e9060e 0x1c04597848d14dd 0x42447789c08dcb 0x54c1b185cb160a) (w 0x155453383e51d72 0x20441288d1c8dcf 0x343a39dcbc31d72 0xc1c1ef87f51a3a)) (q (w 0x38a472843078622 0x1e0674d835287bf 0x95c4f88489050d 0x1cee70b873a8f3b) (w 0x8ec3818c9f0501 0x191432f84a30a26 0xc7437389630db2 0xd12373cbcf0d66))) (q (q (w 0x58c1d280571c86 0x299c2d681cf02a6 0x1b9c385872112c6 0x57420285550f3a) (w 0x294c43287930f82 0x14dc07a854d10b6 0x1cea0a9c31d0dca 0x22bc37745ad871a)) (q (w 0xeec0e7842a8dcf 0x2b9443a473b874a 0x26c426a889b0212 0x1a5c4b087790896) (w 0x14dc4f58d7b12ca 0x244a26ac94f071a 0x258422588371df2 0x253c1c6855508a2))))) (q (q (q (q (w 0x295c5f448219106 0x370407180570212 0x10dc29b875f1de6 0x1c341ef475f929e) (w 0xeec1ee874d0572 0x2fa41028de5085a 0x27044d6884110ba 0x2bb42df885b10c2)) (q (w 0x1b34271891301f2 0x1d7c4b08d150d66 0xe3429b869d063a 0x256c41085d50e3a) (w 0x220c4a7843709aa 0x17e38e805e87bf 0x24dc02f83df12c9 0x253c26a895b1042))) (q (q (w 0x101401189031106 0x2a143b9405f8252 0x155422886dd12c2 0xe34781894f080a) (w 0x36f439d898687bf 0x262c1ef89370f32 0x216c40e87c10f26 0x38b407a838d10ca)) (q (w 0xe3401185371e06 0xf7e02f80f50252 0x1a5c4b288a512c1 0x11bc2d187350d3a) (w 0x290a26ac95b0aaa 0x2f54490889b022a 0xa04214823b07c6 0x1c0c35882b70572)))) (q (q (q (w 0x1b644b084a30a26 0x1b943ce86b3179e 0x274c32c46b1863a 0x248447581151632) (w 0x3bdc0ff81cf042a 0x1ac44b288271226 0x175438e873f0a6e 0x1ac61c689e30d42)) (q (w 0x244c4758bef1241 0x35842df81f103b6 0x3d408d836f1382 0x1b3435889368d9b) (w 0x256c2ea84d5129e 0x17c0ae80f507be 0x4a41c680230e3a 0x354c6898bfe80bf))) (q (q (w 0x3e439283290c8a 0x244c1dc8961074a 0xb343bc86971d7e 0x101429b8d7b043e) (w 0xee6441894f071a 0x3be448985bf1911 0x155422889610e42 0x256c441894f071a)) (q (w 0x8441d943df8772 0x37bc51f89608767 0x7ac2a546b18d3a 0xc6c01a88eb0b96) (w 0xe941a282250512 0x187a01ac5bf01f2 0x3afc0e782051d66 0x258402b8697006a)))))) (q (q (q (q (q (w 0x259428388a5148e 0x24dc39283290d62 0x220c4a7843707be 0x21943c985bf01f2) (w 0x27a443d88611082 0xe341d9891315da 0xd629b83b912b6 0x25843b9811510e9)) (q (w 0x14dc2aa84510dba 0xe34781894f080a 0xb1c15283d68767 0x261c5a18d4b06a6) (w 0xca408d836f0f32 0x262c1d989370e4a 0x216c40e87c10f26 0x1de4489854f10ca))) (q (q (w 0x101429b8f03059a 0xe3401a890301ea 0x8c094805f12d2 0x16fc5828912859b) (w 0xc740a98bcf0852 0xd241f285ad1022 0x1a844f180351206 0x24820a9c38d12d2)) (q (w 0x172c2eb8d0f07d6 0x24dc39286cd0767 0x256c26a894f02a6 0xd448180f5059a) (w 0x4a41c6805f12d2 0x17f455c40358046 0x220c481405f8402 0x8c01a857f1b72)))) (q (q (q (w 0x1d9c40a40238aaa 0x4a628686ee806b 0x54e0fa82ff0829 0x2d02166c8a912f1) (w 0x114c39943b99d56 0xdac16e43d78492 0x77c58c42dd8652 0x13561de885687bf)) (q (w 0x36f22a5c3cd1a05 0xde40f287070f1e 0xa9414846b18652 0xa22366c397054b) (w 0xe1c6d846d9811e 0x1b9661985488dbb 0x156a39dc59f0c81 0x1ad42258aad1416))) (q (q (w 0x454560475f8e3a 0x1dce4e9896c8ecf 0x18923ccc0f91229 0xb02410c6eb169e) (w 0xd0c403882794a6 0xdb4194822d1002 0x215e583855e906f 0x9cc1608c87002d)) (q (w 0xca4116887d1002 0xf5a00bc36d0486 0x25d413b43d7824e 0x904226873290ff) (w 0x22a62db877c914b 0x209a4a4c509178d 0x193c44888870fe6 0x209e1948645045a))))) (q (q (q (q (w 0x25d638e83d31e2d 0x37824d8c8b30801 0xdec49549b383e2 0x9dc3f182f293a7) (w 0xf4c16647f78fee 0x217442649df8bca 0x213643288610f26 0x27de1b08b2910b1)) (q (w 0x277a505c2db0da9 0x90442b49df824a 0x143464d4a3f824e 0xa1a521c5d713d2) (w 0x175c6e24a57942a 0x207c44c82c094cf 0x29b6194822d1032 0x2a1652989ad1cfd))) (q (q (w 0xd1a545c78f068d 0x21a43c98b510c92 0x29b43ea4aad90e2 0x1a047634ac1878e) (w 0x28365068b8495eb 0x3952037c1f500dd 0x2de2583c32d0656 0x3b6c0e64b118476)) (q (w 0x2bac3f786609633 0x2c9e5d98d3e8fdf 0x33406382d30645 0x2ca676d83628647) (w 0x2cb61c4813902f1 0x2cbe03281ef1671 0x2b4a5a7c7831d91 0xf0c11e8b471012)))) (q (q (q (w 0x2d461c48be09013 0x2d6e3f588691d31 0xff20e0c6bd0381 0x340a050c0a1052a) (w 0x325a1fec7d51576 0x25b25aec1f300d6 0x7cc5ba4ae795ce 0x167c109864296eb)) (q (w 0x203c52589a896ef 0x2e4e3908bde970b 0x3b2259dc05d1675 0x2c345234bab85da) (w 0x2f3e35b8e3a9767 0xbc25e8c09f0999 0x79453b42f1867a 0x2f7e07f8b7a867b))) (q (q (w 0x38aa506ca0d15f5 0x20a441589ad1466 0x31241a04be1881e 0x22925fdc329078e) (w 0x1a0456c48a5824e 0x2ffe38e8e2295b3 0xcc221ac6890869 0xddc75243318e4a)) (q (w 0xb7638f82dc980f 0x2ae261cc3911b65 0xa8c6254ab98eda 0x312e3468d5a9877) (w 0x1f522d9c5810b65 0xdb443e47d58e46 0x313e1bf8ec490fb 0x3420c8c0090321))))))) (q (q (q (q (q (q (w 0x1db402f40d181ea 0x1f9e39187e680bf 0xf7a2d6c7650b59 0x78442343df8bba) (w 0x661b68018908f 0x151262ac36b1c35 0x1c845ce45458afe 0x20061b68800973b)) (q (w 0x32c2644c58b1ca5 0x8146f24c9b8af6 0x18462bd8610993f 0xc1a3cec6990f39) (w 0x44c5554307863a 0x2a0638d8a809557 0x29b24efc72513bd 0x1c6c5424a6d86da))) (q (q (w 0x32c62bf8d60950b 0x38fa258c53d0961 0x1c6c73f453d8d02 0x33e63418e009997) (w 0x209a686c57b1e29 0x160423f48278d02 0x1d7e341875e88ff 0xb3242bc72510ad)) (q (w 0x1c9451f42cd8e4a 0x2c9e33e8b26947f 0xb025fdc36b17f5 0x1c7446142c1845a) (w 0x344e3b48f3c9187 0xbc21fec71f07f9 0xdb43ea40118022 0xe2e1c58c9e85e3)))) (q (q (q (w 0x3432258c57b0961 0xdb416047d58e3a 0xff61b683fc8583 0x11da008c3390021) (w 0x1ac70443398e4a 0x16962d285c088ef 0x2cda2e0c5a10e69 0x340c63988d90e2a)) (q (w 0x27a47174b378d6a 0x1a3c343895e98e7 0x34363448022993f 0x34760f7806702d5) (w 0xb02693c3911be1 0x369a160ca53103e 0x25d2694c0570862 0xdac1664d3b86d6))) (q (q (w 0xb3619483c5024a 0x9c2330cc870cc1 0x1e543db4d3f8d0a 0x72e0c681ca8f2b) (w 0x1abe0bd86af0925 0x1252506ca0d0821 0x46c3ea4495808e 0x34ac38a87328fab)) (q (w 0x2fd2695c11b0e4a 0x3b225fac243196e 0xdb44048b470f62 0x2ece5d982768f63) (w 0x7d428689f302a5 0x18fe100863e93e7 0x243a484c0f91211 0x22243284cb781f2))))) (q (q (q (q (w 0x1fac3f48981135a 0x222678c8ade8ca3 0xf1c3618c911985 0x1f561b987d495bf) (w 0x1ffa648c5d70599 0xb726a0c2f705da 0x356e4388d53903a 0x2b2a6b0c5111b2d)) (q (w 0x2d3a565c98b1746 0x95c1624b4f81f6 0x35b61098e0a9acb 0x5926b9c10905b9) (w 0x1ba41a1499f933e 0x267a374c32d021e 0x5924cfc53f021e 0x8d443345638ac6))) (q (q (w 0x3862433c3b1068e 0xcc1274d919466 0xb1c3d587e10067 0x1892127c3a70756) (w 0x25dc0b24d979e0a 0x1ac2838c969b67 0x36f61d38c689b6b 0x1fde3fb832b0685)) (q (w 0x2eae2088bab0829 0x1fcc3fb4dc19cee 0x389406347f78f26 0x7320dfc18d037e) (w 0x1444f84dd3815e 0xa62199c6970666 0x1acc4ff42d185a2 0x21e4339898b135a)))) (q (q (q (w 0x17545c88625088a 0x142c24187bc9723 0x39da241cd1d00ce 0xacc339450b85ee) (w 0x25ec3a183bb0d66 0x262c2ea8acb0e1e 0x8dc6d442b3935a 0x50c005835b1db6)) (q (w 0xad414c41498292 0x26410081be8ce7 0x219e7648866837f 0x142e208850b082d) (w 0x3704285828b1d91 0xd1c14e84168a17 0xbdc5fd429d8756 0x95c1594acb8756))) (q (q (w 0x136c63042b38e3a 0x1c742ae89ff1182 0x318673b8e109183 0x27fc2af82cb12f5) (w 0x9da460c71d1182 0x1c7453449ff9c7a 0xf1c16e89a31576 0x26b446049a38baa)) (q (w 0xf0463448c19316 0x12a2534c4170822 0x1fcc4ff4a6594ca 0x14fc49449ff9066) (w 0xf4411e8ad28a7f 0x347605580c69253 0xd1a612c1271849 0x15c0718277152a)))))) (q (q (q (q (q (w 0x392a54ac17902ea 0x294c00c4c499892 0x3de07b87188033 0xd0251bca3702c9) (w 0x1edc519898b134a 0x24aa6e0c1650f72 0xa541fd4de586da 0x1e3c58f4deb8526)) (q (w 0x2a2e545816a9bdb 0x19826f8c3ad01da 0x198639983530e26 0x2f6a399cd2b0e2e) (w 0x19e45ed4d2b8486 0x112c4c58a530aba 0x2f6e08a8dc08cf3 0x90c225811b0e65))) (q (q (w 0xdf41168df08e67 0x20ac2064dc183ca 0x1a144a54df185f2 0x2fd24a5cc9f129a) (w 0x1c943994bf587a6 0xc7c14347338b0a 0x1cce3438732993f 0xa7e3f98243053d)) (q (w 0x37ee48781e711fd 0x37f61e582e50829 0x1d7a5ffcbff0ff5 0x2a123afccf90e1e) (w 0xbdc26a4cf98486 0x137a700c4170822 0xb2c36344df8a7e 0xf422b42cb8e86)))) (q (q (q (w 0x1f7201ec55b0abe 0x1d220fbc1f70efe 0x330c433455f87aa 0x47c74146c78f06) (w 0x11142ac87809c0f 0x1fec7648e008ab3 0x382608d82dc8f03 0x28226efc3ad1bbd)) (q (w 0x12a2706c5e5024a 0x144e2898e178a3e 0x1e2a70cc2fd1d29 0x209c4b1478b8636) (w 0xc0e40183029c37 0x1424034887f0c49 0x9da43fc1f505f2 0xbec52386f10c96))) (q (q (w 0x22cc420881f0a0e 0x105c4e38e4a8c97 0x10024e3c1ed075a 0x22bc574847d0342) (w 0x68628387eb107a 0x1d1a298c8530a61 0x10a2711c739079e 0x1a6433a4e29960a)) (q (w 0xe241b2469988ba 0x38b62cc85749c57 0x1cd471dc35b0eb5 0x290271ec5910bea) (w 0x1a3421b8d570e2e 0x1a6c36a4e3f845a 0x1d5c1fa84ef19aa 0x1cd42b78d7f0eb6))))) (q (q (q (q (w 0x1b562c885f50ec6 0x1d22720c53b0a9d 0xd7c2b983bb0b96 0x351610c8d449c87) (w 0x1532728c3831815 0x5347284e53954e 0x2bfe2c48afe9cab 0x335a72dc6950cdd)) (q (w 0xc747144cd78706 0x176c3114e2984a2 0x398e11e8e629cff 0x3a0e4ad876d12c9) (w 0x35662fd8d590c75 0x271a747c68f0801 0x181c23549c785f6 0x33da748c5730aea))) (q (q (w 0x341419f4cf78d3a 0x2e5c2344e9584e2 0x19d41b286cb0ad6 0x1c7c6b544698ce2) (w 0x14dc5258e2e8d97 0x10e451d4d6b8afa 0xb5c44644398456 0x3a666bf846a911b)) (q (w 0x15ba74dc03102d5 0x10dc6224ea588b2 0x231e4638b1e9d57 0x3a962f9858f1d49) (w 0x12a2759cd0504e5 0x17cc6574ebf89ca 0x176435d8748995f 0x5ac00a85529d83)))) (q (q (q (w 0x27a444287c101e6 0x1a0c45f4ec390f6 0x3b162c38a48917f 0x5940b58031187d) (w 0x545154ec799a2 0x5ac2a9854d0062 0xbb43d64ecb82ca 0x1aec59842eb85d6)) (q (w 0x1cdc39c87490d7a 0x1af64bf85e5079a 0x1d7a39bc50317f1 0xeb401b497f8baa) (w 0x33d667a8e2c97f3 0x26f2435c59f10d5 0x3b3e1c482110ede 0xe242cf89eb175d))) (q (q (w 0x25fe2c0897e975f 0x36a2719c7631c65 0x29326d4c3870d2e 0x32044b44a4d8d3a) (w 0x38fc3898e2e9903 0x3bbe34d85c09da7 0x321c6954ef18ec2 0x112423e4d2b85e2)) (q (w 0x4aa663ccc71de7 0x4ae19480eb01f6 0x11aa746c0eb1d19 0x38c0bd4ef589ca) (w 0xe3c3b78eee9def 0x37266e484009df3 0x1872401c8030601 0xf3c6324cab9956))))))))) (q (q (q (q (q (q (q (q (w 0x3c0607a8ed29dff 0x1972782c6b5061d 0x2ce222ac65f08aa 0x2032784c1f305f6) (w 0xb0619488070582 0x3c2e3b8838d1e05 0x3c02786c7911a85 0x28e45a14f018b16)) (q (w 0x2eda788c22d1e02 0xf4c1fe4f15841a 0x3c66260863c9e2f 0x378278dc2ed1c99) (w 0x16442b74de183de 0x164c09d8a509e47 0x3c9e2fa8f2294a3 0x1e0a650cca10829))) (q (q (w 0x1b5a796c0e701e6 0xb6e33a866f05b6 0xcac17980591cd1 0x2c7c5748273065a) (w 0x2a4c7804e69845a 0x2de603589d316f2 0x11565a6883508a9 0x1f9241ac68519f1)) (q (w 0xca46b447e580d6 0x97a6b4c81d19f3 0x2e1c7174f2f8d2a 0x11de2be853708ee) (w 0x376a3f2c37b0fc9 0x17cc6bf4ddb870a 0x1aec39c87429e73 0x1dfc63b87fd191e)))) (q (q (q (w 0x3cee2de87870f06 0x28cc38380f914b1 0x3a146604a5993d2 0x1dc68e4cc18c8a) (w 0x14dc786898680ef 0x3d45ed4d1d8afe 0x116c3674bdb8afe 0x7d43f64e858d2a)) (q (w 0x274c11686e88fdb 0x27942a440e581ca 0x380a374c9e91302 0xade14982ad056e) (w 0x34fa185c30b1609 0x112c33049e585f6 0x5a2330c7250486 0x1e5602d82490f2a))) (q (q (w 0xc6c21682b507b9 0x15ba15ac2091126 0x31f21eec66f09e6 0x118c56644f380d6) (w 0x2b363228d568cdf 0x6960d2839f0355 0x378a1cfc0291bfd 0x8b456643818702)) (q (w 0x31f62f68572959b 0x34fe1428d8b0969 0x269a070c0fd01c1 0x2f826f1c3c506d6) (w 0x2f86489885501f2 0x1b526bbc1dd1aed 0x17d42c8876317c6 0x2f5a5f1c72f0dab))))) (q (q (q (q (w 0x2f8e5f18dff9c7a 0xd6e3ad835b0ae5 0x62a701ce390829 0x13a4742418b8d5a) (w 0x38e672d82db0946 0x3c3617d81f31b2d 0x262c47c8bbb0ab9 0x13942b8455d8236)) (q (w 0x17cc273863902de 0x2eee07f817291f3 0x34e638d8d39020d 0x35da3cbc0690f2d) (w 0xc943ac4f3d9066 0x2ebe4358bae864b 0x188a77dc0fd1df5 0xb7c14c4f3f9342))) (q (q (w 0x197c11d83669e87 0x30ac62084548cbf 0x1c7c6108d3888ab 0x41c44e881d0486) (w 0x1bb411f8b30820f 0x26b44598bd518ca 0x20bc2f085e714a6 0xf3420a8c6f1052)) (q (w 0x1bb617d871b03b2 0xdc41e38243166d 0x2ffa59bc6850e36 0x1bbc46a8e7709fa) (w 0x22b444c86a70d52 0x2a140cc8bd5174a 0x191435a85d50e36 0x52c0a2800a974b)))) (q (q (q (w 0x141c6be414b8ae6 0x207444b8b4a97ff 0x4ec0a683929697 0x3c8c77a86409843) (w 0x31962c885f31e72 0x8be11780f31671 0x15bc22c845d1b25 0x11662c787630bea)) (q (w 0x2aba2c7c45d1c71 0xe342964aaf83b2 0x1c0415c8f428a5b 0x8e215cc39d0e06) (w 0x113c24047018622 0x2b4618d8ad09a73 0x138a73bc7651d71 0x278a464c2111192))) (q (q (w 0x13f42f54eb98b2a 0x23645a588d28bd7 0x218a5a5c71f0e8a 0xa4c73848638ede) (w 0x26fc1868b049ce3 0x23ec18588ce9deb 0x166c34a87348617 0x3ce627f861c91f7)) (q (w 0x15c2667ce99199d 0x16c3bf4f439d7e 0x165c4094f4580c6 0x262627289889e8f) (w 0x35924d5c5991355 0x129c2e342ad855a 0x294c4d68e788b8f 0x6cc0364d658d6a)))))) (q (q (q (q (q (w 0x6ce2868a7e80db 0x1d2253fc69f1b5d 0x19726d7c5dd079a 0x1976389856f088a) (w 0x1152275c52909d5 0x3bb46924455981e 0x34964c08dd91d56 0x1d1a5c5c4331715)) (q (w 0x13e430e42cb8596 0x1c041424e798bb2 0x119c2ba4701850e 0x3d260a383649ddb) (w 0x332a6bac5dd1ae9 0x287a5eccd0317b2 0x13e466444d789ae 0x3d2e1e38e8a9997))) (q (q (w 0x3e4553caa715d9 0x21ec4f488850f26 0x18f410b85329e9b 0x14ce3aa87510c72) (w 0x30a236bc2df0dad 0x24aa550c54b1542 0x4ec1f34335866a 0x262c38e8df887cf)) (q (w 0x37e62ea8625135a 0xabe1ce82af05a1 0x339a168ccfb19f9 0x339e6b185750916) (w 0x327a03bc52100ed 0x342a290c08b0722 0x327e34b85a10b32 0x33ee6b085f10951)))) (q (q (q (w 0x9608581110049 0x342e08581110efd 0x1c5c6b0c7131aad 0x1b5c3384f4f8a9e) (w 0x3a862338ea09ea3 0x256a7a9c5e518dd 0x2594495894f17fe 0xd44126835297ff)) (q (w 0x33361bf8ccc849b 0x28840a38e6b15f1 0x36c423585749cd7 0x17b43204f559442) (w 0x18044d54f578b26 0x2f7e1078bde9357 0x14fa413c36d104d 0xdd4399453f8e4a))) (q (q (w 0x29361c68a4c8e67 0x302a716c1411c59 0x1c7c7114c0b829a 0x3bfe38f8efe9c47) (w 0x24a2290c69d0a41 0x1c94612492986da 0x3a7e1bb8e9e984b 0x3c02788c3751e21)) (q (w 0x118c1ee4f0186f6 0x2de61338b7887bb 0x1f922c9c59311f1 0xabc15c47e58b16) (w 0xae609e8380855f 0x2e2a1c0c37d1bc1 0x15fc79848f98b0e 0x20261b688089717))))) (q (q (q (q (w 0x386a462c36d1189 0x1c9426f4de186da 0x386e2518e8489bf 0x1ba2279c68709e5) (w 0x1a0456646e9886e 0x11de1ba8476959b 0x3d2a6b2c71b1ac9 0x16345ba4e8586e2)) (q (w 0x2cbe17c8b2e96eb 0x3122560c7231581 0x16145d04c4986ee 0x38a61bf8e289743) (w 0x1972330c6870cc1 0x358c71b465d8e12 0x2d762c68b5c9c6f 0x27fa6dac58d1b69))) (q (q (w 0x1a0414f49ff86ee 0x10e607d8438853f 0x8ba3cac1170f29 0x155c2ac422f80c2) (w 0xbae17584bc8aaf 0x1bb225ec68d0c95 0xdac3c0455986fa 0x5e39180168c97)) (q (w 0x2d20d0c68b0341 0x2d606680c705a6 0x31e048859d0931 0x692169c0f51205) (w 0x375a0d2c4cb0576 0xa0215dc3e106fe 0x18ea265c31d06fe 0x17c431f459d99f6)))) (q (q (q (w 0x128c2e4463b8b86 0x1bb60c684a88c7f 0x22ac25085df0595 0xf4c6cf42cb9d4e) (w 0x1db478947818bba 0x5a408b8eea9157 0x14047394cfb82d6 0x2fc46238d4c9ce7)) (q (w 0x128467d806300b6 0x16f42dc81f3169a 0x1e1c7758e4e988f 0x33ee67d806300b6) (w 0xd4261bcc3704e1 0x1da1cbc399072e 0x16a42f44077813e 0x17a62e18d8c8b53))) (q (q (w 0x2b1a5d7c389175d 0x26f26c6c22d0582 0x3c645db4e4f8706 0xc6c36c4ea78bee) (w 0x3c4e1e68f528db3 0x25a2037c1f300dd 0x279e1c4813913ce 0x31520e5c1fb0395)) (q (w 0x3a0c4b483ad05fe 0x3c6630a8763136a 0xda41c787071289 0xd445e483409e63) (w 0x1c941a84bc98652 0x4ec58b89550776 0x199c4b04b178212 0x17d42b787230eae))))))) (q (q (q (q (q (q (w 0x378c1e2895506a2 0x1d8c39a8b171242 0xca408482dd12d2 0x1532333c59f06d6) (w 0x203c2948a4b1b72 0x382c1a085370166 0x10c0e4885501c6 0x13a425485b10bd2)) (q (w 0x18f42db84c10eae 0xca42fe8a5d07f2 0x1554103859f06d6 0x14a42d88cde8087) (w 0x3abc67043f99b9e 0x26a42a785b70b76 0x14dc2aa894f1b72 0x25542fb89208b77))) (q (q (w 0x1962365ce090d96 0x2b942e5871f0236 0x240c58bc6cb1036 0x131c1d18ed499bf) (w 0x284c34d83931b4e 0x25842a589651d06 0x162c02b894f1af2 0x3d455583a502c2)) (q (w 0x1efc46c817d130e 0x76408987d91466 0x12a440a881b103a 0x17cc3658921052e) (w 0x10142e585f70bda 0xf1c38f873f0692 0x1854194837302ba 0x3a4c31c417d8b22)))) (q (q (q (w 0x30a44b28e830a4e 0x3a94222845d12c2 0xa5e2c886150ade 0xe8e4008243168d) (w 0x1a8434a892b12c2 0x261c14b8854898f 0x205440c8a331132 0x5f42b9810905ba)) (q (w 0x21544c342978b22 0xd4440a8e931466 0x258429387230c72 0x11741dd8cb50212) (w 0x1d5c3ad8bd71d4a 0x25a43b185f50ade 0x16441948373052e 0x292c3848e2e852f))) (q (q (w 0x261c40a880f19f2 0x42407a8c890b16 0x1d8c3ad8bd70776 0xdce4a785910bea) (w 0x73c39183bb1329 0x13bc32089610eba 0x118e2fa84e508c6 0x85c31e8bb910e5)) (q (w 0x2594344848311d6 0x162c231846b1bde 0xdcc42a876301ea 0x2f5c0848d7f06d6) (w 0x253c79184450b22 0xa8473143738bea 0x27bc508834d02fe 0xe544c787cf033a))))) (q (q (q (q (w 0x201c407885503aa 0x3cc4116894507f6 0xd241b48335071e 0x3e449089030652) (w 0x33520bfc3bb1226 0x340bf8735090e 0x1d5c3ad800b05be 0x2b546bf8109026a)) (q (w 0x12a44d585e90ae6 0x1cec2db84c11312 0x16442fa87630c7a 0x27ac4b2417f9206) (w 0x103417c82ff1256 0xf143838a331056 0x2484475836b10aa 0x81c10e8913128a))) (q (q (w 0x5fc0e78213043e 0xdca0bfc3291206 0x324c40742a1852e 0x3c2c4958b1f00ca) (w 0x259433d8d3486e7 0xe3467b87350ef2 0x21045a1822d1256 0x352c3dc87bd1466)) (q (w 0x23ac1b9894f0b16 0xca408987630b22 0x3d4150894506de 0xeec60b43fb83a2) (w 0x14a44a7858b0eb6 0x88431e86410b6e 0x164448981d107f6 0x25141b785f50ec6)))) (q (q (q (w 0x19021fdc0f50542 0x171410c84a91312 0x1d8c2c88d450b86 0x25141fd84638bea) (w 0x121c71e43fb8542 0xa646a285331bd6 0xe8406f82df0326 0x36643ab875b0372)) (q (w 0x12a42b98ad51afe 0x16442fa86391312 0xfec49b41938ec6 0x6ec66a89211c7a) (w 0x3c9c2c88bd71afe 0x1d8c2fa875b0eae 0xe2436a87348373 0x1644481817f126e))) (q (q (w 0x3084111417f8ec6 0x107413e80c317ae 0x284c34d8da71a6e 0x364c2e284c50992) (w 0x6e46e7845d0c72 0x17d43b185910eb6 0x3c9c252817f02ba 0xa8449b40c38946)) (q (w 0x118c4a28be302fe 0x37fa0dcc7630b22 0x17220ddc7630b22 0x1b52111c59118fa) (w 0x17d43b181bb1c76 0x1cfc1fd8c5e8377 0x251213ec17f0ec6 0x6ec49b827d0542)))))) (q (q (q (q (q (w 0x5fe0bf81b90446 0x16440bf81930c79 0x19020bfc5f50ec6 0x5fc061863d0982) (w 0x30e2c887630bea 0x21540bfc36b15f5 0xf1c194819381f2 0x73c48980c312d2)) (q (w 0x6e649b85910c82 0xdbc1b9858b129d 0x23ac0898b710652 0x87c110890305a6) (w 0x24dc0dc8945136e 0x73c06189690c2a 0x30ea0dcc5910c82 0x386413b839905ce))) (q (q (w 0x364440f8b6f068e 0x5843dc87bd1466 0x24ac4a98065045a 0x19ec25184ab1a92) (w 0x88e22e89608377 0x28b41398d05129e 0x27a440f8b6f1176 0x5843dc87bd1466)) (q (w 0x24ac4a98065045a 0x16dc2e484a71a92 0x6ee0dd89130cf6 0x24ac2c5806916d5) (w 0x13942438d49129e 0x23ac0dd863909ee 0x19ec0e782190442 0x15bc222815d05a6)))) (q (q (q (w 0x1ac59141bb8b22 0x253c3bc892b0b16 0x13dc27284871a92 0x6ec31e86410b6e) (w 0x111441c8109001a 0x194c2b785731afe 0xe0c16985910e6a 0x19a413141bb82ba)) (q (w 0x8662b68b9706ca 0x9f628e85230d45 0x28cc40f8eb316dd 0x5860b087b90f7a) (w 0x15c0358493129d 0x171448981d102c2 0xa6c13e8643098a 0x19ec4b0885907c2))) (q (q (w 0x7460c082671796 0x253c7808b870fc9 0x2c00681d111f6 0x8642ba8af9029e) (w 0x17dc4908267045a 0x1cd42f685f30952 0x53e1c18bcb0b22 0x23ac4a28221189d)) (q (w 0x34d41bc8937074a 0x2c2c6ab8b43068a 0x224444787170f26 0x3d43228ecd1a62) (w 0x2d9469a41d18b16 0x1ee46a5427d80ce 0x244c490837914b2 0x88410b820b128a))))) (q (q (q (q (w 0x3d40e7827d11d6 0x17b43b542a18b16 0x255431e84e70c86 0x38bc2a985370b6e) (w 0x28ac7a28d3885bf 0x14e429d8cc7169a 0x2d2173c58b0e12 0x2b5471284a90136)) (q (w 0x31947aa846b029a 0x1a9c173887512aa 0x294c420885d1d56 0xb7c42d88611316) (w 0x1cbc393872d0102 0x3d434b89610c8a 0x1a744b282a10b16 0x19ec350894f0ef2))) (q (q (w 0x1064489409b800a 0x9f40f781e3128a 0x1c9c33d809b11d6 0x3d434e89650ef2) (w 0x26e350894f0b16 0x19c69a8b7302cd 0x261c2048944816b 0x1e4c67c8bc902ca)) (q (w 0xb7c432881d0f82 0xdbc39180b511d6 0x78e150858b01ea 0x31945108e6b0015) (w 0x1a5c35087270e5a 0x276443a427d8e5e 0x9f44aa42df8a6e 0x78c49b82df0136)))) (q (q (q (w 0x3d4397872d0542 0x25940e882350b16 0x1de434b89610d3a 0x19ec39386a1129e) (w 0x24847aa8c988137 0x1a843968d671ac6 0x26e04d81090e5e 0x25520e8ce511241)) (q (w 0x19ec04d81e38046 0x9f633d81e28137 0x11ac0bc8d6d02ed 0x9f42ba8d6319ce) (w 0x1cbc34b86a10e5a 0x244a13ec09b1206 0x87c10989450326 0x28320c9c329039e))) (q (q (w 0xf4c0ea885506d6 0x1e0c29d80d883ab 0x29605287fd0fae 0xebc755888b0555) (w 0x2943548231012a 0x285418d839511d6 0x374417181d5128a 0xd5c11d8249048e)) (q (w 0x38c489856f0b96 0x31940bd8a9d08d6 0xca41e9800d0326 0x3c8449b800b0d6a) (w 0x50409f89691242 0x19ec0618ce9026a 0x253c39787270e5a 0x191434e89650d42)))))))) (q (q (q (q (q (q (w 0x26c481869712c2 0x19ec0f1827d0212 0x248426782cc812b 0x4c449b89551b72) (w 0x26e7908a71026a 0x25143b1817b153a 0x35ec6938213076e 0xb4c48983350b3e)) (q (w 0x25407180f901ea 0x21404d40a59256 0x349c4a2817b0ec6 0x2542cf8d7b0722) (w 0x263c16e89368137 0x59c00587b7028e 0xde402b80750102 0x34fc1128d568103))) (q (q (w 0x191432b83490652 0xe945bd885481b3 0xf3453a8c6b0b6e 0x51c490800b03b2) (w 0x36449b8a21029a 0x3a0c05a88eb0102 0x19fc04a86150e6a 0x255406189690b22)) (q (w 0x253c3bc858b05be 0x20604d890306f2 0x5f405ace990add 0x1cac1c38c65126e) (w 0x25a42c886570102 0x162c16f89550186 0x253c3bc809b1206 0x25144da89ce8103)))) (q (q (q (w 0xb7c4aa85910102 0x185404d89030b16 0x2063bc894f012a 0x15e42c882df12a9) (w 0xb7a04dc779129e 0x78e4a789551b72 0x244c4758f19126d 0x240c109821d0282)) (q (w 0x9f630a8e830542 0x24dc1e3858b1329 0x240c1c68387128a 0x1c6c13e8d270e6a) (w 0x26c0f180c312d2 0x1de433f8081039e 0x24da040c095129e 0x251419a8387052e))) (q (q (w 0x1fea13ec92b1e16 0x221c2858c450d4e 0x35942f385e11052 0xa861e6867d1542) (w 0x11142b7862f1959 0x248400581d90542 0x24dc510814d028e 0x3c2c4a28379052e)) (q (w 0x1cd474180c312d2 0xa8630a859b012a 0x24449b836b01b1 0x251415089030282) (w 0x1cd4741867d1e16 0x36630a859b012a 0x24430686370935 0x20a455742a18b36))))) (q (q (q (q (w 0x11144758d6505fe 0x22424d84970a52 0x51c490800b079a 0xa5c49b8a21029a) (w 0x10c4150890306f2 0x1cd4741867d01b2 0x1854061896904fa 0x25142cd80a5012a)) (q (w 0x25a206cc92b1e16 0x80402f8ab9162e 0x24dc0aa86b11226 0x19f44b28e831b96) (w 0x166c30a815d0046 0x5564aa8f0b128a 0x248426784451541 0x18dc1038969018e))) (q (q (w 0x349c3068d5112ca 0x554481833513d6 0x204785894501b2 0x206052892b012a) (w 0xa451381410969 0x13ec028800b0056 0x34fa063c16d01b6 0x50409f800b0052)) (q (w 0x5b4063877903c6 0x25448183350b3e 0x36c32b80a51256 0x32f455740c78102) (w 0xde435a892117aa 0x3a0c0a6823b05c6 0x12d41428289136a 0x36638d86570e6a)))) (q (q (q (w 0x3a9c6328bb90951 0x1cac1c381510402 0x78c061896901b2 0x253c3bc809b0cfe) (w 0x57432b80950c2a 0x25a433e80d88137 0x369c061827d12ca 0xa404d859b02aa)) (q (w 0x40c002802b003e 0x36c063815d0202 0x24ac04a86150102 0xe1c6eb401f814a) (w 0x1c55281570292 0x1d8c3b68f508103 0x372c1c382571bae 0x10246b4409b8b36))) (q (q (w 0x350c1ac8d1d10e2 0x111404d89370e4a 0x166c04a8ca91e4a 0x14dc785894506f2) (w 0x1404040c78afe 0x25540ae8095018e 0x50c3b184ce818f 0xd0c49b89a51b96)) (q (w 0x262c2a786491686 0x1ee43db8a3313d2 0x1f404481670016 0x15fc01180c700ae) (w 0xde42cd89550a6e 0x24da03ecf0b128a 0x1f475282970136 0x1f604a8f0b128a)))))) (q (q (q (q (q (w 0x15c04c81bf0351 0x21540b388eb0b6e 0x7bc0a58553074a 0x27a464487bf039e) (w 0x205440d89951242 0xb741e3817d1556 0x1c7c1b785910b16 0x14b2063c0c312d2)) (q (w 0x3d4206cc945136a 0xe1c12b8dd71e3e 0x19bc06c80c7126e 0x25430a85910186) (w 0x31e03e8779129e 0x262c2ae85571a85 0xdbc432885b103a 0x14dc49b8e2f0652))) (q (q (w 0x162c06389550666 0x1f604a807d129e 0x31e29b857d1c5d 0x22d406dc7af0015) (w 0x2a74063894f0122 0x28cc4f4834110aa 0x199c1e388150326 0x167c06c832906d6)) (q (w 0x349c3b189690c2a 0x116c04d4101812a 0x40449b89f10666 0xd0204dc09512aa) (w 0x205454e8a3310aa 0xca41b586670326 0x248449b800b079a 0x33a40a0813f026a)))) (q (q (q (w 0x3643b189690136 0x240c19a859f1a4e 0x29400f896100fa 0x7e49580950c2a) (w 0x20a477d8ddf1225 0x9b41b58a090016 0x349c7098631126e 0x172c04a8903066a)) (q (w 0x3641e68eed0ae6 0x25a430a892b0b22 0x7c6b389210186 0x24dc1c38f5480fb) (w 0x27ec06c807d02fa 0x358c2b9892b0c2a 0x30c4b48591003e 0xeec0cc8e8280fb))) (q (q (w 0xd941b187350476 0x2a84741409b870e 0x5f44a240a5936a 0x349c39a8903071a) (w 0x258404d8937014a 0x11142e5892100fa 0x15d42b98d6712d2 0x25430a85910186)) (q (w 0x25a203ec01f1256 0x80402f8ab919be 0x2484489894f12ca 0x2aac358867f0cfa) (w 0x15fc4a289370046 0xcd41c8838d070e 0x3c0a02fc7211256 0x19fc33e894f1d06))))) (q (q (q (w 0x17c080c0230c2a 0x17e03e89551256 0x133c2bf8ee11205 0x206c57285650ac2) (w 0x25a471c82dd088a 0x166c6a88a1301b2 0x1c9429b80950c2a 0x40e4aa86dd126e)) (q (w 0x216a0a1cd0d1d05 0x35ac063881b114e 0x349c48182d306de 0x18544a78db90286) (w 0x1c941948537012a 0x18ec439414992aa 0x80466e83f90c86 0x15fc4898aab1242))) (q (q (w 0x1cac19a86b11b1e 0x5242cd810301b2 0x258436e89370e4a 0x7c03e895500be) (w 0x248200fc92b0c2a 0x46c08989551ace 0x24ac19a8387126e 0x244a02fc01f0212)) (q (w 0x38c0058efb03aa 0x44c481817504da 0x25846c48db1126e 0x18c449089b5014a) (w 0x1cd44b484450b96 0x30c2ba85731ace 0x1f608486150b22 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289377796),(8,6003850765341304011137817189195794),(11,21103604058721730042939936438568927236),(12,15237474507535237349417),(15,15099822102),(16,8560118009301034123397),(17,11342250071),(18,19647369056666439204921348),(25,10847144912193109417993),(26,1400655221998632989),(27,572010483352567839),(28,968375087236694169),(30,465525886129820185030955788999480819941448),(32,128450951049373550557331463),(33,5192928275962807279542237795983415),(38,1035941177416278159),(41,1035941177416278183),(42,59847953106111429574983815),(47,15101009960),(54,12090143720935419795259396),(55,653661659850430338636724617220),(59,61964864567030738534408327),(62,8560302678327239712791),(64,4706091021029104417552505985089669),(65,7969916788280344584325),(74,15638208681),(77,4706053873458750745110487298211934),(80,5152237176899039540323917461823620),(84,130857387237473),(86,72845455265533977341075596),(90,8486502191785355886792),(93,127006949040225),(97,17114603735),(98,6494006103054195196039),(99,186922815791124),(100,1153061708514058399),(101,72845455238512379174199438),(104,243210874096099334),(105,2398355985747843219481),(107,12544200349668402716691),(109,65288783381669162695835780),(112,707149814161391763),(114,50778131442607107936034835),(116,841826430791996211116215140358),(123,1387139474911371269),(128,1013411082570358871),(131,38387453520365542636445737),(148,111225344864159682556985361),(149,51509978373943148145705034125632774150),(150,12214345785),(161,1157518019409928265),(167,348486532787932151514059260977462114435092),(169,96718234970215894479208465),(172,12618104422856248598550),(173,29319919527920164615618580),(176,1159778955964252328045740778823216796199354372),(191,19647332235249081641074708),(192,15099961385),(193,436896997979693073),(197,77380144830927622167199917),(199,986374640124461203),(200,68010157747890537482051728),(201,1013398437112561719),(204,4685981958111276548134),(208,69124541297237837503443252967146651689),(210,72544293924466170686316692),(217,106389641527148872808505361),(220,77379554490086765215793308),(221,77379554490086764209168409),(224,38387564236874176417710124),(225,7969822190145161576469),(227,8191075032088595030158),(229,67103463518287554891948182),(232,106115154231326),(233,77380661344279578776371383),(234,386275679120092060316648841236),(251,1298155927744276515104901705023492),(268,4726353624198287743841478299205800),(273,118210990497894),(279,257518126605642150600580997125),(281,77378373749830215053598877),(293,17531416839961858464342022),(294,51513548157273642612160143723340152838),(295,30830006760662941449904137),(297,11437512786193770922015),(301,27204041026120535947534340),(303,8560329690579020873862),(310,7969822190145161576581),(314,97020134199069293020495880),(316,140200014766233),(327,21762140573662811898560516),(328,2361457992901016780828),(331,8302003217594464002073),(334,96725429056284504185110548),(335,15976492713127677714473),(338,2361457992901016723484),(339,110025384171172074539810884),(342,77077544224957612330131621),(343,9445818460806795747517),(345,8377209640308586653791743034196055),(346,77378373727303970311102609),(347,77380624486820780614983845),(348,65289927228437014676447367),(349,1040437629076996265),(350,19647332235249631396921376),(352,169881459154985),(354,1148519072331563174),(357,8276168942867644272325612404326476),(358,3468384250457722642463),(360,70428415467721782899925129),(361,1245205),(362,1144046262788145329),(364,67102172214685994126139542),(365,9372026980913873797318),(366,1396185707835744278),(368,631421964071222995437049077910),(373,2271852729299684337516471925555249),(376,1396172513494884393),(377,1783487578738401321),(378,109960827248721),(385,33852062992223840661471248),(386,33852284393686771224117264),(387,1148544361770131625),(389,77378373727311666556936337),(391,38387453493345594139607071),(400,7121262964898364047376),(401,4868293345967529398097962876371080),(402,5192928280497533648345992797618320),(408,11437373169657520111635),(409,8523359642337515217047),(410,12415467544),(411,109411541598340),(412,3813849396033160534623430702349225468627140612),(413,2576145827361938038853907807453232),(414,34154552751081376004120596),(422,11437260579666835849238),(426,127006949040254),(429,77380661294731738014490807),(448,84628054292737532555853841),(453,9445602263832808644761),(459,93696104726487173115076630),(461,1270082716897075218),(463,65289115463601484794634373),(465,4685981958109330333737),(472,1387144423116480532),(473,1148524014361894999),(476,7140254969859233053838988727148576),(491,255042247670922653255986462727),(492,945882303675396962261433434142),(494,1044962121640239311),(495,106390158108042179712901137),(496,106115691372716),(499,65289927228437564365152392),(503,1967611635297661163630850262376468),(504,1153061707238965407),(510,38387564200847577482453033),(511,1035950524204638342),(512,111225344864159682557190192),(513,534855084150508445653827526803),(517,824253301151490198),(521,534845713794706710874597507206),(527,1157531219388539030),(538,1603343595321532489),(540,26599393626343492689403909),(552,1040449175090028713),(554,267919558568484413320721111647156409450983791717318688),(555,30830929165428868883472390),(556,1148549861476065481),(559,55616823417928518548504709),(562,8191327264457945768071),(564,596757225156464094129975386278),(571,3210062261837581459476),(575,279805582297442758076450619465),(586,70125372288515545213755527),(592,224306412503116),(600,436899197472735252),(606,8620303885320536507529950050721800),(607,8560262140434176327816),(609,1950089428332740633),(611,8597088031700324720695),(613,72846340790326953747202212),(615,139652339318879),(617,911158024905799160728799019036),(618,1819489987813892140),(619,27203819656174557982982159),(622,124826276857160326758129737),(623,1012738318761402366118972284932),(624,14093884489946423287870),(625,77378373727307819205763225),(627,9445746396616225054880),(629,77380661308242535956865169),(633,732891635790277066021579030553),(634,28412966823211121752072223),(637,8560262138234951344264),(645,122113314269304000203915296),(647,65288783422205408773849223),(649,132505782591689),(650,70125667463443971732283528),(656,1085460430070161553),(662,1153048512696950953),(663,39881383643390443131807643919503704200),(664,257512082308639522224418922528),(670,35667370426229327921487910),(671,12617996333166656675859),(673,123322977823560946099568718),(674,28412966746644428917776404),(677,115457101755155197461012511),(680,30829305680793252013326340),(684,2576145827361938065859560505335833),(686,8377209640305302768533059932708889),(687,14093884489946221633567),(689,1906764406486890619787100750528532),(691,111527244034444843116969992),(699,8191327264457341788313),(705,227807566622059739684645552148),(711,76775645027646454818857161),(713,77379554481079565893968025),(718,557139516568430229037910327455),(722,3542202755249359912988),(723,14905261980171404451881),(724,6896331255149192808456098286911508),(726,1148549859328319657),(728,9445746396066468855963),(729,99135754568063921825587268),(733,3813890255507608975641596738610777471745949714),(736,1153049061446058137),(739,123160135065804),(756,77379554490088964775714969),(757,2555863413828945381759494065324062),(773,9445881516149314142367),(774,905316444572688532),(776,3800466180031243804745),(799,121510666297500),(803,106389051208817217095868447),(805,6490650874821122007319212233965600),(806,267426484172910318936398544964),(808,735374771084188675204687839268),(809,999917878961954963),(810,1603338648190296100),(812,12618104422856248205334),(814,886432171481282662989499785299),(815,7261573110636117258354211385303138),(816,2089306092919866334079714331009046),(817,59487456041162078251922754660907933734),(821,70427898954367079189643417),(825,103916332499109),(827,9408924972660920205478),(828,1022594089789398633430980943945),(844,1040449724912836774),(855,4482947375375549550863339308130440),(862,115457101755158495526133791),(867,422001312349050552263911304533411333455876),(870,2361467001749538906140),(871,8560262142083645120710),(873,140203236122793),(875,1144046262788145343),(876,70125113998062017867710609),(878,127005875314838),(879,9445818460804647592017),(880,1044962121572753543),(881,1783478785128718412),(882,841828546412180536716733620230),(883,15348200036564359315504),(884,15385052982418453635108),(886,927853684095951003),(888,111225344855152482161532969),(896,70124818809616195329785988),(899,1387144423116521501),(908,1387139474911297541),(921,3800421132487614603289),(923,13577312605488242499661),(925,9445746397715199426713),(926,3320765254175459262470),(928,71780887918211005427820056093351346208),(932,1720444884026638398),(933,1589840494832894014),(937,77682892722613245707739286),(943,38387564200847579227545673),(947,693273021577870709375000322068),(953,106691504047171055576039497),(955,213856219611140),(956,1638469),(957,216055242866692),(958,29319919527920164615618633),(959,218254266122244),(960,314470019017590703177699950623),(961,222652312633348),(962,3318039),(963,224851335888900),(964,48664761806122537024356420),(965,58337681405931763667296401),(966,3449113),(967,2531609),(968,2810165),(969,3547445),(970,19608202243916197124102777795615334407),(971,31435465902747074045485073),(972,139648446742549),(974,69823472874997517238272169),(975,3318025),(976,3350793),(979,10920940896786848227336),(980,3481873),(981,216057927548972),(982,33853243727977340482420752),(983,7969822190145161552008),(984,6003885430684718550825935592112132),(985,314456417052422382028715196441),(986,153387912511564),(989,26598766387497142648471569),(991,3514649),(992,3547417),(995,292172589687836833353583214612),(996,3350811),(1000,3547421),(1001,3383583),(1002,4685909891719199383577),(1005,3547423),(1007,106389641527147773028409361),(1009,3252519),(1010,1261048030589820950),(1011,108203030288100962167349295),(1014,96717644530287598515855377),(1015,19608405107635383391180355269332115494),(1017,3547433),(1018,140203706032318),(1019,589387836962129036130011435645288908390406),(1020,217707194990636),(1021,222657145061452),(1022,222105241501740),(1023,224854020571180),(1024,1337638915230064681),(1025,19344953156848290564997136),(1028,4353940543891166322729),(1029,3449141),(1032,1153061708312879287),(1033,999917878961954969),(1035,267426484172766186153988898852),(1038,3547447),(1039,3481897),(1040,2292184664666116030829683314130976),(1042,972895730502197383),(1043,59380540563497),(1049,3547457),(1050,124826276857168573564903465),(1051,572013781216206868),(1055,3023177),(1056,3481929),(1057,1785012995462407642489164067422228),(1059,314466089676631058707153936406),(1060,463918595274211350),(1061,3210026235790281138196),(1062,12581165904208033292308),(1063,3210026233041032306717),(1064,1603340847951675433),(1065,15385052969222434914345),(1066,10469515325),(1067,1906764406487333341657515841339414),(1070,3481957),(1071,3449173),(1073,1085494518286393528),(1075,122112871268191716920950790),(1077,1085494518890299545),(1079,160950945523586523114898718742),(1082,103366958002694580072947734),(1083,89467889817517193542574097),(1086,572013781216264233),(1087,17281931571694787006981027716349067281),(1088,3514721),(1089,140750978621593),(1092,5152281742740121750094793346826382),(1094,9445602261634188107936),(1097,9445602263833815277713),(1099,3449191),(1100,3481959),(1103,1535760462040563732),(1106,1785067471473855432441669295087623),(1108,66796730625445310543560777),(1109,8892344074404938121361),(1113,3481969),(1114,1040442027190591623),(1118,1148519072331563158),(1119,812122821726039217393512292420),(1120,68623971425745345577512485867504189444),(1121,314465182982266337839064473622),(1122,3837193013549020291080),(1123,267426484172766187253500510228),(1124,77380661164109754017226905),(1125,19647258430255639380131872),(1126,3137877),(1127,77378373745326616365760657),(1133,725166961448943632),(1137,18777313062001057206815743967708217352),(1143,10470227989),(1144,711652310518341665),(1145,101709120864280),(1148,1531277205123473481),(1149,1153048513300996280),(1156,100066027552789),(1170,227805752716839498075793948684),(1171,55616823422432118175875205),(1172,11437553347727475466281),(1188,812120101421584147895967621137),(1189,1080990367828746281),(1205,7969822193993922060423),(1206,103366958043230825345597513),(1207,103366958043227526810714191),(1208,1148519072331382814),(1209,84122438606985),(1210,4685869359321949069343),(1211,2892057),(1212,12618104422856315822102),(1213,1720444882952806462),(1214,77075810226492936693735511),(1215,4685981958111478079561),(1216,3416421),(1217,34156213174255431224787012),(1218,1387141674538827801),(1219,169328817659929),(1221,3383639),(1222,314470321470415540720411058234),(1223,3383607),(1224,2547993),(1225,2393542229418227824032738944663572),(1226,35666558584841949149339670),(1227,84628017358724685541613588),(1228,4259907860301184861458891054197260163404054532),(1229,544759509646406076895413289100),(1230,2810137),(1231,2393557092557860778727296989298707),(1232,106692389477358200485765142),(1233,314466089676631050460212944918),(1234,12617996333166656643094),(1235,11437373172956122243103),(1236,1531274456679915540),(1237,120410952949913),(1238,3383679),(1239,87421443301508),(1240,128452537793668148296753200),(1241,693275741697817789794676277265),(1242,17247764544),(1243,88517129011230),(1244,68010047175512486482985096),(1245,15237542090120239046726),(1246,77380144655275690619568285),(1247,77380144655277889709932703),(1248,35666780080896968117895188),(1249,103065279977135281921474630),(1250,2531613),(1251,34155733365228339298902045),(1252,17249067072),(1253,17248010304),(1254,9445777919610364362792),(1256,104465886863513),(1257,11274756121),(1258,3137889),(1259,2576168111189302646921681460396064),(1261,140202632290463),(1262,1153061706769375391),(1263,38386641791565406776213535),(1264,65289927187904618030112904),(1265,1153040265353035945),(1266,732894659211671279963491057700),(1267,100615985504382),(1268,3416405),(1270,103668968123693699798007840),(1271,227799102960640744570732314636),(1272,1044962120432017577),(1273,279803768724218858952743911441),(1274,11843246596168339816480),(1275,633894820470041541673427067048),(1276,14130642861308592652320),(1277,1040450275608436886),(1278,1013428677843869846),(1279,1072087508490742223327675457544),(1280,968384434159108228),(1281,103064505213886385210654752),(1282,8191327264457543114887),(1283,9408812373322373521543),(1284,124826276771579287373799446),(1285,1080995317645164711),(1286,314465182133603519358229020692),(1287,2629943),(1288,160950945671164979304068284436),(1289,132506252288184),(1291,67101249760377172994998414),(1292,767558491468895913001336774678),(1293,314470926191642825358326612016),(1294,15200554017583478210592),(1295,3320765255823988736044),(1297,101167351906367),(1298,77380661164109754017243289),(1299,574473699433001609407595872390),(1300,436896997979717661),(1301,373841655125557252),(1303,1148536666664984729),(1304,127558852092039),(1305,3416373),(1306,108203546823956623799140390),(1307,217895582867781681650568708116),(1308,2793781),(1309,26599393603825494552510484),(1310,26599393603830442690379796),(1311,1906764406487333341657515841363975),(1312,31435687268180657363517460),(1313,6916581478613943833437058046877713),(1314,34155733495852522252419145),(1315,812122821762973238486863740936),(1316,29319845722925072281501716),(1317,3514709),(1318,1085473624411111560),(1319,725163659088871452),(1320,1013428126947205273),(1321,3383655),(1322,14093884494344469831742),(1323,70124818818631641123307656),(1325,9445746394416664543325),(1326,77380661308242536426627225),(1327,436893148883689497),(1328,1144045712428294318),(1329,77379554463061318557016224),(1330,8191345273908451582099),(1331,3579064714901120606237),(1332,1000352270493922194139581325344),(1333,118207768879236),(1334,170980970782761),(1335,633898146676301985933656662152),(1336,100615582834820),(1337,72845197092194933510815880),(1338,227807566105550905620778106900),(1339,4169256927622238306324),(1340,1445688469493268500),(1341,65289410566464070132859025),(1342,18777130473263230519975806581998821396),(1343,72845750562080486868721817),(1344,314468205850222213968555532350),(1345,13422567513),(1346,124826276857169123925016614),(1347,900819987542515766),(1348,900803494868099096),(1349,217895582867718631255785504776),(1350,707149264137011332),(1351,86321931657350),(1352,14093884496544566927454),(1353,2793769),(1354,294034540509158277072276471141806347984932),(1355,4169256927622842359846),(1356,7969822186296669437973),(1357,7969822186295728988181),(1358,65288783422205409042309253),(1359,534850852282945979700842012823),(1361,2109531549725297279084583350173704),(1363,841892317581233613433825632276),(1364,3449175),(1365,4353827953900481929241),(1366,12654939360908164923412),(1368,96718751479049957943935007),(1369,3449161),(1370,2109610787560398836092709978243080),(1371,2109610786955935926285395525107720),(1372,1085491220154228896),(1373,3137847),(1374,314473645684251975838515740710),(1375,1148524020133732502),(1376,4685936901221731721257),(1377,3449129),(1378,103064763441275221303656456),(1379,1387141674337493028),(1380,97019543903250137147949076),(1381,4685981937217938235412),(1382,3800335554748510183444),(1383,12618577297518587437078),(1384,70124818809616195195641989),(1385,11437512784544570728486),(1387,1396185707835744294),(1388,195719982514217),(1389,2576168112700238546999185020272672),(1390,227807566105550905620778090504),(1391,314467903286622317148817997871),(1392,2695479),(1393,1878058225124384845),(1394,3514711),(1395,93997782941217449241624649),(1396,10920940896786848227366),(1397,10920981429183494561830),(1398,1531277205526167581),(1399,1603335348313161769),(1400,886403456061535570322036416582),(1401,109964048244800),(1402,1603340847884345380),(1403,12617996333166656798775),(1404,972895730301067411),(1405,19647332235249631396888596),(1406,3578974625862586146824),(1407,10330613561229677109270),(1408,107606942200094863701344276),(1409,86867257270295),(1410,106115557081245),(1411,59485346393230877836646684064951377924),(1412,141299996352662),(1413,3514697),(1414,2695465),(1415,2109610786955935926285395390889992),(1416,10921224632909758275592),(1417,986407080079646870),(1418,9445602261634255151261),(1420,67102135271650004401569934),(1421,1035945575865442455),(1422,1531274456747098185),(1423,1387139474911469588),(1424,27808540847419403025063956),(1426,125731532119097580047204360),(1427,4169459615997909925924),(1428,828762948294140054),(1429,1785012996066870552296478654775316),(1430,7969817686545936883848),(1431,2109588495873798739760253547741201),(1432,4169455102501000265774),(1433,549700692219197856098387468438),(1434,109963377156150),(1435,38387564200847577683779625),(1436,17281748935912820717339926705188536328),(1437,812122821504678280811744927751),(1438,99136086609449551411879961),(1439,102770058275972432921960468),(1440,1540300898059345990),(1441,169328481959961),(1442,2292179711696774792755625199009824),(1443,1333127616471048230),(1444,812122821762973238486863757380),(1445,2576168110282645202702860428959782),(1446,217709342736460),(1447,2398351474449688182790),(1448,7969817686545936883860),(1449,106691540900119108827791428),(1450,2109610786955935926285395525402656),(1451,4169401060404648001568),(1452,77380144655277889710121120),(1453,69122249362666984037601406715074740231),(1454,1967626488462807592306674355085332),(1455,17248010352),(1456,84628054252200188107096069),(1457,1148538865956675741),(1459,84629862177247794328444948),(1460,102770058257947039296159764),(1462,31132348864502544201973768),(1463,1387139474911428633),(1464,4685869341728152215577),(1466,2292152467645739166581436457361428),(1467,9445746396615687774361),(1468,40134926188569),(1470,39881383643391652943156546327947608200),(1471,1967621539120760303886273182072840),(1472,66497856775239681491280019),(1473,864776896871931929),(1474,1391662868231430164),(1476,1265559879306215444),(1477,3210039749337942302745),(1478,15347983837391013478432),(1479,12654903335411560087584),(1480,38552297525415483866662067206969622550),(1481,103366958029716727928602697),(1482,72845455256526777146785932),(1483,109413756493959),(1484,1144046262788087982),(1485,38387490413869084560539692),(1486,1022569908321500267456127115302),(1487,10469777501),(1488,2109586025132282222282367259844616),(1489,127558852329543),(1490,2576145825548512415939967798607910),(1491,69521204589656107308613785),(1492,101167351906343),(1493,122113314206227216940335136),(1494,7969961814377993674887),(1495,1085491217536589974),(1496,945824577910340335369708093502),(1497,153824911779821020458324547491185597644808),(1498,9445746394416664543327),(1499,77379554463065167451390111),(1500,77379554476576516559077533),(1501,65287897924442826694787205),(1502,65289410679057909577621637),(1503,12214280233),(1504,31131979875570177766735876),(1505,1148524020201087142),(1506,812122821762932697843544236040),(1507,812120101089506725772176728081),(1508,422001315452576172962174286935895906107412),(1509,9445602261634725044384),(1510,1040432681274491015),(1511,34156250045217882449068076),(1512,71334740861516989099909265),(1513,2576145825245727450618361171550216),(1514,13208400242012188368934),(1516,63477898356985088577031112086896042078),(1517,28412966764659377183121433),(1518,131951059410985),(1519,8117414155484079988869),(1520,47152792861339363301589040),(1522,465542171322968919444188243786843137130518),(1523,140754602934335),(1524,100066162040855),(1525,118210990096519),(1526,89466672332408328712167460),(1527,9445602261633114284177),(1528,1787959290313760772),(1529,7121289990348714803263),(1530,314470925933172214101184864278),(1531,1837530776884428881),(1532,572010483352330269),(1533,4685765761687045406740),(1534,12986944727089064181791),(1535,911196412728258917389950582849),(1536,96718234826097957221507104),(1537,25993897505195122300600324),(1538,38387748641265069291192352),(1539,1387144422378250260),(1540,93696104730989123407650835),(1541,968380035106267295),(1542,1531277205727543364),(1543,12987079838376621965344),(1544,111225344837137533896097839),(1545,84628054252200188509888531),(1546,314466089898014509987650600980),(1548,8892235968219517862033),(1549,108202698242201285109932073),(1550,14093884489946423025695),(1551,1148536666665377993),(1553,1477224663141916697),(1554,93694961005834405560000519),(1555,62871559003799854209179781),(1556,1612358493171146822),(1557,12987016787981637361696),(1558,983009019246844143406284005401),(1559,4132561614353581309996),(1560,224854490456110),(1561,436900296380293126),(1562,118209782145156),(1563,421999318811389578267941264858316764659748),(1564,905316444572688534),(1565,4132561606655657517102),(1566,84628054252205136379322373),(1567,102762089264512691911835652),(1568,59490092511740755843565005894603890720),(1569,122609975935006),(1570,1603340847951962180),(1571,46524947476487056316797496975641993241),(1572,2398355985747843350569),(1573,195719982555177),(1574,86441664311034065799340054),(1576,140200551833630),(1577,7748752016770491319457928652120096),(1578,4685765761687045406742),(1579,99135754568056224505602065),(1580,7748752016770343659936946055667744),(1581,968378385771577503),(1582,972895727079120967),(1583,1153039715059875870),(1584,8194885799887391228530166235234329),(1585,11806208971939372064785),(1587,767558489734897463723427094553),(1588,1819489987478298665),(1589,1785012996067018162277865350152212),(1590,972895730502393991),(1591,314470018906806646048475709472),(1592,130869466852464702311833605),(1593,1878049428628643860),(1594,38387453520383135225143337),(1595,224306882388046),(1596,1148550411030372524),(1597,17281748995341499385625023305551626248),(1598,1013430327178879126),(1599,70125667467947571359719569),(1600,132506655113342),(1601,12986944727638820380704),(1602,139648580722783),(1603,2941239),(1604,1878041180814901273),(1605,1824027674583752780),(1606,1785005566613209172068741805162504),(1607,1783495277937418316),(1608,3579064714899979952159),(1609,129659360333134167904780296),(1610,1148536114828992671),(1611,1967626490880917445407372778569736),(1613,4685909891719199170580),(1614,981902929958609095),(1615,8523373144339364757657),(1616,2393485284176420696549990733185046),(1617,70125667467949770584162437),(1618,8560262140434175893637),(1619,972895730905194655),(1620,8560262138234951237764),(1621,29319919527920164481302548),(1622,8560262142083443769477),(1623,77379554463065167384281233),(1624,292182262238096376660257587220),(1625,29319919527920164615225364),(1626,1080995317645164735),(1627,126454307012629),(1628,8191327264457543311495),(1629,2576168112700718175857000131002400),(1631,7140220300586809573380627290947616),(1632,7261894955399589720454443146010656),(1633,93695551342177711003418671),(1634,421967249968927848407219898209318868238340),(1636,106389051190798420002734111),(1637,106389051190797869844267039),(1638,106115154436265),(1639,631418941461512557183219908808),(1640,1531274456746631173),(1641,140203706351847),(1643,1085495068042207415),(1644,1085486270942552248),(1645,106389051217826614702506001),(1646,77379554463060768935116959),(1647,68010305285796733724926007),(1649,60452489789383690295517316),(1650,1932094823180304404),(1651,8597218685024631701641),(1652,123709487833241),(1653,132506252427473),(1654,7969822202789545279623),(1655,2393564522011669832017055712542742),(1656,131404995559591),(1657,5192928273243978730658218756079769),(1658,69823399011459476965474401),(1659,1148550410627645609),(1660,11437512784544503373846),(1661,1012719580189769839445409005593),(1662,8486475169636828758163),(1663,7969822189595405721735),(1664,108203214796074095909396553),(1665,14093884491596093440062),(1666,3800258986957171122180),(1667,2292184663456931934276724996833312),(1668,29319845722925072617046036),(1669,1787946096174227460),(1670,92916316561481),(1671,140202632290494),(1672,77380661164111953577377951),(1673,77077913376017366998450333),(1674,130857454854241),(1675,106389051190802268360810527),(1676,100617059295385),(1677,1540340482491293783),(1679,55616491367525793297211525),(1680,12618036868861905264662),(1681,38386973868998523199995908),(1682,69288281167687010489379809787074166857),(1683,1153049063056547993),(1684,72846340934460285911605257),(1685,3800421132488084480041),(1686,77380661294719091550183581),(1687,1153061707239055532),(1689,968378385838825631),(1690,812122821762932697843544301585),(1691,77380144848956865694474416),(1693,4685869359322553049119),(1694,1531277205794529300),(1695,4706088545755186001186284773867656),(1696,1842034374364053553),(1699,3578974625862586146838),(1702,693275741697858329887904022548),(1703,1531277204183556121),(1705,1950128462002315286),(1706,131951596797973),(1707,31435687178094369956986900),(1708,557139516568425717738950090902),(1709,1544804495538970646),(1710,65289115531152180200521876),(1711,70126220906306276448305288),(1712,31435133775772158670438420),(1713,118761685901462),(1714,124826276857169123924820030),(1715,123709487833238),(1719,2393485284176568275008928950255638),(1720,7969862720892540469396),(1721,1396198906136109111),(1722,106390158035981836895903769),(1723,96716463925153882192470033),(1724,1040449725181534344),(1726,111225344864159681416273961),(1727,122060287959175),(1728,96717644530285399425548319),(1729,972895727079465095),(1730,21761550277852453192908804),(1731,1040449724912943272),(1733,118761685573767),(1734,463903750726541353),(1735,127008090169479),(1736,15385071003411885137940),(1738,106389641527148872540037137),(1739,2292184663456931943283924251574304),(1741,1153061706366836926),(1742,124825944775242850415198246),(1743,314470019017617729175188652064),(1744,96717644530288698296041501),(1745,68009493665100585403318407),(1746,100616455241791),(1747,72846340934460285912645768),(1748,1040432130579267720),(1749,65289410679057909309161607),(1750,65289410679070554162667655),(1751,14093884489946423107615),(1752,1040432681274646678),(1753,106690950460167170545598484),(1754,2292152473992710359482038294355988),(1755,7969822186296669437985),(1756,14362935385),(1757,8744801644813093511366),(1758,1819489987679625257),(1759,93696104726487173115076646),(1760,3246919713490594897928),(1761,1040449724912705683),(1762,3579091737048640643101),(1763,38386715538020300621275180),(1764,18777576763039185704515063686598361120),(1766,27447697414),(1767,123709689569481),(1768,6789194545579406041221),(1769,67103020796430335752716433),(1770,8302034750497363517593),(1771,1040435979876753577),(1772,1603338648525807652),(1773,100616656593031),(1774,8560118009301034106889),(1776,9371981886635228192809),(1777,1396163717603188767),(1778,11274756151),(1779,14094316844858177626215),(1780,106389051208817216156344337),(1782,1265542284972466196),(1783,17114734823),(1784,1029985760017671638346864263185),(1785,77378373754336014710841497),(1786,1387212592434675732),(1787,2941237),(1788,1022644862607760086704482541600),(1789,8486204919017993150497),(1790,96718751334929821461717024),(1792,1000352269977413360075713994784),(1793,980545227577919305606689456159),(1794,1040449724912705686),(1795,1787976884513071108),(1797,10470203527),(1798,124826276740054089982205983),(1799,13134590744420275560516),(1800,96717644530288698027540505),(1802,13577312602188096593959),(1803,1085487370991157449),(1804,732894659248524227467590967313),(1805,1040450275138724041),(1806,999917878961823879),(1807,999917878961578119),(1808,999917878961758355),(1809,1720444882952609847),(1811,55616823417928518548480145),(1812,633898145016045479153871675549),(1813,100616455266454),(1814,118210789040281),(1815,1531272257321115668),(1816,101167352037439),(1817,140202833535135),(1818,11274821689),(1819,569517707998534876020811677844),(1820,76775645027646454818742470),(1823,3615958195350213566484),(1824,1531272256381157395),(1825,7748415323678461416582051009650798),(1826,106390158035981836896362576),(1827,106390158108042179981795401),(1828,65288783381669163635449991),(1829,1387141674337452073),(1830,17531453733450004876681220),(1831,9445818439364641030301),(1832,106115154305174),(1833,102770058275972433190518804),(1834,118210453495967),(1835,89464347867014655639887880),(1836,1603338648525545477),(1837,130857387499718),(1838,14093884494345342033979),(1839,56494056020445901363822927813426593796),(1840,34155733477832074415423532),(1841,17531453724441157293981700),(1842,96718234826099057001693225),(1843,1842020078028251140),(1844,6247715052583963014803221121277972),(1846,96718234826099057001693229),(1847,13577312605488242360365),(1848,8560118009301436801190),(1849,12986944725439058878496),(1850,8276134276314787336632057165553712),(1851,140202632290487),(1852,106390158035981836896297033),(1853,58488607957887477777485742128578789408),(1854,108203399286036679835312166),(1855,106389051208812818512216095),(1856,4462669903023358581927225664348293),(1857,17247895648),(1858,96718751479049957876768785),(1859,435577548373867558925081936580159710945297),(1860,64987179224159200287596694),(1861,96717644530288698027483153),(1862,26642391046),(1863,111225344864155832655675433),(1864,69521204589664901790875782),(1865,123709890871453),(1866,419277059592065861437995015396979374325764),(1867,29319882611908517675851780),(1869,693273020434023940974337753095),(1870,6003873048262011134469767468040196),(1871,1387144422109716500),(1872,1044962121572868231),(1873,869295895434592406),(1874,123709488226505),(1875,77379554463065167250063519),(1876,1010274529158647972564272996414),(1877,1603340847951962185),(1878,792301272401073634323598729239),(1880,725163654659670032),(1882,846786653429897554816791928851),(1883,5841613759645180657457954581348376),(1884,1153039715597222057),(1885,812120101089538250969568321543),(1886,824242854582960260),(1887,119860794851527),(1888,14093884491595690663998),(1889,106691098178248142907187205),(1890,29319845686892426971840532),(1891,6896712539472108586501012254302228),(1892,222105711386670),(1893,56497869123355513540706377574400598036),(1894,1603338648861311012),(1895,1085473625350578329),(1896,5192928280498898851525933378298006),(1897,12544182327025636548628),(1899,222852783929048802568889008159),(1900,15090967924551734296582),(1901,105015642783903),(1902,761192459464155268),(1903,1153061707239252167),(1904,68009493773195773157253270),(1905,689133765914558518),(1906,1387144423116521517),(1907,68009493773203469805756551),(1908,100615985488004),(1909,224851805773830),(1911,1153054009248383129),(1912,1148550409621012633),(1913,812120101642945080629511397444),(1914,633898145016018454256968523933),(1915,7969822190145161461781),(1916,132504641609881),(1917,8301863581822666064019),(1918,68010047175525681025196180),(1919,1720444884026351671),(1920,186921876004889),(1922,314470925933356867184471965727),(1923,292183169190859650088986394644),(1924,153824911779821018040030118843565664796680),(1926,18777576763039186479381907470037622809),(1927,2393564521407059343750801901477910),(1928,40135865737241),(1929,314470018648552225717470101535),(1930,77379554463065167451660447),(1931,38387564200847577012576287),(1932,9482639794041383993361),(1933,2292073234949199604302580040261636),(1934,58337681405931764137042065),(1936,92919001399433),(1940,3023169),(1941,2576145825548291014478687577382980),(1942,222652782518278),(1943,8523301094442780655750),(1944,1387210400323747869),(1945,111225344864161882049978405),(1946,124824837894025687425540121),(1947,115457101795695838296924199),(1948,106389051217826615441088529),(1949,519972560543231194711176781302967417487364),(1950,130868618329267156377919505),(1951,21103462059577629325639993877820866582),(1952,693273021061321325871452291079),(1953,67103426741923787600134294),(1954,1787969185918369801),(1955,999917328266616985),(1956,968375087236694163),(1958,13023838213585336991773),(1959,102762531986364965799100436),(1963,77379554476575966333501593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2301296 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2964aa8143129d 0x133c36e809b12c1 0x25a40528ee117d2 0x18542cf8d270ec6) (w 0x25403e89550212 0x1b7408089608137 0x26c481811b126e 0x42402f807d12aa)) (q (w 0x7e4958095003e 0x5fa02fc0f51c5d 0x13d4490407d8652 0x172c00f81810bfa) (w 0x24846dc82cc812b 0x26e2e5846f0aaa 0x24a4764868d1189 0xbe40348725131e))) (q (q (w 0x36634687a6814b 0x1a417c80a50fd2 0x2544b4801f0302 0x142c4558964814b) (w 0x1c1c48981f90b8a 0x60430a8829100e 0x156a080c8eb003e 0x4044c589ad1d52)) (q (w 0x25a41e38725014a 0x6b42cf815d012a 0x17ec25484ab040e 0x1e1c3c1809b0be2) (w 0x1f742e58a3f023e 0x14dc19484391c0e 0x26e00f81810afa 0x1c9404d8d5b02b1)))) (q (q (q (w 0x337c04a89690b96 0x169204ac09512d2 0x11bc3bc8b1d1716 0x7a04dc5370b0a) (w 0x195435540a59e22 0x207c77288510f62 0x28cc4c088530dd2 0x1a3419488151032)) (q (w 0x1202080c437045a 0x20f402b8675088a 0x214c0ba81730e5e 0x2b5c76481090476) (w 0x228c080892905ba 0x38c0758dcd0f06 0x34ac21b89611476 0x10e4103868d045a))) (q (q (w 0xca469d88a51242 0x14dc2be80a51206 0xf1c392801f0302 0x1fac4c08dd8814b) (w 0xcbc7318e570452 0x1a341a8834d0e2a 0x25e4257809a8203 0x21045728b1d1846)) (q (w 0x205440c881b13d2 0x3cc07384470202 0x1de434684771742 0x240c08d806b0a6e) (w 0xf1c05285790b3e 0x1c9400f81810c2a 0x2b8c04d40a588de 0x2e846118979088e))))) (q (q (q (q (w 0x14dc392811b00d6 0x27a421b868d0afa 0x2b9440c8841102a 0x84c42a409b9036) (w 0x240c2cf863d10a6 0x27a458e85b70136 0x2540c08615102a 0x14dc05289690ec6)) (q (w 0x10dc00f868d0afa 0x12a41dd8d9a8137 0x4242f485c506a2 0x81c02189130c7a) (w 0x28ec49080f914ba 0x167c194822d1bc6 0x254392801f0302 0x14dc05289690ec6))) (q (q (w 0x40e04d84370afa 0x3cc0738be70201 0x240c08d806b08ee 0x7c0c0809b0206) (w 0x25a43b180950e4a 0x17144894095814a 0x28cc6e787070c86 0x378c04a8815129e)) (q (w 0x5bc49b89450652 0x7c0c08389071e 0x12a406189550b3e 0x1aba04dc5f90bde) (w 0x253c47d808708da 0x292c09e8a71018e 0x3a7c425880f126e 0x30c4aa801f10aa)))) (q (q (q (w 0x171448980f90136 0x17e42f784a90c86 0x98c5e140e78b3e 0x40609e81d31796) (w 0x23ec4c78a1912c1 0x270458f8db9100e 0x40449b87250652 0x244c07c80e7128a)) (q (w 0x99c32185b70b8a 0x30c4aa801f0302 0x17bc25485cb0212 0x26c2cf87350bf2) (w 0x207c5f6836081cf 0x284440689370776 0xbe442a8e9f109e 0x244c475894501f2))) (q (q (w 0x73c109821d043e 0x2c3443b41018302 0x1de45ee88eb178e 0x148c292894f1b72) (w 0x40407384f71b9e 0x26c39a822d0cf6 0x6042fc85ef0952 0x30c4aa859f003e)) (q (w 0x38fc38a8a3a8137 0x1de448980f901cf 0x1a542f4894f1b72 0x1bcc2608cb50952) (w 0x60439d863d09d2 0x1cd406189550a6e 0x1d6c3ab801f045a 0x40449041038b3e)))))) (q (q (q (q (q (w 0x8b433d8103040e 0x25542cf801f0e6a 0x7a450841038186 0x21541dd80f9027b) (w 0x2f74116875b1226 0x373c29485e911d6 0x1cec04a894f1572 0xe3c0b78937128a)) (q (w 0x7c0c081030712 0x25606189550b3e 0x2542fe809b1241 0x8b433d8100812b) (w 0x212c49b83890e6a 0x24844a280f9075a 0x84c103821f1226 0x167c0618955003e))) (q (q (w 0xbec5d789648137 0x21544258a95126e 0x5d4071801f0302 0x23419241438b3e) (w 0x269c2dd83bb1426 0x203c4c7898b1496 0x1c941948343100e 0x50c4a28abf126e)) (q (w 0x99c4898105019e 0x5e406189550302 0x19ec00f822d04da 0x26c0ba80e30e6a) (w 0x362067c0950b3e 0x253c5ee80c71526 0x2ddc2478ceb0a4a 0x17bc25480cf0b8a)))) (q (q (q (w 0x40c07180570bf2 0x60439a817502f2 0x30c4aa859f003e 0x259204dc09b012a) (w 0x25843d880cf9bde 0x29b472580eb01f6 0x2064519881f163e 0x1c941948de3102a)) (q (w 0xe241c78937128a 0x255400f81810136 0x10c4a2409b8186 0x40c1c4838f126e) (w 0x25404d89210bfa 0x4f2021c0c312aa 0x126c04688eb05f2 0xbc44b08695045a))) (q (q (w 0x3e47988807131e 0x1714262891310aa 0x6046e784a90c86 0xf1c194859f003e) (w 0xe3c4a28389126e 0x2fea04ac04312d2 0x21542948bdd01f2 0x17a43208ab91226)) (q (w 0x25a400f80950be2 0x25141c489370086 0x81c2cf8cdd071e 0x3a9c75f8bb6812b) (w 0x81c2cf8a511356 0x24dc05289448137 0x3942081c389071e 0xca451d413d8272))))) (q (q (q (q (w 0x2f120a1c22d0ef2 0x1a43bc8877161a 0x25945ee88eb0d1e 0x7c0c085230a4a) (w 0x52604d894f1b72 0x139c47585b70f2d 0x52433d84a90a32 0x373c4a781030e6a)) (q (w 0x10c4b4859f003e 0x13dc04d8955040e 0x7c3cb88ea8293 0xd020a5c94f09ee) (w 0xe9419480f9170a 0x251433d814b1126 0x253c08180a50e6a 0x10c4b4801f0302))) (q (q (w 0x17a4489809b12aa 0x5242f8863d0b6e 0x25820a5c2070b3e 0x14a447d8bdd10fa) (w 0x7c0a580950a4e 0x2ca0a5c04312d2 0x72470580b38182 0xe2477e8b2d05b2)) (q (w 0x16c40a589370272 0x52425385f10bd2 0x2a520a4c2070b3e 0x8b45ee894510aa) (w 0x60409c8baf027a 0x17ec25485c5003e 0x524321873b0be2 0x167c39a867b040e)))) (q (q (q (w 0x23ec41b8960827b 0x52e0218969003e 0x5d44dc826d19c5 0x52c6dc89c10212) (w 0x1c7400f826701f2 0x10c4b4809b12aa 0x171448985b70b96 0x1cec2f885fb0952)) (q (w 0x167c10381490c86 0x253a09ec13d126e 0x10c4b480950206 0x1fda04ac09b12aa) (w 0x1a444b2822d0286 0x156c02b8961089a 0x4244c589b91726 0x26a44e0886510b6))) (q (q (w 0x1c7400f818101f2 0x16dc2e5804312d2 0x255429b85c51226 0x253c04a87350cf6) (w 0x17ec254809b1b72 0x524321873b0be2 0x1aba0a1c59f040e 0x23ec046814b87fe)) (q (w 0x25409e8cff0286 0x26c0a4873b0c86 0x2c6a04ac59f040e 0x5e4357856d09da) (w 0x14a4046873b0c86 0x26e47d859f043a 0x167c39d814b0c85 0x13dc50d413d91f6))))))) (q (q (q (q (q (q (w 0x133c1b083bb027a 0x24dc29e81410476 0x6040bc810917ea 0x1cd433d80951242) (w 0x259435a871b0b3e 0x23ec4b0804312d2 0x7c509809b17ba 0x50e4098936827b)) (q (w 0x31bc08389550b96 0x87c4a283cd1e26 0x167c0c0813d039e 0x259435a80951242) (w 0x23ec4b0804312d2 0x7c509809b17ba 0x172c65c8936827b 0x3c4c637810712aa))) (q (q (w 0x73c10f8945079a 0x3b8a083c6b50302 0x41c0bc810917ea 0x60409e8009000a) (w 0x248402189690b3e 0x259447d8961012a 0x7c509809b17ba 0x49416889548137)) (q (w 0x41e4b08bf50212 0x190c2d7863f0c25 0x2554080859f0e76 0x29c457c8efb045a) (w 0x1ec0058107126e 0x26c043848f0916 0x60447d8a1312ca 0x24840218969003e)))) (q (q (q (w 0x167c39a867b012a 0x8b43bc80e68137 0x6044aa8db90a6e 0x39e04d894f003e) (w 0x16dc407871319c9 0xca43218b1f1aae 0x12a449b87790a4a 0x32bc63e866b045a)) (q (w 0x8740ba80e301ce 0x99c00380090126 0x1cd433d801f0302 0x9b2083c09b0b3e) (w 0x24dc00583d30326 0x339c335857508ce 0x10c4b4801f04ce 0x167c39a80951242))) (q (q (w 0x25d449b4107820e 0x4040e141259242 0x41c4aa822d01ce 0x19ec04a8921003e) (w 0x2582083c59f0e6a 0x9dc4248bdd10d6 0x29c43f9807f045a 0x1c740ac812510e2)) (q (w 0x6044aa84cf1b72 0x2540218969003e 0x253c2cf87350cf6 0x41c08480570136) (w 0x5265ee8276827b 0x258440c8691103e 0xf4c1948b6d06a2 0x24dc3bc807f0e3e))))) (q (q (q (q (w 0x4d40a0822d0016 0x41c0848045027a 0x25a400f818100ae 0x19ec04a89210086) (w 0x26e04d859f0e6a 0x5ec08480e30f8d 0xf4c194819302f2 0x8b433589370e3e)) (q (w 0x25a400f818104ce 0x1cd404a89210086 0x3bda083c09b0b3e 0x255411680e70202) (w 0x1cd433d809b020e 0x254490859f003e 0x25846c78f2e8137 0x111449b826714da))) (q (q (w 0x1c7c2cf85370aca 0x40c4a78be9099e 0x25544d3881b15ca 0x25a41e9801f0302) (w 0x24dc04a89210086 0x6e2073c09b0712 0x26c1c482130c5a 0x3e40ea410181ce)) (q (w 0x17cc25485c51226 0x40439d8f570b96 0x10c4b4838f128a 0xe2449b80951242) (w 0x37c2080c09b01ce 0x87438388eb1466 0x190c4898855039e 0x7c0c0810116ee)))) (q (q (q (w 0xf4c1c789450b3e 0x254490804312d2 0x26c1c489370652 0x20b456180d88203) (w 0x23ac0ee8069082a 0x148c2928bdd020f 0x17b46e784a9129e 0x6042c981930c7a)) (q (w 0xe3c4a2859f003e 0x26c1c4893707a6 0x254490804312d2 0xd4209ec10101ce) (w 0x2ee40848913006a 0x328201ac3290ae6 0x23ac2b881dd0212 0x145c28c84e517ba))) (q (q (w 0x130431a80350952 0x39c080813d0c52 0x251438f83d30652 0x26c1c4838f126e) (w 0x10c4b480951242 0xd62cf801f0302 0x24dc6bb8a0f05b9 0x15c46ea89210212)) (q (w 0x146427288eb14a2 0x35dc47540438302 0xe9442a8bdf1052 0xb7462a800b131e) (w 0x256084813f026a 0x12a44a78525020d 0x60404a8c7d1b9e 0x10c3198e8305f6)))))) (q (q (q (q (q (w 0x26d43b189690c5e 0x7c2cf80350c2a 0x167c67489210286 0x2a021c0350c5e) (w 0x3bec1368961179a 0x36e408181250ebe 0x25a42cf8181129e 0x7c30a8e830ec6)) (q (w 0x26e4aa80350c6e 0x2994073c26d0015 0x383449b83891dce 0x14a44758d771052) (w 0x7c0c0809b0a3a 0x18cc30a89b50b3e 0x17940d686370c5e 0x255401a876312d2))) (q (q (w 0x27a40718ed28137 0x35dc081882b02ea 0x1444475894f1b72 0x18dc2cf809b0a32) (w 0x10c4aa85e517c2 0xbec0c0876312d2 0x185401a89b51d06 0x1af4378409b803e)) (q (w 0x21b457288b311ae 0x1c744a7868f02b2 0x40608489550bca 0x383449b8389153d) (w 0x14a44758d771052 0x17945f0809b0202 0x3a0c17d859f0302 0x13dc00f8615136a)))) (q (q (q (w 0x25a402189550c6e 0x69a04dc0350ec6 0x144428e80ff0dda 0x31544a783a510aa) (w 0x4c449b800b014a 0x25a40848139026e 0x26d474182fb0ec6 0x18dc319801f0c2a)) (q (w 0x3b9c0734101806a 0x282083c59f0712 0xe9450b81a90162 0x382c5fd818d0396) (w 0x25a40058da301c6 0x9b2050c9370322 0x41c05080b18e56 0x373c28e85290322))) (q (q (w 0xbec3b887630b3e 0x7c30a89b51d06 0xd431b862f0c66 0x24c06081c68143) (w 0x11c1b240c18016 0x9b449b80c1024b 0x40c052817902ea 0x167c13380a1129e)) (q (w 0x18544da876312d2 0xd431b862f003e 0x26c49089550202 0x25ac05940438086) (w 0xb641af81cd1ab2 0x248409c8389165a 0xeec1e383cd126e 0x25a430a89b50b3e))))) (q (q (q (q (w 0x18dc31786330ec6 0x133a021c043006a 0xf3449b8be10282 0x244c49088eb1e32) (w 0x6041098207043a 0x3a0c17d876312d2 0x7c30a8035136a 0x3cf4438409b8212)) (q (w 0x253c03f815911d6 0x2f8407f8bbd02f6 0x255426783cd0e3a 0xe240a08a711242) (w 0x25a42cf81810272 0x26d474182fb0ec6 0x42400f8615006a 0x111463f40a18136))) (q (q (w 0x35dc2b280b391d6 0x3064aa8921099e 0x20243458b3110a1 0x159421885df0bc6) (w 0x32b404384450936 0x30409b81310016 0x14dc052894f098e 0x10c2cf818112aa)) (q (w 0x31541d383c70e3e 0x260400f8e8305f6 0x20a440d8ae5102a 0x28449b82dd131e) (w 0x26d4084876312d2 0x652060c615006a 0x26419181a3052a 0x3fc47585c300fe)))) (q (q (q (w 0x24840058d77012a 0x30409d813f026a 0x263c1d288551052 0x24dc1e382dd18aa) (w 0x99c084809b0142 0x25a43b8876d0302 0x26d474182fb0ec6 0x10c00f8615006a)) (q (w 0x27c22084cc812b 0x3f470281a50126 0x18ac59b8be112c2 0x358c2b984a90b96) (w 0x1db40c082670016 0x10c00f82fb0ee2 0x25a44da83c70326 0x185401a8e830ec6))) (q (q (w 0x2c42cf809518fa 0x26d41e381931b06 0x185401a876312d2 0x5e204dc59f012a) (w 0x64c04a859f0e56 0x1d8c4b489b5078e 0x26e04d8615006a 0x2a050c0871775)) (q (w 0x5cc24c80fd08c2 0x2e0449040b18142 0x2c3f48e931c1a 0x2c402b807b04ee) (w 0x31241d288550142 0x60470d822d0d16 0x10c00f82fb0b3e 0xf1c0c98329012a)))))))) (q (q (q (q (q (q (q (w 0x2554052894f098e 0x26d43b189690136 0x10e30a80351d06 0x6040218ac112c1) (w 0x25a430a89b5003e 0x41a021c0350ec6 0x105442a81cf1df6 0xe2417d8181081e)) (q (w 0x8ec5a3881f105e 0x3a0c4da801f1c56 0xe245118615006a 0xe2409281788137) (w 0x8ec13a840e8143 0x2c07e836510aa 0x5d413680570142 0x1a3c1c482fb02f2))) (q (q (w 0x15cc26740a1929e 0x18c4109820717c2 0xe2404d8a230142 0x167c0c08043126e) (w 0x3a0c17d876312d2 0x7c30a8035136a 0x13143674035812a 0x13642d440438922)) (q (w 0xb744bc85610876 0x262c5258aab147a 0x14dc08d857f131e 0x2554403880f0e4a) (w 0x8b416982971686 0xd4481801f0c2a 0x26e788894e812b 0x7c01a8903012a)))) (q (q (q (w 0x3c547538f42812b 0x31f449089b70bee 0x251430a81090226 0x207c11684f28143) (w 0xca405083531032 0x60439989550b22 0x2544da80351206 0x7c12187230c2a)) (q (w 0xca453683528143 0x7c12187230302 0x31f46e78f14814b 0x46c08989551242) (w 0x253c2cd80a50212 0x251401a89030142 0x25630a8095136a 0x201c29b857f1e69))) (q (q (w 0x361c5a1844512aa 0x166c6c7822d1e5e 0xd4481801f04ce 0x26c04a89610692) (w 0x25601a8903003e 0x14dc43a899d0fc9 0x219438a84c28137 0x3d41168f011c7e)) (q (w 0x260458040a18b16 0x60405040a593d2 0xd4481801f129e 0x3063f980d88163) (w 0x27a40b38d290a9d 0x158443888690f82 0x14dc2bf871d088a 0x5347748955195a))))) (q (q (q (q (w 0x240c00f81810212 0x25a401a82d30a4e 0x166c4b2869b1c66 0x36604a89370162) (w 0x27a41008a5b0a99 0xe046e087b91226 0x2514293801f00ca 0x15fc29b82d319ae)) (q (w 0x1a6c06c8d6712aa 0x25449b89650b36 0x240c05886151d06 0x11144e14101806a) (w 0x16dc02185cb0a9a 0x23ac10588ab1572 0x14dc2bf871d0202 0x25a406c8d6712aa))) (q (q (w 0xb4c29389031c66 0x24dc4b2869b006a 0x366058859b012a 0x255450881471b49) (w 0x2f6c67882e30016 0x215437d8d370092 0x17142648ca51b4e 0x172c27684a914c6)) (q (w 0x22ac55c85af0086 0xb4c293818104ce 0x7c30a8e83045a 0x251406c892103b2) (w 0x25449b859b19ae 0x240c05889650d36 0x15fc3b34043806a 0x36ec57a82228093)))) (q (q (q (w 0x10341718d370d4a 0x25540618969079a 0x21743df882b0092 0x3a7c406880f1466) (w 0x149c0c0891310aa 0x1854741822d05a6 0x36449081d9003e 0x24dc2cd8cd7128a)) (q (w 0x2c44b2869b012a 0x10a080c0351206 0x2c1a021c101042e 0x26045298b1f1cb2) (w 0x9dc3f587e91466 0x258432286810e36 0x2a080c44508ba 0xeac0808af9195a))) (q (q (w 0x31b44b483cd1422 0xb4c29381810186 0x36449081d9045a 0xbe401a890300ca) (w 0x251400f804311d6 0x25449b859b19ae 0x10e05889650d36 0x262c31c8acf163d)) (q (w 0x1ee43db85b71466 0x15fc08a80490b06 0x76402189550a6e 0x251416980d91242) (w 0x3a0c34d852719ae 0x7c0c0861512ca 0x25449b80351206 0x2902021c0b10b36)))))) (q (q (q (q (q (w 0x156a06cca3b0e2a 0x2c7c2a6870b09a6 0x28cc4f4898b1172 0x9dc3f587e90fe6) (w 0x124402b84451b82 0x15fc06c84310936 0xbec345822d0a6e 0x16dc5e8859c8203)) (q (w 0x27a46c8854d0d4a 0x8b406c84310b36 0x7c0c080430d16 0x2f92081c0b10a52) (w 0x21a413b805702be 0x244c49081030fd6 0x10c40e781e503b2 0x1c8417d853701b2))) (q (q (w 0x14a4080869512c2 0x8b43458b2f11d6 0x240c2cd80430afe 0x185400f8181006a) (w 0x1d8c27541038162 0x142c02489691242 0x7c0c0882b0f72 0x2c42cd80351206)) (q (w 0x1ae429e40498086 0x28cc1d888671a0a 0x10f419687830092 0x2584390853701b2) (w 0x23ac29481010d2a 0x2c430a859b165e 0xbec0818b3900b2 0x8b40c080430d16)))) (q (q (q (w 0x7c01a89030afe 0x2dbc51980488203 0x16408080e50f06 0x2cbc47581031672) (w 0x36421e826705f6 0x14dc01a89030afe 0x604021868b045a 0x26b45d84049803e)) (q (w 0xf8c3f48969099e 0x27dc73483bb07ca 0x1aa438883a51a0a 0x28cc6c88b1f068e) (w 0x1c84116868b04ce 0x742080c95512c2 0x3482081c109022a 0x40c2948221176a))) (q (q (w 0x1fac4348e1911d6 0xe0c47d89610202 0x10f40248945136a 0x185429b857f01b2) (w 0x24dc01a89030302 0x2554058859b012a 0x7c11680430d16 0x3a8c14982188093)) (q (w 0x5344fe41018aea 0x1a1435a85591242 0x25449b80351206 0x30c4b480b10b36) (w 0x41e024801f0086 0x1a5422e8ea505b5 0x30c02186db0162 0x2c9c3548160824b))))) (q (q (q (q (w 0x73c4758bdd00ca 0x15b40a7800d0106 0x4042548109186a 0x8b439a85ed0be6) (w 0x25144da83830376 0x6041338615020e 0x25449b80351206 0x1a1436d80b10b36)) (q (w 0x4944b086b5003e 0x10c02480c312d2 0x10c01a82d28087 0x10e0f888ea806b) (w 0x12612187230a79 0x20e4b482791241 0x141c2c0897f1a2e 0x248204ac03512b6))) (q (q (w 0x2c61dd83cd13a2 0x34844a78eb912a9 0x1e7423440c38cfe 0x2c0c4aa410184ae) (w 0x3be475c8e511206 0x19fc061894f0212 0x335c18e810112c2 0x30e1c3867b0ede)) (q (w 0x2e42083c67d12c9 0x240c2bd81f10a1a 0x2554047809111d6 0x843448c35129e) (w 0xf6c188810914ae 0x95c6eb82bb1b62 0x16b44b4810712c2 0xd44ad867b12ca)))) (q (q (q (w 0xadc11c4107870e 0xc745e184cb0042 0x58c15b8ddc824b 0x26f471481cf07c2) (w 0x21c42df87c11226 0x25a42ea80c31382 0xb4c2bc803512b6 0x16544aa81030e42)) (q (w 0x19fc4a78ef91206 0x335c080812512c2 0xe1c083876f063a 0x3c1c48940c38cf6) (w 0xf946878e290b96 0x1c8408181250186 0x165448182d312aa 0x258433f894f1df2))) (q (q (w 0x335c18e85790202 0x256c33d81070ede 0x1d6a061c387006a 0x41e2e585d718a2) (w 0x32c4084811512e1 0x7cc1bc8721020e 0x165448182d312aa 0x33dc33f894f1de2)) (q (w 0xe1c01a895b0ec2 0x23ac27f82ea826f 0x2e6c0478c6f1b3e 0xa6c15b83a70512) (w 0x24841dd8edb141a 0x42408a85bd06c6 0xde465884b11966 0xb4c29b85d503e6))))))) (q (q (q (q (q (q (w 0x165444189551206 0x1cd42bc867f129e 0x256c34e86db070e 0x4dc4b4871b006a) (w 0x2aa44b7413d92c2 0x367c27082eb11a6 0x258433f8b9b18de 0x25a42ea80230dba)) (q (w 0x14dc01a895b0af6 0x6a406e800a8287 0xc6461381ab018a 0x253c29581fd013a) (w 0x24ac3dd8b7911d6 0xa6c1d283a70286 0x244c2db85bd141a 0xde41dd8edb0476))) (q (q (w 0xd9464d84b11966 0x175436d8b090e56 0x7cc29b857b12d2 0xd44ad876f128a) (w 0x37608a89210212 0x18421e8b8916c1 0x1f044428df88287 0x22141dc414b8f6e)) (q (w 0xa3a0a7c5d510e2 0x1c442a78015163e 0x2d0457288d718a6 0x134427f84f910b6) (w 0x1c7429b86251bf2 0x5560a787930baa 0x1c4436e8b1f1255 0x25bc26d89610e86)))) (q (q (q (w 0x21e44c589ad1682 0x14dc0a7879302aa 0x24820a7c5d50e3a 0x34520aac913162a) (w 0x1a2c06741578d92 0x1a044b040cf9256 0x24aa067c92b019e 0x2c43a341598d02)) (q (w 0x28ec42d8711135a 0x53c0b5416d8a9e 0x4242bd899f0296 0x175438e8cb10232) (w 0x21c208cc03512b6 0x128401e8e6718e2 0x12c465885bd0232 0x15ec29b81f31966))) (q (q (w 0xd44ad85d50e3a 0x12445548d1a807b 0x5b43a4843111a6 0x8b437a86b30162) (w 0x16841c487351a2a 0x15ec29b803d1206 0x256c4b085d50e3a 0x2d020a5c94f006a)) (q (w 0x20cc5548e8b0166 0x2c43a488d911a6 0x1cd468a86f50d66 0x256c2ea85a10712) (w 0x52c16980b3806a 0x33c4b4867b1256 0x38d44a7815912c2 0x24ac345868d12ca))))) (q (q (q (q (w 0x1a2c4b2414b926e 0x1a2c495414f9df2 0x73c1d28b5882b3 0x40c4bc8cb1155a) (w 0xdec0ac89650ede 0x253c0a7890305a6 0x52c4a283830d1a 0x1c74495857b126e)) (q (w 0x256c06789690baa 0x1e4458f414b806a 0x379408d832912f2 0x15ec77c890305a6) (w 0x33c4b485d50e3a 0x253c0a5803512b6 0x26620a7c92b0d1a 0x10f421d898b135a))) (q (q (w 0x14dc58f8a3b100e 0x8b42ea871d0af6 0x3b244c7892882b3 0x7d474282bd1052) (w 0x3ec53d878311d6 0xca4116815901c6 0x16840848127023e 0x25d448188c31242)) (q (w 0x25143ea83c706e2 0x15ec346894f029e 0x25a42ea871d1256 0x52c01a895b019e) (w 0x33e495868b12ca 0x37343be8f2b18ed 0x253c3bc85071476 0x256c2ea857b0a6e)))) (q (q (q (w 0x3adc377414b806a 0x21e445686251afa 0x1c343548816829f 0x1d0c79d82f30696) (w 0x24a419c8e231d82 0x53c4c7898b135a 0x3ec075877f0fba 0x175451f89750e4a)) (q (w 0x8b419485370af6 0x1aec2dc8bf70b7e 0x381c179414f98ee 0x22cc4bc8e230dde) (w 0x203421e898b135a 0x53c58f8a3b100e 0x14dc5fb8c770d76 0x175419487250af6))) (q (q (w 0x25e20a7c5b9045a 0x201c21e898b09be 0x1c946e68b1f1476 0x8b41948537147e) (w 0x2d042228e3882b3 0x1a5439f86db1316 0x1ec428681f682db 0x391431080fb01d6)) (q (w 0x21e458f833f15da 0x5b43f4880710b6 0x11bc2d08159029e 0x33c0ae822d0296) (w 0x28fc4ba89610e4a 0xd44ad857b0baa 0x3794194892b0a6e 0x59c1348b428297)))))) (q (q (q (q (q (w 0x215c43887c10f26 0xb4c08d814f92f2 0x14dc2ea814b1206 0x24ac01a895b0af6) (w 0x52e1948de50e4a 0x14dc08d80f5029d 0x24aa0a7c3290e4a 0x269c4904159845a)) (q (w 0x84421583bb07d6 0x1ec44a289cb071e 0xe9407d80eb1226 0x27a419f834315da) (w 0x21a440e87f30f26 0xca429b872510e2 0x24ac6f2814f1206 0x56401a895b0af6))) (q (q (w 0xe3c688416d92d2 0x1ec40b7c9451396 0x23120bec969074a 0x23240b882e300ae) (w 0x2d1a0bfc765071e 0x5fc4a282fb1d5a 0x5f45638a331056 0x5fe0fd810912d2)) (q (w 0xe940b788091d91 0x5fc3f58a33067e 0x3ec489878303f6 0x25a419480e301f2) (w 0x15c046814882df 0x1a542d08497103e 0xd0c2188779101a 0x1b6c194816f1476)))) (q (q (q (w 0x25e429f844517d2 0x240c0ac816d15ee 0x15ec29b8a3f029e 0x33c495803512b6) (w 0xca46f287250692 0x2c7419c408d92c2 0x30946e6816f18ee 0x1fa44f4898f1316)) (q (w 0x244c0fd817d0fd6 0x240c07c80fb01d6 0x14dc5a18e4b163e 0x379439280cf0af6) (w 0x175c49085d30652 0x234116803512b6 0x30cc76941499256 0x115c75a416d963a))) (q (q (w 0x28ec21e843b0f0e 0xca439285371b9a 0x292c5ad816d0a86 0x201c4078a331316) (w 0x174c2e6822d0292 0x15ec29b814b011a 0x33c495803512b6 0x5ba046cde50e4a)) (q (w 0x29b41a980fb002e 0x5e48183290486 0x5c0a4c2c10685 0xcc41a9811b17d2) (w 0x1c941a480cf14da 0x37941eb892b0486 0xd44ad857b0652 0x1b8a00bc08d0a6e))))) (q (q (q (q (w 0x1fa44f48b9d11f2 0x28920a5c5370fd6 0xbec4a289cb071e 0x1dfc0a5827105c6) (w 0x240c4b4811f17d2 0x1ccc4bf86610872 0x90c1a480cf002e 0x379404683d71256)) (q (w 0xd44ad857b0652 0x251200bc1590a6e 0x29b4495408d9b7a 0x1dbc1c789be8297) (w 0x25141d584d482df 0x25120bec3a502de 0x15c0b8838f0b4e 0x203440f827304e2))) (q (q (w 0x1e0c0fd817d158e 0x38c07c80fb1226 0x2fa4481814902fb 0xbc41a981090236) (w 0x1c941a480cf0296 0x24ac121801712ca 0x15ec1948de507ae 0x56429b803512b6)) (q (w 0x52453683308293 0x5266f2892b0486 0x1754222867712d1 0xcc429f85610476) (w 0xd0c403898f1316 0x15ec29b811f01d6 0xca4392803512b6 0x1754640411f8d22)))) (q (q (q (w 0x52e01a895b0b96 0x5664c58ba315ed 0x256c2bd8343100e 0x52c3488329006a) (w 0x15ec0ac417f92c2 0x52c348803512b6 0x3b240b7894482b3 0x564403833f074a)) (q (w 0xca41a48be903f6 0xe3c6f941598476 0xe9476489450ede 0x1e4c1a8833f0776) (w 0x5644bc8871103a 0x3e407d89130f06 0x90411e817f05a6 0xd44ad857b0476))) (q (q (w 0x47c0a583290e4a 0x5bc046415992c2 0x207c19f8271074a 0x7ec40a88191466) (w 0x5f44898783069e 0x23619480f901f6 0x11cc4a785a1092d 0x207c57b827300ae)) (q (w 0x201c40680bb1316 0x28ec1a1817f0862 0x215c0848be9011a 0xd24067811f02b2) (w 0x14dc51f86910e4a 0x52c0a789030652 0x5c4b2814912c2 0x256c2bd892b1bca))))))))) (q (q (q (q (q (q (q (w 0x5e495822d006a 0x15c0e782f91545 0x29ec0bb817511d6 0x16fc5218aec811b) (w 0x86c489892111d6 0x14dc0e78211040a 0x47e01a895b0af6 0x26920a4c3e50649)) (q (w 0x262c1168345020e 0x219442d81090f26 0x244c57680f9157e 0x10ac1d281490616) (w 0x256c2bd8537023e 0x25941c1892b006a 0x53e00b893707ca 0x40c0acc37b0b05))) (q (q (w 0x244c47785bf03ce 0x15ec29b81490616 0xe0c495803512b6 0x53c4818017126e) (w 0x16fc07781588293 0x8544908913022a 0x256c2bd85370412 0x73c481892b006a)) (q (w 0x3d41168b3882df 0x23ac5ee806506f6 0x240c0a481cf02de 0x256c2bd89c9029e) (w 0x2514067892b006a 0xd8411d8e688293 0xf8c1bd89650706 0x25e443887930fe6)))) (q (q (q (w 0x15ec07a871d019e 0x76c490892b0baa 0x5c49b803512b6 0x53e00b89370206) (w 0x3d40a781031961 0x24dc4a2892b06f6 0x25a42ea871d002e 0x53e01a895b0292)) (q (w 0x16842db8a45129d 0x2c07e8d710356 0x347c04e83b5018a 0x248418a8dc51226) (w 0x14dc7288ea306ca 0x5c49b83830af6 0x256c4b289690baa 0x168404940c5806a))) (q (q (w 0x1c07e8d7102e2 0xed445481aa82df 0x168400e894f1d46 0x14dc07f826d02e2) (w 0x256c2ea83830af6 0x5bc005401d806a 0x1de40ef8ab482df 0x9741af83e31242)) (q (w 0x253c4bf806912c2 0xe0c067892b0af6 0x14342ea8017126e 0x36b20bec03512b6) (w 0x24dc1c1817d0b42 0x740b7417d802e 0x143400b89370706 0x7601a895b11d6))))) (q (q (q (q (w 0x5f400e81831225 0x25a406288eb0a1a 0x7601a895b12ca 0x108425384a516f9) (w 0x391c2db81ab1336 0xc2c0bd85a1129e 0x3fc475807f0132 0x371443c891307be)) (q (w 0x3b8c4bc89211316 0x7408481390266 0x24dc1c1857b0a6e 0x25a42ea871d002e) (w 0x47c01a895b12ca 0x25940a4814f1206 0x37d4467401d928a 0x3e447587150436))) (q (q (w 0x2174116894915de 0x219443087931082 0x1de448985bf163a 0x14dc77c8ecf129e) (w 0x24ac01a895b0af6 0xe0c00e876f019e 0x1fe4a28017126e 0x15341bd822d113d)) (q (w 0x244c47783a50b7e 0xe0c3b78e4f16b2 0x175c4d240c59206 0x262c0ff8b1f1242) (w 0x1ee43db89131466 0x40c0ac81650b7e 0x73c481837b01ea 0x251400e807f018a)))) (q (q (q (w 0x15ec4958017126e 0x7629b803512b6 0x32c40b2870b1bd9 0x1fe01a895b0af6) (w 0x1d6a062c3f70eb1 0x125413141498c06 0x364218836719e2 0x147c4958377045a)) (q (w 0x31436881490952 0x1d841fb860b02ae 0x46474b40c58d36 0x3144b48cb30286) (w 0x1fc08481151242 0x14dc48182d303e6 0x33c01a895b0af6 0x741bb8017126e))) (q (q (w 0x11c27d41199256 0x8ec131808d172e 0x24ac09c8d1906ca 0x33b2046c5a10712) (w 0x98c5cb804709f6 0xe24584836505ae 0x3cf43d641438b42 0x25e442385bd10e2)) (q (w 0x30140a1810919de 0x2a04046892103c2 0x1c7405989610162 0x4641c48eef16be) (w 0xd44ad857b0a6e 0x1b6c00b8937019e 0x11bc495801d06ee 0x16dc266408d8d36)))))) (q (q (q (q (q (w 0x3ba41588583087e 0x147c0c586ad0212 0x182c25481f3018a 0x34bc0a4890305a6) (w 0x25a45af89e707ee 0x172c2eb85d51242 0x15ec29b869b011a 0x24dc067803512b6)) (q (w 0x741bb86db002e 0x52c4b0408d9256 0xb4c0f9809b00fe 0xd44ad857b1206) (w 0x253c495801d06ee 0x8b4424407f811a 0x24ac4b48def12c2 0x2f7a04dc08d129e))) (q (q (w 0xe9442a82f50b6e 0x1c7401b88471e1e 0x4cc77189210136 0x14dc084807f0272) (w 0x24dc01a895b0af6 0x1fe046801d002e 0x2c41b286511621 0x244c107817100ae)) (q (w 0x36447580e301f2 0xddc3bc822d10fe 0x1fc38e8389129e 0x33c00b8937011a) (w 0x7429b857b1256 0x1fe01a895b0baa 0x312c0838679110d 0x25a45af8def12c2)))) (q (q (q (w 0x256c2bd838900fe 0x5c49b892b006a 0x1fe046894f0db6 0xddc03f80a11205) (w 0x2344a7892b003a 0x174060884480ff 0x27a40d0408d9d76 0xb245ff409b886e)) (q (w 0x214c45b8aeb1d92 0x211441e8b0b0fe6 0x1e0c04d816d0b66 0x36407d80eb011a) (w 0x14dc23784370d46 0xd44ad80cf0af6 0xddc03f896505f6 0x2ce495822d003a))) (q (q (w 0x30600887ed1b09 0x20cc3f98b5b04ee 0x3ec07588911302 0x14dc06c8ecd01ea) (w 0x1c8411683770af6 0x3d407580c0818b 0x1bc25840c186ee 0x1e1c3bd8e750f36)) (q (w 0x3b240378a76820f 0x16e463b87fb0f42 0xd0c4078a4b0a9a 0x8fc0608107065a) (w 0x22bc575827712de 0x14dc41587eb10d2 0x10ec11683770af6 0x1be17d80c5087a))))) (q (q (q (q (w 0x34142dc8bcf0a79 0x28cc58f854d0656 0x260457a86a913d2 0x4474a40c1845a) (w 0x191c068401186ee 0x1fc44c588811a42 0x1dfc37180110fd2 0x1aa406080eb0a8e)) (q (w 0x1bc519898115ea 0x8b41bb857b0a6e 0x31421e843b0e42 0x114c3f7401185f6) (w 0x1c843228011048a 0x2cc4a7869512c2 0xd44ad8017019e 0xddc03f896505f6))) (q (q (w 0x20a037c92b003a 0x24dc01a895b0bae 0x2544814083802e 0x262c4208879167a) (w 0x5c49b892b10da 0x256c00e807f12ca 0x25f204ac44b006a 0x25443a896d0212)) (q (w 0xd44ad857b0a6e 0x2e9204ac017126e 0x33c4bf8011048a 0x24ac4b282fb12b6) (w 0x5c01a807f003a 0x240c169803c8167 0x7400b893706ee 0x170201ec0b31256)))) (q (q (q (w 0x24dc4a7803d0712 0x1cfc3ba806f002e 0xd403f801d080a 0x2c4359833a807b) (w 0xb4c5ae40c19a2a 0xf428380c11206 0x17541bb80b312c2 0x256c00b8937019e)) (q (w 0x1fc4b282fb006a 0xf6037801d1256 0x15ec0b584bd0f79 0x7cc1be807f12ca) (w 0x1ac01a895b003a 0x2ce48182d31256 0x22dc5758e151d91 0x20f458587f310a6))) (q (q (w 0x5b43c185b3108a 0x14dc21b809b011a 0xddc28382fb0af6 0x256c00e892b019e) (w 0x3ec03f8965006a 0x210445f408d81d6 0x25b423f886d0a8e 0x14dc041808d12c2)) (q (w 0x256c283803d0af6 0x2cc03f8965006a 0xf404a8968811b 0x5c49b80b30712) (w 0x15ec04d80c6812b 0x7449582fb06ee 0x1fc4b2803512b6 0x23604a8961011a))))))) (q (q (q (q (q (q (w 0x25607a81151961 0x4cc7718087144d 0x440a18431005e 0xe242d08735018a) (w 0x5c49b80cf0aaa 0x259417d803512b6 0x1bc00e892b00fe 0xbe4b0808d129e)) (q (w 0x8b400880591671 0x7cc1bb82fb0af6 0x26e615825a8023 0xbc48182d30021) (w 0x256c00b80cf12c2 0x23403f8965006a 0x219a008c92b003a 0x158c3c9810f0f06))) (q (q (w 0x189426d86bf110a 0x15ec2e984fd1e1a 0xddc03f8965019e 0xd44ad801d03e6) (w 0x24ac030805901ea 0x12840728786805f 0x16f425b8b448167 0x3d4258857b0166)) (q (w 0x21ec04d8afe8167 0x153c43289e90f82 0x164030802f0166 0xbec067857b0a6e) (w 0x12c4495837712ca 0x740f9807f01ea 0x3c22017c03512b6 0x15ec07a802f045a)))) (q (q (q (w 0x2594067803512b6 0x24ac00e837700fe 0x32b427b8d96805f 0x4cc771835503c2) (w 0x9e41b183611242 0x1cd468a86b30ea2 0x240c1c485a10106 0x2344a78011005e)) (q (w 0xbec037803d12d2 0x24dc00e807f12ca 0x15ec49580cf002e 0x8c008c03512b6) (w 0x76344894e802f 0x153a017c9031106 0x253c26e84710dca 0x25e408481271872))) (q (q (w 0x21e44f4898b15ee 0x272c2ea862510f6 0x30c08f89370e4a 0x256c2bd8537080a) (w 0x5a01ec011006a 0x1ebc209401d803a 0x7ec648892080c3 0x1d446eb893700c2)) (q (w 0x19f44b08d15116a 0x251400e80910b42 0x28a4489803d0eea 0x240c01a895b0af6) (w 0x19ec36d8267066a 0x760088017005e 0x80c4898a671241 0x256c2bd8537041e))))) (q (q (q (q (w 0xac19b402f806a 0xbc3068c390f5e 0x22c2d084990936 0x143428388eb129e) (w 0x5c33d801d09ee 0xcd4481803512b6 0x2a00ec01104ce 0x29fc3d7896b0056)) (q (w 0xcd42d0860d0a56 0x240c290808b04ce 0x3f464d89128057 0xf601a895b01c6) (w 0x4cc4908d3b126d 0x15ec01e81710262 0xcd4481803512b6 0x2872037c01104ce))) (q (q (w 0x19fc08484f71182 0xa40138171019a 0x17542bd8023001a 0xa2401a895b16be) (w 0x22c1338335063e 0xac4a7869d1206 0x2b5a013c01112ca 0x96449b896115ce)) (q (w 0x1bc013800b04aa 0x148411d802b129e 0x240c00885370116 0x17544b2876f128a) (w 0xd44ad801d16be 0x11c476c82ca804f 0x23e45a0896d088e 0x21e44f4898b135a)))) (q (q (q (w 0x14dc284862510f6 0xae2ea871d0af6 0x253a037c36b1345 0x4240938c390056) (w 0xd44ad857b00de 0x1dcc312407f8022 0x1b744a782f512c2 0x256c2bd85371872)) (q (w 0x2a72041c011006a 0x211c48982f50b42 0x4e467789210b7e 0x20c08481331dc6) (w 0x9c475807f126e 0x8c4a2871d0baa 0x15ec29b876f16be 0xcd4481803512b6))) (q (q (w 0x744b2801104ce 0x21a42d98d24804f 0x25b433f85b91076 0x258432286110cf2) (w 0x14dc2aa84510ef2 0x4401a895b0af6 0x11d430f407f929e 0x27a44c5887b1682)) (q (w 0x20e2ea857b10b6 0x11c423c89ed1681 0x15ec29b80830a92 0x49c02040838baa) (w 0x14840518dcd0476 0xbd406584a10a9e 0x13dc27c847b08f2 0x16e42bd8537171e)))))) (q (q (q (q (w 0x24dc00b80830b7a 0x3bbc4a785d500fe 0x441338335004e 0x256c481801d12ca) (w 0x21a44f4886d006a 0x111c23880e88083 0x21a44f48041089a 0x16f42dc857b0a6e)) (q (w 0x3bbc4a780170106 0x441338335004e 0x256c481801d12ca 0x6240704041806a) (w 0x249c64f82590016 0x25b40848be912c2 0x16fc489804112f2 0x175403f80170106))) (q (q (w 0x256c2bd85370e3a 0x253c34e8735006a 0x99c19a80271dde 0x240c00e89650022) (w 0x258433f80228083 0x1044b48def00ff 0x240c0138eef129e 0x25940088267066a)) (q (w 0x1fc4a74027803a 0xcd44818ef11bde 0x744b2801104ce 0x211c091802a8083) (w 0x251447582f51242 0x244c108820f03f6 0x15ec4a780830b7e 0x2a015c03512b6)))) (q (w 0x7ec07f8be91bb6 0x38c01e8c9b1226 0xd44ad810902ee 0x4413383351206) (w 0x7b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220453289377796),(8,1376343),(11,852055),(12,15237474507535237349417),(14,62128245702680),(15,1843240),(16,8560118009301034123397),(17,11342250071),(18,19647369056666439204921348),(19,87966768955416),(21,495224680623667304071428759584),(23,88520954880087),(25,10847144912193109417993),(26,225),(27,572010483352567839),(28,968375087236694169),(30,534838761253610160615495761943),(32,140193571274776),(33,79171347030041),(36,4058747597767737475113),(38,1035941177416278159),(41,1035941177416278183),(42,59847953106111429574983815),(47,1531272257321115673),(48,534845713794706710874597425286),(54,12090143720935419795259396),(55,38386973837479376276873238),(59,61964864567030738534408327),(62,2398355985748178763796),(64,4706091021029104417552505985089669),(74,35666780058361374104084505),(80,40135932846105),(82,15385052980218423443476),(84,130857387237473),(86,72845455265533977341075596),(88,824242852971683903),(90,8486502191785355886792),(93,127006949040225),(97,106115154387049),(99,186922815791124),(100,1153061708514058399),(105,2398355985747843219481),(107,12544200349668402716691),(108,31435318306269888021561364),(109,65288783381669162695835780),(110,636377955874385840340990091284),(115,65288783381669163635458182),(123,1387139474911371269),(128,596757225156464085333815197865),(129,869295339235123223),(146,5192893615759947091041291668365478),(148,111225344864159682556985361),(149,51509978373943148145705034125632774150),(150,12214345785),(155,77077913155327785480020033),(158,633898146381073011562695696449),(169,96718234970215894479208465),(170,9445602261634254094364),(171,1148550411701772385),(173,29319919527920164615618580),(176,1159778955964252328045740778823216796199354372),(197,77380144830927622167199917),(199,986374640124461203),(204,4685981958111276548134),(217,106389641527148872808505361),(224,38387564236874176417710124),(279,257518126605642150600580997125),(281,77378373749830215053598877),(293,17531416839961858464342022),(294,51513548157273642612160143723340152838),(295,30830006760662941449904137),(297,11437512786193770922015),(303,8560329690579020873862),(310,7969822190145161576581),(327,21762140573662811898560516),(328,2361457992901016780828),(334,96725429056284504185110548),(335,15976492713127677714473),(338,2361457992901016723484),(339,110025384171172074539810884),(342,77077544224957612330131621),(343,9445818460806795747517),(345,8377209640308586653791743034196055),(346,77378373727303970311102609),(348,65289927228437014676447367),(352,169881459154985),(354,1148519072331563174),(361,1245205),(362,1144046262788145329),(364,67102172214685994126139542),(365,9372026980913873797318),(366,1396185707835744278),(368,631421964071222995437049077910),(373,2271852729299684337516471925555249),(376,1396172513494884393),(385,33852062992223840661471248),(386,33852284393686771224117264),(387,1148544361770131625),(389,77378373727311666556936337),(391,38387453493345594139607071),(400,7121262964898364047376),(409,8523359642337515217047),(410,12415467544),(414,34154552751081376004120596),(426,127006949040254),(429,77380661294731738014490807),(453,9445602263832808644761),(459,93696104726487173115076630),(461,1270082716897075218),(463,65289115463601484794634373),(465,4685981958109330333737),(472,1387144423116480532),(473,1148524014361894999),(492,945882303675396962261433434142),(494,1044962121640239311),(495,106390158108042179712901137),(496,106115691372716),(499,65289927228437564365152392),(503,1967611635297661163630850262376468),(504,1153061707238965407),(510,38387564200847577482453033),(512,111225344864159682557190192),(513,534855084150508445653827526803),(517,824253301151490198),(521,534845713794706710874597507206),(527,1157531219388539030),(538,1603343595321532489),(554,267919558568484413320721111647156409450983791717318688),(556,1148549861476065481),(559,55616823417928518548504709),(562,8191327264457945768071),(564,596757225156464094129975386278),(592,224306412503116),(600,436899197472735252),(607,8560262140434176327816),(618,1819489987813892140),(619,27203819656174557982982159),(625,77378373727307819205763225),(633,732891635790277066021579030553),(645,122113314269304000203915296),(647,65288783422205408773849223),(649,132505782591689),(650,70125667463443971732283528),(656,1085460430070161553),(662,1153048512696950953),(663,39881383643390443131807643919503704200),(664,257512082308639522224418922528),(670,35667370426229327921487910),(674,28412966746644428917776404),(677,115457101755155197461012511),(680,30829305680793252013326340),(686,8377209640305302768533059932708889),(687,14093884489946221633567),(691,111527244034444843116969992),(699,8191327264457341788313),(705,227807566622059739684645552148),(711,76775645027646454818857161),(726,1148549859328319657),(739,123160135065804),(757,2555863413828945381759494065324062),(774,905316444572688532),(805,6490650874821122007319212233965600),(806,267426484172910318936398544964),(809,999917878961954963),(812,12618104422856248205334),(814,886432171481282662989499785299),(815,7261573110636117258354211385303138),(817,59487456041162078251922754660907933734),(825,103916332499109),(844,1040449724912836774),(867,422001312349050552263911304533411333455876),(870,2361467001749538906140),(871,8560262142083645120710),(873,140203236122793),(875,1144046262788145343),(876,70125113998062017867710609),(878,127005875314838),(879,9445818460804647592017),(880,1044962121572753543),(883,15348200036564359315504),(884,15385052982418453635108),(896,70124818809616195329785988),(899,1387144423116521501),(908,1387139474911297541),(923,13577312605488242499661),(926,3320765254175459262470),(928,71780887918211005427820056093351346208),(932,1720444884026638398),(933,1589840494832894014),(937,77682892722613245707739286),(955,213856219611140),(956,1638469),(959,218254266122244),(960,314470019017590703177699950623),(961,222652312633348),(962,3318039),(963,224851335888900),(964,48664761806122537024356420),(965,58337681405931763667296401),(966,3449113),(967,2531609),(969,3547445),(970,19608202243916197124102777795615334407),(972,139648446742549),(974,69823472874997517238272169),(975,3318025),(980,3481873),(981,216057927548972),(983,7969822190145161552008),(985,314456417052422382028715196441),(986,153387912511564),(991,3514649),(992,3547417),(996,3350811),(1000,3547421),(1001,3383583),(1005,3547423),(1007,106389641527147773028409361),(1009,3252519),(1011,108203030288100962167349295),(1017,3547433),(1018,140203706032318),(1020,217707194990636),(1021,222657145061452),(1022,222105241501740),(1023,224854020571180),(1024,1337638915230064681),(1025,19344953156848290564997136),(1029,3449141),(1032,1153061708312879287),(1033,999917878961954969),(1038,3547447),(1039,3481897),(1040,2292184664666116030829683314130976),(1042,972895730502197383),(1043,59380540563497),(1049,3547457),(1050,124826276857168573564903465),(1051,572013781216206868),(1055,3023177),(1056,3481929),(1057,1785012995462407642489164067422228),(1062,12581165904208033292308),(1066,10469515325),(1067,1906764406487333341657515841339414),(1070,3481957),(1071,3449173),(1073,1085494518286393528),(1075,122112871268191716920950790),(1079,160950945523586523114898718742),(1086,572013781216264233),(1088,3514721),(1092,5152281742740121750094793346826382),(1094,9445602261634188107936),(1099,3449191),(1100,3481959),(1113,3481969),(1118,1148519072331563158),(1119,812122821726039217393512292420),(1121,314465182982266337839064473622),(1123,267426484172766187253500510228),(1125,19647258430255639380131872),(1126,3137877),(1133,725166961448943632),(1137,18777313062001057206815743967708217352),(1143,10470227989),(1144,711652310518341665),(1145,101709120864280),(1148,1531277205123473481),(1156,100066027552789),(1170,227805752716839498075793948684),(1172,11437553347727475466281),(1188,812120101421584147895967621137),(1189,1080990367828746281),(1209,84122438606985),(1211,2892057),(1212,12618104422856315822102),(1213,1720444882952806462),(1216,3416421),(1217,34156213174255431224787012),(1218,1387141674538827801),(1219,169328817659929),(1221,3383639),(1222,314470321470415540720411058234),(1223,3383607),(1224,2547993),(1225,2393542229418227824032738944663572),(1226,35666558584841949149339670),(1227,84628017358724685541613588),(1229,544759509646406076895413289100),(1232,106692389477358200485765142),(1234,12617996333166656643094),(1238,3383679),(1239,87421443301508),(1240,128452537793668148296753200),(1241,693275741697817789794676277265),(1242,17247764544),(1245,15237542090120239046726),(1248,35666780080896968117895188),(1250,2531613),(1251,34155733365228339298902045),(1252,17249067072),(1253,17248010304),(1254,9445777919610364362792),(1257,11274756121),(1258,3137889),(1259,2576168111189302646921681460396064),(1261,140202632290463),(1262,1153061706769375391),(1263,38386641791565406776213535),(1264,65289927187904618030112904),(1265,1153040265353035945),(1266,732894659211671279963491057700),(1268,3416405),(1271,227799102960640744570732314636),(1272,1044962120432017577),(1273,279803768724218858952743911441),(1274,11843246596168339816480),(1276,14130642861308592652320),(1277,1040450275608436886),(1279,1072087508490742223327675457544),(1280,968384434159108228),(1281,103064505213886385210654752),(1282,8191327264457543114887),(1283,9408812373322373521543),(1284,124826276771579287373799446),(1285,1080995317645164711),(1286,314465182133603519358229020692),(1287,2629943),(1293,314470926191642825358326612016),(1295,3320765255823988736044),(1297,101167351906367),(1301,373841655125557252),(1303,1148536666664984729),(1304,127558852092039),(1305,3416373),(1306,108203546823956623799140390),(1307,217895582867781681650568708116),(1308,2793781),(1309,26599393603825494552510484),(1315,812122821762973238486863740936),(1316,29319845722925072281501716),(1317,3514709),(1318,1085473624411111560),(1319,725163659088871452),(1321,3383655),(1322,14093884494344469831742),(1327,436893148883689497),(1328,1144045712428294318),(1332,1000352270493922194139581325344),(1333,118207768879236),(1334,170980970782761),(1335,633898146676301985933656662152),(1337,72845197092194933510815880),(1338,227807566105550905620778106900),(1339,4169256927622238306324),(1340,1445688469493268500),(1342,18777130473263230519975806581998821396),(1345,13422567513),(1346,124826276857169123925016614),(1347,900819987542515766),(1348,900803494868099096),(1349,217895582867718631255785504776),(1350,707149264137011332),(1351,86321931657350),(1352,14093884496544566927454),(1355,4169256927622842359846),(1356,7969822186296669437973),(1357,7969822186295728988181),(1363,841892317581233613433825632276),(1365,4353827953900481929241),(1366,12654939360908164923412),(1368,96718751479049957943935007),(1369,3449161),(1370,2109610787560398836092709978243080),(1371,2109610786955935926285395525107720),(1373,3137847),(1374,314473645684251975838515740710),(1376,4685936901221731721257),(1377,3449129),(1378,103064763441275221303656456),(1380,97019543903250137147949076),(1381,4685981937217938235412),(1382,3800335554748510183444),(1384,70124818809616195195641989),(1385,11437512784544570728486),(1387,1396185707835744294),(1388,195719982514217),(1389,2576168112700238546999185020272672),(1390,227807566105550905620778090504),(1391,314467903286622317148817997871),(1392,2695479),(1396,10920940896786848227366),(1398,1531277205526167581),(1400,886403456061535570322036416582),(1401,109964048244800),(1405,19647332235249631396888596),(1406,3578974625862586146824),(1407,10330613561229677109270),(1410,106115557081245),(1412,141299996352662),(1413,3514697),(1415,2109610786955935926285395390889992),(1417,986407080079646870),(1418,9445602261634255151261),(1420,67102135271650004401569934),(1423,1387139474911469588),(1424,27808540847419403025063956),(1426,125731532119097580047204360),(1427,4169459615997909925924),(1428,828762948294140054),(1429,1785012996066870552296478654775316),(1431,2109588495873798739760253547741201),(1433,549700692219197856098387468438),(1434,109963377156150),(1436,17281748935912820717339926705188536328),(1437,812122821504678280811744927751),(1439,102770058275972432921960468),(1441,169328481959961),(1443,1333127616471048230),(1444,812122821762973238486863757380),(1445,2576168110282645202702860428959782),(1446,217709342736460),(1447,2398351474449688182790),(1448,7969817686545936883860),(1449,106691540900119108827791428),(1450,2109610786955935926285395525402656),(1451,4169401060404648001568),(1455,17248010352),(1456,84628054252200188107096069),(1457,1148538865956675741),(1459,84629862177247794328444948),(1460,102770058257947039296159764),(1463,1387139474911428633),(1464,4685869341728152215577),(1466,2292152467645739166581436457361428),(1471,1967621539120760303886273182072840),(1473,864776896871931929),(1478,15347983837391013478432),(1482,72845455256526777146785932),(1483,109413756493959),(1484,1144046262788087982),(1485,38387490413869084560539692),(1487,10469777501),(1491,69521204589656107308613785),(1492,101167351906343),(1493,122113314206227216940335136),(1494,7969961814377993674887),(1497,153824911779821020458324547491185597644808),(1502,65289410679057909577621637),(1503,12214280233),(1504,31131979875570177766735876),(1505,1148524020201087142),(1508,422001315452576172962174286935895906107412),(1511,34156250045217882449068076),(1513,2576145825245727450618361171550216),(1514,13208400242012188368934),(1516,63477898356985088577031112086896042078),(1518,131951059410985),(1523,140754602934335),(1525,118210990096519),(1527,9445602261633114284177),(1528,1787959290313760772),(1529,7121289990348714803263),(1531,1837530776884428881),(1532,572010483352330269),(1534,12986944727089064181791),(1536,96718234826097957221507104),(1537,25993897505195122300600324),(1538,38387748641265069291192352),(1539,1387144422378250260),(1540,93696104730989123407650835),(1541,968380035106267295),(1542,1531277205727543364),(1543,12987079838376621965344),(1544,111225344837137533896097839),(1545,84628054252200188509888531),(1546,314466089898014509987650600980),(1548,8892235968219517862033),(1549,108202698242201285109932073),(1550,14093884489946423025695),(1551,1148536666665377993),(1556,1612358493171146822),(1557,12987016787981637361696),(1558,983009019246844143406284005401),(1559,4132561614353581309996),(1560,224854490456110),(1562,118209782145156),(1563,421999318811389578267941264858316764659748),(1564,905316444572688534),(1565,4132561606655657517102),(1566,84628054252205136379322373),(1567,102762089264512691911835652),(1568,59490092511740755843565005894603890720),(1569,122609975935006),(1570,1603340847951962180),(1571,46524947476487056316797496975641993241),(1572,2398355985747843350569),(1573,195719982555177),(1574,86441664311034065799340054),(1576,140200551833630),(1577,7748752016770491319457928652120096),(1579,99135754568056224505602065),(1580,7748752016770343659936946055667744),(1581,968378385771577503),(1582,972895727079120967),(1583,1153039715059875870),(1584,8194885799887391228530166235234329),(1585,11806208971939372064785),(1587,767558489734897463723427094553),(1588,1819489987478298665),(1589,1785012996067018162277865350152212),(1590,972895730502393991),(1591,314470018906806646048475709472),(1593,1878049428628643860),(1594,38387453520383135225143337),(1595,224306882388046),(1596,1148550411030372524),(1597,17281748995341499385625023305551626248),(1601,12986944727638820380704),(1602,139648580722783),(1603,2941239),(1604,1878041180814901273),(1605,1824027674583752780),(1606,1785005566613209172068741805162504),(1607,1783495277937418316),(1609,129659360333134167904780296),(1610,1148536114828992671),(1611,1967626490880917445407372778569736),(1614,981902929958609095),(1615,8523373144339364757657),(1617,70125667467949770584162437),(1618,8560262140434175893637),(1619,972895730905194655),(1620,8560262138234951237764),(1621,29319919527920164481302548),(1622,8560262142083443769477),(1624,292182262238096376660257587220),(1625,29319919527920164615225364),(1627,126454307012629),(1629,2576168112700718175857000131002400),(1631,7140220300586809573380627290947616),(1632,7261894955399589720454443146010656),(1633,93695551342177711003418671),(1634,421967249968927848407219898209318868238340),(1636,106389051190798420002734111),(1637,106389051190797869844267039),(1638,106115154436265),(1639,631418941461512557183219908808),(1640,1531274456746631173),(1641,140203706351847),(1643,1085495068042207415),(1644,1085486270942552248),(1645,106389051217826614702506001),(1651,8597218685024631701641),(1655,2393564522011669832017055712542742),(1657,5192928273243978730658218756079769),(1658,69823399011459476965474401),(1660,11437512784544503373846),(1661,1012719580189769839445409005593),(1662,8486475169636828758163),(1664,108203214796074095909396553),(1665,14093884491596093440062),(1666,3800258986957171122180),(1667,2292184663456931934276724996833312),(1668,29319845722925072617046036),(1669,1787946096174227460),(1670,92916316561481),(1673,77077913376017366998450333),(1674,130857454854241),(1676,100617059295385),(1681,38386973868998523199995908),(1686,77380661294719091550183581),(1689,968378385838825631),(1690,812122821762932697843544301585),(1691,77380144848956865694474416),(1694,1531277205794529300),(1695,4706088545755186001186284773867656),(1696,1842034374364053553),(1699,3578974625862586146838),(1702,693275741697858329887904022548),(1703,1531277204183556121),(1705,1950128462002315286),(1706,131951596797973),(1707,31435687178094369956986900),(1710,65289115531152180200521876),(1711,70126220906306276448305288),(1712,31435133775772158670438420),(1713,118761685901462),(1714,124826276857169123924820030),(1719,2393485284176568275008928950255638),(1720,7969862720892540469396),(1721,1396198906136109111),(1722,106390158035981836895903769),(1723,96716463925153882192470033),(1724,1040449725181534344),(1726,111225344864159681416273961),(1727,122060287959175),(1728,96717644530285399425548319),(1731,1040449724912943272),(1733,118761685573767),(1734,463903750726541353),(1736,15385071003411885137940),(1738,106389641527148872540037137),(1739,2292184663456931943283924251574304),(1742,124825944775242850415198246),(1743,314470019017617729175188652064),(1744,96717644530288698296041501),(1748,1040432130579267720),(1749,65289410679057909309161607),(1751,14093884489946423107615),(1752,1040432681274646678),(1753,106690950460167170545598484),(1754,2292152473992710359482038294355988),(1755,7969822186296669437985),(1759,93696104726487173115076646),(1761,1040449724912705683),(1763,38386715538020300621275180),(1764,18777576763039185704515063686598361120),(1766,27447697414),(1768,6789194545579406041221),(1769,67103020796430335752716433),(1771,1040435979876753577),(1772,1603338648525807652),(1776,9371981886635228192809),(1778,11274756151),(1779,14094316844858177626215),(1780,106389051208817216156344337),(1783,17114734823),(1787,2941237),(1789,8486204919017993150497),(1790,96718751334929821461717024),(1792,1000352269977413360075713994784),(1793,980545227577919305606689456159),(1797,10470203527),(1799,13134590744420275560516),(1800,96717644530288698027540505),(1802,13577312602188096593959),(1803,1085487370991157449),(1806,999917878961823879),(1807,999917878961578119),(1808,999917878961758355),(1811,55616823417928518548480145),(1812,633898145016045479153871675549),(1814,118210789040281),(1815,1531272257321115668),(1816,101167352037439),(1819,569517707998534876020811677844),(1823,3615958195350213566484),(1824,1531272256381157395),(1825,7748415323678461416582051009650798),(1827,106390158108042179981795401),(1828,65288783381669163635449991),(1830,17531453733450004876681220),(1831,9445818439364641030301),(1833,102770058275972433190518804),(1834,118210453495967),(1837,130857387499718),(1838,14093884494345342033979),(1839,56494056020445901363822927813426593796),(1840,34155733477832074415423532),(1842,96718234826099057001693225),(1846,96718234826099057001693229),(1847,13577312605488242360365),(1848,8560118009301436801190),(1849,12986944725439058878496),(1851,140202632290487),(1852,106390158035981836896297033),(1853,58488607957887477777485742128578789408),(1854,108203399286036679835312166),(1855,106389051208812818512216095),(1856,4462669903023358581927225664348293),(1859,435577548373867558925081936580159710945297),(1860,64987179224159200287596694),(1862,26642391046),(1863,111225344864155832655675433),(1864,69521204589664901790875782),(1869,693273020434023940974337753095),(1870,6003873048262011134469767468040196),(1872,1044962121572868231),(1873,869295895434592406),(1877,1603340847951962185),(1880,725163654659670032),(1884,1153039715597222057),(1886,824242854582960260),(1888,14093884491595690663998),(1889,106691098178248142907187205),(1890,29319845686892426971840532),(1891,6896712539472108586501012254302228),(1892,222105711386670),(1893,56497869123355513540706377574400598036),(1894,1603338648861311012),(1896,5192928280498898851525933378298006),(1899,222852783929048802568889008159),(1901,105015642783903),(1902,761192459464155268),(1903,1153061707239252167),(1909,224851805773830),(1911,1153054009248383129),(1912,1148550409621012633),(1913,812120101642945080629511397444),(1914,633898145016018454256968523933),(1916,132504641609881),(1919,1720444884026351671),(1922,314470925933356867184471965727),(1931,38387564200847577012576287),(1933,2292073234949199604302580040261636),(1934,58337681405931764137042065),(1936,92919001399433),(1940,3023169),(1942,222652782518278),(1945,111225344864161882049978405),(1947,115457101795695838296924199),(1948,106389051217826615441088529),(1951,21103462059577629325639993877820866582),(1952,693273021061321325871452291079),(1954,1787969185918369801),(1955,999917328266616985),(1956,968375087236694163),(1958,13023838213585336991773),(1959,102762531986364965799100436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2301296 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc0db80a71d91 0x13fc49080b10ff6 0x21e4489862503f6 0x16fc2de89370fb6) (w 0x1bc438898b0b72 0x23ac01e897919de 0x3be42d08945005e 0x175400b802b0122)) (q (w 0x9c02089690e3a 0x15ec29b801d12ca 0x240c008803512b6 0x251418d88ea802f) (w 0x248414381e103be 0x2ef403089af009e 0x23aa00ec091039e 0x7ac014894515a2))) (q (q (w 0x74489810503da 0x16843068c390f5e 0x760e780910d42 0x25843bc8507117d) (w 0x15ec34e869712ca 0x253c008803512b6 0x1dbc7238964804f 0x9c14482b51396)) (q (w 0x210443d808b0636 0x21844f4892111d6 0x2bb40eb81eb128a 0x15ec29b85bf03da) (w 0xcd400b801d129e 0x256c008890304ce 0x8cc1c5402b806a 0x253c6868964805f)))) (q (q (q (w 0x240c1338335003a 0xf601a895b0022 0x24dc22f810900dd 0x15ec12c82570016) (w 0xcd40f089211c4e 0x23ac481801104ce 0x5c01a895b03ea 0x2582020c02b1226)) (q (w 0x253c02080618cfe 0x240c1338335003a 0x256c00b80110046 0x37bc0304041806a) (w 0x23ac290804112d2 0x744a7802303ea 0x444818267066a 0x5c01e803512b6))) (q (q (w 0x77c29088ea803b 0xbc2718921111a 0x744a2876f063a 0x240c01a895b007a) (w 0x73c0088267066a 0x5e0158913002e 0x253c41e89e9018d 0x7600886a1004e)) (q (w 0xf0c2de88310c95 0x26542c187bf0ba6 0x1c9408d89970a8a 0x12c41bc857b0a6e) (w 0x1e2a013c0f503e6 0x248455688eb074a 0x277c32c81f10776 0x46c1b785451186))))) (q (q (q (q (w 0x8c06189370652 0x256c2bd871d0baa 0xe3400b80f5006a 0x20745e4402b8022) (w 0x15740e78871100e 0x1c9407a85450cb2 0x256a017c36f0236 0x55201ec0350766)) (q (w 0xbc0f381db060e 0x24dc1b7803d0a8a 0xac4b489cb0b5a 0x256c2bd8405071a) (w 0x3d400e8011006a 0x175c628402b802e 0x19245b789a51bae 0x262c159854f12d2))) (q (q (w 0x1ee43db8a3313d2 0xe1c36e810915fe 0x9c33e893712c2 0x2514011837903e6) (w 0x15ec29b89650056 0x74008803512b6 0x2582013c01701ea 0xfba015c1371bde)) (q (w 0x7cc1bc80f50af6 0xc4c06e813c805f 0x2484084840b0dba 0x1c742ea80951962) (w 0xbc49b802b12d2 0x256c011837903e6 0x5c07a8011006a 0x15c5374023804e)))) (q (q (q (w 0x73c1f086b302c6 0x22647278e2917aa 0x21c443689130f82 0x15ec4e086590b7e) (w 0x8ec08180c312b6 0x1e744b08721024a 0x1dbc39a85a3063a 0xe3407a801d004e)) (q (w 0xd40088023128a 0xae00b815d0aaa 0xbe2ea803d12d1 0x251401a895b0056) (w 0xbc4ad402b8046 0xbe0118945006a 0x7c411d8c1911d5 0xdbc017854510ae))) (q (q (w 0xac49b83290236 0xe343b787350b46 0x740138023128a 0x155400b815d01ea) (w 0xd44ad857b0a6e 0x14ec39e40118022 0x5e2a9854d0a72 0x7609f85971b55)) (q (w 0x154c71784bb1455 0x274c0504023886e 0x30b4701402784ce 0x7842ee8ada8057) (w 0x128c2e3402f879a 0x13e42248b54807b 0x18604e8b948083 0x3baa037cc2d1699)))))) (q (q (q (q (q (w 0x3d140b581690222 0x332c60984a1169a 0x311a03fcbfd1ce6 0x76c03f4083997e) (w 0x1bbc151880280ff 0x13c4026408b8dd6 0x20743f98c36809b 0x2bc4548408d847a)) (q (w 0x1d941c78cf2812b 0x3bd458a409b87ca 0x253c77c8964813b 0x29e00889548147) (w 0x2c619482c1163d 0x276a059c38d1d71 0x19418240c18c12 0x36fc15482731252))) (q (q (w 0x3634400887d14da 0xc6c14440c3904e 0x293416b8672818b 0xe74157848d14e6) (w 0xc744f1842d085e 0x31e34d876f071a 0x3364065c595014d 0x8b434080c2819b)) (q (w 0x1014061c2430e36 0x7c40328b38819f 0x33e067893681a3 0x37649c80f50161) (w 0x12419080f501a1 0x126171822d0d02 0x1acc0248e170e05 0x307c3ad87f50bfe)))) (q (q (q (w 0x1262ca869b0ede 0x582068ca6d05e1 0x7c40328add087a 0x1a0406888df01ea) (w 0x16d414d85b7045a 0x54425480df18f2 0x147c6bf85730212 0x1bf438187550a56)) (q (w 0x1241dd841b07d6 0x1a6c3b78c1f0706 0x209c49b40d18b2a 0x33c06e80d10d4a) (w 0x31c066838313a6 0x3341c18d8712c2 0x31c053892b018e 0x16244a789650146))) (q (q (w 0x256a063c0a31206 0x31e06380cd806a 0x3052067c2d704c9 0x12406e40d18bba) (w 0x162441380c30d4a 0x336420e89d3080a 0x82448e40498b2a 0x2bfc4d9811311ce)) (q (w 0x162458f880f0f7e 0x274c0e7804901ea 0x324a024c3291b0e 0x239c407811300ca) (w 0x8341108b1f123a 0x274c0e7895701ea 0x30448d40658652 0x1a9406e8c671a6e))))) (q (q (q (q (w 0x101441380c314da 0x90c194869b0ede 0x274c02480650e46 0x16546c38cd90846) (w 0x31c4a780a7126e 0x32c66b40499256 0x1264a7869b0092 0x253c02480b3014d)) (q (w 0x259405189030ede 0xe5c16382a48093 0x15ca032c35306a2 0x320c76340c18bfe) (w 0x9b4201800a8187 0x5042cb801d1d12 0x1a4c22e8cac818f 0x11c022835e8197))) (q (q (w 0x11e02881cc808b 0x29a206ec3a71309 0x357a06fcdfd1d92 0x27a45b440e18b2a) (w 0x39645c88af0f26 0x36a2074c35d0ae9 0x13bc24482d5055a 0x1a5c4f886710f3a)) (q (w 0x1b5a081c257070e 0x40c27789e30ea2 0x1a5c1b089f10ce2 0x1cd2081c257070e) (w 0xccc36b856b0ea2 0x27c43388db109de 0x95c1c3869706c2 0xde45648e10820b)))) (q (q (q (w 0x24dc0818104820f 0x416645850a8207 0x7d44a489ff1089 0x9c49d410f80d2) (w 0x466081892a822b 0x10545a3824f04ed 0x8b441587eb1802 0x163a08dc2fb0d16)) (q (w 0x240a08fc6950b2a 0x253a091c9370712 0x10c40704125804e 0x2ce44f480571e9e) (w 0x3d4116868b0236 0x25140f982fb0b12 0x195c49581250d2a 0x29c1b489650206))) (q (q (w 0x38649b83830246 0x15bc39a874f023d 0x1a542ca845d1a2a 0x38467a89368207) (w 0x17744fa8ab08237 0x46e08d8902823f 0x24dc08d81411205 0x48e01389508237)) (q (w 0x46408d81030249 0xf0462440e181c2 0x23aa081c32b074e 0x15c034817b041e) (w 0x38fc38980d88233 0x38607080a68237 0x4961d680ed0679 0x38601a80e112b5))))))) (q (q (q (q (q (q (w 0x8e208ac11511ed 0x12241898da90102 0x11a46d8805108ba 0x1cd464f86750202) (w 0x1a4449b838704ae 0x2ec074405181c2 0x1cd433a8937019a 0x384348859508ba)) (q (w 0x166439a4081814e 0x9c48183890177 0x29c4958081129e 0x1440708691126e) (w 0x1a34116811a80a3 0x840054081886e 0x1a4468a8ea10dee 0x3d2402880cd01c2))) (q (q (w 0x33d2074c937070e 0x24dc1c480cd0282 0x46e01389028203 0x4064a789550202) (w 0x404495825701d1 0x3a6008893712aa 0x24dc0538c3513f5 0x406028872901d2)) (q (w 0x3a408080cb014d 0x33468a86f50e52 0x14602880e10d22 0x1f0455988810105) (w 0x161c45c88b1116e 0x2924375808383e6 0x141c2c384370d12 0xec09540cb83e6)))) (q (q (q (w 0xb7456b83430077 0xf1c38f881d0f26 0x702070c36b0652 0x2aec16e40e98756) (w 0x15d42e581090e92 0xd3a080c3c70ade 0xee19483510076 0xcfc1a18121169d)) (q (w 0x20743c980e105ba 0x232a093c36b0652 0x5ec0e7820f10aa 0x89411b8029064e) (w 0x214010828505c6 0x15cc1aa81350016 0x334c369874f0ade 0xca420289691bde))) (q (q (w 0xe4439a805106d6 0xa634b86e10b32 0x2e6416a866d1ce1 0x7e00f87748257) (w 0x1a5c39a840504ce 0x345406641318e7e 0x63c30741338d2e 0xd0c0d6885501c6)) (q (w 0x23643c980e1067e 0x4d42b985cb0e92 0xa0401082250016 0x1acc37b81010cda) (w 0xf1c098876d0266 0x1b841ee80290e7e 0x240c1c885990e6a 0x1a5c028832906d6))))) (q (q (q (q (w 0x2512010c0a70aaa 0x29c481859910c6 0xa6133802111e6 0x2724070c12b05b5) (w 0x23cc4e68d150052 0x16641ee82670042 0x33405386971206 0x1441a48d868043)) (q (w 0x2524374883c8053 0x4ae0ab89688203 0x2ecc0bd897317b9 0x35c408c8211026a) (w 0x1de42df80e31226 0x253c3468a830102 0x1664116886312ca 0x4644894131871e))) (q (q (w 0x20f407180f9148e 0x161c3bc86e90102 0x3794098822d129e 0x253c495868d12ca) (w 0xd242cc8d8710c6 0xe3c066802100a2 0x4664818945014e 0x33402883c70255)) (q (w 0x24aa095c6910232 0x78408f413186e2 0x2360468126823f 0x3764040889101d6) (w 0xca44a7868d1506 0x2362093c71f045a 0x1c340758745011a 0x1a3454181270102)))) (q (q (q (w 0x1c7c1168329129e 0x25a43488d150d66 0x4ac08c81311bde 0x334010892b00a2) (w 0x2a0c040408d8aaa 0x29a093c94f01c6 0x8f4764408d811a 0xf140f08c4910de)) (q (w 0x5cc084813b1242 0x1743c188eb041e 0x3ac07d810f00ae 0x2a0c21b80811766) (w 0x271c4898127014e 0x8b4046896505f6 0x24ac4a7868d0652 0x8408c8131019a))) (q (q (w 0x1664053408d80a2 0x29a046c903011a 0x841a481199b0e 0x125a010c08d00a2) (w 0x367a046c4611462 0x49e6478b4d0d76 0x4ae49f85911279 0x21ec7a28c8f0c41)) (q (w 0x29244f4810d0a02 0x10dc69e8a7515ba 0x29c2ca894e8263 0x4de3a586208267) (w 0x30e0f385bf0185 0x5a09cc1db16e1 0x1e3c38c413d93d2 0x1dfc7a2814396c2)))))) (q (q (q (q (q (w 0x2654093810d022e 0x16f4283871f0652 0xdbc07a81310b72 0x50e0318142824f) (w 0x1aa411880e50dd5 0x3965a687f90d76 0x1efc02d881b0499 0x1f8c5f88aff18f6)) (q (w 0xf3c1e8814301ca 0x4c42de85b9024e 0x3d438f836f0652 0x2052072c6890a0e) (w 0x1dfc126853b18e6 0x28ea093c7e317e2 0x1ee47a041499ac2 0x1fe46448bf1024e))) (q (q (w 0xca41e783d1054a 0x8c407a871f06de 0x33e457084848297 0x28aa0a7c11700b6) (w 0x23647178ec1086a 0x205440e89e91302 0x121441f8e1482ab 0xd44569815f0aa2)) (q (w 0x52c0a781551812 0x3942838a5f0e3e 0xdbc07a86890292 0x3960a482350652) (w 0x1fe427c86c51b3d 0x59a0a5cc8f169a 0x16c0a7c81b0f7e 0xca45f8812705ba)))) (q (q (q (w 0xdbc05080f50e3e 0x2b4c08b8550824f 0x38bc384853b06a2 0x261c40a880f1496) (w 0xca41d383bd1912 0x5561b780a101ea 0x2bea078c0f10285 0xdbc4c94143874e)) (q (w 0x396c37a86ce82af 0x110c04641598d2a 0x56429a4005800a 0x19d413d808f0e6a) (w 0x97c72d86cf09d2 0x1a540288349000a 0x15bc3008150811b 0x1c25480a713f6))) (q (q (w 0x1b3c274808d1952 0x57402883491cb6 0x1634a80050042 0x16002845d014d) (w 0x1cd41e3874f12d1 0x162402b827b191a 0x15bc6bc823b0212 0x29c34c89fb08ba)) (q (w 0x1a54028836f1a2a 0x3344a281f3000a 0x1441a481190042 0xa601480a6800f) (w 0x14b468a876501c1 0x12436d8029071a 0x1a5423780cd000e 0x4cc01a80050946))))) (q (q (q (q (w 0x292c69e400588de 0x312003c005129e 0x24ac4758697071a 0x8402b806b00ce) (w 0x2bf2014c005129e 0x251411280290ef2 0x1c40787071686 0x1441b783290b7e)) (q (w 0x33401080ed000a 0xe9c1d5814a800f 0x4c40698c050b7a 0x3d438f83c7024e) (w 0xdbc2c681f301e2 0x2a4495408d8652 0x144a7836f0142 0x3902054c0510042))) (q (q (w 0x31ec3dc8f4513d2 0x5543fc8bf102ca 0x20c354840105da 0x141c34480cb1492) (w 0x2a435986c912ca 0x7cc04680f112d2 0xdbc1948657128a 0x3d44a7858d00a2)) (q (w 0x20e00287790042 0x52463d82250051 0x141c344811303b6 0x1d946f7896518be) (w 0x3d42c683290e7e 0x1441b78005129e 0x1dbc04e40298042 0x1a24072408d83fe)))) (q (q (q (w 0x4e4490808d12ca 0x10141c6802912d2 0x1de4050892b0106 0x1441b783290cae) (w 0x3d4002894f0b1a 0x1600389130042 0x1e4d989770fbd 0x444aa80050199)) (q (w 0x15bc76f80b4800b 0x2bea014c5f50043 0x192028c329078e 0x22041a083430186) (w 0x20743e0879313d2 0xca444e88951136 0x3652032c0f50b12 0x2a041cbf1191e))) (q (q (w 0x12a40a284bf0112 0x329c41285750c02 0x1a8405389210ade 0x30a422285890272) (w 0x1241c689e3136a 0x1cdc041409d928a 0x33403288eb0b12 0x1c641a182250db2)) (q (w 0x294c3c98881115a 0x19f404e889d1136 0xe3402486a10d6a 0xca438f80f5128a) (w 0x196002896106de 0x8545828bf31a05 0x23ac48988d50636 0x11546ca85bf1132)))))))) (q (q (q (q (q (q (q (w 0x1ad438d85891aea 0x8ec718408383b6 0x21e44d68a851a06 0x333464289210106) (w 0x44322867d1caa 0x144b08937014e 0x26d41c680490e7e 0x25141c689e300ca)) (q (w 0x31c0a0841e80cb 0xa1c212839e8107 0xf4c0cc823b0e02 0x321449089371a7e) (w 0x240c04883e70106 0x1a840028961014e 0xe344f180490e7e 0x278c4da8065128a))) (q (q (w 0x367a032c945071a 0xf1c35a8adf1cc2 0x1aa41188b268107 0x90c4f2409d85ee) (w 0x1435187348143 0x2d640e8ad28153 0x91c3f38c8718cd 0x8d46ab40c38e46)) (q (w 0x1ad43c040c5887a 0x3866d986268197 0x3572072c70f1975 0x3ccc32741198276) (w 0x3d476541278d52 0x51630483f08263 0x52e25385ff199d 0x23e20a8c50716a5)))) (q (q (q (w 0x1c5c5b7415593d2 0x56600a80130a9e 0xca41a989291c99 0x53e0a7835282c3) (w 0xdbc56983cf02c1 0x1e0a0b0c22b044e 0xbb43d94167821a 0x3b0c6154169848e)) (q (w 0x20c2ec8c8b18ee 0x3b241d38c310f06 0x34c08681171596 0x20e4ca8c0501ea) (w 0x39f2069c8330209 0x18242bb416d8e0a 0x5c641a887882df 0x394a0bec0491285))) (q (q (w 0x1420bfca3313d2 0xc34214405186d6 0x22640b641818ed2 0x367a0b6c8191696) (w 0x217476641838d6a 0x1dbc34e89cc8313 0x30720c6c40504ce 0x35f20c7c61d13aa)) (q (w 0x5b417841918d6a 0x28ac02f416d8486 0x64e1748c1080bf 0xd0a021c0431205) (w 0x152a0cac2691a0a 0xfc12541a193f2 0xee07a803a8347 0x36820d2ce8d002d))))) (q (q (q (q (w 0x379c32e41a7878e 0x11520d4c6b50e1e 0x3b120d5ca531102 0x6e62df81ed0a0e) (w 0x10dc33f818910c1 0x3cdc56941899a7a 0xf4438f898f135a 0x30f43c180de8377)) (q (w 0x8ec0cc40df86fa 0x6fe33f8eaa8333 0x9ac2de8b9b17a9 0x35c1e082ef04de) (w 0x37c2088417181e 0x294c54580590e36 0x20ac4408a4b100e 0x203c3df81651466))) (q (q (w 0x1660f9837d068e 0x3b2a06fc0e51965 0x20ac41689e90f1a 0x140c27e80df020a) (w 0x26c43de40e59a0e 0x2dd453e816b0cb6 0xdf417d868500d6 0x1cdc50f41c183e6)) (q (w 0x71e07a8a368387 0xf1c1bc871b0105 0x20e0f9832902d2 0x374a01fc03f0901) (w 0x176479c41698406 0x72e144892a8393 0x306a0e8c26d1db9 0x10dc08041d3990e)))) (q (q (q (w 0x3922080c68d0b0e 0x1e449541d58436 0x7760348bd280f3 0x77e09a8ce70f5d) (w 0x50415c8cfd01cd 0x39e2cc838f000a 0x2a080c22d0201 0x1467e826d03aa)) (q (w 0x75610d8599071e 0x4ec1f38cfd03a1 0x16641c78005040a 0x1409a8cfc83a3) (w 0x4fc28741358b32 0x9b470f809283c7 0x772049c20507ce 0x24c48e88dd05fa))) (q (q (w 0xe3c0028571088a 0x24e495846f0b32 0x172c37788351159 0x24dc495809317ba) (w 0x141c07381d103aa 0x33436d846f0b0e 0x4ec00289610d6a 0x24e00889551242)) (q (w 0x19449b88371255 0x25542cc894f018e 0x74600289610022 0x38c0e886830125) (w 0xe3c20289210232 0x444aa89610b32 0x78c2094093800a 0xff40eb892b1226)))))) (q (q (q (q (q (w 0x39c49b83d30196 0x11bc2c38507026a 0x144b08599071e 0x255406680930bba) (w 0xf4c63a40cb8022 0x31c03289371256 0x24c2ee80cb129e 0x3342cc838f080a)) (q (w 0x444aa89610d6a 0x50432f4065800a 0xeec38689370cfa 0x26b46818a91183a) (w 0x23ac0d9887914a6 0x244c5cf8921190a 0x19410882050436 0x258439f871b0d6a))) (q (q (w 0x444aa80cd000a 0x24dc5df80b080cb 0x144b0892b0136 0x24e00889550b32) (w 0x8469e85cb1405 0x24c350894f1506 0x2e7c47580f90a1a 0x73c108821b1226)) (q (w 0x272c39a80cd000a 0x16640328969080a 0x26e0088955071e 0x10b40bd80cf1ba1) (w 0x78c1838f210016 0x77c36d80e70152 0x10144e587350136 0x25542cc806512d2)))) (q (q (q (w 0x2a6002838f0022 0x24c5de80f91225 0x2a400e80b30016 0x272c39a809b03be) (w 0x14202806512d2 0x444aa8599071e 0x221c529829e80cb 0x2b645df89371122)) (q (w 0x6343bc892b174e 0x194051896508de 0x444aa859912c2 0x1ffa008c38f000a) (w 0x104420b83c105de 0x23f2032cdfd1862 0x24e478891b03b2 0x26e2ff86050951))) (q (q (w 0x30c450f8bf71991 0x3302051c1e10756 0x24aa054c83314a6 0x162454440b38d3e) (w 0x39e30384648197 0x60203bc1fd00ed 0x854185411987d2 0x6361ba84f28303)) (q (w 0x2c20d9c5871ce5 0x162409c40b186da 0x2861b880a08273 0x2cba0c9c6850325) (w 0xdb456041d186fa 0x31607d80c483ab 0xa7a0e0c58d0381 0x1c8c3ca41d786da))))) (q (q (q (q (w 0x7762c58cfa83b3 0x5b204ac71b0129 0x7cc083416d86da 0x77e1bb8530820f) (w 0x1fa079c0f302b1 0xbe4087407f8b12 0x5661c8892a821f 0x1a7449541e38e6a)) (q (w 0x7a6188892a83cb 0x24aa0f5c3131255 0xc6c49541ef846e 0x7e618e892a83ef) (w 0x24aa100c6a11255 0xe344954205870e 0x8261bf892a840f 0x24aa105c3091255))) (q (q (w 0x244495408f811e 0x216042892a8123 0x24aa03ac0751255 0x944495420d870a) (w 0x226044892a8423 0x24aa109c2811255 0xa1c495421584fe 0x866141892a842f)) (q (w 0x98a10dc26704c1 0x99c351421d84ce 0x8861338392843f 0x1212085c10b1e89) (w 0x217402b81bf0dbe 0x84458242238396 0xf8c1af84270423 0x2952113c209029a)))) (q (q (q (w 0x83401c422991b2 0x61c24f8c3e8073 0x35401880030f8a 0x187c27f80968007) (w 0x28ac0018c8f051a 0x292c6a78aed0972 0x1dfc4c387a3101e 0x5ac0188c030eee)) (q (w 0x3d47a6817f0f72 0x27144c3400381aa 0xc40018c03033e 0x3d40bf87b902d6) (w 0x1c5c492400381aa 0x4c00a800f13de 0x217c4058aa6833f 0x67c001819d0f9a))) (q (q (w 0x3d40bf87b902d6 0x3b1c2ec874c8007 0x26b442f8ad30592 0x3d43e587cd131e) (w 0x1b143a6419d87a2 0x353c25c8131191e 0x205440e89e911b2 0x8ae0028960833f)) (q (w 0x1c7c0cf8ad3048e 0xea41d787f907a2 0x2b4c164874c833f 0x219442d881d135a) (w 0x127c24e85ab0262 0x6740cf819b030e 0xf443e1871f01ea 0x4c61d483af0ff2))))))) (q (q (q (q (q (q (w 0x323c04b80b70c3d 0x12cc31340978f4a 0x1f4443d819b012e 0xe6c2a6886513d2) (w 0x3d40b581310e1e 0x1d3204bc7c3075e 0x10ec38782c9191e 0x26b46a78aed15a6)) (q (w 0x1ee43db89e9131e 0x2fc43fc83d1012e 0xebc1d4810d0e3e 0x2de0248944812f) (w 0xdbc07b8a3919a1 0x25c00140f78652 0x25e089836f03ce 0x1c3c4d6888518a5))) (q (q (w 0x1edc3e083af1b8e 0x71c4ca85830876 0x3dc04b8a7515fe 0x3bc1b783290e3e) (w 0x176463b40ef83ce 0x231a098c6270c4a 0x21342a687170e26 0x444a04187845a)) (q (w 0xa620cdc00511fe 0x2020cec1eb0416 0xfc139408186ee 0xfe41e87eb00ba) (w 0x17646b889b0129 0x1fe41128e8d0685 0xe9c11d82490432 0x330c12982e305ee)))) (q (q (q (w 0x20743c98d810822 0xdac39181e11066 0x360204ac3c50652 0xdac17d82f1141e) (w 0x13f473f419f878a 0xdac53c8e008417 0x24405984988467 0x189462684d68167)) (q (w 0x8de0db8bfd1656 0x189411b84fd1dad 0x22145fe87b70fa6 0x76c2c481650f82) (w 0x1ebc75e8178846f 0x8e4022800a8473 0x8e61d58e6c808b 0x5e40ba8bad1519))) (q (q (w 0x87211ec26d0282 0x370c7a4836307ea 0x21c048807b0016 0x1bfa03dc14102ee) (w 0xf1403e4087833a 0x15d45cb846a80fb 0x358c00281410712 0x387410e419d8282)) (q (w 0x2f0c60f8a0a8483 0x1d941c186db1022 0x91623780050092 0x91e0f2876103c5) (w 0x198a125cd8b04c9 0x2f6472185cb0476 0x93635a8a53135a 0x93e2b8804d0399))))) (q (q (q (q (w 0x23920e9c1d305e1 0x3592128c3cd1aee 0x9564d68d0318ba 0xe471684ed00a5) (w 0x85a029c0051026 0x125a12bc23b05c6 0x28d42228ca9005a 0xb610b81cb0476)) (q (w 0xd8c12cc2d70439 0x1820a3c1471e92 0x72a0e2cedb038a 0x87212dc1e503d6) (w 0xc5c1628ea3009e 0xf94214811903f2 0xe611d8038809f 0x862027c209009d))) (q (q (w 0x144c651411983de 0x25a45b8892083df 0x1e4042800a8433 0x18241fb82e080f3) (w 0x9766a084a0810b 0x2482106c20d13c1 0x13f4664425f9816 0x4a617f812884c3)) (q (w 0x342c1478c630ff1 0x3740798c130222 0x383a131c0f5053a 0x76c48142658876) (w 0x7dc78e42679242 0x9a4108821684d3 0x84610481f7011e 0x12a2135c7131b39)))) (q (q (q (w 0x24c015418b8316 0x113c59d402b835a 0x2160a680848127 0xae17d8c070055) (w 0x30ac1308bfd00dd 0x2484042893680df 0x2160fe808484df 0x1fea022c26d0089)) (q (w 0x6ce5fe81b31996 0xca025c04b0439 0x8b45748277058e 0x9b662889368067) (w 0x6ce1df81b30ff9 0x1e0c796810d1a99 0x134023846a84e3 0xb8c02b8214808f))) (q (q (w 0x85661a8362809b 0x6dc0da80d50309 0x3cc2ec805e81ab 0x10cc523405b80b6) (w 0x1bbc0458dc70172 0x22e1e783d11cde 0x64205cc1f7044d 0x181c58c41858a0e)) (q (w 0x53428d80af00c2 0x194250406183fa 0x1962e785010c36 0x287a057c22d0dd1) (w 0xd0a0c8cb9b0abe 0x6720dac3410d9a 0x6de481819d8b32 0x50a139c379126e)))))) (q (q (q (q (q (w 0x42c11b41438656 0x9743fc85db192e 0x161c2de85b905da 0x1fa085c1f30a0e) (w 0x20b4418878d1102 0x105411c810a84eb 0xa740d9410b84ea 0x7cc07a858704ea)) (q (w 0x22143dc8a330792 0x6ce0f98aff0f82 0x3d40f981430215 0x9b469989208217) (w 0x9211cc93712d2 0x42400688bd0536 0x42c1dd81b3042a 0x24dc1028239036e))) (q (q (w 0x42e139896912ca 0x1124098888100b9 0xbdc12e87ff0bb2 0x365a098c5070b0e) (w 0x1ad4098874101a6 0xf2c1e085070b0e 0x54c794812881a7 0x27a41318afe8263)) (q (w 0x21ec41987c10f26 0x16243128c97110a 0x5aa0d9c1f301ea 0x28cc4f4878d01e6) (w 0x41c415882d1a16 0x1fec5a6825d1756 0x3d40f981430b12 0x4445198866820f)))) (q (q (q (w 0x30c420b88431056 0x13f45fb87fb04ba 0x6de0f980f50b12 0x367c63784fd04b9) (w 0x3a60a18a0d01d2 0x1e4c138829d09a9 0x5e212ec8330f82 0x1e4131c1fb0276)) (q (w 0x2644661426d826a 0x3cc5f841dd83ba 0x1e4c4f4816b15fe 0x1bbc45c88af0f82) (w 0x16241d584070ff2 0xef41e181f301ea 0x54009814884e3 0x45c3df878302d6))) (q (q (w 0x71c119880f021a 0x16241948271130e 0x8ca009c1f301ea 0x2bea00ac7fb1862) (w 0x330c1248c311d1a 0x2eac414898f04a6 0x16e463b87fb169a 0x7841b583290b7a)) (q (w 0xea139c723078a 0xf1c01b8411141e 0xafc05a403b8e3e 0x1b143a48c6f11b2) (w 0x1c7c1e3836b0bb2 0xb0c3ed80d4816b 0x1b0c0c88c6f11b2 0x367a06ac5dd0516))))) (q (q (q (q (w 0x9de2ec84f90d82 0x310213cca330761 0x221444e88d918b2 0x9e45c6427b8e36) (w 0x16e463b8a1f1862 0x3a6a13cc1430b7a 0xcb4416812f0f1a 0xde457d841118d6)) (q (w 0xdac01d805084fb 0x13fc1d583028077 0x1b046cf8a0d18de 0x1460a182790bb2) (w 0x16f42dc801518ed 0x1c645f840158652 0xca43e0879315fe 0x1ed413e427981ea))) (q (q (w 0x5aa13ec03704ee 0x28cc4f4878d00b6 0x3a4082882b105a 0xde407a85bd0b72) (w 0x1efc0798b6080b7 0x206c3c38a3313d2 0x2d46618c77102a 0x2654028810d022e)) (q (w 0x327428a84a8816b 0x16340a8862481d3 0x34c02d41058a0e 0x15b404484be80b7) (w 0x81439a8753186a 0x26e04d85950402 0x112435b89bb10f1 0x1a0c391827304c2)))) (q (q (q (w 0x34e0f0800512c2 0x42c2ee83cd0305 0x141c54181e101a6 0x144b08965129e) (w 0x71c0b3823281a7 0x54607a836b0652 0x4c6e48f1b1329 0x8c40a883a7179e)) (q (w 0x141c3bc80f10292 0x76407a87230d06 0x4e4a7836b0652 0xcd4481859904d9) (w 0xde402d810a82cf 0x24840b381f30026 0x2a0c4a7868301a6 0x25940028961173e))) (q (q (w 0x41a009c5bd0b72 0x37414e82611dae 0x1f045198831110a 0xde40b287b90f7e) (w 0x42448182d30b12 0x8e439a87531e8e 0x259449b82050136 0x16e4b485950402)) (q (w 0xca40e3811702a1 0x13f400a40d386d6 0x3d41b583c304e2 0x30465280e8802b) (w 0x2654098810911d6 0x34069836b002a 0x2f3c33e89650b12 0x22406983ab074e))))))))) (q (q (q (q (q (q (q (q (w 0x281c710800b001a 0x162455589211886 0x25a42ca820112ca 0x16e42de805b0e46) (w 0x1bba00ac00512c2 0x227445c8bd504ae 0x9cc04a84fd0d6e 0x244131867d1242)) (q (w 0x1c8c00a83351206 0x144b08b9f00b6 0x8042de85b912ca 0x23c13140158b2a) (w 0x23ac19a89031242 0x16540fa81f303c2 0x1624041893680b7 0x78c39a8903040a))) (q (q (w 0x16c00a873f0eea 0x259400982010b2a 0x18542028b9f12c2 0x21ec03f4013800a) (w 0x3d1455a40158f72 0x30bc45084f90bb6 0x153c0df853b054e 0x28cc4f48981053a)) (q (w 0x7cc07a8275002a 0x2d3200ac67f06f2 0x5ac23e8f450892 0x1fe3dc883d1826) (w 0x1de464a80151241 0x253c0028961040a 0x16f42dc8a8312d2 0x112432640158db6)))) (q (q (q (w 0x22845a686ab09f2 0x1de432280f117e2 0x2652060c329129e 0x1b6c33f80c117ce) (w 0x1c8c1bc81f3129e 0xa6c541800512c2 0x2aac4908c43028a 0x258400a89370e46)) (q (w 0x16e45418969000a 0x5636d8b5f0b7a 0x5419a80bb1205 0x560f286db16be) (w 0x31dc50f87c901a9 0xf341d583a704ee 0x2ee2de85b9006e 0x221a060c2051445))) (q (q (w 0x19fc0df88910152 0x50c1d58c2f143e 0x534060827d04ee 0x1c6c36d8555126e) (w 0xde40f9800512c2 0x2a607a894f0b1a 0xeac63b81dd143d 0xf1c01d82770286)) (q (w 0x2ec49080a90652 0x65c2dc85bd01ea 0x7cc1bc858d173e 0x253c00289610aaa) (w 0x4b405d40a9802a 0x59c490805303c2 0x16645cf8a83032e 0x253c00a80a91206))))) (q (q (q (q (w 0x62a00ac00512c2 0x24840a28b6303d6 0x24dc60f87231556 0x2d7c4b48735040a) (w 0x144b081e50db6 0x542c48b9f0b2a 0x225c33240538b6e 0xafc469864509a2)) (q (w 0x2e6c1878daf05d6 0x6cc1d583a700a2 0x24846428037079a 0x16e41bc81f308de) (w 0x1cfc07a85890b7a 0x14600289610e36 0x147c3568a61010d 0x12a41f983ed1db6))) (q (q (w 0x15d46b18b1306c6 0x7940028205029a 0xf1c05a40878b2a 0x14404389370652) (w 0x3d4029873f0e36 0x1b6c0f983790b12 0x14600a800512c2 0x111449b80390cc9)) (q (w 0x1be418780b306d6 0x234c44b802d05c6 0xeac1d38b9b1b5e 0x191438d8921006e) (w 0x2d7c13185b90b7a 0x240c39a8091173e 0x542ca8051066a 0x4c36d81e512c2)))) (q (q (q (w 0xd6c39a4013800a 0xbec283811e802b 0x6c476488428073 0x176c3fd81070792) (w 0x41a028c0f503e6 0x2f3c0128d9709fa 0x8bc1d583a7046e 0x3d40f9837714ee)) (q (w 0x3a72012c68505f6 0x22441d583a70fe6 0x1a1417d8ad903be 0x26045e786e680a7) (w 0x29dc56c83ab074e 0x8f2054c68505f6 0x14f2059c5990712 0xddc081809d1782))) (q (q (w 0x2d635a871b05f6 0x7843f980a104dd 0x2b640298891039e 0x14e4b48965045a) (w 0x5cc09d8e8114d5 0x43c475820f12e6 0x144a781350296 0x14a050c59901c6)) (q (w 0x3ac4b280b5000a 0x2ca029c54701f6 0x2d60fd80b38282 0xbec1bb80510049) (w 0x21449040258b12 0x16240e888eb004a 0x24dc4b4822d0d0a 0x220405140258162)))))) (q (q (q (q (q (w 0x4c42a088b70792 0x14345e780a91afa 0x29dc47583ab074e 0x2cc11c81cf041e) (w 0x24dc01289030712 0x16f42dc800506ee 0x9602980b10d0a 0x41c1e483bf036d)) (q (w 0xb3c10d405189fa 0x9601289648147 0x1e4c4d683d9163d 0x286c6be88b9115a) (w 0xbec1bb8c8b17ee 0x1ff43ff87ab1046 0x40c04e853d047e 0x3c1435a86850e36))) (q (q (w 0x16f4029837705f6 0x287a012c0250b72 0x65411f879304f6 0x1c6c1178b390a7a) (w 0x2e6c2c48681045a 0x3644468874880a7 0x31a461d84071916 0xe9c5cd805305ca)) (q (w 0x7cc2c480590756 0x14e340822d06ee 0x4c5cf802512c9 0x1c5c06c40258456) (w 0x166340822d159a 0x1a9402b8d911649 0x16421884cd0936 0x307c2ff84a9013e)))) (q (q (q (w 0x23ac34d852b002a 0x4cc49b8b5f12d2 0x162402981d1129e 0x240c08d80b103e6) (w 0x16dc116868105a6 0x16f42dc86db06ee 0xc3c081898c80a7 0x23ac49082f9006e)) (q (w 0x24dc059820f03f6 0x162054c37703aa 0x16dc3bc8a830142 0x2a44b4868106ee) (w 0x2482050c5b90b7a 0x90c3918a6d04a6 0xe2449b8a2f0177 0x2a44b480a11de2))) (q (q (w 0x16f42dc80530b32 0x4c1158025173e 0x263c6b982548027 0x1c8c5554025878e) (w 0x83c414825080a7 0xe24059824d149e 0x1c6c1d189310282 0x1a141bb8599032e)) (q (w 0x194c0e28c5a8143 0x1dc056821d0016 0x7f4254809f194a 0x534589852b00c2) (w 0x126a030c69b000a 0x240a3407796ce 0x7406d4009800a 0x33200ec091177a))))) (q (q (q (q (w 0x81c39a40138026 0x46c04fc76f03ca 0x1b6c00989450092 0x1b6c08d80488153) (w 0x632060c945015b 0x20344c7881f02c2 0x34e121871b100e 0x8d468588a1054d)) (q (w 0x260405281630a9e 0x211441e87c113d2 0x604475806718ae 0x248433f8219126e) (w 0x240c4b0877904ce 0x2e7c2de808d05a6 0x1dbc36d8049000a 0x25140608207019a))) (q (q (w 0x4c05485790b2a 0x76c6da40a58e7e 0x27a402f40a98bba 0x1124227806310f6) (w 0x16240828ab50c4a 0x247a02fc6830a0e 0x2512031c9350272 0x16345a440c18026)) (q (w 0x35602e8b0b129e 0x73206cc73f1909 0x7fc1af82d90096 0x172c06c83e3029a) (w 0x46c4a7404b973e 0x1f04440806e81b7 0x1be2c488d911ae 0xd0c40381ab101d)))) (q (q (q (w 0x99c0378a910e22 0x19141168e551242 0x1ad438d858901ea 0x11bc2aa837b0d0a) (w 0x25841c1804b01b6 0x3d441b404b800a 0x144b0804b126e 0x10c05c82668097)) (q (w 0x1de402f406f839e 0xeec0cc405f929e 0x23c0fb8211042e 0x2a140d1805c8173) (w 0x220439c83d50d52 0x275c6cf882110f2 0x2e4475850d07be 0x17c1008e551242))) (q (q (w 0x16f42c4867d00de 0x144b086b5173e 0x25941a482071206 0xb640f48b3280bb) (w 0x3640a681ff044e 0x81c5cf805d0b96 0xf443c981b480bb 0xca43128d9f110a)) (q (w 0x72c03a80ce80bf 0xe9411282690426 0x1d60fb89871686 0x371c01188cd1a05) (w 0x260c224844f0462 0x141c21b80d50292 0x3d42c486b508de 0x19f4194836f018a))))))) (q (q (q (q (q (q (w 0x37dc01640238c8a 0xb604781f700ea 0x23ac021850d00bd 0x253c0998201005a) (w 0x162407a86450046 0x2e7c0cb85b90b7a 0x81c00289610d6a 0x2594481893706de)) (q (w 0x1f9c77f82908047 0x22e446c81c7024e 0x9e45f88891113a 0x323c322867d018a) (w 0x1ad45cf81970b7a 0xdbc194800512c2 0x24dc01186190c2e 0x2594481804b00ba))) (q (q (w 0x4c05280c1019a 0x1cd4122821e8047 0xf9473b83630ad2 0x10e3b280050706) (w 0x24dc025c0f50161 0x25844b480ad0086 0x44c490405d800a 0xeec0e78723132a)) (q (w 0x13c214842f126e 0x7e404685791a26 0x2e7c10381e5013e 0x25a43b2800512c2) (w 0x23e2ca8244809f 0x4443848d011455 0x27a452981631c5e 0x211441e883b0f82)))) (q (q (q (w 0x191433e80671a6a 0x1bc4a7825f11d6 0x32c2de80f50ef2 0xf9410a800d011e) (w 0x144b08b9f0302 0x25a43b2804f12ca 0x80439a4067840e 0x34b4490408f8b2a)) (q (w 0x28cc0da40a59886 0x44c061807f132a 0x19f428380a503b6 0x3d43bc894f0c8a) (w 0x23c06585b90b7a 0x24dc194836f0e46 0x1d94027896500ce 0x2e7c4b08969032e))) (q (q (w 0x144a2805d040e 0x33401180131206 0x8e0ff82268027 0x302027c5dd1e2d) (w 0x160a009c0130022 0x3dc07780970a72 0x16241b780ed03ce 0x331400d8b4280bb)) (q (w 0x14ec1d78a33131e 0x3bfc73781c280cf 0x294c4d688b30fce 0x191435a8807101a) (w 0x45c4f48c3e80ff 0x38443d8ec30bb2 0xdbc07a862700be 0x26b40da897a80bf))))) (q (q (q (q (w 0x221443c81bb0f26 0xca40ad861d0e1e 0x5340f48b28814b 0x19a011c2090046) (w 0x1ee43db83cf07a2 0x5940ab8a370b06 0xca407681e71a8e 0x462033c72306de)) (q (w 0x45c12e40898112 0x1f7c07088851d86 0x3d40f989f30a1a 0x30ac64586208163) (w 0x1f0441888850a16 0x21ec3ef40b98f7e 0x406b807113d2 0xc43cf8785025e))) (q (q (w 0x27a40798e5e8003 0x4285882b1466 0x2e40b58aff0062 0x342000c0f503e6) (w 0x3d40f98001079a 0x189c29c85ea8003 0x22142a68c2b0c42 0xc63dc87c113d2)) (q (w 0x30ac3138bfd00a1 0x12b4515405183e6 0x15342a986270036 0x28cc4f488851686) (w 0x6e07a87b90f82 0x12b464582eb18c1 0x18843138c0f0392 0x221414e80dd0aa6)))) (q (q (q (w 0x1f0451989e91062 0x3d40f987b90f7e 0xc3dc8afe80e3 0xe0f380f502fe) (w 0x2e651989e9167d 0x20cc3e087930055 0x3052015c051110a 0x159c74740c1879a)) (q (w 0x30e34786b50486 0x69a067c1710c39 0xeb41b580251052 0x161c7a6862681a3) (w 0x934456812881ab 0x28ba06bc71b0d6a 0x39ec62240d98b2e 0x10442e887b0a02))) (q (q (w 0x8c443089e91492 0x62469e84370cfe 0x20ac03240418b0e 0x5fc06a86211cf2) (w 0x7b41d683771e9a 0x3bca032c58701f2 0x17740c740dd89f2 0x1a417e80c281c3)) (q (w 0x7842ee81a08187 0x5d407e807881d3 0x55450f40ed82f2 0x9dc387887b0d86) (w 0x188409b83ab074e 0xdc1e6802f180a 0xbe38d81e10bba 0x113c22489ff0279)))))) (q (q (q (q (q (w 0x37a455b888510f6 0x1a428482f903ea 0x3c3c340698d0e 0x174405f80bd0942) (w 0x188c124811d035e 0x220412983510416 0x20bc418898f0f52 0xbfc0a9850d1052)) (q (w 0x784391836b0652 0x4743bf400f878a 0x141474340bd8242 0x268450486231052) (w 0x2fe2ee83c703c2 0x220452a8cdb0321 0x20a441886c1135a 0x1c6c17c8d77061e))) (q (q (w 0x3be1e685dd03c2 0xca079c5dd1e7d 0xf241d587ab0fc2 0x360420a8c01077e) (w 0x189c44288330fe6 0xbec1bb868f0a0e 0x25c033403383c2 0x89411d804c80cf)) (q (w 0x6245ea8a470dde 0x210445986b50e36 0x216c4308dfb14a6 0x141c21b8d3d1492) (w 0x17740ed80de809b 0x201470a8300812f 0x22cc6458bd50dde 0xa06fc6a714a6)))) (q (q (q (w 0x7cc6844003875a 0x1b207bc50701ea 0x141c684406d81d6 0x2e0c103804c81d7) (w 0x144b0868301d6 0x3ec479804c81f7 0x1400989610d06 0x15e44778965129e)) (q (w 0x173c03f8074809b 0xdbc05287310bb2 0x23ac103893717de 0x144a2892100de) (w 0x25c3418507032e 0x8ac35a80f50e36 0x3d407581f10af2 0x25944a789030af2))) (q (q (w 0x240a026c013009a 0x1344b2894f01ee 0x16444ad85790026 0x8fc2b3404d92d2) (w 0x5b2037c19305d2 0xdec19480d3036a 0x1d472a893680eb 0x238c0f389451242)) (q (w 0x2a4115806f0d6a 0x1ac1bd850701ea 0x144a580f700df 0x39203ac9030af2) (w 0xdec07a81f305f6 0x1d603a894e80ff 0x1d448080271299 0x1d65628552804f))))) (q (q (q (q (w 0x9e2c8802712b5 0x13401381231209 0x277413340278026 0x3ac0f989450eca) (w 0x25940098579004e 0x256c4a7890301ea 0x7cc47140278b22 0x3b42026c94112be)) (q (w 0x424133860907d6 0xca43918243029e 0x2960e780f506f6 0x3d402681c11289) (w 0x1364b2837b00d6 0x2a607a858d01d5 0x2104459808b19f1 0x17642e78937103a))) (q (q (w 0x8c432886102be 0x1c6c2a980751956 0x25a43bc89130d6a 0x141c34180f5080a) (w 0x2a413381e70b1a 0x240c009822b12ca 0x250407b895e8047 0x218203ac58d000a)) (q (w 0x260c118885b01be 0x19140c48d3d1956 0x3dc0758af303e2 0x141c2c686b50e36) (w 0x25944b480f50d06 0x8e011801300ea 0x2f546148e5d0345 0xbb452989ad004a)))) (q (q (q (w 0x1c6c3138d0710f2 0x240a012c6b5013a 0x27a469e40238046 0x1634283861d10f6) (w 0x1d9401085cb01ea 0x8c01380050026 0x25140f980a88043 0x240c4b280130042)) (q (w 0x7cc03789688043 0x144a580f516fe 0x141c035837b0b1a 0x247405289168047) (w 0x1634026806b03b6 0x1ac1bd858d16fe 0x10c4ee80f50a0e 0x14011804d0eca))) (q (q (w 0x8448189650b1a 0xa2010c94f0026 0x8406640238ec6 0x9e1e980f28043) (w 0x6e2026ca9b1add 0x9a035c90f196e 0x247407681e10212 0x239c0358263041e)) (q (w 0x10dc1b583c713e6 0x140cd89330b0e 0x141c0ac859902ba 0x5e43c48176804f) (w 0x161c07089190276 0x241a035c92d15e6 0x5e409d8a6b01fe 0x3440988eb102f6)))))))) (q (q (q (q (q (w 0x1be35a836b078e 0x245c012813b1b6d 0x1ac074806f150e 0x442cc80270d6a) (w 0x141c09a807902b2 0x73c0718d08804b 0x50410681770b0e 0x1e40ac8599004a)) (q (w 0x25944b48507026a 0x4c3ba81e30cf6 0x256c01080110b32 0x11140e78b56804b) (w 0x9e09d816f02f2 0x2c3c4f9844f00d9 0x7841e28b571492 0x161c21b80c51242))) (q (q (w 0xca41b58645004e 0x2922013c50702ba 0x24dc0f081411532 0x9c2c384370472) (w 0x141c344894512c2 0x1cfc09a8079000a 0x25940ac85990022 0x84009802512b6)) (q (w 0x33a012c94f006a 0x80c12785cb0b0e 0x24641dd88e10276 0x24b4027816d0186) (w 0x252c2cc83690712 0x144a086b50a0e 0x5a402340278022 0x172c09d82030ae2)))) (q (q (q (w 0x33c48c83bb11c2 0xdb4027816d0186 0x11e4a086b50a0e 0x73c48c80e316a1) (w 0x39e431385dd002e 0x216c43c80930c3a 0x24b40a0824d1076 0x1c6c0138587008e)) (q (w 0x252c2cc89471282 0x5e2838011000a 0x4ec71b80e30101 0xe44f9891d1d62) (w 0x258c1e3858700ca 0x9e1bb8599000a 0xe60f683ad01a9 0x56c222826b10f1))) (q (q (w 0x28c2e580550c3a 0x80c4a5852f1112 0x38c07380730156 0xe448a8e37151e) (w 0x4ec03488ed0406 0x90c39189230b0e 0xd2401383a3033e 0x141c00880050b32)) (q (w 0x2472013c01706ee 0x24cc019890f016a 0x6946474033800a 0x24c30e8e7911f2) (w 0x26b455988810352 0x22c445b89e914a6 0x141c0c288af115a 0x83c05940478b0e))))) (q (q (q (q (w 0x24e448a88ed009f 0xe40198069008e 0x5c1bb80270b0e 0x144a585990a0e) (w 0x73c1dd8044802f 0x9344148c011cca 0x24c41d681410712 0x1c6c05083a3121a)) (q (w 0x255c49f895d06ee 0x4d40088599002e 0x9401a80051296 0x5e4b280130042) (w 0x2482013c0111289 0x25844ad819f145e 0xce01380050b32 0x24dc475804f1225))) (q (q (w 0x161c0348039008b 0xddc01989610a0e 0x8c0668005004e 0x5c4b28599000a) (w 0x253c01280210026 0x7c4286805e802f 0xb447540218b12 0x191402e80211226)) (q (w 0x25a44a286b5040e 0x165400285551206 0x256c11583490402 0x395404b89208043) (w 0x3d42c4871b0d6a 0x8ac4818969126e 0x81404740238042 0x256a012c775125a)))) (q (q (w 0xd401080250046 0x240c2c480828043 0x256c002896112d2 0x8e00980170042) (w 0x24e449885890001 0x23c1b4820511ea 0x11bc2aa80230eea 0x4c00b8021080a)) (w 0x1806a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9372026971562722598952),(1,21103462054624660464053297830768648217),(2,231),(3,2292152473388800851996934523748369),(4,968375087236538409),(7,2292167330180577215116298158333969),(8,1581209),(9,1761373),(10,77380661339771032890433719),(11,16107888840),(12,15237474507535237349417),(13,5699597286802281582306961593147398),(14,534855084150508433008705609768),(15,1157564758318645288),(19,1253440),(20,77380661330765482903134408),(21,2497890372691830784438843089965778740302782484),(23,314467903397424396374408437791),(24,46691689215358998870438510841611665428),(26,225),(27,572010483352567839),(29,38386973828460082058682400),(30,15034196175),(31,8437739913246327817891402729422855),(32,314470623701901978371725983764),(33,9408920459712893739049),(34,968358036148289552),(36,12952928328),(37,56628540153881),(38,19732323980800862038106733913743803891809501052949),(39,968374535735943313),(40,7139687984254112208088384793731097),(41,3800425631689195380761),(44,3800425633338530013204),(45,64987179102522421553725473),(48,4888595569564203076100146882289705),(49,72542264503359148389048345),(50,38386973855486078204846109),(51,21103583761462891766630810229632344068),(52,255044967938511257853009141777),(56,382498484185437982257464660334166950486033),(59,381154802944844359840151256154858695368724),(60,84122438541352),(61,631414709962808406561548083348),(62,2398346975798601441300),(63,172883050800959230405451566006201376645145),(64,396356903745429524),(66,631421964071191466391299661969),(67,76775681844556913683193896),(68,70125113921494776686878760),(70,1085473625417703581),(71,1153039715597221928),(72,110511187370024),(74,71949171127640465448950625032561033247),(77,9408843898519765311528),(79,132505648242728),(83,214),(86,132504104402985),(87,15385052982418453635113),(88,2292152473388800892537579520598033),(91,7516782656),(92,15384998937021754187796),(93,711625370335895593),(94,1787959290716413956),(95,1416229364953007422951939686159697213766418449),(96,2576106208444534865820482990759956),(98,468428241074798597),(99,7933005276387560652953),(100,1153061708514058399),(101,109961364119641),(102,96),(107,2408773154852815261795368757902997693739311121),(108,1148536115969646745),(109,13423018025),(110,812120101642985617424204243012),(119,172880558173904002399883121460749711695889),(120,26599061508385672509202437),(128,436899746289098769),(138,900825488791437353),(146,508942494772469785),(149,977386678698819648),(154,118210923012243),(156,572010482681241625),(162,1153061706769203359),(165,9408875425917187055816),(171,292180447927025247431390576660),(172,12416393256),(183,9408812373322172194969),(190,131948912115776),(195,32644834466741867291942932),(196,3800466178930456690708),(206,118210923258009),(207,34155954870277360027246623),(212,7748766898952993365385630368718931),(223,195720318345289),(233,31435871780650793260474409),(234,572013781887410217),(235,1950255458145460265),(236,2089306088687998771623656480251911),(242,16175145000),(245,132503030833192),(247,596757224676844247363819208837),(252,132504104607784),(256,15638011944),(258,12416639016),(259,12953526312),(268,9371657606567779631129),(272,864792845495762985),(273,318052719921593214675920818867580346912742444928368680),(276,15938558901715424993342),(277,102),(284,968375083410571294),(288,69521425955105633276846121),(291,1148550410627391528),(293,8486475169635620995239),(294,562182363670450216403520257971159613374567),(300,1035932928863944745),(301,8892159400978202820648),(305,65289927187891423689253000),(306,1603343596730990669),(307,86871619936289),(327,21762140573662811898560516),(361,1245205),(465,4685981958109330333737),(556,1148549861476065481),(592,224306412503116),(867,422001312349050552263911304533411333455876),(879,9445818460804647592017),(937,77682892722613245707739286),(956,1638469),(969,3547445),(972,139648446742549),(1020,217707194990636),(1038,3547447),(1056,3481929),(1066,10469515325),(1070,3481957),(1118,1148519072331563158),(1133,725166961448943632),(1156,100066027552789),(1226,35666558584841949149339670),(1229,544759509646406076895413289100),(1241,693275741697817789794676277265),(1252,17249067072),(1268,3416405),(1280,968384434159108228),(1282,8191327264457543114887),(1283,9408812373322373521543),(1303,1148536666664984729),(1317,3514709),(1338,227807566105550905620778106900),(1339,4169256927622238306324),(1345,13422567513),(1347,900819987542515766),(1350,707149264137011332),(1355,4169256927622842359846),(1365,4353827953900481929241),(1374,314473645684251975838515740710),(1377,3449129),(1390,227807566105550905620778090504),(1391,314467903286622317148817997871),(1407,10330613561229677109270),(1412,141299996352662),(1417,986407080079646870),(1424,27808540847419403025063956),(1434,109963377156150),(1443,1333127616471048230),(1492,101167351906343),(1514,13208400242012188368934),(1525,118210990096519),(1532,572010483352330269),(1541,968380035106267295),(1542,1531277205727543364),(1546,314466089898014509987650600980),(1551,1148536666665377993),(1569,122609975935006),(1573,195719982555177),(1590,972895730502393991),(1602,139648580722783),(1614,981902929958609095),(1666,3800258986957171122180),(1676,100617059295385),(1681,38386973868998523199995908),(1694,1531277205794529300),(1705,1950128462002315286),(1706,131951596797973),(1753,106690950460167170545598484),(1766,27447697414),(1776,9371981886635228192809),(1797,10470203527),(1808,999917878961758355),(1814,118210789040281),(1819,569517707998534876020811677844),(1864,69521204589664901790875782),(1880,725163654659670032),(1911,1153054009248383129),(1912,1148550409621012633),(1922,314470925933356867184471965727),(1955,999917328266616985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2301296 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x327400684ab1a45 0x281471085710016 0x45c08685cb1626 0x18c4ca8c150212) (w 0xd241e38d550b12 0x257c38d85950026 0x25640f98967000a 0x240400b846f02fa)) (q (w 0x1dd404740218002 0x1240108935040a 0xd400b846f0002 0x2724103808e8003) (w 0x5c0008021928a 0x434006828e8047 0x2bfc0b5800b022e 0x310c0188a071c42))) (q (q (w 0x162455580b11242 0x15544b082d30e46 0x7cc1b5873f08de 0x11644ad8595000a) (w 0x400980231206 0x36cc0284023802e 0x1d4c07a85890212 0x8140f9808f0472)) (q (w 0x165439f8937019a 0x8c010890306f2 0x259400b80010026 0x6a46828b208003) (w 0x2344354843d17aa 0x2e40c38059112a 0x1c6c1bd86850b12 0x3d42ca822b0d6a)))) (q (q (q (w 0x240c4b4846f02fa 0x400b8013019a 0x1a142c4807e8047 0x8ac48186b50e36) (w 0xe2c48002804b 0x4009802512c9 0x8e06689690046 0x1449b804b12c1)) (q (w 0x940218944804b 0xac490402d9206 0x1c48988eb010a 0xddc07a8589024a) (w 0x1401289650c2a 0x2562003c0cd005a 0x1c4814025806a 0x600980010046))) (q (q (w 0x5640478011003d 0x7e04d8f46800f 0x1f2010c021000d 0xf141b58329009a) (w 0x2154107801c8047 0x99400788eb0046 0x78439180951122 0x248449b867d0c8a)) (q (w 0x14066896112ca 0x5641008a2f0122 0x84003801f0b2a 0x1fa41d38018800f) (w 0x90c3548b47152e 0x3e19483a31bc2 0x93200cc005126e 0x1e6453b401f8e36))))) (q (q (q (q (w 0xddc20b8829003e 0x236a00fc68505f6 0x7ec09d891501ae 0x841d6801e8043) (w 0xe2406381cf03f6 0x1a142ca813b0032 0x6601380070456 0x7e49c8f05122d)) (q (w 0x20b45618ba9168d 0x8617d8377082e 0x50478280d71d61 0x73c01083ad12d2) (w 0x7c0a08389018e 0xbec1bb85950032 0x1c115800f0d0a 0x40668027000a))) (q (q (w 0x902007c013002e 0xd8c1b28d19037a 0x31c0a08595000a 0x3bc47440198712) (w 0x24441d583a7041e 0x6448f8bf9006e 0x75449a8389018e 0x94003802706ee)) (q (w 0x4115800f12ce 0x2482007c013002e 0x24dc115819f01b2 0x3fc636800a8033) (w 0x38c0e78a7710aa 0xe2403d80c70012 0x1c01385950032 0x40078965019a)))) (q (q (q (w 0x244a000c013002e 0x314490808d00ce 0xdbc33f86450272 0x240c4b482070b1a) (w 0xca42aa894f128a 0x1e00980010456 0x21ec0df86df0c3d 0x321443089e910ba)) (q (w 0x3d46058d3d04ce 0x1dbc4818579126e 0x79410381f9013e 0x1b6c05b822b128a) (w 0x89442082228013 0x10dc69e818910c2 0x1c004400f81ea 0x256a003c0130002))) (q (q (w 0x332004c09f0b22 0x19fc0074007800e 0x79410381f91206 0x2dc11589450ec2) (w 0x24fa007c0cb0db6 0x3c004812b0052 0x4c2aa80070ec2 0x2b4003c001000a)) (q (w 0x1e00381150002 0x1b6c11580f50081 0x3344a7896903e6 0x1c00980011206) (w 0x3e02989208013 0x43440e87930d8d 0x34f40788a7510ca 0xde40ec80f50ef2)))))) (q (q (q (q (q (w 0x32c49b81f30652 0x96c45e4017929e 0x29d411280570212 0x3d43bc818915ba) (w 0x253c4b08017040a 0x32c0f98379000a 0x4003800901b6 0x1e48180cd0026)) (q (w 0x1c004c46f016d 0x7ba00bc0010db6 0x5ac0058c9d00ae 0x6c5028e210ae2) (w 0x45c2e585d91626 0xf1c0ab8c150212 0x1a6c4b482d30b12 0x1c8c0f983790b2a))) (q (q (w 0x86200cc00512c2 0x660f980190b12 0x321449085890181 0x6e0f9896905a6) (w 0x33400c8937010e 0x23ac03889b2803f 0xc2c4891300c2 0x11bc36d896905a6)) (q (w 0x155400f83790b2a 0x6c0d68019126e 0x1c0098017019a 0x222001c9030002) (w 0x92c110800b03d6 0x281c06480151c42 0x12400281450c12 0x1d8439a86db08de)))) (q (q (q (w 0x2200cc5950d36 0x162400740098db6 0x1ee42188076801f 0xb4c2c480b900b2) (w 0x542ff84a90a3e 0x25840078937040a 0x14009801703e6 0x1a6c3b0873506d2)) (q (w 0xc00c8595183e 0x240c0668001000e 0x3a4470581768007 0x2482003c13b04c6) (w 0x253c4b48a83005e 0x1e4003800f92c2 0x4d42cc800502b2 0x1c3455e4007804e))) (q (q (w 0x15d42e5844503a6 0x1a1c12183290ae6 0xddc1e38961129e 0x16640028969126e) (w 0x5609d8027000e 0x2a0c03280690089 0xd240028961129e 0x9c003801512d2)) (q (w 0x9c002800e800f 0x24b2003c0cd000e 0x3e40eb890b009e 0x23840c48891112a) (w 0x4041168c4b015e 0x24ec4a085870cfe 0x74a007c011000a 0x5bc3ad84450776))))) (q (q (q (q (w 0x191434080bb0c12 0x1c123800f0ec2 0x266a008c22b0b32 0x12ac04c84a9007a) (w 0x4ec09f84a10016 0x373471b80dd181a 0xfc107883d1496 0x242446f80af111e)) (q (w 0x1a1c625822d01c6 0x24bc0408101166a 0x140a58135150e 0x91c00783770c2a) (w 0x441158599000e 0x2802003c19d019a 0x1a005c0fd01fe 0x7b401d40098012))) (q (q (w 0x2fa007c91310aa 0x461e38d530452 0x2fac0bb800d1519 0x1fe40088109017a) (w 0x23ac1d583a715be 0x83c01d8c851242 0x3c02d801d04c6 0x1c8c1b5832912d2)) (q (w 0x5642aa800512c2 0x2400385990122 0x2fe40058912801b 0x21c71681771242) (w 0x16644b489370282 0x2400681590122 0x9641b2400b800e 0xe247778beb1612)))) (q (q (w 0x25a2006c0050282 0x24002896103aa 0x2c00689370016 0x24da004c0cd000e) (w 0x28bc05b89610176 0x2477882470712 0xc2cc800708de 0x4c00280010db6)) (w 0x14e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h62 h64 h122 h124
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u26 := (R (R (R Z4048 u62 62) u90 90) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u42 := (R (R (R Z4122 u62 62) u106 106) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have good : Claims4 f s2301296 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3530,(R u1 Z5 1),(R u1 Z5 1)⟩,Z807,Z1603,Z2421⟩,⟨⟨Z179,Z3762,Z179,Z179⟩,Z1037,Z1842,(R u50 Z2651 50)⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3936,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,Z1203,Z2022,Z2910⟩,⟨Z621,Z1426,Z2228,Z3323⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3602,(R u65 Z64 65),(R u65 Z64 65)⟩,Z823,Z1647,(R Z2458 u64 64)⟩,⟨⟨(R Z296 u69 69),Z3813,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1079 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u124 Z2693 124)⟩,⟨⟨Z529,(R (R Z3979 u62 62) u126 126),Z529,Z529⟩,Z1228,Z2050,(R u57 Z3013 57)⟩,⟨Z716,(R u85 Z1487 85),(R u124 Z2269 124),Z3359⟩⟩,⟨⟨⟨Z113,Z3656,Z113,Z113⟩,Z944,(R (R (R Z1762 u97 97) u106 106) u114 114),Z2486⟩,⟨⟨Z386,Z3854,Z386,Z386⟩,(R u21 Z1131 21),(R u101 Z1933 101),Z2823⟩,⟨⟨Z548,Z4072,Z548,Z548⟩,(R (R u26 Z1311 26) u58 58),(R u42 Z2128 42),Z3231⟩,⟨Z762,Z1557,(R Z2353 u62 62),Z3439⟩⟩,⟨⟨⟨Z155,Z3712,Z155,Z155⟩,(R Z984 u81 81),Z1801,Z2618⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3903,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1171 85),(R u37 Z1974 37),Z2865⟩,⟨⟨Z586,(R (R Z4152 u62 62) u126 126),Z586,Z586⟩,(R (R Z1389 u89 89) u123 123),Z2194,(R u124 Z3295 124)⟩,⟨Z787,Z1584,Z2398,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R u65 Z25 65),(R u65 Z25 65)⟩,Z811,Z1609,Z2427⟩,⟨⟨Z183,Z3776,Z183,Z183⟩,Z1041,Z1853,(R u50 Z2659 50)⟩,⟨⟨Z512,Z3945,Z512,Z512⟩,Z1215,Z2029,(R u57 Z2921 57)⟩,⟨Z645,(R u124 Z1430 124),(R u42 Z2236 42),Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u50 Z896 50),Z1654,Z2463⟩,⟨⟨(R Z323 u5 5),Z3823,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1085 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u50 Z2766 50)⟩,⟨⟨Z533,Z4027,Z533,Z533⟩,(R u57 (R u26 Z1239 26) 57),Z2055,(R u124 (R u122 Z3090 122) 124)⟩,⟨Z721,(R u26 Z1506 26),(R u37 Z2287 37),Z3395⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3663,(R u65 Z118 65),(R u65 Z118 65)⟩,Z956,Z1771,(R u50 Z2557 50)⟩,⟨⟨Z403,Z3871,Z403,Z403⟩,(R u21 Z1142 21),(R u101 Z1939 101),Z2837⟩,⟨⟨Z555,Z4105,Z555,Z555⟩,Z1341,(R (R u42 Z2138 42) u58 58),(R Z3235 u64 64)⟩,⟨Z772,Z1561,(R (R Z2380 u106 106) u126 126),Z3449⟩⟩,⟨⟨⟨Z160,Z3718,Z160,Z160⟩,Z992,(R Z1813 u97 97),Z2627⟩,⟨⟨(R u26 Z465 26),Z3914,(R u26 Z465 26),(R u26 Z465 26)⟩,Z1189,(R u101 Z1987 101),Z2878⟩,⟨⟨Z590,(R (R Z4167 u62 62) u126 126),Z590,Z590⟩,Z1394,Z2203,Z3299⟩,⟨Z791,Z1588,Z2406,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3570,(R u1 Z37 1),(R u1 Z37 1)⟩,Z815,(R Z1629 u64 64),Z2433⟩,⟨⟨Z187,Z3783,Z187,Z187⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1865,(R u124 Z2678 124)⟩,⟨⟨Z517,Z3957,Z517,Z517⟩,Z1219,Z2042,(R u57 Z2925 57)⟩,⟨Z657,(R u124 Z1440 124),(R u124 Z2255 124),Z3337⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u50 (R u26 Z901 26) 50),Z1712,Z2471⟩,⟨⟨Z343,Z3828,Z343,Z343⟩,(R u85 Z1105 85),(R u37 Z1908 37),(R (R (R Z2804 u114 114) u117 117) u126 126)⟩,⟨⟨Z539,Z4056,Z539,Z539⟩,(R u57 Z1251 57),Z2059,(R u124 Z3095 124)⟩,⟨Z743,(R Z1524 u62 62),(R u101 Z2311 101),Z3427⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R u65 Z129 65),(R u65 Z129 65)⟩,Z967,Z1782,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u1 Z408 1),Z3882,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1157 85),(R u37 Z1959 37),Z2841⟩,⟨⟨Z559,Z4113,Z559,Z559⟩,Z1364,(R (R u42 Z2142 42) u58 58),Z3246⟩,⟨Z778,Z1571,Z2386,Z3458⟩⟩,⟨⟨⟨Z164,Z3724,Z164,Z164⟩,Z1011,Z1821,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u26 Z473 26),Z3919,(R u26 Z473 26),(R u26 Z473 26)⟩,Z1194,(R u101 Z1997 101),(R Z2885 u64 64)⟩,⟨Z612,Z1399,(R Z2218 u105 105),(R u124 Z3309 124)⟩,⟨Z795,Z1595,Z2412,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3577,(R u1 Z44 1),(R u1 Z44 1)⟩,Z819,Z1634,Z2439⟩,⟨⟨Z284,Z3789,Z284,Z284⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1869,Z2683⟩,⟨⟨Z521,Z3966,Z521,Z521⟩,Z1224,Z2046,(R (R u57 Z2929 57) u58 58)⟩,⟨Z678,(R u21 Z1452 21),(R u124 Z2259 124),Z3351⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R (R Z934 u81 81) u90 90) u114 114),(R u42 Z1727 42),Z2482⟩,⟨⟨Z370,Z3832,Z370,Z370⟩,(R u85 Z1111 85),(R u37 Z1912 37),Z2813⟩,⟨⟨Z544,Z4064,Z544,Z544⟩,(R u26 Z1300 26),(R u57 (R u42 Z2070 42) 57),(R u57 Z3118 57)⟩,⟨Z751,(R (R Z1551 u90 90) u126 126),(R u42 Z2330 42),Z3433⟩⟩,⟨⟨⟨Z149,Z3690,Z149,Z149⟩,Z972,Z1796,Z2601⟩,⟨⟨Z429,Z3886,Z429,Z429⟩,(R u85 Z1167 85),(R u37 Z1969 37),(R Z2858 u117 117)⟩,⟨⟨Z563,Z4137,Z563,Z563⟩,Z1372,Z2188,(R (R Z3259 u123 123) u125 125)⟩,⟨Z783,Z1579,Z2390,Z3465⟩⟩,⟨⟨⟨Z175,Z3758,Z175,Z175⟩,Z1020,Z1830,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z3928,(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,Z1199,Z2016,Z2905⟩,⟨Z616,(R u26 Z1406 26),Z2223,Z3318⟩,⟨Z799,Z1599,Z2416,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3545,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z808,Z1604,Z2424⟩,⟨⟨Z180,Z3763,Z180,Z180⟩,Z1038,Z1843,Z2653⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z3938 u62 62) u126 126),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,Z1205,Z2025,Z2911⟩,⟨(R Z642 u5 5),(R u124 Z1427 124),Z2230,Z3325⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3608,(R u65 Z65 65),(R u65 Z65 65)⟩,Z824,Z1649,(R Z2459 u64 64)⟩,⟨⟨Z300,Z3817,Z300,Z300⟩,(R u21 Z1080 21),(R u101 Z1889 101),(R Z2696 u114 114)⟩,⟨⟨Z530,Z3980,Z530,Z530⟩,Z1230,Z2051,(R u57 Z3014 57)⟩,⟨Z718,(R (R Z1496 u89 89) u125 125),(R Z2271 u106 106),Z3372⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3658,(R u65 Z115 65),(R u65 Z115 65)⟩,Z945,(R (R (R Z1763 u97 97) u106 106) u114 114),Z2487⟩,⟨⟨Z396,Z3861,Z396,Z396⟩,(R u21 Z1132 21),(R u101 Z1934 101),Z2824⟩,⟨⟨Z550,Z4075,Z550,Z550⟩,(R (R u26 Z1312 26) u58 58),(R u42 Z2130 42),(R Z3232 u64 64)⟩,⟨Z764,Z1558,Z2359,Z3445⟩⟩,⟨⟨⟨Z156,Z3713,Z156,Z156⟩,(R Z985 u81 81),Z1808,Z2619⟩,⟨⟨Z459,Z3906,Z459,Z459⟩,Z1182,Z1983,Z2866⟩,⟨⟨Z587,Z4153,Z587,Z587⟩,(R (R Z1390 u89 89) u123 123),Z2195,(R u124 Z3296 124)⟩,⟨Z788,Z1585,Z2399,Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3566,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z812,Z1620,Z2428⟩,⟨⟨Z184,Z3778,Z184,Z184⟩,(R u21 Z1044 21),Z1854,(R u50 Z2660 50)⟩,⟨⟨Z513,Z3946,Z513,Z513⟩,Z1216,Z2030,(R u57 Z2922 57)⟩,⟨Z647,Z1437,(R u42 Z2238 42),Z3331⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u26 Z897 26),Z1655,Z2464⟩,⟨⟨Z331,Z3825,Z331,Z331⟩,Z1102,Z1905,(R (R Z2777 u53 53) u62 62)⟩,⟨⟨Z534,(R (R Z4032 u62 62) u126 126),Z534,Z534⟩,(R u57 (R u26 Z1242 26) 57),Z2056,(R u124 (R u122 Z3091 122) 124)⟩,⟨Z723,(R u26 Z1511 26),(R u37 Z2291 37),Z3401⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z957 u17 17),Z1773,(R u50 Z2560 50)⟩,⟨⟨Z404,Z3875,Z404,Z404⟩,(R u21 Z1144 21),(R u101 Z1941 101),Z2838⟩,⟨⟨Z556,Z4107,Z556,Z556⟩,Z1358,(R u42 Z2139 42),(R Z3236 u64 64)⟩,⟨Z773,Z1562,Z2382,Z3451⟩⟩,⟨⟨⟨Z161,Z3719,Z161,Z161⟩,Z995,(R Z1814 u97 97),Z2630⟩,⟨⟨(R u42 (R u26 Z469 26) 42),(R (R Z3916 u62 62) u126 126),(R u42 (R u26 Z469 26) 42),(R u42 (R u26 Z469 26) 42)⟩,Z1190,(R u101 Z1988 101),(R Z2880 u64 64)⟩,⟨Z591,(R u26 Z1395 26),Z2205,Z3300⟩,⟨Z792,Z1589,Z2408,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,Z816,(R Z1630 u64 64),Z2434⟩,⟨⟨Z190,Z3784,Z190,Z190⟩,(R u85 Z1060 85),Z1866,Z2679⟩,⟨⟨Z518,(R (R Z3959 u62 62) u126 126),Z518,Z518⟩,Z1221,Z2043,(R u57 Z2926 57)⟩,⟨(R Z665 u69 69),(R Z1441 u90 90),Z2256,Z3339⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u50 Z902 50),(R u42 Z1723 42),Z2475⟩,⟨⟨(R Z349 u69 69),Z3829,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1106 85),(R u37 Z1909 37),Z2806⟩,⟨⟨Z541,Z4058,Z541,Z541⟩,(R u26 Z1293 26),Z2060,(R u124 Z3097 124)⟩,⟨Z747,Z1529,(R u101 Z2317 101),Z3428⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R u65 Z130 65),(R u65 Z130 65)⟩,Z969,Z1785,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u1 Z411 1),Z3883,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1158 85),(R u37 Z1960 37),Z2850⟩,⟨⟨Z560,Z4126,Z560,Z560⟩,Z1365,(R (R u42 Z2143 42) u58 58),Z3247⟩,⟨Z779,Z1572,Z2387,Z3460⟩⟩,⟨⟨⟨Z172,Z3746,Z172,Z172⟩,Z1013,Z1822,(R Z2643 u113 113)⟩,⟨⟨(R u42 Z474 42),Z3922,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1195,(R u101 Z1998 101),Z2891⟩,⟨Z613,Z1400,(R (R Z2219 u105 105) u123 123),Z3310⟩,⟨Z796,Z1596,Z2413,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3578,(R u1 Z45 1),(R u1 Z45 1)⟩,Z820,Z1637,Z2444⟩,⟨⟨Z286,Z3791,Z286,Z286⟩,Z1076,Z1870,(R u124 Z2690 124)⟩,⟨⟨Z522,Z3972,Z522,Z522⟩,Z1225,Z2047,(R u57 Z3010 57)⟩,⟨Z693,(R u21 Z1467 21),(R u124 Z2266 124),Z3352⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3652,(R u1 Z102 1),(R u1 Z102 1)⟩,Z936,(R u50 (R u42 Z1729 42) 50),Z2483⟩,⟨⟨Z372,Z3833,Z372,Z372⟩,(R u85 Z1112 85),(R u37 Z1913 37),Z2814⟩,⟨⟨Z545,Z4067,Z545,Z545⟩,(R u26 Z1302 26),(R u57 (R u42 Z2074 42) 57),(R u57 Z3124 57)⟩,⟨Z756,Z1553,(R u42 Z2336 42),Z3434⟩⟩,⟨⟨⟨Z150,Z3707,Z150,Z150⟩,Z980,Z1797,Z2613⟩,⟨⟨(R u65 Z434 65),Z3896,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1168 85),(R u37 Z1970 37),Z2859⟩,⟨⟨Z564,(R (R Z4139 u62 62) u126 126),Z564,Z564⟩,Z1373,Z2191,(R (R Z3260 u123 123) u125 125)⟩,⟨Z784,Z1580,Z2391,Z3467⟩⟩,⟨⟨⟨Z176,Z3759,Z176,Z176⟩,Z1023,Z1837,Z2647⟩,⟨⟨(R u42 (R u26 Z479 26) 42),Z3930,(R u42 (R u26 Z479 26) 42),(R u42 (R u26 Z479 26) 42)⟩,Z1200,Z2017,Z2906⟩,⟨Z617,(R u26 Z1408 26),(R u42 Z2224 42),Z3319⟩,⟨Z804,Z1600,Z2417,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R u65 Z19 65),(R u65 Z19 65)⟩,Z809,Z1606,Z2425⟩,⟨⟨Z181,Z3764,Z181,Z181⟩,Z1039,Z1844,Z2654⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3939,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,Z1206,Z2026,(R u57 Z2919 57)⟩,⟨(R Z643 u5 5),Z1428,Z2232,Z3326⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3610,(R u65 Z66 65),(R u65 Z66 65)⟩,Z883,Z1652,(R Z2460 u64 64)⟩,⟨⟨Z305,Z3820,Z305,Z305⟩,(R u21 Z1081 21),(R u101 Z1891 101),Z2753⟩,⟨⟨Z531,Z4019,Z531,Z531⟩,Z1231,Z2052,(R u57 Z3015 57)⟩,⟨Z719,Z1500,(R u37 Z2278 37),Z3375⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3660,(R u65 Z116 65),(R u65 Z116 65)⟩,Z946,Z1765,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z400,Z3866,Z400,Z400⟩,(R u21 Z1133 21),(R u101 Z1936 101),Z2826⟩,⟨⟨Z551,(R (R Z4077 u62 62) u126 126),Z551,Z551⟩,(R (R u26 Z1313 26) u58 58),(R u42 Z2132 42),(R Z3233 u64 64)⟩,⟨Z770,Z1559,Z2370,Z3446⟩⟩,⟨⟨⟨Z158,Z3715,Z158,Z158⟩,(R Z988 u81 81),Z1809,Z2620⟩,⟨⟨(R u26 Z462 26),Z3909,(R u26 Z462 26),(R u26 Z462 26)⟩,Z1187,(R u101 Z1985 101),Z2869⟩,⟨⟨Z588,(R (R Z4163 u62 62) u126 126),Z588,Z588⟩,(R (R Z1391 u89 89) u123 123),Z2196,(R u124 Z3297 124)⟩,⟨Z789,Z1586,Z2401,Z3505⟩⟩⟩,⟨⟨⟨⟨Z35,Z3568,Z35,Z35⟩,Z813,Z1627,Z2429⟩,⟨⟨Z185,Z3780,Z185,Z185⟩,(R u21 Z1046 21),Z1862,(R u50 Z2663 50)⟩,⟨⟨Z515,Z3952,Z515,Z515⟩,Z1217,Z2031,(R u57 Z2923 57)⟩,⟨Z648,(R u124 Z1438 124),Z2241,Z3333⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u50 (R u26 Z898 26) 50),Z1657,Z2465⟩,⟨⟨Z334,Z3826,Z334,Z334⟩,(R u85 Z1103 85),(R u37 Z1906 37),Z2795⟩,⟨⟨Z536,Z4050,Z536,Z536⟩,(R u57 (R u26 Z1245 26) 57),Z2057,(R u124 (R u122 Z3092 122) 124)⟩,⟨Z724,(R u26 Z1512 26),(R u37 Z2296 37),Z3405⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3666,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z959 u17 17),Z1774,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨Z405,Z3880,Z405,Z405⟩,(R u21 Z1145 21),Z1957,Z2839⟩,⟨⟨Z557,Z4110,Z557,Z557⟩,Z1362,(R (R u42 Z2140 42) u58 58),Z3237⟩,⟨Z775,Z1563,Z2383,Z3454⟩⟩,⟨⟨⟨Z162,Z3721,Z162,Z162⟩,Z997,(R Z1817 u97 97),Z2639⟩,⟨⟨(R u26 Z471 26),Z3917,(R u26 Z471 26),(R u26 Z471 26)⟩,Z1191,(R u101 Z1995 101),(R Z2881 u64 64)⟩,⟨Z593,(R u26 Z1396 26),Z2214,(R u124 Z3307 124)⟩,⟨Z793,Z1591,Z2409,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3574,(R u1 Z39 1),(R u1 Z39 1)⟩,Z817,(R Z1631 u64 64),Z2435⟩,⟨⟨Z261,Z3786,Z261,Z261⟩,(R u85 Z1062 85),Z1867,(R u124 Z2681 124)⟩,⟨⟨Z519,Z3960,Z519,Z519⟩,Z1222,Z2044,(R u57 Z2927 57)⟩,⟨(R Z670 u69 69),Z1447,(R u124 Z2257 124),Z3341⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u50 (R u26 Z903 26) 50),(R u50 Z1724 50),Z2476⟩,⟨⟨(R Z352 u69 69),Z3830,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1107 85),(R u37 Z1910 37),Z2811⟩,⟨⟨Z542,Z4061,Z542,Z542⟩,(R u26 Z1296 26),Z2061,(R u124 (R Z3103 u123 123) 124)⟩,⟨Z748,Z1540,(R (R Z2325 u105 105) u125 125),Z3430⟩⟩,⟨⟨⟨Z139,Z3680,Z139,Z139⟩,Z970,(R Z1787 u33 33),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u1 Z417 1),Z3884,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1159 85),(R u37 Z1961 37),(R Z2855 u117 117)⟩,⟨⟨Z561,(R (R Z4131 u62 62) u126 126),Z561,Z561⟩,Z1366,Z2170,Z3257⟩,⟨Z780,Z1573,Z2388,Z3462⟩⟩,⟨⟨⟨Z173,Z3752,Z173,Z173⟩,Z1014,Z1824,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z3924,(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,Z1196,(R u101 Z2000 101),Z2893⟩,⟨Z614,Z1402,(R (R Z2220 u105 105) u123 123),(R Z3314 u126 126)⟩,⟨Z797,Z1597,Z2414,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3579,(R u65 Z62 65),(R u65 Z62 65)⟩,Z821,Z1638,(R Z2456 u64 64)⟩,⟨⟨Z287,Z3792,Z287,Z287⟩,(R u21 Z1077 21),(R u37 Z1875 37),(R u124 Z2691 124)⟩,⟨⟨Z524,Z3974,Z524,Z524⟩,Z1226,Z2048,(R u57 Z3011 57)⟩,⟨Z694,(R u85 Z1475 85),Z2267,Z3353⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3653,(R u1 Z103 1),(R u1 Z103 1)⟩,Z941,(R u50 (R u42 Z1732 42) 50),Z2484⟩,⟨⟨Z377,Z3835,Z377,Z377⟩,Z1129,Z1931,Z2815⟩,⟨⟨Z546,Z4069,Z546,Z546⟩,(R u26 Z1305 26),(R u57 Z2076 57),(R (R Z3129 u53 53) u62 62)⟩,⟨Z760,Z1554,(R u42 Z2340 42),Z3436⟩⟩,⟨⟨⟨Z151,Z3708,Z151,Z151⟩,Z982,Z1799,Z2615⟩,⟨⟨(R u65 Z437 65),Z3897,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1169 85),(R u37 Z1971 37),Z2862⟩,⟨⟨Z565,Z4140,Z565,Z565⟩,Z1375,Z2192,(R Z3261 u125 125)⟩,⟨Z785,Z1582,Z2392,Z3471⟩⟩,⟨⟨⟨Z177,Z3760,Z177,Z177⟩,Z1032,Z1839,(R u50 Z2648 50)⟩,⟨⟨Z486,Z3931,Z486,Z486⟩,Z1201,Z2019,Z2907⟩,⟨Z618,Z1411,(R u42 Z2225 42),Z3321⟩,⟨Z805,Z1601,Z2418,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R u65 Z21 65),(R u65 Z21 65)⟩,Z810,Z1608,Z2426⟩,⟨⟨Z182,Z3775,Z182,Z182⟩,Z1040,Z1850,Z2657⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3940,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,Z1213,Z2028,(R u57 Z2920 57)⟩,⟨(R Z644 u5 5),(R u124 Z1429 124),(R u42 Z2234 42),Z3327⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u26 Z894 26),Z1653,(R Z2461 u64 64)⟩,⟨⟨Z308,Z3821,Z308,Z308⟩,(R u21 Z1083 21),(R u101 Z1895 101),(R u50 Z2765 50)⟩,⟨⟨Z532,Z4022,Z532,Z532⟩,Z1232,Z2054,(R u124 (R u122 Z3089 122) 124)⟩,⟨Z720,(R u26 Z1501 26),(R u37 Z2284 37),Z3385⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3661,(R u65 Z117 65),(R u65 Z117 65)⟩,Z954,Z1770,(R u50 Z2548 50)⟩,⟨⟨Z401,Z3868,Z401,Z401⟩,(R u21 Z1140 21),(R u101 Z1937 101),(R Z2829 u53 53)⟩,⟨⟨Z554,Z4078,Z554,Z554⟩,(R (R u26 Z1314 26) u58 58),(R u42 Z2135 42),(R Z3234 u64 64)⟩,⟨Z771,Z1560,(R (R Z2376 u106 106) u126 126),Z3447⟩⟩,⟨⟨⟨Z159,Z3716,Z159,Z159⟩,Z989,Z1811,Z2626⟩,⟨⟨(R u42 Z463 42),Z3911,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1188,(R u101 Z1986 101),Z2875⟩,⟨⟨Z589,Z4164,Z589,Z589⟩,(R (R Z1393 u89 89) u123 123),Z2201,Z3298⟩,⟨Z790,Z1587,Z2402,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3569,(R u1 Z36 1),(R u1 Z36 1)⟩,Z814,(R Z1628 u64 64),Z2432⟩,⟨⟨Z186,Z3782,Z186,Z186⟩,(R u21 Z1050 21),Z1863,Z2666⟩,⟨⟨Z516,Z3954,Z516,Z516⟩,Z1218,Z2034,(R u57 Z2924 57)⟩,⟨Z651,(R u124 Z1439 124),Z2254,Z3335⟩⟩,⟨⟨⟨Z88,Z3617,Z88,Z88⟩,(R u50 Z899 50),Z1658,Z2469⟩,⟨⟨Z335,Z3827,Z335,Z335⟩,(R u85 Z1104 85),(R u37 Z1907 37),(R (R Z2803 u117 117) u126 126)⟩,⟨⟨Z538,Z4053,Z538,Z538⟩,(R u57 Z1248 57),Z2058,(R u124 (R u122 Z3093 122) 124)⟩,⟨Z742,(R u26 Z1517 26),(R u101 Z2304 101),Z3424⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3668,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z962 u17 17),Z1775,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,(R u85 Z1156 85),Z1958,Z2840⟩,⟨⟨Z558,(R (R Z4112 u62 62) u126 126),Z558,Z558⟩,Z1363,(R (R u42 Z2141 42) u58 58),Z3245⟩,⟨Z777,Z1566,Z2385,Z3456⟩⟩,⟨⟨⟨Z163,Z3722,Z163,Z163⟩,Z1008,Z1818,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u42 Z472 42),Z3918,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1193,(R u101 Z1996 101),(R Z2884 u64 64)⟩,⟨Z597,(R u26 Z1397 26),(R (R Z2217 u105 105) u123 123),(R u124 Z3308 124)⟩,⟨Z794,Z1592,Z2411,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3575,(R u1 Z43 1),(R u1 Z43 1)⟩,Z818,(R Z1632 u64 64),Z2436⟩,⟨⟨(R Z270 u5 5),Z3787,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1066 85),Z1868,(R u124 Z2682 124)⟩,⟨⟨Z520,Z3965,Z520,Z520⟩,Z1223,Z2045,(R u57 Z2928 57)⟩,⟨Z671,(R u21 Z1449 21),Z2258,Z3345⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3645,(R u1 Z99 1),(R u1 Z99 1)⟩,Z921,(R u50 (R u42 Z1726 42) 50),Z2481⟩,⟨⟨Z366,Z3831,Z366,Z366⟩,(R u85 Z1109 85),(R u37 Z1911 37),Z2812⟩,⟨⟨Z543,(R (R Z4063 u62 62) u126 126),Z543,Z543⟩,(R u26 Z1299 26),(R u57 (R u42 Z2067 42) 57),(R u57 Z3117 57)⟩,⟨Z749,(R (R Z1548 u90 90) u126 126),Z2329,Z3432⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,Z971,(R Z1788 u33 33),Z2594⟩,⟨⟨(R u1 Z421 1),Z3885,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1166 85),(R u37 Z1962 37),(R Z2856 u117 117)⟩,⟨⟨Z562,Z4134,Z562,Z562⟩,Z1367,Z2187,(R (R Z3258 u123 123) u125 125)⟩,⟨Z781,Z1577,Z2389,Z3463⟩⟩,⟨⟨⟨Z174,Z3756,Z174,Z174⟩,Z1015,Z1825,(R Z2645 u123 123)⟩,⟨⟨(R u26 Z476 26),Z3925,(R u26 Z476 26),(R u26 Z476 26)⟩,Z1197,Z2011,Z2894⟩,⟨Z615,(R u26 Z1405 26),(R Z2221 u123 123),Z3317⟩,⟨Z798,Z1598,Z2415,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3598,(R u65 Z63 65),(R u65 Z63 65)⟩,Z822,Z1642,Z2457⟩,⟨⟨Z288,Z3810,Z288,Z288⟩,(R u21 Z1078 21),(R u37 Z1879 37),Z2692⟩,⟨⟨Z528,Z3977,Z528,Z528⟩,Z1227,Z2049,(R u57 Z3012 57)⟩,⟨Z697,(R u85 Z1481 85),(R u124 Z2268 124),Z3357⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,(R u1 Z104 1),(R u1 Z104 1)⟩,Z943,Z1751,Z2485⟩,⟨⟨Z378,Z3841,Z378,Z378⟩,(R u21 Z1130 21),(R u101 Z1932 101),Z2816⟩,⟨⟨Z547,Z4070,Z547,Z547⟩,(R (R u26 Z1310 26) u58 58),(R u57 Z2080 57),Z3211⟩,⟨Z761,Z1556,(R u42 Z2342 42),Z3437⟩⟩,⟨⟨⟨Z154,Z3710,Z154,Z154⟩,(R Z983 u81 81),Z1800,Z2616⟩,⟨⟨(R u65 Z443 65),Z3902,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1170 85),(R u37 Z1972 37),Z2863⟩,⟨⟨Z570,Z4150,Z570,Z570⟩,(R Z1388 u89 89),Z2193,(R (R Z3263 u123 123) u125 125)⟩,⟨Z786,Z1583,Z2394,Z3475⟩⟩,⟨⟨⟨Z178,Z3761,Z178,Z178⟩,Z1036,Z1840,(R u50 Z2650 50)⟩,⟨⟨Z496,Z3933,Z496,Z496⟩,Z1202,Z2020,Z2908⟩,⟨Z619,Z1425,(R u42 Z2227 42),Z3322⟩,⟨Z806,Z1602,Z2420,Z3525⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
