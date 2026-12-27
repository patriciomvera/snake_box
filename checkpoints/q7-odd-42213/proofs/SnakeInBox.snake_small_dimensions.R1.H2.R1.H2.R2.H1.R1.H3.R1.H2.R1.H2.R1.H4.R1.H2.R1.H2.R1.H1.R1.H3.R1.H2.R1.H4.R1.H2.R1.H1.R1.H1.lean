import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2303723 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 26941189333009) (lf 123160135155916) (lf 139648178307096)) (node (lf 7674638256168252833928) (lf 11658630518499585654812) (lf 16175145191) (lf 7674638256168252833928)) (node (lf 32437673631771) (lf 57729259987013) (lf 8523751521) (lf 32437673631771)) (node (lf 56628003282983) (lf 132506252353681) (lf 3490121) (lf 56628003282983))) (node (node (lf 4764917767) (lf 106114751733905) (lf 140202833862863) (lf 126456722931776)) (node (lf 172037) (lf 106115691372703) (lf 69826572574823) (lf 172037)) (node (lf 8191210140627843072142) (lf 8560226109437932765320) (lf 3178765) (lf 8191210140627843072142)) (node (lf 1384489) (lf 103367511432038939215151174) (lf 3473751) (lf 1384489))) (node (node (lf 40133852274697) (lf 1387141674337337364) (lf 1013431976714764448) (lf 40133852274697)) (node (lf 87421443301523) (lf 106115691421873) (lf 7584194609) (lf 87421443301523)) (node (lf 53328528744465) (lf 15906513101) (lf 3408169) (lf 53328528744465)) (node (lf 1532079) (lf 5973401673) (lf 3408231) (lf 1532079))) (node (node (lf 7379454313395251101828) (lf 35737953558553) (lf 131407143297191) (lf 7379454313395251101828)) (node (lf 1253401) (lf 56630151028807) (lf 8523800663) (lf 1253401)) (node (lf 123708011454621) (lf 53331750412361) (lf 3359031) (lf 123708011454621)) (node (lf 3288719399) (lf 15101272217) (lf 3359103) (lf 3288719399)))) (node (node (node (lf 9798992004) (lf 62125695672361) (lf 53332690001999) (lf 100066161770526)) (node (lf 10134659219) (lf 1564735) (lf 16175145161) (lf 10134659219)) (node (lf 1286173) (lf 57729796874249) (lf 3162371) (lf 1286173)) (node (lf 56628540203047) (lf 679955) (lf 3244363) (lf 56628540203047))) (node (node (lf 11208302727) (lf 8855234388183685070992) (lf 140202699612319) (lf 1638472)) (node (lf 1237015) (lf 140200686117023) (lf 132507192058063) (lf 1237015)) (node (lf 35736342749213) (lf 181425459019852) (lf 3375385) (lf 35736342749213)) (node (lf 31339370061861) (lf 103367511432038939215052822) (lf 3211615) (lf 31339370061861))) (node (node (lf 84122371432583) (lf 93696104730989123407855638) (lf 843875) (lf 84122371432583)) (node (lf 100615985504407) (lf 106115624206496) (lf 1085498367919587504) (lf 100615985504407)) (node (lf 123705863954589) (lf 5436465223) (lf 3162411) (lf 123705863954589)) (node (lf 7315267629) (lf 48934106505241) (lf 3539303) (lf 7315267629))) (node (node (lf 112709673787525) (lf 3825541145) (lf 1071984270166769830) (lf 112709673787525)) (node (lf 84628054144109948558278664) (lf 56630687948871) (lf 7986667575) (lf 84628054144109948558278664)) (node (lf 123708011454609) (lf 62128917192721) (lf 3522871) (lf 123708011454609)) (node (lf 7449600047) (lf 6376087635) (lf 3506559) (lf 7449600047)))) (node (node (node (lf 4630683653) (lf 62126769446929) (lf 69825364418591) (lf 139648580960286)) (node (lf 1677893651) (lf 69823350956087) (lf 1080992019110232232) (lf 1677893651)) (node (lf 6936696433977169445004) (lf 99135754527527676485877768) (lf 3293443) (lf 6936696433977169445004)) (node (lf 127005338443943) (lf 12544200349672228290580) (lf 3375445) (lf 127005338443943))) (node (node (lf 13356032135) (lf 3959873587) (lf 9371954918371161194702) (lf 131956428636256)) (node (lf 30238650343447) (lf 105015642808479) (lf 1080995317645164718) (lf 30238650343447)) (node (lf 53328528793617) (lf 1679437) (lf 3522841) (lf 53328528793617)) (node (lf 89464347826477860678565896) (lf 122609976533143) (lf 3514795) (lf 89464347826477860678565896))) (node (node (lf 92918464454789) (lf 104465886920854) (lf 1603338648525766692) (lf 92918464454789)) (node (lf 118209782161559) (lf 598085) (lf 974899) (lf 118209782161559)) (node (lf 106113677910161) (lf 14027448519) (lf 3326251) (lf 106113677910161)) (node (lf 7315234829) (lf 53332287234073) (lf 3285391) (lf 7315234829))) (node (node (lf 25840603766799) (lf 12819341499) (lf 7047274537) (lf 25840603766799)) (node (lf 84628054252200188107194376) (lf 127008023060679) (lf 8255135803) (lf 84628054252200188107194376)) (node (lf 2751766533) (lf 123709085573265) (lf 3408193) (lf 2751766533)) (node (lf 16040468655) (lf 1810525) (lf 85772107743256) (lf 16040468655)))) (node (node (node (lf 13221666949) (lf 106114751766697) (lf 123710025195679) (lf 109963377180726)) (node (lf 1677893637) (lf 106115691405495) (lf 1639371844329504812) (lf 1677893637)) (node (lf 86441664369572614550765582) (lf 128106595147913) (lf 3547567) (lf 86441664369572614550765582)) (node (lf 127005875364007) (lf 1531274456746983444) (lf 3539285) (lf 127005875364007))) (node (node (lf 40134925950983) (lf 1387141674337452068) (lf 6510321745) (lf 139653412798566)) (node (lf 47832446984211) (lf 1581121) (lf 7584211053) (lf 47832446984211)) (node (lf 53328528777241) (lf 7315628109) (lf 3440927) (lf 53328528777241)) (node (lf 1044931881915957384) (lf 118761685827734) (lf 3457381) (lf 1044931881915957384))) (node (node (lf 92919001391241) (lf 104465886920854) (lf 108203214755541699262988326) (lf 92919001391241)) (node (lf 118209782210711) (lf 112713432342661) (lf 811059) (lf 118209782210711)) (node (lf 106113677893785) (lf 16040714439) (lf 3424565) (lf 106113677893785)) (node (lf 11879686285) (lf 14564384969) (lf 3449251) (lf 11879686285))) (node (node (lf 82209907429036952849072136) (lf 4362575931) (lf 7584161865) (lf 82209907429036952849072136)) (node (lf 972861642219094152) (lf 963883583378350214) (lf 17114710206) (lf 972861642219094152)) (node (lf 95119098552453) (lf 132506252353741) (lf 3342663) (lf 95119098552453)) (node (lf 16040583343) (lf 6510321693) (lf 117657945423896) (lf 16040583343))))) (node (node (node (node (lf 1106053) (lf 62125695688745) (lf 121510666272924) (lf 100066027552796)) (node (lf 1204243) (lf 106115557187741) (lf 15638257865) (lf 1204243)) (node (lf 50029859676187) (lf 40136939708425) (lf 8523751489) (lf 50029859676187)) (node (lf 30239321546759) (lf 8265082710607389065360) (lf 3539273) (lf 30239321546759))) (node (node (lf 4765048839) (lf 132504104607913) (lf 123710025097375) (lf 1572928)) (node (lf 86321931657363) (lf 140200686117047) (lf 62129856897103) (lf 86321931657363)) (node (lf 1318945) (lf 8560262138234951729288) (lf 3375377) (lf 1318945)) (node (lf 22542605918217) (lf 103366625961301253300994070) (lf 3490135) (lf 22542605918217))) (node (node (lf 40134926016521) (lf 1499191) (lf 1013431976714698912) (lf 40134926016521)) (node (lf 100615582834835) (lf 869299194305052832) (lf 62129722499121) (lf 100615582834835)) (node (lf 53330676293657) (lf 14832738501) (lf 3457321) (lf 53330676293657)) (node (lf 12483674284) (lf 5973401625) (lf 3424615) (lf 12483674284))) (node (node (lf 24740957921293) (lf 31339772715033) (lf 130857454854342) (lf 24740957921293)) (node (lf 18143619768329) (lf 56630687899719) (lf 8523800631) (lf 18143619768329)) (node (lf 106113677861009) (lf 62128917192777) (lf 3408183) (lf 106113677861009)) (node (lf 4228259887) (lf 14564270233) (lf 3383707) (lf 4228259887)))) (node (node (node (lf 1089541) (lf 35737416572945) (lf 69825498701911) (lf 105563719991326)) (node (lf 10403111059) (lf 35738356244535) (lf 16175145129) (lf 10403111059)) (node (lf 85837127663781805736280084) (lf 99135754527527676485877828) (lf 3187075) (lf 85837127663781805736280084)) (node (lf 56628540137479) (lf 5839151123) (lf 3260747) (lf 56628540137479))) (node (node (lf 13355786375) (lf 450611) (lf 140202699579599) (lf 139651399532616)) (node (lf 17044108140563) (lf 105015911309471) (lf 132507192058031) (lf 17044108140563)) (node (lf 53328528793629) (lf 1695949) (lf 3408153) (lf 53328528793629)) (node (lf 31339370061833) (lf 122610110881991) (lf 3318163) (lf 31339370061833))) (node (node (lf 92919001325703) (lf 93696104703966975552176150) (lf 7046996005) (lf 92919001325703)) (node (lf 118208171548823) (lf 106115489988768) (lf 1085498367650955440) (lf 118208171548823)) (node (lf 88521357598865) (lf 7449747535) (lf 3244331) (lf 88521357598865)) (node (lf 4094009381) (lf 6510288969) (lf 3178861) (lf 4094009381))) (node (node (lf 112710479126669) (lf 1531963) (lf 1908841) (lf 112710479126669)) (node (lf 84628054252200188107210772) (lf 56630687883271) (lf 1908953) (lf 84628054252200188107210772)) (node (lf 1351717) (lf 123709085573321) (lf 3277117) (lf 1351717)) (node (lf 11879702695) (lf 14967087323) (lf 100065222246416) (lf 11879702695)))) (node (node (node (lf 10000343173) (lf 106114751783081) (lf 105785658228184424664121374) (lf 1376296)) (node (lf 172051) (lf 69823216705591) (lf 1941613) (lf 172051)) (node (lf 8117288054694580748428) (lf 99135754527527676485861384) (lf 3326211) (lf 8117288054694580748428)) (node (lf 100616656707719) (lf 1531274456747098132) (lf 3391829) (lf 100616656707719))) (node (node (lf 1122313) (lf 3691405331) (lf 9371950412022486253726) (lf 1835104)) (node (lf 47830836387863) (lf 140200551833775) (lf 1144046262788145326) (lf 47830836387863)) (node (lf 53330676293663) (lf 6241787981) (lf 3522845) (lf 53330676293663)) (node (lf 792726454291169416) (lf 122060287959238) (lf 3375461) (lf 792726454291169416))) (node (node (lf 110510650499205) (lf 12752183462) (lf 1603340847951675428) (lf 110510650499205)) (node (lf 100615985488019) (lf 4899512325) (lf 1007715) (lf 100615985488019)) (node (lf 123705863954577) (lf 14966989007) (lf 3440941) (lf 123705863954577)) (node (lf 90673421238059478307602444) (lf 123709622509769) (lf 3482023) (lf 90673421238059478307602444))) (node (node (lf 43432789811215) (lf 12685107355) (lf 62129454243913) (lf 43432789811215)) (node (lf 720660063086346376) (lf 127007083520135) (lf 2089087) (lf 720660063086346376)) (node (lf 335909) (lf 123709085556937) (lf 3440961) (lf 335909)) (node (lf 12819226791) (lf 6510321755) (lf 100065759117336) (lf 12819226791)))) (node (node (node (lf 1543577607) (lf 132503030833321) (lf 123710025162959) (lf 1490998)) (node (lf 1677893637) (lf 106115691405471) (lf 132507057627309) (lf 1677893637)) (node (lf 88521357615255) (lf 119311039013001) (lf 3383707) (lf 88521357615255)) (node (lf 819750800968704134) (lf 1761367) (lf 3359063) (lf 819750800968704134))) (node (node (lf 22541666164741) (lf 1387141674337452052) (lf 106389051217826615441096736) (lf 1966192)) (node (lf 47830836371463) (lf 35738356260897) (lf 62129856946257) (lf 47830836371463)) (node (lf 53328528777233) (lf 7315496973) (lf 3490079) (lf 53328528777233)) (node (lf 1044931881915941000) (lf 999917878962077846) (lf 3506533) (lf 1044931881915941000))) (node (node (lf 110511187435657) (lf 4362543159) (lf 131407277777095) (lf 110511187435657)) (node (lf 118209782145159) (lf 13691822212) (lf 679987) (lf 118209782145159)) (node (lf 123705863938201) (lf 16040845519) (lf 3473717) (lf 123705863938201)) (node (lf 12684992677) (lf 119311441666201) (lf 3187075) (lf 12684992677))) (node (node (lf 114908697059465) (lf 4362575917) (lf 7584161833) (lf 114908697059465)) (node (lf 972865490711134344) (lf 1035941177416278150) (lf 17114579134) (lf 972865490711134344)) (node (lf 11544076420) (lf 123709085556881) (lf 3375433) (lf 11544076420)) (node (lf 16040452239) (lf 12839366271999406604316) (lf 123155503644696) (lf 16040452239))))) (node (node (node (node (lf 1204357) (lf 35737416605737) (lf 1826911) (lf 105563585773596)) (node (lf 1543675923) (lf 106115557073053) (lf 15638257833) (lf 1543675923)) (node (lf 87421711769747) (lf 57729796874311) (lf 8523620417) (lf 87421711769747)) (node (lf 56628540153895) (lf 712787) (lf 3162443) (lf 56628540153895))) (node (node (lf 79187223900077411688054791) (lf 132503030800529) (lf 140202833862815) (lf 139650862661696)) (node (lf 86321931657349) (lf 106115691307167) (lf 62129856897071) (lf 86321931657349)) (node (lf 18144022470681) (lf 8560262142083443769480) (lf 3391763) (lf 18144022470681)) (node (lf 26940786663433) (lf 103367511432038939215151126) (lf 3539287) (lf 26940786663433))) (node (node (lf 40134926082057) (lf 93694038668630720082395158) (lf 1013431976446263456) (lf 40134926082057)) (node (lf 118207768879251) (lf 106115624304816) (lf 132507192074449) (lf 118207768879251)) (node (lf 88521357631641) (lf 8707854109071898083468) (lf 3506473) (lf 88521357631641)) (node (lf 1417261) (lf 53332287348809) (lf 3457383) (lf 1417261))) (node (node (lf 9887797121270329483268) (lf 4362543145) (lf 130857454854310) (lf 9887797121270329483268)) (node (lf 31338296188937) (lf 47833655336967) (lf 7986798679) (lf 31338296188937)) (node (lf 123705863905425) (lf 53331750363153) (lf 3473719) (lf 123705863905425)) (node (lf 7449485359) (lf 1008925627905540248) (lf 3408255) (lf 7449485359)))) (node (node (node (lf 1409359877) (lf 62126769446953) (lf 53332690001951) (lf 126454441230366)) (node (lf 84672462880915) (lf 35738356211759) (lf 132506789159081) (lf 84672462880915)) (node (lf 85837127663781805736230924) (lf 99135164195684672269221896) (lf 3227907) (lf 85837127663781805736230924)) (node (lf 10847144912193109417990) (lf 6241689621) (lf 3293515) (lf 10847144912193109417990))) (node (node (lf 11208417415) (lf 483379) (lf 140202699579551) (lf 1753174)) (node (lf 30238247673875) (lf 140200551866551) (lf 140203907735759) (lf 30238247673875)) (node (lf 35736342749209) (lf 1794255) (lf 3473689) (lf 35736342749209)) (node (lf 89464347826477860678582308) (lf 122610110881943) (lf 3375457) (lf 89464347826477860678582308))) (node (node (lf 110511187370119) (lf 93696104730989123407757334) (lf 1603340847951921220) (lf 110511187370119)) (node (lf 100615582834823) (lf 1613893) (lf 1085497268139327664) (lf 100615582834823)) (node (lf 106113677910169) (lf 6375989319) (lf 3260715) (lf 106113677910169)) (node (lf 7315234853) (lf 6510288921) (lf 3244397) (lf 7315234853))) (node (node (lf 1171471) (lf 4228358203) (lf 7584161895) (lf 1171471)) (node (lf 84628054252196339615170568) (lf 12027736546106405347334) (lf 1900760) (lf 84628054252196339615170568)) (node (lf 3020234789) (lf 132505178595529) (lf 3277119) (lf 3020234789)) (node (lf 12819243183) (lf 14832853147) (lf 105562780467216) (lf 12819243183)))) (node (node (node (lf 11074084997) (lf 106114751783057) (lf 123710025195735) (lf 139649252048936)) (node (lf 1946361877) (lf 69823216672799) (lf 7584194637) (lf 1946361877)) (node (lf 8117414157133615890572) (lf 128107132035271) (lf 3350935) (lf 8117414157133615890572)) (node (lf 127005875314855) (lf 1531272257321074708) (lf 3473749) (lf 127005875314855))) (node (node (lf 22541666164743) (lf 4094107685) (lf 1843297) (lf 139653010145376)) (node (lf 30238247673863) (lf 140200551833759) (lf 1144045712428351662) (lf 30238247673863)) (node (lf 18143888220177) (lf 6241755205) (lf 3359007) (lf 18143888220177)) (node (lf 1044931881915957412) (lf 999917878962077846) (lf 3391845) (lf 1044931881915957412))) (node (node (lf 92919001325701) (lf 12752183446) (lf 108203214782563847118798918) (lf 92919001325701)) (node (lf 118209782145171) (lf 630853) (lf 1007667) (lf 118209782145171)) (node (lf 123708011454623) (lf 16040730831) (lf 3375413) (lf 123708011454623)) (node (lf 11879686309) (lf 15101272279) (lf 3539315) (lf 11879686309))) (node (node (lf 927837190414786694) (lf 104466222637210) (lf 62129454243881) (lf 927837190414786694)) (node (lf 7969714099905612644488) (lf 127008023109831) (lf 115457101795695841518534718) (lf 7969714099905612644488)) (node (lf 368677) (lf 132505178579145) (lf 3547567) (lf 368677)) (node (lf 11745419407) (lf 6241869853) (lf 105563317338136) (lf 11745419407)))) (node (node (node (lf 4764803079) (lf 106114751766673) (lf 140202833862871) (lf 139650191573046)) (node (lf 204821) (lf 140200686117051) (lf 15906472108) (lf 204821)) (node (lf 7010483411371519295630) (lf 128107132035209) (lf 3457287) (lf 7010483411371519295630)) (node (lf 1035923583082487942) (lf 65427317907527) (lf 3408215) (lf 1035923583082487942))) (node (node (lf 40133852209157) (lf 1387139474911428628) (lf 1013431976714764496) (lf 2080894)) (node (lf 47832447049751) (lf 4362575905) (lf 62129856946225) (lf 47832447049751)) (node (lf 53330676293661) (lf 14027432133) (lf 3227943) (lf 53330676293661)) (node (lf 163831125229612) (lf 1777753) (lf 3539301) (lf 163831125229612))) (node (node (lf 110512261177481) (lf 3825655849) (lf 131407277777063) (lf 110512261177481)) (node (lf 7895918115861830975622) (lf 1630279) (lf 13651140118577370775602) (lf 7895918115861830975622)) (node (lf 106113677893777) (lf 16040714383) (lf 3506485) (lf 106113677893777)) (node (lf 15906218149) (lf 14564384921) (lf 3219847) (lf 15906218149))) (node (node (lf 7674566190327676371080) (lf 4362575901) (lf 7047028777) (lf 7674566190327676371080)) (node (lf 972865490711117960) (lf 1035945575865442438) (lf 140203706269886) (lf 972865490711117960)) (node (lf 1368103) (lf 132506252353737) (lf 3408201) (lf 1368103)) (node (lf 1450033) (lf 123709890977949) (lf 126454038577176) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 26941055115281) (lf 53332690034775) (lf 1277980)) (node (lf 82814444134824463330082835) (lf 103916332482716) (lf 128108608430249) (lf 82814444134824463330082835)) (node (lf 981886983952621714) (lf 57729796874309) (lf 7584096321) (lf 981886983952621714)) (node (lf 56627600613383) (lf 745555) (lf 3195211) (lf 56627600613383))) (node (node (lf 10134560903) (lf 132504104607889) (lf 140202699612375) (lf 123158724870216)) (node (lf 85771907383428) (lf 140200686117039) (lf 140203907735783) (lf 85771907383428)) (node (lf 18144022470673) (lf 8560262142083443753096) (lf 3424531) (lf 18144022470673)) (node (lf 31338833174537) (lf 103367511405016791359471638) (lf 3277149) (lf 31338833174537))) (node (node (lf 79791760533807327459983364) (lf 93696104730989123407855654) (lf 1013430876934635680) (lf 79791760533807327459983364)) (node (lf 87421443301511) (lf 106115624304800) (lf 1085498367919587536) (lf 87421443301511)) (node (lf 106113677910173) (lf 1695823) (lf 3522857) (lf 106113677910173)) (node (lf 4094042157) (lf 53332287348761) (lf 3506535) (lf 4094042157))) (node (node (lf 86321394720901) (lf 4362543129) (lf 127558852591782) (lf 86321394720901)) (node (lf 84626873552489231146975240) (lf 56629748359175) (lf 7986798647) (lf 84626873552489231146975240)) (node (lf 123708011454617) (lf 62127843385361) (lf 3506487) (lf 123708011454617)) (node (lf 4228243495) (lf 6376104027) (lf 3441023) (lf 4228243495)))) (node (node (node (lf 2483134469) (lf 62125695639569) (lf 53332689936415) (lf 1294366)) (node (lf 1220629) (lf 35738356211743) (lf 15638012073) (lf 1220629)) (node (lf 121508719730837) (lf 99135754527523827993837576) (lf 3252619) (lf 121508719730837)) (node (lf 100617059377319) (lf 1531274456747098180) (lf 3342667) (lf 100617059377319))) (node (node (lf 13355901063) (lf 417811) (lf 140202699514015) (lf 139652339056726)) (node (lf 17044108140551) (lf 140200551866527) (lf 140203907735727) (lf 17044108140551)) (node (lf 53328528793625) (lf 14631420108) (lf 3490073) (lf 53328528793625)) (node (lf 89464347826474012186542088) (lf 119311441649815) (lf 3408225) (lf 89464347826474012186542088))) (node (node (lf 84122371432581) (lf 93696104730988573316399126) (lf 1603340847951921188) (lf 84122371432581)) (node (lf 118207768879239) (lf 5167980613) (lf 974931) (lf 118207768879239)) (node (lf 123705863954585) (lf 7449731143) (lf 3309867) (lf 123705863954585)) (node (lf 7315365933) (lf 5973286937) (lf 3342701) (lf 7315365933))) (node (node (lf 17043571204103) (lf 4094124083) (lf 7047274569) (lf 17043571204103)) (node (lf 84628054252200188107210760) (lf 118211393167559) (lf 8523833435) (lf 84628054252200188107210760)) (node (lf 3020234789) (lf 132506252353743) (lf 3375425) (lf 3020234789)) (node (lf 11879702671) (lf 14967070875) (lf 1179664) (lf 11879702671)))) (node (node (node (lf 11074183301) (lf 132504104607919) (lf 140202833862875) (lf 105565330604086)) (node (lf 1946361877) (lf 96114251527134608856825886) (lf 7584194605) (lf 1946361877)) (node (lf 86441664369572614550798358) (lf 119310502125705) (lf 3416479) (lf 86441664369572614550798358)) (node (lf 127004935774343) (lf 1531274456344330260) (lf 3490133) (lf 127004935774343))) (node (node (lf 40133852209159) (lf 3825508373) (lf 6510338141) (lf 1884262)) (node (lf 47832447000599) (lf 140200551768223) (lf 1974385) (lf 47832447000599)) (node (lf 35736342732825) (lf 7315497029) (lf 3408159) (lf 35736342732825)) (node (lf 1044928033423917192) (lf 122060287959190) (lf 3424613) (lf 1044928033423917192))) (node (node (lf 110511187370117) (lf 12282282134) (lf 108203214782563847118798886) (lf 110511187370117)) (node (lf 100615985488007) (lf 565253) (lf 811091) (lf 100615985488007)) (node (lf 88521223381137) (lf 14966972615) (lf 3391797) (lf 88521223381137)) (node (lf 12685025453) (lf 123709622509721) (lf 3252619) (lf 12685025453))) (node (node (lf 927837191354310790) (lf 1548349) (lf 57731273269289) (lf 927837191354310790)) (node (lf 972865490711134356) (lf 127008023044231) (lf 17114710238) (lf 972865490711134356)) (node (lf 303109) (lf 114912724066449) (lf 3227975) (lf 303109)) (node (lf 16040452263) (lf 6510321741) (lf 109961363914776) (lf 16040452263)))) (node (node (node (lf 2617434119) (lf 132504104607917) (lf 123710025162911) (lf 109964048269376)) (node (lf 237589) (lf 106115691372719) (lf 1957999) (lf 237589)) (node (lf 8191075032088930599054) (lf 7969930299079227113608) (lf 3178761) (lf 8191075032088930599054)) (node (lf 1035927981531652230) (lf 52232641372183) (lf 3424599) (lf 1035927981531652230))) (node (node (lf 22541666230281) (lf 1387141673934684180) (lf 8302034753247350751392) (lf 22541666230281)) (node (lf 47832446984199) (lf 96716463925156082222497824) (lf 7584194641) (lf 47832446984199)) (node (lf 35736342700049) (lf 14832771277) (lf 3375401) (lf 35736342700049)) (node (lf 1433773) (lf 6510288983) (lf 3359079) (lf 1433773))) (node (node (lf 110512261243017) (lf 3825655833) (lf 128108608413863) (lf 110512261243017)) (node (lf 7896026202252887867526) (lf 47834058006599) (lf 8523800679) (lf 7896026202252887867526)) (node (lf 123705863938193) (lf 1712209) (lf 3522869) (lf 123705863938193)) (node (lf 15906349229) (lf 15101272265) (lf 3416479) (lf 15906349229))) (node (node (lf 7674638256168252850312) (lf 4094009373) (lf 62129453998121) (lf 7674638256168252850312)) (node (lf 17044376608787) (lf 1646665) (lf 140203706269886) (lf 17044376608787)) (node (lf 30239724216359) (lf 123709085524113) (lf 3457353) (lf 30239724216359)) (node (lf 35737416622121) (lf 123709890863261) (lf 1245208) (lf 35737416622121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fe17183c50741 0x190605c80bf0001 0x190e024804f0011 0x70a322c3850749) (w 0x2214ec29d054e 0x16d2323c04d00ae 0x133c1d146498bbe 0x10341e383a38752)) (q (w 0x8ac04e823a8753 0x10ae21583b2878f 0x15ec325c5e30b35 0x193e2f185608c9b) (w 0x8ac07582490a52 0xf0c0754651813a 0x9cc0834653816e 0x14a2089c113022a))) (q (q (w 0x136c1d242738c96 0x8ac124465589a2 0xf041c94657817a 0x178c2f04659870a) (w 0xf0405e83a68bc3 0xea232dc38509d2 0x55430743a98166 0x3ea32ec6330c46)) (q (w 0xa940e1465f829e 0xf84313429b8536 0xf7c2fd42a587c6 0x1642152c2a50bee) (w 0x16b22fdc59b0bc6 0x17ec1ca45ad8bc6 0x15662ec85588c4f 0x10b4330c2a909f5)))) (q (q (q (w 0x17142e985a08cc7 0x199e32785548ccb 0x1142334c48f09d9 0xad412a466b89ae) (w 0x19be2ef85928cdb 0x10ec1c886718b5e 0x166a1c8c385077e 0x119a2d6c43b0b5a)) (q (w 0x19b430b4673832a 0x107c1db46258c4a 0x19c6338843a8ceb 0x9022b7c64f0add) (w 0x156615f85730ab2 0x70a2b9c48909d9 0x158412346778432 0x153c2d5858c8cf3))) (q (q (w 0x95a2c6c1bd0652 0xaa4164467b8326 0x14542a8467d829a 0x13642284551837a) (w 0xc8c19e83248cff 0xcf60ea81c2864b 0x1572340c5df0aad 0x8f4341c5970b62)) (q (w 0x8ac12d8685872a 0x16e42e985948d0f 0x1a2e22883950d13 0x165a346c2ad0385) (w 0x178c2df468f8b62 0x1a4e0a680f28d23 0x6f234ac4db0729 0xfb422046978a9e))))) (q (q (q (q (w 0x1a6611182c887db 0x12340dd81dd0991 0x33406180088d37 0xef422f84ec8d3b) (w 0x1a861e586288d3f 0x17da351c3cb0c31 0x177c2a045f78796 0x3f2353c5570d4b)) (q (w 0x1a7432386a9814a 0x28c32346ab8186 0x191e35580fb01ee 0x4741ab83ef0861) (w 0x175c286411d8242 0x1aae000854b0863 0xca400084310b11 0x1ab611582388863))) (q (q (w 0x1384357c40b0741 0x164c2ef857c8d63 0x6ea35ac30b0d67 0x8ac12346b780a2) (w 0x138c35dc25b0d73 0x1afe0b984508d7b 0x1612289c5150a25 0x145619485210bb6)) (q (w 0x159c290c5b10b45 0x1b0e0b981ac8d83 0xa4435e46c588f6 0xfe404f83928d7b) (w 0x5cc23e84508d8f 0x1b2e14c82c68d93 0x1b361c284e90741 0xeae27683ab09ed)))) (q (q (q (w 0x92a32bc4e90cad 0x16c42c046cf8d82 0x14c22a2c5450b03 0xa1414d45318a32) (w 0x1b460a382cb0592 0x70c14d8283058d 0xe3a369c1470432 0x143400046d585a2)) (q (w 0x146c33c450f8a1e 0xe64359830c8cf3 0xe4c2fd86ae8daf 0x164a36cc38509c2) (w 0x7ac16246a58d4a 0xd7c26346db83e6 0x132c1a0849c8dbb 0x11f418743418992))) (q (q (w 0xb4430c46df808a 0x151e28c85468dc3 0x8f22b4c5190ad1 0x1b8e04e825f0456) (w 0x6f228cc5190abd 0x152c0de455f8d56 0x1aae2c483288a97 0x118422f83ab0c79)) (q (w 0x1b9e2ef852a8dcb 0x19242be46e98aae 0x1b1610686c48dd7 0x155c2c986950479) (w 0x1bb632485408aaf 0x1942377c09d0479 0x1bc627180b1052a 0x14b42bfc5d30afd)))))) (q (q (q (q (q (w 0x1bd635983948de7 0xe3a37bc66f0a55 0x142400046f987ee 0xb4431445098a16) (w 0x1bee28286e48a17 0x5cc07886e70aad 0x155e022809d05a2 0x95409782a10c1d)) (q (w 0x184c2768557075e 0x18a434f845f032a 0x1b9e37d862305e2 0x183c2f782270da1) (w 0x4e409781410c0e 0xb2c0a88382844f 0x132c1a081df0936 0x184c30782230992))) (q (q (w 0x10d411385570de2 0x117c373861b0c52 0xbd4178869f08c2 0x18ec37d86230dca) (w 0x186c0ca8612844f 0x89c1c1c25f04d2 0x89c28086e4844f 0x164c1c942278bfe)) (q (w 0x192c2aa45178a2e 0x150e2e985428aaf 0x13fc31e46e58a5a 0xb741d086af080a) (w 0x18f227fc69f08c2 0xe9a357c4e109f2 0x13a405b865304e6 0x1abc27f46e7870a)))) (q (q (q (w 0x183c358863d056a 0x186c1c284610752 0x1a7c04e81430dce 0x1b3c1d343a985ba) (w 0x13a405b822b09ff 0x183c15082c68d5f 0x48c0a1812f0c46 0x1bf628286228df7)) (q (w 0x183c15a82a10c7a 0x3ac05480b304aa 0x155412082770df6 0x2742cd851b0a52) (w 0x1bfe15184f88df7 0x1ac41d4863d0c46 0x65430981730df6 0xe141c186af0c36))) (q (q (w 0x11840be82dd0c5a 0x89e11385ff0d3e 0x3aa1c1c5190ddd 0x1ac21d4c3930dee) (w 0x134412246b1870a 0x8ac1254245849a 0x1bee04c80f0849b 0x1c060b9847d035d)) (q (w 0x146e28d85610495 0x11436f85450e01 0x1b661fc86d88dbf 0xd8c24984c70c75) (w 0x15ec2d9830b08a6 0x11f4358859b0bc6 0x184c31e817305a2 0x131e27b862d0c52))))) (q (q (q (q (w 0x131a36cc09f0db1 0xf7417c835706a2 0x117c01882dd09da 0x89c0ca869f08c2) (w 0x1c061f184ec898f 0x131e263845f044e 0x1584381c5e30a7d 0x1fe02c807e8ac3)) (q (w 0x183a27fc4e909fd 0x13fc05480bd023a 0x7d40f9825d09f2 0xb740be819b0c26) (w 0x18b430d822b0062 0xb24369860e823b 0x19041278289052a 0xca42c485d70a1a))) (q (q (w 0xfcc1fb80a10c46 0xe3c1ca86bd0c0e 0x16c42c885670d8e 0x1ac42cd85a30bc6) (w 0xd1c1ab84f70c7a 0xf8c31482f905a2 0x5f408e819109da 0x118422f803105ba)) (q (w 0x8ac113869f086a 0xe14263861b09d2 0x564311411d8c5a 0x159c36386bd0c0e) (w 0x168c2f185b10b22 0x6461c286b10b36 0x13dc1ab870105f1 0x18b408e81910c7a)))) (q (q (q (w 0x117c01882dd02fa 0x186c113869f08c2 0xf74276411d898e 0x89c22f811d0323) (w 0x89e04780f6823b 0x3f21a3c28f0d75 0x191a263c3e300be 0x89403f45a387c6)) (q (w 0x19061f084ec80ff 0xd5c17c46478c6a 0x13b41d583e309ee 0x1aba323c0310c8e) (w 0x199c11d469f870a 0xbe41ef86328d5f 0x13b41d584f706ae 0x474230845f0062))) (q (q (w 0xf5434f862e8757 0x187416e84ed077a 0xeac0be86010c6a 0x117c230811d0c8e) (w 0xeac300861d04be 0x117c230811d0c8e 0x18ac16886de8c5f 0x9a427683bd07be)) (q (w 0x18d431781950c2a 0x5f432383ab0c02 0x474230845f05ba 0x18062a381ac8757) (w 0x95230ac5e30b65 0x1364227462b8192 0xf0c373462f847a 0x115426984f48c6b))))))) (q (q (q (q (q (q (w 0xb8c20883a28c8f 0x40c2c6469f8792 0xc06e46bb8202 0x75c11446bd800a) (w 0x75e16482c703e2 0xeca114c6b30625 0x3541dc46b3882a 0xb4433583948da7)) (q (w 0x19142fd83928dbf 0x1c16059860e8dcf 0x1c1e14182850385 0x41a384c42509f5) (w 0x764088811507fa 0x182a083c1610596 0x44605480b30c4a 0xc4408ac6f301d1))) (q (q (w 0xbc01882568c17 0x1c2e26b84588c4b 0xc3a386c3d509d9 0x7cc0ce470f8c9a) (w 0xeee06583ba8e23 0x1c42389c0d10771 0xee412b82550c4a 0x56c053471181a2)) (q (w 0xc01480fb01f2 0x9540f9819d000e 0x128427a471584ae 0x13d426a824e8e2f) (w 0x17642e985e70aca 0x1162127c5c30b8a 0x15f42e0830f034e 0x16d636485b50bbe)))) (q (q (q (w 0xb8c272844905a2 0xf5415285f908ee 0x10d427683bd07c2 0xb441e085b4854b) (w 0x1c1a2dac4e50892 0x170e16482cb053e 0x85c0e187070d95 0x115a2f3c5c3043e)) (q (w 0x17642db424f849e 0x17e6344844c8b6f 0xa6a344c4050889 0x1b2e16382cb043e) (w 0x11122e2c5d30b89 0xb8c2da4719883e 0x10541fe84408b6b 0x1c442da862c8e37))) (q (q (w 0x16d612e81a10c36 0x148a38ec3e108d6 0x45c03c85350bc6 0x6f4194810100e6) (w 0x16ac2eb854f0b12 0x61c00085110a1a 0x16fa039c1270302 0x1c7415240798e06)) (q (w 0x18a2286c2690bfe 0x672291c63b0912 0x94c12a81eb019a 0xc7c1d882fc8a9f) (w 0x29c19582d90006 0xfac044810f0806 0x111422380fb01fa 0x1aa2087c37f00b6))))) (q (q (q (q (w 0x97430d458980ae 0x684164854f0b7f 0x1c42af454f82ce 0x46408080ff00de) (w 0x21a037c127022e 0x177c29280730d76 0x12540c0806f0a6e 0x12fc27782e9034e)) (q (w 0x13d4323845709aa 0x16cc2f485c7089e 0x14d429d85e30b62 0x2c2f7809f00de) (w 0x1a740e2821d0c0e 0xe1420884a10152 0x70c2d1844909ca 0x18b4307863d0e2a))) (q (q (w 0xa84151829902e6 0x6840f685bf0e22 0x153c14483e102ce 0x8fc26a84f480e3) (w 0x178c2d885550bd2 0x128403785350a76 0x2c0e2809f0822 0x181c307863d09ca)) (q (w 0x18b4054869d050e 0x1c542e182a10546 0x5cc2df85ef0e22 0x9dc14483e10342) (w 0x43c0b382cb04e2 0xf840b380710596 0x148c25b84910a9e 0xa9423585ff0a1a)))) (q (q (q (w 0x18dc31182690342 0x13e422e825280e3 0x27c31340738546 0xf042708607074a) (w 0x18f438382d1070a 0x183a080c6290c5a 0x45e316863d0822 0x66405480d10202)) (q (w 0xb1c315825304aa 0x16fc039848302ce 0x95a080c3e109da 0x34408cc3b908be) (w 0x5f40548256824f 0x70c38381068333 0x176429c806e820f 0x2c2cf85ef0c0e))) (q (q (w 0x1a743228643020e 0x3f407b80a90186 0x70c0e2860f02ce 0x134c25c84f48187) (w 0x17942dd84530d92 0x164c2cb85df0b62 0xe14061808f072a 0x45c16883c109c2)) (q (w 0x18ec314862d0c7a 0x120c240846b02e6 0xa64150828900e6 0x16fc0938101053e) (w 0x1c431183e109da 0x30e2e985b880e3 0x40607d801301ed 0xb22083c48109d9)))))) (q (q (q (q (q (w 0x87414d41a783d6 0x70a0f5c2c70596 0xb2c14c829f043e 0xb7423342a5858e) (w 0x70a22ec17d05d3 0xa8c129445f8532 0x114430a859a897f 0x112417182d1074e)) (q (w 0x7b60f6833c89df 0xc4a19ec02b08cd 0x144c000450d86ce 0x148e02183128a27) (w 0x149613b8289058d 0x14d614f81a704a5 0x94a29dc2b30d19 0x112422b454f83ee))) (q (q (w 0x167e20e83b68b37 0x4822d1c6f5061d 0x7d6158825103ea 0x1394171844908b1) (w 0x17bc107863a8b73 0x17961e086448bc7 0x7060df81c1050d 0xe82143c3850dcd)) (q (w 0x99431145e985c6 0x18da315c1670c2b 0x41c24486290b6a 0x178a2dac46b07c2) (w 0xf842768483021e 0xae403881fd0596 0xc4c2618452821f 0x177c2d8857d0b76)))) (q (q (q (w 0x27c1ca85930b2e 0x170c1e082d10c0e 0xe140fe863b0c52 0x13b423585b5021e) (w 0x1c40d481ab07c2 0x1c631586150572 0x13b4087c1270e21 0x684038862d07c2)) (q (w 0xecc22d84f680e3 0x1c603885be824f 0x17fa0d4c3df0ae5 0xc7a038c07104d2) (w 0x13ea0d5c3a705ba 0x2f430d44c38512 0xabc27d45938c1e 0x97c1e342af8386))) (q (q (w 0x165e1df86b0878f 0x18fa2dac46f0b71 0x99436245b989ca 0x1856059869e8bbf) (w 0x1bc2315c21b0d35 0x2dc088463f84be 0x7ae0a881ea8223 0x93a323c25f0ca1)) (q (w 0x1394277424f89ce 0x6288800089df 0x21a012c51d0049 0x15240de40878a4e) (w 0x6f62a681bc8a23 0xca20e9c55303a5 0x161c194451d8b0a 0x15262c583288a4f))))) (q (q (q (q (w 0x1372194c58f0651 0x174c01244dd8baa 0x21e2ec8086804b 0x14ca297c5b10a5d) (w 0x176c28845338aea 0x14762ed851c8a23 0x14f2293c5dd0a4d 0x175c2bb453d8bae)) (q (w 0x6f62e881bc8a9b 0x22a4c5d10a91 0xefc36c40018b56 0x13be23784ee8aa7) (w 0xafa2bac1730c5d 0x15be14786570ade 0x8e22bbc17308a5 0x181a2c2c1730cfe))) (q (q (w 0x8b42af458784fa 0x19242c2458b845e 0x10c0d845858d02 0x9222c7c1730c52) (w 0x9222d5c28f017a 0x14ec12a45b18ad2 0x9f412d856e8ba3 0x8ac35786568adf)) (q (w 0xb222e9c28f04b6 0x87422f45d5854e 0x117e16582c7042a 0x175e1c483870861) (w 0xc4a2ecc0970731 0x1bdc1cc45db86c6 0x25c317c0f10bbb 0x1a5411d465187f2)))) (q (q (q (w 0x157a33fc6810cde 0x6b20c0c181030e 0x8540e1418782fa 0x2b4287421d843a) (w 0x12840c284568d1b 0x6142cd469b8892 0x127c20284f68d3f 0x1ac615082548d5f)) (q (w 0x182235dc3f3071d 0x184230ec61d0552 0x184630e82a10546 0x187604880ab01d5) (w 0xe4c26d84cf0491 0x14ac294866f0c9e 0x1162362c0b101d6 0x138c34d46d9830a))) (q (q (w 0x1b9e177842a8d37 0x1bc602282d10625 0x115237ac1830495 0x1a32381c4490942) (w 0x6f42b6468d816a 0x126214bc26d052e 0x91a28ec51d0b96 0x72424c456d8526)) (q (w 0x15b6118856c8e3b 0x1c7e06d80d50011 0x166a010c02108b1 0x820f2c1e503c2) (w 0x10b43074021803e 0x112422647218c7a 0xcd419c84528e47 0x1c742a885ce866b)))))))) (q (q (q (q (q (q (q (w 0xce619c844c88a7 0xc4a2a8c2b50c1d 0x1b940d8472586ca 0x1c84330472781e2) (w 0x92a330c63d0c1e 0x81434b47298162 0x139c34f41ff83fe 0x14b42bf83128e57)) (q (w 0x114437681ae8e5b 0x6ba376c449030a 0xd3c22c472f830a 0x139c22484710d3e) (w 0x129c27b434f830a 0x17262b485c88d3f 0x1aea15bc2b709f5 0x19e429f46bb870e))) (q (q (w 0x1cc6273859a8cf3 0x19b2399c52f01cd 0x2c430d473581b2 0x1ce62d7843a8e6f) (w 0x1b6239dc1dd0939 0xb6c19146d989ce 0x7dc0cd4325864a 0x18ea0cdc46708c6)) (q (w 0x1cfe311873d8a0e 0xc7a3a0c1f90961 0x14e02982d906ee 0x1c921bbc5c90489) (w 0x62412347258082 0x11523a1c4e7051a 0xeca1a4c34b0692 0xeac232434b884e)))) (q (q (q (w 0xbea1d5c4f308c6 0x21a22dc45b06b2 0xd0c223408781fe 0xbf207fc31f05b6) (w 0xc7c1d8874586ae 0x1d1e04480090032 0x1d1c001802f01fd 0xe8207fc0fd01f6)) (q (w 0x1c0304747880a 0x1a3c1cb4749814e 0x1d2e01582fa872f 0xf5e1eb80cb0ce9) (w 0xcf23a6c379065d 0x11840ce433d8052 0x672018c03103ee 0x94c03980cd03ee))) (q (q (w 0x118637f84ed04aa 0xee23a7c11d04ad 0xd5c17d47518632 0x3ea3a9c3b9076e) (w 0x126024814b018e 0x52e25182e108a9 0xb1a251c70b0b71 0x8dc228470b8552)) (q (w 0x4742324237872a 0x192411b475588c6 0x17ec36a42378cde 0x7e42a745fb8b72) (w 0x153e272864483f3 0x17621adc35b0961 0xb40ce45d985a2 0xa0c10e86d08eaf))))) (q (q (q (q (w 0x1d660e6851c843b 0x11623adc3e509d9 0x8740f5475d8cca 0x13f40f88706843b) (w 0x1b440a382a9058e 0x1d8629d84fa8ebf 0x112423782d10d15 0x1d9606c82548ec7)) (q (w 0xe523b3c0410a19 0xf3c2ec47698bf2 0xf2c16883988bb3 0x1db61be84448ed7) (w 0xfa61f383e90725 0x19423b7c0b7074d 0x177407546518272 0x1dc60ad84408bbb))) (q (q (w 0xbea354c0550d51 0x3aa3b9c48f090a 0x1a0c11d4775812a 0x110e1c084428eef) (w 0x13f23bcc09f0475 0x1692217c4ad085e 0x18042de44ad8b62 0x18061b884448b63)) (q (w 0xee23bdc5190b79 0x3da1abc3b706ae 0x19d23bec3e102ce 0x97c124467587aa) (w 0x1e061ac84f68eff 0x11123c1c15901ed 0xbc1db478582a6 0xf641dc47878766)))) (q (q (q (w 0xcf41924789805a 0xbce001848305e6 0x13ea192c1490881 0x110219ec4f70e82) (w 0xfbc1f647478e8e 0x6d40f982c887db 0x1e2e211843e87df 0x9223bbc7770729)) (q (w 0x10943c2478d8522 0x1e3e24584ec8f0b 0xbc40cd878908cd 0x5ac0dd47898906) (w 0x1e4e0ca81b68f23 0x19a23cac04d01f5 0x65412b479787c6 0xae01587128f33))) (q (q (w 0x3ea389c48309d9 0xf04316479b80be 0x274329479d8c52 0x1e8632a824a8f3f) (w 0x19da0f8c1f10965 0x6416d46778426 0xb6e25384688033 0x144a0a5c4730295)) (q (w 0xcba234c0930142 0x1dd23d1c36b06e6 0x4c0d94775824a 0x162c11d4013802e) (w 0x7ec1ae84b08b17 0xd761c284ee83f7 0x19ea277c19504a5 0xb44228467b81b6)))))) (q (q (q (q (q (w 0x1e9e01981ba8f4b 0x22e0c9808b01b9 0xb1a06ec02b01f5 0xa8c34c4193829a) (w 0x11941ac82f88f53 0x1eb615182548f57 0xb1a1d5c4a70755 0x9dc11f47af82b2)) (q (w 0xd4e1a984468f63 0x3f21d5c4810755 0xd5425a47b380aa 0x62264c4c9099a) (w 0x11d434d40198686 0x1c0e23687028d37 0x16aa328c3cd0ca1 0x4a42b745ab89d2))) (q (q (w 0x15be1e887248253 0x1dba392c0070ea5 0x97c3cf475389d2 0xd761e0835c8edf) (w 0x1d32378c47d0de1 0x84c1f7436f86de 0x1bb623886ec87df 0x1caa3a6c4e90f41)) (q (w 0x137c381472b88e2 0x1bc61e786f08e07 0x1e7e1f983f70651 0xe8235fc4490d7d) (w 0x167417184550d5e 0x842af46af8b82 0x8e40f1826d010a 0x1ae412581ad047a)))) (q (q (q (w 0x8ac2b485470a32 0x8e20f1c18509ce 0x14640f181ad038e 0x71e0c2822b0a8e) (w 0x7940f486790359 0x1cac0c284e708e2 0x84042800083c7 0x8f4228824b0022)) (q (w 0x14fc34086490c9e 0x139c224822b0a82 0x460c2847102e6 0x14640e3800d0479) (w 0x12f438e400d8456 0x16f4228844f066e 0x440d781ad001a 0x11c434b85110b96))) (q (q (w 0x8ac0f18449030a 0x1472008c72b02e6 0xe1c26e4021866e 0x724008802109e2) (w 0x16f4228844f097a 0x6b4395834f001a 0x139c0c28471035e 0x5dc11e40218892)) (q (w 0xb44114838e810b 0x9020e3c3850782 0x61412541e38d06 0x193c325874c83cb) (w 0xcde234879e83d3 0x11421a7c6d5072a 0x191225ec23d0ef6 0x1152139c0eb04e6))))) (q (q (q (q (w 0x3b222ac44905c6 0xc05344dd816e 0x16a420944f1800e 0xb8c1d344138a4e) (w 0x1254226451189ca 0x2e4119824a8a4f 0x11340e684988467 0x11020e6c4d708a2)) (q (w 0x65425f435386a6 0x15d632485748abf 0xcba2bcc57905d9 0x13322d4c37b06e2) (w 0x142c1ca45cb86be 0x1c7624287548cf3 0x1cae31483650bdd 0x1d361ca84690651))) (q (q (w 0x3ea284c5090a3d 0x2dc139451f8096 0xb7c185477b89d2 0x3541db47a186c2) (w 0x1ede0b9823c8f6b 0x560dc80150369 0x9ca3dcc3c30c89 0x1aaa3ddc12d0166)) (q (w 0x1de23dec409080e 0x2dc124477984fa 0x1efe11584e904be 0xbb23e0c1730361) (w 0x3f2176c6ab0a9a 0x8f2044c0fb0112 0x1ae22a6c2490cce 0x2740764667830a)))) (q (q (q (w 0xa4c0e780108f87 0x137c11586670472 0x14fc348864f0d02 0x5cc2a08649089e) (w 0x952008c4710892 0x113a0e7c2530eae 0x440d642938b62 0x1d5e1f3858c8b63)) (q (w 0x8e23e2c2e30615 0x5cc11581b10d4e 0x7a605b81e88f8f 0x3ca2bcc5130af1) (w 0x2e41d240a5814a 0x1f2e03886128f93 0x11c40c281730b61 0x8b411781808b63))) (q (q (w 0x1f3616886be8303 0x11a251c2e30945 0xad438440478a12 0xee43a580f48a13) (w 0x192c34884a281eb 0x1b0c03c859a8947 0x1134375830a80f3 0x1bae0b98238889b)) (q (w 0x1e423e7c2890f7d 0x1f4618984510066 0x1f4e04e82d10cfd 0x8160b782050361) (w 0x1f562a581830a1d 0xbea01dc03b0a1d 0xa8416447d78f32 0x29602a80a48fb3))))))) (q (q (q (q (q (q (w 0x6ba3edc1830001 0x360b98449001a 0x143a335c2d10cd5 0xce41c747dd8142) (w 0x169c1fd433985aa 0xb541c743fb8a92 0x6322a4c79f0652 0x6360d781b103c2)) (q (w 0x6ba0f0c03f0361 0x5f423345a78046 0x5cc13e82408fbf 0xa040de856a84fb) (w 0x9ec0ba8240837b 0xb4c16f84308503 0xa6414f81c28863 0x152a2b5c255053f))) (q (q (w 0x80c2a547e18402 0x81c3f042038412 0xb3c1728430840f 0x7600e85a68413) (w 0xe9c00f801b035d 0x1034307401b803a 0x5b413f8240803b 0x5b605c83a6803f)) (q (w 0x22218c2a309f5 0x15b4103454b819a 0x11e2878047034a 0x3dc0d2c0c10011) (w 0x15b61468696840f 0xa722d3c2230fb1 0x1f6616382cb0432 0x1f8614e86770591)))) (q (q (q (w 0xb2c16382990ced 0x94c08d808a8533 0x22e2e881c304ea 0x46e13c827b0d2d) (w 0x48213ac44908a1 0x17c2090c4fd03f6 0x6e20fdc09d013e 0x1f82228c225091a)) (q (w 0xa0e3ec8283050a 0x188a246c66f0d5d 0xaac0e145f18862 0x1ad41ca41c38562) (w 0x1ad62af84b08563 0xb1410982190115 0xd7c189408b8546 0x152e2a5861a8fc3))) (q (q (w 0x1f8e13d81750471 0x2a4088861104a9 0x1ad427c41118166 0x1ea42f881c10842) (w 0x70630d87d90546 0x3ca2f8c37b065d 0xa6a308c04b018e 0x64e0c982cb0432)) (q (w 0xce235ac2d10729 0xce6324866f0892 0x1f96171870f0741 0x18ec307865d0b4d) (w 0x84c38345a7886a 0x1fa614c85c30fcf 0xf8407b47eb82b2 0x3240a780f68fdb))))) (q (q (q (q (w 0x144433285b48fdf 0x12143d584668fe3 0x1eac31284668f57 0x1fd61ef86688fe7) (w 0x1b523f6c15b0fd9 0x5843f4448d891a 0x1e6e1f1879a8fd3 0x11423fbc3f9050d)) (q (w 0xcc187405d80ba 0xe5437b865288a3 0x1d743a94653870a 0x53c30882068ebb) (w 0x1540258008840f 0x12e02587aa80ab 0x6da25dc4bb0615 0x127c36e461182fa))) (q (q (w 0x1b7617184550616 0x194a2bcc0230af1 0x1fe604b8261026e 0x115a3fdc64b0ea5) (w 0x5ea3fec4a50312 0x1ffe0ea87ab0006 0xd743f8816b0c21 0x1ffc0dc4611870a)) (q (w 0xffc19741b7836e 0xe3a3ffc3fd0fe3 0x15ec3d045f98bf2 0x1c3e38787529003) (w 0xc42396c72d01dd 0xadc15743118afe 0x11241c2848c855f 0x12361f0878e856f)))) (q (q (q (w 0x112436e84930bf1 0x15fc2c8869105a2 0x17e61c286d50b2a 0xb8c28584510c21) (w 0x18a428885a10afe 0x6543f94451870a 0xa1425783408c23 0x1a743f642858e0e)) (q (w 0x27c303815b0d52 0x6da3f9c3e1011e 0x1ecc103404b8096 0x28c02a41b7829e) (w 0x56c1f080fb0fda 0x69606381a4840f 0xe6c30781170f75 0x1eaa3d9c63d09c2))) (q (q (w 0x1aa40044803832a 0xf8406380c1100b 0xd342bc40c18292 0xe141d386450496) (w 0x15e63128008818f 0x94a2fdc3850bf5 0x189c2dc453b8a76 0xac2403c38505a2)) (q (w 0xe14168836305c6 0x2026336860e8563 0xa3434082810b19 0x1934185458d8516) (w 0x34c06b80088c9b 0x20362b487be9017 0x1332160c2c109f5 0x35c3d5480f86ea)))))) (q (q (q (q (q (w 0x1ee23d5c799032a 0xb443bb48118a42 0x1db61ef876c9027 0x8ac04e83851025) (w 0x205609680ea9027 0x112436e84930ed1 0x1a442bf87ab0c6e 0x142c1ca85910b2a)) (q (w 0xe141cd87f50c52 0x1b7631e84e10916 0x142c01982dd0641 0x3b43a98381059a) (w 0x14bc29085ef072a 0x158c2b3813f0cde 0x2dc14887bf0c8e 0x1ecc27086dd0c36))) (q (q (w 0x99c24583850c7a 0xe0624685ff013a 0x110c2b183f10a2d 0x4fc15d85ef0f7e) (w 0x1d5a221c09d070a 0xea414682cf05be 0x191c32986350ef6 0x204c13d82790886)) (q (w 0x99c1c2876d0c52 0x110e05b84e9013a 0x181c29586810ef1 0x110c091814901d6) (w 0x142430d822b016e 0x17fc04e8267084a 0x1fd42854443891a 0x3ac295866f072a)))) (q (q (q (w 0x110c30780b3025a 0x17fc133809d0702 0xe061c2848d0c46 0x18f2221c48509d9) (w 0x19bc34886af0e06 0xe143f983950b22 0x18a417184e50a16 0x121431b84490fea)) (q (w 0x16aa284c3e109da 0x81a28bc65b0d82 0x23c3bb85870182 0x8ac28b860f036e) (w 0xb8c284861b04b6 0x18a424286370a16 0x17fc1f087f509da 0xe041c286230c76))) (q (q (w 0x6de24286108183 0x81e32787cf0e11 0x1d4a192c4250649 0x1426325824b08ba) (w 0x145e27084a108a9 0xb8c22a84bb0ed1 0x6dc31b84e50892 0x16442ca86910afe)) (q (w 0x1fd42858629072a 0x203222ac3850736 0xe5432985990576 0x2741c282d11026) (w 0x81c30744bb84ce 0x2741e385d30aaa 0x4b41478646840f 0x11141fe87a28b57))))) (q (q (q (q (w 0x161c2128149064a 0xf7c281863d040e 0x13a405b85ab0c1e 0x52425d86288293) (w 0x188c31d84550c36 0x3061c080c1013a 0x5f42a786650b35 0x94c0548405093e)) (q (w 0xad433684fb09f2 0x1414319414989ca 0xc9631180c1040f 0x2ec1a784a31001) (w 0x183c337817d081a 0x52435780a904ae 0x18cc1c2848b08a2 0x139428586290182))) (q (q (w 0x1e5c0db86370892 0x1cf4192863d0736 0x17fc31180c10c66 0x10e432685b88177) (w 0x141431e82b7086e 0x304319838505c6 0x2ec30d84e90c46 0x17fc3cb862905a2)) (q (w 0x1cf41d5863c8177 0x18cc05d86370a0a 0x18ea05dc6230182 0x1d6c31b848b0562) (w 0xbfc25d861b036e 0x188c06086330736 0xc9605d809d01c2 0x18f21a7c40d0f75)))) (q (q (q (w 0x183c0a483818a0a 0x30431984e5069e 0x188c05d8267013a 0xab415587b28293) (w 0xc5c3c981b903da 0x18dc0ca867304a6 0x99c04e86690292 0x18a424786230176)) (q (w 0x101c2c64149864a 0x191c29582d5069a 0x1dbc32986350ef6 0x186c0f6c4e9016e) (w 0x50c133809d0292 0x30431986230176 0x3063f386d08177 0x1f620a4c1610505))) (q (q (w 0xcc2d142838e0e 0x59c3be80fb011e 0x1c1c16542ab87c2 0x56414142ad82b2) (w 0xa9c10982c88507 0xc6c31542838506 0xa1a18dc4cb0682 0x101438380a903f6)) (q (w 0xa8c218808b04aa 0xd6a192c39b0f52 0x12fc21886ff031e 0x13e41ad84fa8683) (w 0x84e10c8213053a 0x92a10cc5cb0fa1 0xc5c0dc429d8fbe 0xd021a7c1950ce6))))))))) (q (q (q (q (q (q (q (q (w 0x1cec0da43418abe 0xcac1b6817d099a 0x18e425a844908ae 0x7e424f8223064a) (w 0xcc3c8823e864b 0x48c04580e904ee 0x139431c87a90222 0xe6c1a7832509a2)) (q (w 0x146429880e10572 0xe4c2c886910b32 0x88c18d8385013a 0xa2409182c68117) (w 0x1484288411184ee 0x145c15585c70152 0x121431b850b05c6 0xe1424686410c76))) (q (q (w 0x1fac30342ab8c52 0x6dc31b82e30aa6 0xc963cb86290736 0xcc05486930b25) (w 0x201c3f28451011e 0xd6e31482d1070a 0x13d40ef84d30431 0x64c16482890536)) (q (w 0x15fc0618593029a 0x16442ca82870bc2 0x181c04f86c707f2 0x1d5424f84ab055a) (w 0x122c111835b0c6e 0xc9420584e1070a 0x18a416882ab0c66 0x18cc280863b0f2e)))) (q (q (q (w 0x2ec2ff87970556 0x18dc30a85a68433 0xae41cd81b708aa 0xf1a155c7f50c52) (w 0x186c3df876f0222 0x14c428c864b0556 0x2742cc85910ad2 0x2ec1c287f50cf2)) (q (w 0x18da088c219013a 0x122c242863b0562 0xe6c17f83e509da 0x2cc40842ab8c66) (w 0xa842cd860f0b8e 0x77c0da82c502fa 0xdb4266849d03ba 0x7e425a86370656))) (q (q (w 0x88c18d834f093e 0xc6e280863a83bf 0x102c27084f303be 0x183a0efc669091e) (w 0x4bc30385ef043a 0xa1c13983f90282 0x87604e80b704be 0x18a410e81df0c35)) (q (w 0x444319840b0556 0x138410c80e1013a 0x8dc35741118176 0x13a411584490eee) (w 0x70431b8277013e 0x142c24287d90c0e 0xe1432081670292 0x7063cb86290572))))) (q (q (q (q (w 0x1fac30383f9056d 0xe6c0db863709ca 0x70431987970c52 0x8660ac828283bf) (w 0x122c1d585f90c6d 0x101409d8390846f 0x6ec11082c10bde 0x27c13b823f02d6)) (q (w 0x7421d428387f2 0xa0c3ec8123029a 0x176c31b8033090a 0x8dc31d83630562) (w 0x77c30d84e90456 0x27c3cb862905a2 0x15fc2cc851907f2 0x1b1c33785af0b2a))) (q (q (w 0x70431982190c0e 0x2cc288401d870a 0x6dc22a86370b4e 0x18a415c83850736) (w 0x72c14b41c18fea 0x1b8c3ba824b03ce 0x2dc12f87bf078e 0x70430d84e90456)) (q (w 0x15a429885190c96 0x181c1ca85990b22 0xe143fa81490a16 0x742ff809d0572) (w 0x52605d81110c7a 0xb141fc87070c0d 0x1bfc111808b03f2 0x17fc12182a30682)))) (q (q (q (w 0x18f42478669003a 0x13ec154860e8117 0x8740e0c405081a 0x18a4045861b09d2) (w 0x2740a486330556 0x44431e801d0bfe 0x1e5c2ff401d8176 0xe6c00e83c30f3a)) (q (w 0x22e2568644803b 0x2ee0c582eb09fd 0x446115825b0f19 0x6f20a4c28b0ad9) (w 0x11120dec26d0396 0x2cc40a41cb87c2 0x79e348802083bf 0x5cc008823d0aaa))) (q (q (w 0xe920fcc25d0456 0x172402342198d9e 0x16c400881af0042 0x9740c2822b02e6) (w 0x11e05f80ba8023 0x2ee0c182e509fd 0x79a10ec3650a45 0x113c2de85b30a8e)) (q (w 0x79e115844902e6 0x80a11bc2690c25 0x6360c681b10a7a 0x22e20882950115) (w 0x9b612986db039d 0x22a141c1f70961 0x60c10c408b817a 0x8ac045428b817e)))))) (q (q (q (q (q (w 0x19bc1b487388117 0x19dc0dc4297881a 0x150c2e280208557 0xac611581730aca) (w 0x146433f844b0481 0x199a15bc5a50b3a 0x32407d42c18562 0xfc09f872685d7)) (q (w 0x177c2b086b8864b 0x6a146c28d02fe 0x111a00dc5410b3a 0x19621adc3e102b6) (w 0x17a21b2c55d0d1e 0x15142ed436d89ca 0x1ae03583448723 0x1afa05dc0bf0175))) (q (q (w 0x13a411943a588e2 0x44627181108467 0x1f320e4c1c908a5 0xf143d0441188fa) (w 0x10de2738666878b 0x1ff2225c25d0b61 0xf0c3bd444f89ce 0x114e27284a288a3)) (q (w 0x64a22ac3cf0fa5 0xefc2fd4193829a 0xd3e243834e88af 0x16aa109c2230425) (w 0x138404544878162 0xac612e82b08117 0x1e2139c3c304e5 0x11c40f3407988e2)))) (q (q (q (w 0x866274821883cf 0x82145c4e90515 0x97421b402182e6 0x8612e8020886f) (w 0x1372063c4e9018d 0xf9c1fd449d808a 0xfee23c801c87cf 0x128e09f804101e1)) (q (w 0x8634885430041 0x1162255c25b0115 0x146c29444598b92 0x3f400c831e895b) (w 0xa601483208033 0x13a43ae84d909fd 0xddc34d4321816e 0x1f6c08d4377830a))) (q (q (w 0x12d612e828d0bbe 0x180a1c8c3910361 0xdac3c544bb813e 0x132e0ca853a86d7) (w 0x162a269c15b09e1 0x1376140824102ee 0x7fa27ac6810ae9 0x8b411e41ff84f2)) (q (w 0x63628c8547031a 0x1214401802f0ce5 0xd9c188852c84f3 0x1e4a188c4a30082) (w 0x34c00481c302f2 0x46c26e40d381ae 0x5e61c587c881af 0x9020e1c0bf0de9))))) (q (q (q (q (w 0xcc04781b10d4e 0x1eda1b3c0fb01ee 0x12e4149438b8d02 0xa4e224817300f2) (w 0xa4a251c25d0c25 0x79e0c281e70982 0x13fc12584d708b1 0xc8619084db0527)) (q (w 0x1a441d181990b69 0xc820ccc2e30c96 0xc860c282e3016e 0xc821bbc29506ed) (w 0x6e2190c3c909d2 0x11dc1904225844a 0x151c0c2800c8643 0x11ec25181e6801b))) (q (q (w 0x43a180d683cf 0xb741cf829c88b3 0x78610781e0853b 0xee2107c7070589) (w 0x136c345439f87ba 0x5cc23e82d1097a 0x13761ec84ec8983 0x122425844ff8906)) (q (w 0x13dc159835908b6 0x13b41d9878709f6 0x1102159c3d5083a 0x88c10744b182c2) (w 0x5fc3ea420f831e 0x19619d80648a2f 0x12a41d7862505f1 0xbe6232846704ae)))) (q (q (q (w 0xf041c2868f0d69 0x5c416986848677 0x69e0f981a682e3 0xeca169c78705f5) (w 0xb4439144a985de 0x106c1e984a88a37 0x14f60c081ae8953 0x18022a9c351065d)) (q (w 0x11cc3e2455f8836 0xe7e3a7839e8ac3 0x179a2b6c3e1020d 0x123438a457582b2) (w 0x12143c9458b87c2 0x168e34f863c8b1b 0x169e26084d70d69 0xc2a2d5c4890e01))) (q (q (w 0xd261a485b185c2 0xbea2dac0930fb9 0x23c07e45c786a2 0x177e04e85a68b97) (w 0x8ac2aa80210ab5 0x177e1e785de8043 0x5cc2ef86830dc5 0x5560aa87188bd3)) (q (w 0xeca2fcc33f0881 0x7dc25945fb87aa 0xea0fbc46708c6 0x8bc1168203006a) (w 0x5cc3db86c3035e 0x80e02287c28077 0x66a116c22b0efd 0x1bdc35a419b8906))))))) (q (q (q (q (q (q (w 0x118e1e08385093a 0x1e1a101c2690405 0x27c34a449d8836 0x12ce33786810ef2) (w 0x19bc324866b071d 0x7540ee84c88c03 0x61412641dd837e 0x85610a8706849b)) (q (w 0x13a40c282e30525 0x62c25680ee8527 0x76c14d40ef806e 0x5440f582210592) (w 0xa6e022872e83b7 0xb8e0b984490979 0x232256c415076d 0x49c159408d8146))) (q (q (w 0x1c34093c41d07aa 0x132624d880e8567 0x192c0f4845d0745 0x75c27c41e9816e) (w 0xe8e2b6858a83af 0x111222ec0a30fd9 0x106c24e85fb0b8e 0xbc419e449d87aa)) (q (w 0xf4c20e83b305de 0xb9e173830e85df 0x10ea19ec2210d6d 0x15f42d7831301ca) (w 0x5642ea82ac81cb 0xf4e1ec86688627 0x51c36582170e0d 0x85422f458b8da2)))) (q (q (q (w 0xf7c38942158b86 0xd2e169834a8b87 0x143a1dac5530769 0x10aa01bc03d006e) (w 0x754265442b86a2 0x1006196840083ab 0x1d62265c37f0f09 0x19243d2851b0672)) (q (w 0xb3e16786f88673 0x1d2a2a9c7510e49 0x171e1ab83b90632 0x12a112c0590449) (w 0x12e24283e307ba 0xdae1b58419065d 0x2ae05580af0a1d 0x1b4a2eac4d70979))) (q (q (w 0x35633d80d50fae 0x19ec3cc82fb0771 0x1960e880648c07 0xc820bcc4e902f1) (w 0x36435841d184c6 0x89624582248643 0x9f20e1c4e90385 0x98c2f4427d84ca)) (q (w 0x177e13485de8bd3 0x372101c3cf0405 0xf2c16740dd819a 0x18461e187f8859f) (w 0x1f1a146c25d0519 0x6840f3461584ba 0xa6e23b829a83cf 0xb8a300c2d10c01))))) (q (q (q (q (w 0x98c23142e388e2 0xc96105832484c7 0x1c3a160c4e70581 0x11dc14944638792) (w 0x3d61ab80f48527 0x5c2006c4710019 0xf4407241718142 0x2d605a80ee81cb)) (q (w 0x42077c39d0539 0x7bc03b401189ce 0x17fa03bc08100fa 0x88c0da407d813a) (w 0x6d61b5843e8103 0x104a0f7c32b0805 0xff43b8429d87d2 0x107c2fc871886d7))) (q (q (w 0x324336863c873b 0x924292823a87d3 0x8243a344138456 0x19641ca83f107ea) (w 0xe141cd86290f3a 0xfd60d4863a8413 0x121c1e786290a06 0x10fe271841f0c1e)) (q (w 0x18ec1be87ff0879 0xb7417886370e06 0x161c1ea83b30952 0x159434085c5078e) (w 0xedc05481110ac6 0xf1a21fc3d5087e 0x158c3ff86810b0e 0xdf4273843d0492)))) (q (q (q (w 0xa243a080a90c6e 0x13ec2cf84a905e2 0x18f420e83b309ee 0xf541158261087e) (w 0x1a3c26786b484c3 0xf1c2b1855d045a 0x2a404e8455079e 0x107427d859f0512)) (q (w 0x191a21fc62907aa 0x13f409184e70512 0xbd41ac84450c6e 0x1fc217ac41d06a2) (w 0x17bc0af84410e36 0xeac31d84790622 0x2741e782f505f6 0x1e1c12d843f0b0e))) (q (q (w 0xb741ea859f0152 0xbd620e86290bf6 0x13dc276831508b5 0x10ac19786b30f0e) (w 0x107422081cb067e 0x18ea188c5ff07aa 0x82c1088613091a 0x1de43408571057e)) (q (w 0x17bc12d8587051e 0x59430386230c1e 0x48c0ad8167029e 0x84611585ff0622) (w 0x157212dc26105e9 0x184c3db803f0e66 0x11ac3b3428f8fea 0x1e3c276850b0c76)))))) (q (q (q (q (q (w 0x15fc37181730c26 0x1dd4295852d0d02 0x17bc1478629079e 0x97c11580b107aa) (w 0x1b12147c125013a 0x18a41e784fb0512 0x110422283f106fe 0x181c092828f02d2)) (q (w 0x188c12f841d07aa 0x1112147c09d04b6 0xffc0b0832f0856 0x10741ea84b107fa) (w 0xa3e12d8623051e 0x84430d812709d9 0xa3c330412787aa 0x188a108c12709e6))) (q (q (w 0xacc30d821104b6 0x8040e44127824e 0x9040f081b104de 0x1a0427a85430dde) (w 0x5cc073852b0a5a 0x1dcc30987cb007e 0x726235832b0662 0x60431482f10c6d)) (q (w 0x1bbc00f85d9035e 0x14b4340866f0a86 0xfc0b980e70a56 0xcb43b986130f96) (w 0x181c23583f10806 0x10c305401f8392 0x1dcc3148613079e 0x10f41af8351062a)))) (q (q (q (w 0x5840b485ef003e 0x38403e846b0246 0x7e1ea83b305ba 0x184c1e780450dad) (w 0xc543b986290a16 0x11141f8835f06a2 0x2a4005801f0882 0xedc3c382dd0af2)) (q (w 0xf5427687b50766 0x67200fc0e100fa 0xec431282570232 0xdcc1bc84908233) (w 0x150c29e86ee82c3 0x39c295852d0d02 0x11418f86288393 0x181c09281c90066))) (q (q (w 0x584223834307fe 0x18dc0e7829f038a 0x1c40d0853508d6 0x177c37b8202824b) (w 0x2c09285c30c52 0xee436980db0012 0x183c0d081730232 0x105420d832f083e)) (q (w 0x36e29a83d509da 0x17bc31181690531 0x1d9c133861b04ee 0x160425e86e3047e) (w 0x16f42dd84db0a32 0x27422482750ec6 0x4543b34125879e 0x14ac3ba41158082))))) (q (q (q (q (w 0x181c30782670966 0x5a40af81530c46 0x27409181150bde 0x10542f84153879e) (w 0x18b42208353088e 0x1ad41cc838507e2 0x175c01b82e682bf 0xe1c1c483490d56)) (q (w 0x1da0b0c3cf099e 0x1acc2d4832f00d2 0x127430182fb01b2 0x12540b085110c5a) (w 0x1a442bf80c30a36 0x57c2c885950c96 0x18dc22484eb00a2 0x54c1e7809d090a))) (q (q (w 0x18a4285848b0c76 0x146001846b091e 0x4d431187e90c0d 0x1442f78115027e) (w 0x122c31d850b08d6 0x123c31483cf013a 0x1d9c37980ec80a3 0xaec31140698082)) (q (w 0x8b420980eb078e 0x16642b485310a32 0x139c03485ef02be 0x54c1e7809d04be) (w 0x19ec06a800880d3 0x121424784eb093a 0xe14313851080ef 0x14403b862c81ab)))) (q (q (q (w 0x54c034861b01aa 0x5dc1e7809d09d6 0x18dc245863b024a 0x123c314850b090a) (w 0x180c39b405188d6 0x13ac33a83570c1e 0x14602880a9091e 0x18b2034c6b10c1d)) (q (w 0x11ac0288077803a 0x456235807680a3 0xbec07d84d301f1 0x4541dc83570b8e) (w 0x17fc242848f09d6 0x140c31140f980a2 0xe24043411582ce 0x1bc34b85390002))) (q (q (w 0x146c2db81d2810f 0x125c0ba806304fe 0x88413585ef010e 0x7f428186230cee) (w 0x5f40c581890026 0x181c1d98405049e 0x3f435482fb011e 0xa540058115093a)) (q (w 0x186c00484a10456 0x33c31e860f00aa 0x49c1eb80c501a2 0x123c31484eb08d6) (w 0x18dc224848b0c76 0x2a402885ff090a 0x146235807701f2 0x184c028864100f9)))))))) (q (q (q (q (q (q (q (w 0x1de028864080c7 0x21e1ea805109d9 0x142c1e780d50c5a 0x35603b85ff0c52) (w 0x17fa07cc2d30765 0x1fd406a41258c82 0x13ba06ac0630c26 0x1435e80df01a6)) (q (w 0x37e1ea844281a7 0x192c0f480ef0ea5 0x97c2cc85910ad2 0xe1430d86b50456) (w 0xf3c06f862d04f2 0x37e02887f50c52 0x3be1c283c10d69 0x35431b80df0249))) (q (q (w 0x18e309805100c6 0x18a2043c0870c25 0x35600e846f0fea 0x37e043862d0c26) (w 0x3bc2b385090b21 0x17fc03e825f0676 0x144314879d0c82 0x18b4274822b070a)) (q (w 0x18dc3cc861b0fea 0x184c031808701be 0x1e6406a863680c7 0x1dc2ff80b70c36) (w 0x18c054870d0c5a 0x1f02028c61300a2 0x18441f3406388fa 0xf2417f850b0daa)))) (q (q (q (w 0x17a40284077870a 0x12d419a8498810f 0x18042a187e30aee 0x159434086490b0a) (w 0x5cc23e822b0ac6 0x2a407b40d585a2 0x11a42e780d50222 0xb44342808f0126)) (q (w 0x183c0b8814f02e6 0x17fc11584ab0176 0x1c41c283c1010e 0x1e92043c4e900a2) (w 0x8140b785410c92 0x91426c82310a2e 0x1da05dc47d0492 0x1b5437886450666))) (q (q (w 0x159c337857f0a42 0xb7c05d85630aca 0x98c231809b0122 0x1141c2850b08fa) (w 0xef41f085ff016e 0x1c421a8291010e 0x1de17f84e900a2 0x170c02b82fd0031)) (q (w 0x33434e80ef0c52 0x174c2ae861b0d1e 0x18b4028858704fa 0xffc303809f024e) (w 0x108420b832f088e 0x67425f408787c2 0x1ce06680730a6a 0x170c32781e50c6d))))) (q (q (q (q (w 0xa1c3db879d0aaa 0x1cc30d84e90456 0x181c04f80870c46 0x68422383f107fe) (w 0x49c316805100e2 0x105c19784050152 0x1ce1f084ed0842 0xa242a1818704a5)) (q (w 0x4a42ac855b0c36 0x27c105858704fa 0x59c30385ef0c46 0x1c4091815b02ca) (w 0x148c2a2858e810f 0x1e7428585e30bde 0x1e8c1bc837b0c52 0x11ac043807306be))) (q (q (w 0x105c19784ed02e6 0xf8402880710842 0x1a12039c1270c5a 0x27c048c4c109b2) (w 0x18a43ce850b0c0e 0x1d04197848306d6 0x11041aa84c5067e 0x18b41c280710396)) (q (w 0x1440b984ed024e 0x26e1f084fb09ee 0x26c0a780870c1d 0x144276817308d6) (w 0x26e093862d07c2 0x26c21280730c1d 0x5cc235808680e7 0x1440a7860f09da)))) (q (q (q (w 0x2ee1f081270c5a 0x186c10683a30c75 0x1c42c385d306ce 0xf8407b808f00a2) (w 0x6a402d81d6819b 0x1a3c32b82090512 0x15542ae864f0c96 0x186c274822b047a)) (q (w 0x20c06686230f5a 0x1c40d08607014e 0x40407d81270c5a 0x13b4235805102e6) (w 0xf8405d80f7011e 0x1a94031408380e6 0xdec31485e301de 0xffc1ad831d06de))) (q (q (w 0x108420b832f0106 0x3ec04d808f0066 0x14403884ed01ee 0x1cc093862d07c2) (w 0xeac31d40638176 0x183c212809a80e7 0x324358406380c6 0x142c11586848107)) (q (w 0x1514286409b82e6 0x11fc021850b0b1e 0xdec31d85e30bde 0x1e74028807106f2) (w 0x71a05dc3d70c52 0x17bc1f880cd8086 0x11ac197837106a6 0x1e8c31484ed0176)))))) (q (q (q (q (q (w 0x18b40a783e100a2 0x17ba05dc35f07ae 0x18a41af8051019a 0x27c1b2823a819b) (w 0x3340f582770456 0x1dc276862308d6 0x18f402880710c52 0x181c1eb862d00c6)) (q (w 0x106422083f106d6 0x1de0a783e10176 0x170c2f1844b0c6d 0x14403b837d06fe) (w 0x1d203bc0630c7a 0x7d408f84f100f6 0x186c06487ef05d6 0x10641b583ed00ee))) (q (q (w 0x53c1f080bb065a 0x188c2c3836680eb 0xe8c04181730bc6 0xffc02880710192) (w 0x72c20c8423065e 0x11ac0a78075088e 0x18da03bc3e109da 0x18f402885c303f2)) (q (w 0x4043a4407b80c6 0xa1c05480f70cbe 0x68404f807b0f3a 0xf5c31684e100a2) (w 0xfc420280630c7a 0x108c19783ff0c0e 0x1d422381cb0832 0x1dc30d83e1029e)))) (q (q (q (w 0x5cc04d818c80ef 0x18dc17284810c76 0x197c1b683a10066 0x16642c880a90c96) (w 0x1c404f8659050e 0x18c31e84e100a2 0xffc30383f1080a 0x13b4235862d070a)) (q (w 0xcbc1eb879d0c52 0x111c0e584190846 0x1ee1f0814f00ea 0x170c02d87450031) (w 0x111c03b804900f6 0x53c1eb80750396 0x3fc0e5401987c2 0xf840b2837f00b6))) (q (q (w 0xe2c29b40498b86 0xa7c0e2806f0302 0x94c14485030c46 0x1e4068817d022e) (w 0x16241bb86070c36 0x24054808f0016 0x1c404480fb01fa 0x137c1f080190c1e)) (q (w 0x18c31e863b0942 0x178c2f785c30c6e 0x45402881a90092 0x6a4031863d0c76) (w 0x2a41bb854a8093 0x1c001811501f6 0x18f41f080710092 0x18dc00c860f00c6))))) (q (q (q (q (w 0x1440d4863b0b86 0x2f42a9862c8007 0x12631b83770152 0x111c1f581ef0865) (w 0x18b404383e10396 0x1a74369845d02e6 0x13400480490c36 0xc02b831d0632)) (q (w 0x1c42e181a90c76 0x183c031863d00a2 0xf84276846b0032 0x5cc28580908007) (w 0x1c4316879d070a 0x126001862900a2 0xfc42ae84d7072d 0x8ac22387b7097a))) (q (q (w 0xcbc30d850b06f6 0x157c256810f02e6 0x59407b808f0092 0x684002800700c2) (w 0x13b4235805100e2 0x402002c00307c2 0x1204004863b022a 0x18f42e383b905ee)) (q (w 0x141f084ed00c6 0x183c045861a800b 0x1240438226800f 0x144002862d02e6) (w 0x13b423580190c1e 0x15b431b400587c2 0x5cc0d8835d0bc6 0x169434e8547009e)))) (q (q (q (w 0x1e7427085e5000e 0x144038862d022e 0x11ac00c80630c7a 0xc31483e109da) (w 0x1e00280a90066 0x150c026c5e30361 0x92431b85650902 0x138c14a822b0dda)) (q (w 0x2430d850b009e 0x1c06280d102e6 0xcc00280a9004e 0x18c31e805100e2) (w 0x13b423580190c1e 0x1532001c00307c2 0x3ec07e80a9011e 0x18dc240863b022a))) (q (q (w 0x138c14a822b0582 0x6840b9810f0c36 0x18c31e805100e2 0xf8427680190c1e) (w 0x21c2e540058006 0x1431681730092 0x144276846b0006 0xe00c860f07c2)) (q (w 0xe9c16a834d0539 0x121c34381110c8a 0xf0c327864b0d1e 0x15742748385016e) (w 0x984371862d0aaa 0x14421a817300fa 0x18a2002c0030bfe 0x17fc00280078bd2))))))) (q (q (q (q (q (w 0xed2002c0510006 0x197420f8155073a 0x2a405884ad0c1e 0xa6a00cc623086a) (w 0x92c2b2854302e6 0x18b41ea822b0032 0xc2ff807103a2 0x1440c284e7000a)) (q (w 0x8ac158824a8033 0x1440c284e700e2 0x12b43d18154804f 0x2dc058862d0c1e) (w 0x18a41ef80270152 0x188c00185ff0032 0xf0c3fd4005800a 0xb743168555070a))) (q (q (w 0x5cc0cd87890dc6 0x1440d083df05e6 0x18dc12180030bfe 0x17fc0288007000a) (w 0x13641c140058006 0x5cc2ef84c10b32 0x1b7a003c3cf013a 0x1a00cc66f0c92)) (q (w 0x17fc028862900e2 0x1261fa80278006 0x1a2a027c3c303bd 0x90202bc68509b2) (w 0x1c9c2a08681057a 0xb3419380330362 0x5cc1c283c300ae 0x6d2030c20d08f6)))) (q (q (q (w 0xe4c24983f100d6 0xb341ef866f09ea 0x12423d817300ae 0x9c1bf805100e2) (w 0xcc07181aa80c7 0x18c2a0859d0362 0x4dc09686070c1e 0xe1402b82cd0246)) (q (w 0x120c31b84e5041a 0xc942f7837f00c2 0x1241e1817308f6 0x1c400185ff07be) (w 0x183a031c02700a2 0x140c027863d0996 0x17fc02880710a56 0x12401383df0006))) (q (q (w 0x6042528078809f 0x13c340828101ae 0x15c16b822f0002 0x120c31b84e5070a) (w 0xc942f7837f00c2 0x1c9c01a802707be 0x12423d820d00c6 0x17fc1e1817300e2)) (q (w 0x13a01ac0510006 0x17bc01a86ef0d02 0xc2ff83c3064a 0x1c4024847b02e6) (w 0x178438b403580a2 0xa8429f863d022e 0x9b401d82890546 0x125c26a82770302))))) (q (q (q (q (w 0x1a0427a87b70482 0x13940b9847b0342 0x1a201dc62d0c6e 0x153a027c0a90166) (w 0x13c1bf81690d12 0x15042ce81e10bde 0x188c2e186370076 0xf0c02b82d7006a)) (q (w 0xc2ff8071070a 0x9c1ef80050c36 0x5cc024847b0c5a 0x6fc08c403580a2) (w 0x7da01dc3b90ad6 0x9c24182f10952 0x1860938049096e 0xfc0f086e501cd))) (q (q (w 0x36c02981230bde 0xcbc054871f0762 0x13b420a841b0076 0x140c311801f02e6) (w 0x18f4030863708ea 0x1c40d08035024e 0x186c00185ff00a2 0x12401383df000a)) (q (w 0x14001807c800b 0x160a085ee8007 0x140439f83410c79 0x7e31d80030c66) (w 0x153c31483d30c59 0xd3c17c402788de 0x1c143164035832a 0x16ac1e986b10bfe)))) (q (q (q (w 0x11bc01386290152 0x13b411180350c6e 0x7740bd402788d6 0x88c25f8081002a) (w 0x3a40ee87a6802b 0x179c1078123053e 0x16941fc85310c0e 0x18f42058027050e)) (q (w 0x1f41de80030c66 0xf64316804f09ca 0x11bc31485ab0bfe 0x13b401a80150c6e) (w 0x9e235801f0446 0x83c20287f70c0d 0x5401382a309f6 0x1f431684e5009e))) (w 0x18a42d583d90bfe 0xef401a863708de 0x11ac00f84ed0446 0xfc0030c66)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222652312633348),(1,225),(2,79171347030041),(3,40135932846105),(6,15976492713127677714473),(8,21103604058721730042939936438568927236),(9,792726454291046533),(10,72846340956965638457598118),(12,15385052980218423443476),(13,69122249362666984037601406715074740231),(14,11342250071),(15,106115154387049),(16,169881459154985),(18,128450951049373550557331463),(20,70125372288515545213755527),(21,7969961814377993674887),(24,131404995559591),(26,72846340961482432224559273),(27,1787969185918369801),(35,255042247670922653255986462727),(37,1040450822276956313),(38,732933044119252698869438644232),(39,869295339235123223),(42,92919001399433),(43,31435318306269888021561364),(46,1085478022457639057),(50,1207024624592855044),(57,17114652784),(62,1245205),(63,72845455238512379174199438),(66,1387139474911297541),(68,972865490711109768),(70,707149814161391763),(82,6235720159176139391109),(85,1787946096174227460),(90,19608202243916197124102777795615334407),(96,869298643274031261),(97,3481957),(99,3813849396033160534623430702349225468627140612),(105,4706091021029104417552505985089669),(110,7969961814378463568007),(114,69121965391603185937408012434232778777),(119,186922815791124),(122,569517707998534876020811677844),(124,8486502191785355886792),(128,972865490711134341),(131,16175128792),(137,544759509646406076895413289100),(141,222105711386670),(142,127006949040225),(144,631421964071222995437049077910),(164,1819489987813892140),(165,108203214796074095909396553),(182,846786653429897554816791928851),(184,26599393626343492689403909),(188,12617996333166656675859),(200,15571017881),(201,869298093518217369),(204,124828342847463884556263497),(210,87421443301508),(211,106114617499808),(219,1040449175090028713),(222,2361467001749538906140),(224,1148524014361894999),(225,93694961005834405560000519),(230,110025384171172074539810884),(232,3800421132487614603289),(234,9408879909722987503781),(235,77077876306887183435038864),(237,869287647889318033),(241,1535760462040563732),(243,531486885349351465),(244,8377209640305302768533059932708889),(246,1967611635297661163630850262376468),(248,1144046262788145329),(253,10470227989),(255,1819489987679625257),(259,15033425985),(263,72844901930778405520072861),(265,1148544361770131625),(266,869295344135151761),(268,1906764406487333341657515841339414),(270,812120101421584147895967621137),(274,1085460430070161553),(276,103064763441275221303656456),(281,11437373169657520111635),(283,11274756121),(294,93696104915636708129972246),(313,292182262238096376660257587220),(314,1603338648861311012),(316,8523359642337515217047),(320,1387144423116480532),(321,1080995317645164711),(322,77077913376017366998450333),(323,35666780080896968117895188),(325,1906764406487333341657515841363975),(326,4353940543891166322729),(329,2089306092919866334079714331009046),(331,6916581478613943833437058046877713),(335,106115691372716),(338,1085473625686335648),(341,8560158547195238596744),(342,869291496783978649),(343,140202632118431),(344,170980970782761),(347,12654939360908164923412),(359,1531277205123473481),(365,9408924972660920205478),(369,3800335554748510183444),(372,127558852329543),(374,30830929165428868883472390),(375,1148549861476065481),(380,72846340961482433365467302),(393,1148524019664003225),(397,16107167841),(400,118210453495967),(404,224306412503116),(411,436900296380293126),(412,69288281167687010489379809787074166857),(414,8560158537849054044293),(416,1148549859328319657),(419,11437512786193770922015),(421,631418941461512557183219908808),(423,8523373153686153199785),(427,118761685901462),(448,17046446145),(453,1878031834294853652),(456,153824911779821020458324547491185597644808),(463,8523364136589280329825),(466,195719982514217),(468,227807566622059739684645552148),(469,17114734823),(477,8191327264457341788313),(482,99135754568063921825587268),(489,14430052521),(500,100615985504382),(503,8560158541147924627616),(509,92916316561481),(512,123160135065804),(520,195719982555177),(521,6288309606532791911637976541741076),(535,1148550410023714975),(536,140202632290487),(539,1396172513494884393),(550,267426484172910318936398544964),(551,108203030288100962167349295),(552,28412966746644428917776404),(553,1022569908321500267456127115302),(555,3800466180031243804745),(556,422001312349050552263911304533411333455876),(559,869298094457749649),(560,77076990863171646383259801),(564,27447697414),(579,4353827953900481929241),(593,11274756151),(602,6003885430684718550825935592112132),(605,100066027552789),(607,140200686051494),(608,3615958195350213566484),(609,17114579007),(611,905316444572688532),(612,8892375591354986004653),(622,15571017929),(639,15503909065),(645,1638469),(647,218254266122244),(649,224851335888900),(650,147890354372684),(652,3547445),(653,1603340847951962185),(654,4132561614353581309996),(655,7969754636150751019143),(659,13134590744420275560516),(663,3514649),(664,3547417),(665,3547421),(669,140200014872742),(673,3481897),(675,3547433),(676,123322977823560946099568718),(680,140200551833630),(683,2810165),(688,812122821726039217393512292420),(692,3547447),(693,106115154411670),(695,99135754568056224505602065),(697,16175005897),(698,1085473625350578329),(703,3481929),(704,3514697),(708,7969898751339095335045),(709,132504104460445),(710,1040432130579267720),(713,100066162040855),(715,1540300898059345990),(717,13208400242012188368934),(721,132506655113342),(723,12544182327025636548628),(725,16174882969),(726,103668968123693699798007840),(728,812120101642945080629511397444),(730,26642391046),(732,103366958043230825345597513),(735,12214280233),(738,3481959),(739,8597218685024631701641),(740,2941239),(744,140200014872726),(746,31435133775772158670438420),(747,373841655125557252),(749,812122821762973238486863740936),(750,227807566105550905620778106900),(753,131951059410985),(755,1085473625350602909),(763,900803494868099096),(768,15385052982418453635108),(773,17281748995341499459303909360840900616),(778,3837193013549020291080),(782,84628054252200188509888531),(786,13356163207),(789,8892402610751847866504),(791,227807566105550905620778090504),(799,4685869341728152215577),(801,84122438606985),(802,12618104422856315822102),(803,35666558584841949149339670),(804,3416421),(805,3383639),(807,3383607),(808,3578974625862586146824),(810,12617996333166656643094),(811,11437373172956122243103),(816,118210453028894),(817,140202162528415),(820,14497161385),(823,3416405),(824,103064505213886385210654752),(825,1044962120432017577),(830,1148524019664019609),(832,3416373),(834,26599393603825494552510484),(838,1787959290313760772),(839,3514709),(840,3383655),(842,1531272256381411348),(844,1085473625820438688),(848,13422567513),(849,900819987542515766),(853,217709342736460),(854,1387141674337493028),(858,1531272257321115668),(861,1531277205727543364),(867,1531277205526167581),(868,1603335348313161769),(869,1085473625686147231),(870,12617996333166656798775),(872,106114684543133),(874,1531274456747098185),(876,108202698242201285109932073),(880,109963377156150),(881,169328481959961),(883,1148536666665377993),(884,2531609),(885,1387141674337452073),(893,84628054252200188107096069),(894,12885942369),(895,140203706032311),(899,106115557081245),(901,1148524020469334175),(904,8486475169635688054937),(905,15503917257),(910,130857387237473),(911,118209782145156),(912,122609975935006),(914,8486475169636828758163),(915,17281748935912820717339926705188536328),(916,767558489734897463723427094553),(917,109960827248721),(918,17281748995341499385625023305551626248),(920,13208364209916567019558),(922,140202162446495),(926,16106922049),(927,16107700321),(934,841826430791996211116215140358),(938,130857454854241),(943,1148539963723473053),(944,140202632208556),(946,118210252169375),(947,812122821762932697843544301585),(949,1531277205794529300),(956,1387144423116521501),(960,140202632405191),(961,7969862720892540469396),(964,1040449724912943272),(967,16175005865),(970,7969898751338826875015),(971,13490266265),(972,127005875314838),(973,905316444572688534),(975,224306882388046),(982,140200686051478),(983,869299194304897177),(984,1387212592434675732),(987,1387139474911469588),(988,12618104422856248205334),(990,1783478785128718412),(1008,99139628415845147576139784),(1026,65288229979349151573491846),(1028,140200014692382),(1029,100615985488004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2303723,get4 s2303723 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2303723 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1014206855109f5 0x2a40598808804f 0x99c272802704e6 0x17fc03e862d0286) (w 0x11bc31485ab07b2 0xee00186330f1e 0x18f4024c003040d 0x14e31b803b00a3)) (q (w 0x18630386d10c1d 0x1ca031c4a70ea9 0x18da034c61308f6 0x1a6309806908e2) (w 0x11ec31d405180a2 0x11ec309406b8b56 0x48c13b82a480df 0x13c3228273056e))) (q (q (w 0x1f4134806f0c76 0x11f4314806b0bfe 0xefc30d80510c46 0x18f420584e10c26) (w 0x146001863300d2 0x8ac32285570f6d 0x17fc03e84a3016e 0x102c27083bf0b56)) (q (w 0xc31980690c7a 0x184c23e862900a2 0x146309847b0c76 0x1a600185010c65) (w 0x146407681a30dc5 0x191410c85a50a62 0x13a41c280b7013a 0x5cc309406b8456)))) (q (q (q (w 0xaa432b860e80df 0x188c0ac82c70512 0x2840498607096a 0x8e411e86c704ee) (w 0x15a42a385190cde 0xe1427485a50b3a 0x128c03585ff0456 0xc31983bf0c26)) (q (w 0x188a038c63d00de 0x9dc25a80738e16 0xcc30a40758c7a 0x1cfc18980f303fa) (w 0x2a431e84b700ea 0xa3408d4077828a 0x1a0411c827700e6 0x40a280770a82))) (q (q (w 0x23c04f80a10c0e 0x132039c63d0456 0xc8c2a1803300b6 0x142c2ad848307c6) (w 0x1cc342823d059a 0xb742c984b70456 0x1c4366864502f2 0xa2c03585ff00de)) (q (w 0xc31983bf070a 0x13a412180510c26 0x13631b822b0946 0x1cc3cf86d5018d) (w 0x193c32581c308d2 0x1d42a0853f0cde 0x2840498607028a 0x1bac3db85ff013e))))) (q (q (q (q (w 0x1441df83850dc6 0x102411584a309d2 0xc319840d0c1e 0x16e309804d02e6) (w 0x1c636a83370b4d 0xb5428982ed02d9 0xe14234868505ae 0x1c42a4822b09d2)) (q (w 0x1a04325868f0036 0x5cc02d85550aba 0x1a40268409080e 0xc31983bf070a) (w 0x128c27480510c26 0x28400880728037 0x8ac0c282b10496 0x8411e40118bfe))) (q (q (w 0x2dc2c98011009b 0x14415882330496 0x184c0c284e90486 0xefc11584a3008e) (w 0x6c1c280030c66 0x114c16787bc8023 0xe142a0853f0cde 0x83433e862280b7)) (q (w 0x143c02d81ad03fa 0x17fc31e80b90b26 0x744280829302e2 0x61412180510022) (w 0x128c00d80470c26 0xc31983bf0456 0x188a008c06f070a 0xac4309401b83fe)))) (q (q (q (w 0x188c13d814880b7 0x3ca038c2770d96 0x156c2a181af0066 0x40a280710d5a) (w 0x23c04f80a10c0e 0x164c2ff804d00e3 0x10dc12580a9016e 0x13a4121805100b6)) (q (w 0x184c0c280110c76 0xefc11584a3008e 0x1bc1c280030c66 0x11c1588232808f) (w 0x11e2518613030a 0x102c16e82db0c79 0x8cc0bc83a702fa 0x8f42aa864f0c96))) (q (q (w 0xefc1c280b90126 0x8ac27480030c66 0x102c2d1404d8902 0x16e0018633080a) (w 0x1be32582e90d99 0x18cc1df823d0aaa 0x16c240822b0006 0xefc03740738c6e)) (q (w 0x16c24080030c66 0x46c365862280df 0x1bc2aa823904ee 0x8ac1218593028a) (w 0x1ebc311406f82fa 0x8e414482770236 0x16942b485190492 0x181c000806f0c8a)))))) (q (q (q (q (q (w 0x1cc03e809f0142 0xefc0be818302fe 0x8ac27480030c66 0x1be31b804d00b6) (w 0x6b413b86cb0035 0x159434085430472 0x412381450ac6 0x27c05080710c0e)) (q (w 0xf8c19140018456 0x6bc01983030c52 0x47432585430d9a 0x1cc16685550ab6) (w 0x164c0008685047a 0x13403782190152 0x1204274824300a2 0x17fc11583850516))) (q (q (w 0x11c31b805b00d6 0x184c25180110c76 0x5cc0018633077e 0xa5c36340018c26) (w 0x181c30785ef07f2 0x48c0ac814d02c6 0xc31983bf070a 0x6e15181d68023)) (q (w 0x5cc11f80270ca9 0x164405485190c96 0x1b1c04f87ad0b32 0x9dc00d82150c0e) (w 0xefc1c28011058e 0x18ec30980030c66 0x46000861b0546 0x13c023c2690751)))) (q (q (q (w 0x181c0fd83f90272 0xefc1c2801b042a 0x186c30980030c66 0x6e00885ff0002) (w 0x2cc1fc8097008d 0x5440ae860f0c0e 0xc31983bf070a 0x13609185ff0c26)) (q (w 0x9a404e81730e4d 0x1342f785e3007e 0x442ff801b0246 0x184c0018633077e) (w 0x18f2008c62300a2 0xfe31d801b8a02 0x4600880030c66 0x13640b187b108bd))) (q (q (w 0x874364809f0bde 0x14642bf80c302e6 0xfe436a85990b2a 0x15d4314850b0c0e) (w 0x18cc1df83850b56 0x4402886130006 0x13631180010c36 0xe4c134817303c5)) (q (w 0x181c0fd827707f2 0x16e2ff85e7054a 0x1edc307840d0ca9 0x181c340864b028e) (w 0x3ac1fc852b0a52 0x9a404e804f008e 0x13402d81230bfe 0x430d86230022))))) (q (q (q (q (w 0xc31983bf0c26 0xe2c2954011870a 0xefc13980eb09a2 0x13e2023c0030c66) (w 0x10a427d404d856a 0xc4014819c80b7 0x5cc02b82cd04b2 0xcbc1ba861304ca)) (q (w 0x18c02684af00b6 0xa624482b5085e 0x2a4059860f0702 0x17fc03e8143008e) (w 0xc31983bf070a 0x994000861b00a2 0xc62d586130022 0xea416c83f10689))) (q (q (w 0x126c054880b03b2 0x50c01483750992 0x17fc03e842f065e 0xfa415a876100b6) (w 0x1034205860f0c7a 0xe142448031080a 0x1440018633077e 0x4413280010c36)) (q (w 0x141400840298c26 0x16ca018c0030c66 0x18dc20880270332 0xefc018863d0756) (w 0x186c30980030c66 0x1cfc01486290002 0xc31980110572 0x18a2008c01d0003)))) (q (q (q (w 0x9e2ff879708f2 0x42014c0891009 0xce2013c001004e 0xfcc2bd859d078a) (w 0x115c0cc85b908de 0x6dc28586370892 0x18cc1df83850736 0xc631480010006)) (q (w 0x16bc2cb83050875 0xefc2c8866f0c96 0x16b42cb40478816 0x11c1c78301060e) (w 0x11e20583bf070a 0x8fc019838d0619 0xfbc0d3816b0556 0xb2c156827704e2))) (q (q (w 0x141431182230d32 0x169428c83f90c0e 0x92026c5a10afe 0x1b4234817d017e) (w 0x1fc1948395044a 0xd8418483070e56 0xefc1c2804d06be 0x11c1fb83f30916)) (q (w 0xc430d822b0022 0x42d586290816 0x18cc2ff80270c76 0x167433785a10006) (w 0xb7c180874c804b 0x1674337802505ca 0xfdc1f983bf070a 0x16ac3148011008e))))))) (q (q (q (q (q (q (w 0x18cc2ff80270c76 0x41404640258006 0x29402581970012 0x16e405485930c6e) (w 0xfe430380250c8a 0x102c0188011008e 0x18cc1df838509c2 0x18a424584ed0006)) (q (w 0x9c31d80010b56 0x11bc00e40258bfe 0x18f41d580318c6e 0x17fc2d58629004a) (w 0x96013863b0002 0x16ac1d580310c51 0x9c31d80010bfe 0x181c0ac86fc804f))) (q (q (w 0x18cc314804707f2 0x18f400887970006 0x17fc0008025004e 0x188c11085ee8023) (w 0x183c0dc81330262 0x162401481a5005a 0x17ba012c05f0246 0x4ec00b8623067a)) (q (w 0x9430380a7027a 0xf8c263879b0112 0x5e091805f091e 0x18dc28583630ac1) (w 0xefc24584850c76 0x18a400080030c66 0x940ed81ba804b 0x17bc2bf80590442)))) (q (q (q (w 0x4ec31185950c1e 0xe1409e86c70256 0x17fc0088017077e 0x9e00186330002) (w 0x18ea014c0c10325 0x17fc00b862907f6 0xc600186330002 0x18f41d5846f0c6d)) (q (w 0x5c314801d0092 0xc31980010bfe 0x17ba00bc0110062 0x183c0d38131044a) (w 0x188c1118029055a 0xc3198031002e 0x4409180010bfe 0x3ba008c0270c0e))) (q (q (w 0x94314857d0cde 0x18ea00bc001091e 0x15a4209402580d2 0x7a409185a50aaa) (w 0x13a404e84510f72 0x18ca013c25f016e 0x182014c0030382 0x9c09c812f0426)) (q (w 0x186c12f802908a2 0xefc012863d0682 0x5c00080030c66 0x18cc39f8011013a) (w 0xeac31b40258006 0xefc0f640278076 0xc60a18267013a 0x9cc054879900a5))))) (q (q (q (q (w 0x9c31e84e10816 0x99c0a180310c36 0x40018633003a 0x760128011013a) (w 0x127c07480330c55 0x83c2cd8123053e 0x181c29885c50bce 0x1ee41fc85a50b42)) (q (w 0x7c31983bf050e 0x139400a817d009e 0xf94111834f0c6e 0x27400b802509da) (w 0xc000801d0c46 0x5600880e10736 0x7e20580290c79 0x188c0018633002a))) (q (q (w 0x7c3194015803a 0x7600e86230006 0x5040be805d0bdd 0x97c00e84510432) (w 0x5430d822b016e 0x5c01284ed07ca 0xe6c00880e1013a 0xc31983bf070a)) (q (w 0xf6c3ca40018002 0x8dc0034011819e 0xcac20040158342 0x761518460802f) (w 0x7e31485ab0c75 0x1eda012c0010c59 0x6ea010c22b0042 0xf6401240278442)))) (q (q (q (w 0xa6314863b0ae6 0x15ca018c1f3033d 0xc319403b87b2 0x7c40ea858c808f) (w 0x11941a78359062e 0x19a40ca84850ce6 0x9e41d784ec8093 0x12424286730f32)) (q (w 0x5401440498c36 0x1260248612809b 0x13e2ff839f0c35 0x186c02780d10bfd) (w 0x13fc00a8628809f 0x17ba024c049009e 0xcc02180fd02ae 0x12602480248087))) (q (q (w 0x13e26084d700ad 0x18ca028c15d0429 0x5ea024c0030092 0xc5c10d858d01a6) (w 0xbe43cc802f05e2 0x13b40258467006a 0x124240861b032a 0x12424084dc805f)) (q (w 0x6442ff4035804a 0xd431480150097 0x12424080250c26 0x5cc027402f805e) (w 0x9201ac2d108fa 0x15f2024c4850096 0x178a027c21d0c02 0x3141c880fd0c86)))))) (q (q (q (q (q (w 0x181c3c1804302b2 0xd428583f9011e 0x18ec314847d0d42 0x14e1ee8173020e) (w 0x27c2ed80430c0d 0x180401a857d011e 0x5cc31483cb0a16 0x11f431d84a300a6)) (q (w 0x1e2408386290c26 0x124017824307ba 0x17fc3118025008e 0x10c1d583808087) (w 0x10c023873d008e 0x941ec86288087 0x14e097863e8093 0xf437d86e90109))) (q (q (w 0x1662ea8684807b 0x16e2b3852f01d9 0x1c4a01ec0990079 0x1daa02ec2ff0092) (w 0x17e02e86290d1e 0x184c2f78485004d 0x10c01980450082 0x1942013c05d0c52)) (q (w 0x188c0b580270a16 0x17c2ae87790dc6 0xbc12f822b07f2 0x11c021809500ba) (w 0x1c38e861280bf 0x10c02e862904be 0x129c39f4007805e 0x188c282863d000e)))) (q (q (q (w 0x1cb40b58026800f 0x11e4058812f00b2 0xeac31d866106c6 0x2741e8822b09e6) (w 0xbc12f805d0c52 0x162c01f40278086 0x9c31e80530c1e 0xf44017850b000e)) (q (w 0x181c021805d0c52 0x4316804700be 0xecc3c080f8800f 0x1c24884ec804f) (w 0x113c2e48728805f 0xaba021c4e70312 0x109c1a54053885a 0x1a540424059865a))) (q (q (w 0x16c125405d85ae 0x17e21683ba80b7 0xb12030c0a30011 0x30c13a4063842e) (w 0x1600285fe80d7 0x165202ec0a100b9 0x1dac168846f00d6 0x1b6237851a80d7)) (q (w 0xc3a037c3f90c0d 0x6ec30940238046 0x1ce2e486d880e3 0x11f41e582d1009d) (w 0x3142e38088809f 0x1c94080800880eb 0xf7400380d101ba 0x13e0b9804e80ef))))) (q (q (q (q (w 0xf7400380c50e49 0x1ee067851e80f3 0x7430d85bf0041 0xf7400386370c26) (w 0x19c200ec0010c5a 0x1a84013876b080a 0xda400e848f0c52 0x181c03785ef013e)) (q (w 0x1c091815902c6 0x1a431e84ed008e 0x9e000862d07ba 0xb2407e80310025) (w 0x1ec10980550012 0x1d425b8077005e 0x1a431e84ed004e 0x1c000862d07ba))) (q (q (w 0x162404f86068027 0x441e98009003a 0x13b401380750026 0xf7400380690c7a) (w 0x32008c0010c5a 0x186c2de85b30d22 0x184c38883a50b7e 0x18ec17f878f0a16)) (q (w 0xf7431b8011003e 0x600380010c5a 0x18a008c3cd0bed 0x139c0f34013854e) (w 0x7e12e8020803b 0x2d2006c25d0019 0x122c309402189ce 0xbe10d8612804f)))) (q (q (q (w 0x184a018c2210c25 0x123c30940558446 0x1a60c7861280c7 0x67203ac1b30c25) (w 0x68424840778342 0x124c3f084cc80f7 0x1c4061803300da 0xb0c034870680ff)) (q (w 0x1a606c82a104a2 0xd2040c0070c6d 0x8c0d7403584ca 0x8e2be85410072) (w 0x3ec07b802b00c1 0xbea015c10101a2 0x1c06883b90c4a 0x13b201cc0d106ae))) (q (q (w 0x1b9c141406180c6 0xa425b86ff097e 0x13b2031c2ff000e 0x1cc21b4083804e) (w 0x9c017807080e7 0x15ac0168076805f 0x4c02a821f0a76 0x192009c2a3058a)) (q (w 0x434081800f0a2a 0x542ff400f8216 0x18f431f860e802b 0x196190860e805b) (w 0x17fa038c2d50a4d 0x186a03bc60f025e 0x1c7c12a40858aa2 0x1a60188068810f)))))))) (q (q (q (q (q (q (w 0x8f2044c1730c01 0xe2045c23b037a 0x1d94307403987ba 0x21630d863d010a) (w 0xdc046c2e10d55 0x15f430e80f10616 0xdc30540918a56 0x14742e682e10156)) (q (w 0xe540368389039a 0x19bc324805d0502 0x183c21c80910d02 0x18dc285873508de) (w 0x1a8431e8629000e 0x12dc04e83f707e6 0x113201bc2670286 0x1aac24c836105c2))) (q (q (w 0x112401e868d0b9a 0x17611586290a16 0x11bc02e84c30c8d 0x99c0a18629096e) (w 0x1a84003863709ce 0x183c3908053038a 0xdc30d84e7090e 0x1a8431e80070c6e)) (q (w 0x9c02583f707e6 0x1cf401384dd0a0a 0x3441ee802a806f 0xb8c26d80568057) (w 0x15ca025c47102e6 0x12600a86290092 0x10e418585b50119 0x16ec32485810046)))) (q (q (q (w 0x18a435083a50096 0x11c40b982650a16 0x1242d583f307ee 0x11c01b80810e7a) (w 0xa400a8082806f 0x17340e6404b896e 0x3a41ca81770156 0x14c433786490032)) (q (w 0x1042b785830afa 0xb430d80510bde 0x142c03b860f08de 0x162c03e85ff0c6e) (w 0xa4003806f07ee 0xf643118047096e 0x13cc01b804b077a 0xb601b86228033))) (q (q (w 0x48c002806900ed 0x6418d8632800b 0x13b4031807a8033 0xa8c2188255075a) (w 0x27400f404b800e 0x124025861b003f 0x14e00386370c7a 0x139c32380b10c1d)) (q (w 0xb2c30d82890246 0xef41428013058a 0x9c04180550b16 0x18f4003863700de) (w 0x15e1ec80628027 0x2bc267814b0bad 0x19bc34880e90d6a 0x160c2be857b0a62))))) (q (q (q (q (w 0x112423680410ece 0x1431480650bde 0x441fb809d0a16 0xa8c043800b00ae) (w 0x1c31b806f00a2 0x1631e80130c76 0x183a005c3d900c1 0x22a02bc7210ebe)) (q (w 0x10c04886470d02 0xd8c02b812f0162 0x142c314844908da 0x441f983f7013a) (w 0x8ac12f84e70016 0x4c31d80050c36 0x1bc31b863d0212 0x17fc003862300a6))) (q (q (w 0xc0238019006e 0x14000802c800b 0x4e1b085b0800b 0x186a00cc2290731) (w 0x1d4218817d0e62 0x10ec01884b9080a 0x30c2d785ef00da 0xcc020816b0d22)) (q (w 0x1ac2c885950cde 0x11cc28583990c5e 0xd8c003873f0c6e 0x1440078606805b) (w 0x1b4038840f046a 0x394224806b0bde 0x186c02085330186 0x16543378637010a)))) (q (q (q (w 0xb443b580190b32 0xd8c279800708f2 0x99c002862304be 0x10b41548120801f) (w 0x61402d80a900ee 0x274134822b09ce 0x5431440198246 0x1dc007802c802b)) (q (w 0xfc0028663013a 0x17fc31d873f07a2 0x183400c8608801f 0xf4439f8045025e) (w 0x139c058824c8033 0x193c31b861b0c1e 0xf4400c80f10a52 0x198c04e804504d2))) (q (q (w 0x1c00d873f0096 0x18a400785ff009a 0x439f400f808e 0xc00786330033) (w 0x3e0ab802a8007 0xa2005c00b0005 0xc02382ff0036 0x186c00f86368037)) (q (w 0x12c39f401f800e 0x742f9401f803e 0x1c2fe85f50096 0x11a00ec2ff0052) (w 0x11c39e801d003e 0x2e001800b0036 0x141c00ec0010c45 0xbbc318401f808e)))))) (q (q (q (q (w 0x2c00d801f0032 0x15fc03f40038006 0x1dac035859502d6 0x18ca005c09d05a2) (w 0x2a00cc08307aa 0x9c02a85ff08de 0x12dc01480810c46 0xc00280190022)) (q (w 0xe04005c0030092 0x146422c4019808e 0x17742cc80ad0ad2 0x274285876b007a) (w 0x50c11582670042 0x6e31480110c36 0xcc054802f0ba1 0x1ac31785dd02d6))) (q (q (w 0x18dc00d809d0a16 0x50c13380070c52 0x2c00c80150022 0x17fc02380050006) (w 0x72005c0030076 0xd1a008c0470702 0x139c0c2860f0562 0x18140078616802b)) (q (w 0x16f42e0809f001a 0x104404485ed00d6 0xf2c237804f02e6 0x4003861f0c42) (w 0xb7414480728003 0x54216805f09f6 0x20c000844908e2 0x3604083dd0022)))) (q (q (q (w 0x19c19780170225 0x33c19480090662 0x3d400986bb0196 0x55c2be868f08d2) (w 0x17ac04485bb0046 0x10440b9808f0976 0xd402786e108ee 0x16403c86a30c32)) (q (w 0x41328435000e 0x2041ee80110106 0x601c8047001a 0x2c00084890321) (w 0x1280050006 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h62 h64 h92 h122 h124
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u26 := (R (R (R Z4048 u62 62) u90 90) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u42 := (R (R (R Z4122 u62 62) u106 106) u126 126)
  have u50 := (R (R (R Z4146 u62 62) u114 114) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have good : Claims4 f s2303723 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1188,(R (R Z2376 u106 106) u126 126),Z3939⟩,⟨Z405,(R Z1524 u62 62),(R u124 Z2678 124),Z405⟩,⟨Z621,Z1821,(R u64 Z3272 64),Z621⟩,⟨Z943,Z2057,Z3658,Z943⟩⟩,⟨⟨(R u1 Z103 1),Z1225,Z2416,Z4072⟩,⟨(R u42 (R u26 Z479 26) 42),Z1585,Z2811,(R u42 (R u26 Z479 26) 42)⟩,⟨Z775,Z1867,Z3372,Z775⟩,⟨Z989,Z2191,Z3721,Z989⟩⟩,⟨⟨Z159,(R (R u26 Z1314 26) u58 58),(R Z2484 u128 128),Z159⟩,⟨Z539,Z1634,(R u64 Z2874 64),Z539⟩,⟨Z795,(R u101 Z1934 101),Z3509,Z795⟩,⟨(R u85 Z1066 85),(R u42 Z2225 42),Z3786,(R u85 Z1066 85)⟩⟩,⟨⟨Z190,Z1400,Z2639,Z190⟩,⟨Z565,Z1771,(R u57 Z3011 57),Z565⟩,⟨Z819,Z2016,Z3572,Z819⟩,⟨(R u21 Z1130 21),(R u124 Z2268 124),Z3880,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1195,Z2387,Z3965⟩,⟨(R u65 Z434 65),Z1553,(R u124 Z2690 124),(R u65 Z434 65)⟩,⟨Z671,Z1837,Z3317,Z671⟩,⟨Z954,(R u57 (R u42 Z2074 42) 57),Z3665,Z954⟩⟩,⟨⟨(R u65 Z117 65),Z1231,Z2424,(R (R Z4112 u62 62) u126 126)⟩,⟨Z512,Z1589,Z2838,Z512⟩,⟨Z780,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3432,Z780⟩,⟨Z1000,Z2195,Z3752,Z1000⟩⟩,⟨⟨Z172,Z1364,(R u57 (R u50 Z2490 50) 57),Z172⟩,⟨Z544,(R (R Z1657 u92 92) u128 128),(R Z2907 u128 128),Z544⟩,⟨Z807,(R u37 Z1959 37),Z3517,Z807⟩,⟨(R u21 Z1080 21),Z2232,Z3792,(R u21 Z1080 21)⟩⟩,⟨⟨Z286,(R u26 Z1408 26),(R Z2645 u123 123),Z286⟩,⟨Z587,Z1782,(R u57 Z3015 57),Z587⟩,⟨Z823,Z2031,Z3579,Z823⟩,⟨(R u21 Z1144 21),(R u37 Z2287 37),Z3885,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1202,Z2401,Z3980⟩,⟨(R u42 Z463 42),Z1560,(R Z2696 u114 114),(R u42 Z463 42)⟩,⟨Z718,Z1843,Z3325,Z718⟩,⟨Z969,(R u42 Z2139 42),Z3707,Z969⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1248 57),Z2429,Z4137⟩,⟨Z518,Z1596,(R Z2855 u117 117),Z518⟩,⟨Z786,Z1905,Z3439,Z786⟩,⟨Z1015,Z2214,Z3763,Z1015⟩⟩,⟨⟨Z179,(R (R Z1388 u89 89) u92 92),(R (R u50 Z2565 50) u58 58),Z179⟩,⟨Z548,(R u50 (R u42 Z1726 42) 50),(R u57 Z2922 57),Z548⟩,⟨Z811,(R u101 Z1985 101),Z3525,Z811⟩,⟨(R u21 Z1086 21),Z2241,Z3823,(R u21 Z1086 21)⟩⟩,⟨⟨Z308,(R u85 Z1475 85),(R u50 Z2651 50),Z308⟩,⟨Z591,Z1799,(R u57 Z3124 57),Z591⟩,⟨(R u26 Z897 26),Z2046,Z3615,(R u26 Z897 26)⟩,⟨(R u85 Z1159 85),Z2329,Z3918,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1219,Z2412,Z4053⟩,⟨(R u26 Z473 26),Z1580,(R (R Z2777 u53 53) u62 62),(R u26 Z473 26)⟩,⟨Z749,Z1854,Z3339,Z749⟩,⟨Z980,(R (R u42 Z2143 42) u58 58),Z3715,Z980⟩⟩,⟨⟨Z151,(R (R u26 Z1310 26) u58 58),(R u64 Z2449 64),Z4153⟩,⟨Z528,Z1606,(R u64 Z2861 64),Z528⟩,⟨Z790,(R u37 Z1913 37),Z3463,Z790⟩,⟨(R Z1040 u92 92),(R (R Z2220 u105 105) u123 123),Z3780,(R Z1040 u92 92)⟩⟩,⟨⟨Z184,(R (R Z1393 u89 89) u123 123),Z2618,Z184⟩,⟨Z557,Z1751,(R u57 Z2927 57),Z557⟩,⟨Z815,(R u101 Z1996 101),Z3566,Z815⟩,⟨(R u85 Z1105 85),(R u124 Z2257 124),Z3861,(R u85 Z1105 85)⟩⟩,⟨⟨Z378,(R u26 Z1501 26),(R u50 Z2659 50),Z378⟩,⟨(R Z615 u92 92),(R Z1813 u97 97),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z615 u92 92)⟩,⟨Z921,Z2051,Z3651,Z921⟩,⟨(R u85 Z1170 85),(R u42 Z2342 42),Z3930,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1189,(R (R Z2380 u106 106) u126 126),Z3945⟩,⟨Z406,Z1529,(R u124 Z2681 124),Z406⟩,⟨Z622,Z1822,(R u64 Z3273 64),Z622⟩,⟨Z944,Z2059,Z3660,Z944⟩⟩,⟨⟨(R u1 Z104 1),Z1226,Z2417,(R (R Z4077 u62 62) u126 126)⟩,⟨Z486,Z1586,Z2812,Z486⟩,⟨Z777,Z1868,Z3392,Z777⟩,⟨Z992,Z2192,Z3722,Z992⟩⟩,⟨⟨Z160,Z1341,(R Z2485 u128 128),Z160⟩,⟨Z541,(R Z1653 u92 92),Z2875,Z541⟩,⟨Z796,(R u101 Z1936 101),Z3512,Z796⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u42 Z2227 42),Z3787,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z261,Z1402,(R (R Z2641 u113 113) u123 123),Z261⟩,⟨Z570,Z1773,(R u57 Z3012 57),Z570⟩,⟨Z820,Z2028,Z3574,Z820⟩,⟨(R u21 Z1131 21),(R u124 Z2269 124),Z3881,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨Z35,Z1199,Z2388,Z3966⟩,⟨(R u65 Z443 65),Z1554,(R u124 Z2691 124),(R u65 Z443 65)⟩,⟨Z694,Z1839,Z3318,Z694⟩,⟨Z956,(R u57 Z2080 57),Z3666,Z956⟩⟩,⟨⟨(R u65 Z118 65),(R u57 (R u26 Z1239 26) 57),Z2425,Z4113⟩,⟨Z513,Z1591,Z2839,Z513⟩,⟨Z781,(R u101 Z1889 101),Z3433,Z781⟩,⟨Z1006,Z2201,Z3756,Z1006⟩⟩,⟨⟨Z175,Z1365,(R u50 Z2557 50),Z175⟩,⟨Z545,(R (R Z1658 u92 92) u128 128),(R Z2910 u128 128),Z545⟩,⟨Z808,(R u37 Z1961 37),Z3521,Z808⟩,⟨(R u21 Z1081 21),(R u42 Z2234 42),Z3810,(R u21 Z1081 21)⟩⟩,⟨⟨Z288,Z1447,Z2647,Z288⟩,⟨Z588,Z1785,(R u124 (R u122 Z3092 122) 124),Z588⟩,⟨Z883,Z2042,Z3602,Z883⟩,⟨(R u85 Z1156 85),(R u101 Z2304 101),Z3902,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1213,Z2406,(R (R Z4032 u62 62) u126 126)⟩,⟨(R u42 (R u26 Z469 26) 42),Z1566,Z2753,(R u42 (R u26 Z469 26) 42)⟩,⟨Z719,Z1844,Z3327,Z719⟩,⟨Z970,(R (R u42 Z2140 42) u58 58),Z3708,Z970⟩⟩,⟨⟨Z141,(R u57 Z1251 57),Z2434,(R (R Z4139 u62 62) u126 126)⟩,⟨Z519,Z1597,(R Z2856 u117 117),Z519⟩,⟨Z787,(R u37 Z1907 37),Z3458,Z787⟩,⟨(R Z1036 u92 92),(R (R Z2217 u105 105) u123 123),Z3775,(R Z1036 u92 92)⟩⟩,⟨⟨Z180,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R u50 Z2567 50) u58 58),Z180⟩,⟨Z550,(R u42 Z1727 42),(R u57 Z2923 57),Z550⟩,⟨Z812,(R u101 Z1986 101),Z3530,Z812⟩,⟨Z1102,Z2254,Z3830,Z1102⟩⟩,⟨⟨Z309,(R u85 Z1481 85),Z2653,Z309⟩,⟨(R Z612 u92 92),Z1801,Z3211,(R Z612 u92 92)⟩,⟨(R u50 (R u26 Z898 26) 50),Z2048,Z3616,(R u50 (R u26 Z898 26) 50)⟩,⟨(R u85 Z1166 85),(R u42 Z2330 42),Z3924,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1221,Z2413,(R (R Z4063 u62 62) u126 126)⟩,⟨(R u42 Z474 42),Z1582,Z2795,(R u42 Z474 42)⟩,⟨Z751,Z1862,Z3341,Z751⟩,⟨(R Z983 u81 81),Z2170,Z3716,(R Z983 u81 81)⟩⟩,⟨⟨Z155,(R (R u26 Z1311 26) u58 58),Z2457,(R (R Z4163 u62 62) u126 126)⟩,⟨Z530,Z1609,Z2862,Z530⟩,⟨Z792,(R u37 Z1915 37),Z3465,Z792⟩,⟨(R Z1041 u92 92),(R Z2221 u123 123),Z3782,(R Z1041 u92 92)⟩⟩,⟨⟨Z185,(R u26 Z1395 26),Z2626,Z185⟩,⟨Z558,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u57 Z2928 57),Z558⟩,⟨Z816,(R u101 Z1998 101),Z3568,Z816⟩,⟨(R u85 Z1107 85),Z2258,Z3866,(R u85 Z1107 85)⟩⟩,⟨⟨Z386,(R u26 Z1511 26),(R u50 Z2660 50),Z386⟩,⟨(R Z616 u92 92),(R Z1814 u97 97),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z616 u92 92)⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),Z2052,Z3652,(R (R (R Z934 u81 81) u90 90) u114 114)⟩,⟨(R u85 Z1171 85),(R Z2353 u62 62),Z3931,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1193,Z2382,Z3946⟩,⟨(R u1 Z408 1),Z1540,(R u124 Z2682 124),(R u1 Z408 1)⟩,⟨Z645,Z1824,(R u64 Z3274 64),Z645⟩,⟨Z945,(R u57 (R u42 Z2067 42) 57),Z3661,Z945⟩⟩,⟨⟨Z113,Z1227,Z2418,Z4078⟩,⟨Z496,Z1587,Z2813,Z496⟩,⟨Z778,Z1869,Z3403,Z778⟩,⟨Z995,Z2193,Z3724,Z995⟩⟩,⟨⟨Z161,Z1362,(R Z2486 u128 128),Z161⟩,⟨Z542,(R (R Z1654 u92 92) u128 128),Z2891,Z542⟩,⟨Z804,Z1957,Z3514,Z804⟩,⟨Z1076,Z2228,Z3789,Z1076⟩⟩,⟨⟨(R Z270 u5 5),(R u26 Z1405 26),(R (R Z2642 u113 113) u123 123),(R Z270 u5 5)⟩,⟨Z582,Z1774,(R u57 Z3013 57),Z582⟩,⟨Z821,Z2029,Z3577,Z821⟩,⟨(R u21 Z1133 21),(R Z2271 u106 106),Z3882,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1200,Z2389,Z3974⟩,⟨(R (R Z455 u89 89) u105 105),Z1558,Z2692,(R (R Z455 u89 89) u105 105)⟩,⟨Z697,Z1840,Z3321,Z697⟩,⟨(R Z962 u17 17),(R u42 Z2135 42),Z3668,(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 (R u26 Z1242 26) 57),Z2427,(R (R Z4131 u62 62) u126 126)⟩,⟨Z515,Z1592,Z2840,Z515⟩,⟨Z783,(R u101 Z1895 101),Z3436,Z783⟩,⟨Z1011,Z2203,Z3758,Z1011⟩⟩,⟨⟨Z176,Z1366,(R (R u50 Z2562 50) u58 58),Z176⟩,⟨Z546,Z1712,(R Z2911 u128 128),Z546⟩,⟨Z809,(R u37 Z1969 37),Z3522,Z809⟩,⟨(R u21 Z1083 21),(R u42 Z2236 42),Z3813,(R u21 Z1083 21)⟩⟩,⟨⟨Z300,(R u21 Z1449 21),(R u50 Z2648 50),Z300⟩,⟨Z589,(R Z1788 u33 33),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),Z589⟩,⟨(R u26 Z894 26),Z2043,Z3610,(R u26 Z894 26)⟩,⟨(R u85 Z1157 85),(R u101 Z2311 101),Z3903,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1216,Z2409,Z4033⟩,⟨(R u26 Z471 26),Z1572,(R u50 Z2765 50),(R u26 Z471 26)⟩,⟨Z723,Z1850,Z3328,Z723⟩,⟨Z971,(R (R u42 Z2141 42) u58 58),Z3712,Z971⟩⟩,⟨⟨Z149,(R u26 Z1299 26),Z2435,Z4140⟩,⟨Z520,Z1598,(R Z2858 u117 117),Z520⟩,⟨Z788,(R u37 Z1910 37),Z3460,Z788⟩,⟨(R Z1037 u92 92),(R Z2218 u105 105),Z3776,(R Z1037 u92 92)⟩⟩,⟨⟨Z181,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2615,Z181⟩,⟨Z554,(R u50 (R u42 Z1729 42) 50),(R u57 Z2925 57),Z554⟩,⟨Z813,(R u101 Z1987 101),Z3563,Z813⟩,⟨(R u85 Z1103 85),(R u124 Z2255 124),Z3841,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1496 u89 89) u125 125),Z2654,(R Z349 u69 69)⟩,⟨Z613,Z1808,Z3237,Z613⟩,⟨(R u50 (R u26 Z901 26) 50),Z2049,Z3620,(R u50 (R u26 Z901 26) 50)⟩,⟨(R u85 Z1167 85),(R u42 Z2336 42),Z3925,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1222,Z2414,Z4064⟩,⟨(R u42 (R u26 Z475 26) 42),Z1583,(R (R (R Z2804 u114 114) u117 117) u126 126),(R u42 (R u26 Z475 26) 42)⟩,⟨Z771,Z1863,Z3345,Z771⟩,⟨(R Z985 u81 81),Z2187,Z3718,(R Z985 u81 81)⟩⟩,⟨⟨Z156,(R (R u26 Z1312 26) u58 58),(R Z2482 u128 128),(R (R Z4167 u62 62) u126 126)⟩,⟨Z531,(R u64 Z1622 64),Z2863,Z531⟩,⟨Z793,(R u101 Z1932 101),Z3501,Z793⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2223,Z3783,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z186,(R u26 Z1396 26),Z2627,Z186⟩,⟨Z560,Z1765,(R (R u57 Z2929 57) u58 58),Z560⟩,⟨Z817,(R u101 Z2000 101),Z3569,Z817⟩,⟨(R u85 Z1109 85),(R u124 Z2259 124),Z3868,(R u85 Z1109 85)⟩⟩,⟨⟨Z401,(R u26 Z1512 26),(R u50 Z2663 50),Z401⟩,⟨(R Z617 u92 92),(R Z1817 u97 97),(R (R Z3261 u125 125) u128 128),(R Z617 u92 92)⟩,⟨Z936,Z2054,Z3653,Z936⟩,⟨Z1182,Z2359,Z3933,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1194,Z2383,(R (R Z3959 u62 62) u126 126)⟩,⟨Z429,(R (R Z1551 u90 90) u126 126),Z2683,Z429⟩,⟨(R Z670 u69 69),Z1830,(R u64 Z3284 64),(R Z670 u69 69)⟩,⟨Z946,(R u57 (R u42 Z2070 42) 57),Z3663,Z946⟩⟩,⟨⟨(R u65 Z116 65),Z1228,Z2420,Z4105⟩,⟨(R (R Z510 u90 90) u106 106),Z1588,Z2837,(R (R Z510 u90 90) u106 106)⟩,⟨Z779,Z1870,Z3405,Z779⟩,⟨Z997,Z2194,Z3746,Z997⟩⟩,⟨⟨Z163,Z1363,(R Z2487 u128 128),Z163⟩,⟨Z543,(R (R Z1655 u92 92) u128 128),(R Z2906 u128 128),Z543⟩,⟨Z806,Z1958,Z3515,Z806⟩,⟨(R u21 Z1078 21),Z2230,Z3791,(R u21 Z1078 21)⟩⟩,⟨⟨Z284,(R u26 Z1406 26),(R (R Z2644 u113 113) u123 123),Z284⟩,⟨Z586,Z1775,(R u57 Z3014 57),Z586⟩,⟨Z822,Z2030,Z3578,Z822⟩,⟨(R u21 Z1140 21),(R u37 Z2278 37),Z3883,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1201,Z2391,(R (R Z3979 u62 62) u126 126)⟩,⟨Z459,Z1559,(R u124 Z2693 124),Z459⟩,⟨Z716,Z1842,Z3322,Z716⟩,⟨Z967,(R (R u42 Z2138 42) u58 58),Z3670,Z967⟩⟩,⟨⟨(R u65 Z129 65),(R u57 (R u26 Z1245 26) 57),Z2428,Z4132⟩,⟨Z517,Z1595,Z2841,Z517⟩,⟨Z784,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3437,Z784⟩,⟨Z1013,Z2205,Z3759,Z1013⟩⟩,⟨⟨Z178,Z1367,(R (R u50 Z2563 50) u58 58),Z178⟩,⟨Z547,(R u42 Z1723 42),(R u57 Z2921 57),Z547⟩,⟨Z810,(R u37 Z1970 37),Z3524,Z810⟩,⟨(R u21 Z1085 21),(R u42 Z2238 42),Z3817,(R u21 Z1085 21)⟩⟩,⟨⟨Z305,(R u21 Z1452 21),(R u50 Z2650 50),Z305⟩,⟨Z590,Z1796,(R u57 Z3117 57),Z590⟩,⟨(R u50 Z896 50),Z2045,Z3614,(R u50 Z896 50)⟩,⟨(R u85 Z1158 85),(R u101 Z2317 101),(R (R Z3916 u62 62) u126 126),(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1217,Z2411,Z4050⟩,⟨(R u42 Z472 42),Z1577,(R u50 Z2766 50),(R u42 Z472 42)⟩,⟨Z747,Z1853,Z3331,Z747⟩,⟨Z972,(R (R u42 Z2142 42) u58 58),Z3713,Z972⟩⟩,⟨⟨Z150,(R u26 Z1302 26),(R u64 Z2438 64),(R (R Z4152 u62 62) u126 126)⟩,⟨Z522,Z1599,Z2859,Z522⟩,⟨Z789,(R u37 Z1911 37),Z3462,Z789⟩,⟨(R Z1039 u92 92),(R (R Z2219 u105 105) u123 123),Z3778,(R Z1039 u92 92)⟩⟩,⟨⟨Z182,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2616,Z182⟩,⟨Z555,(R u50 (R u42 Z1732 42) 50),(R u57 Z2926 57),Z555⟩,⟨Z814,(R u101 Z1995 101),Z3564,Z814⟩,⟨(R u85 Z1104 85),Z2256,Z3854,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1500,Z2657,(R Z352 u69 69)⟩,⟨(R Z614 u92 92),Z1811,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z614 u92 92)⟩,⟨(R u50 (R u26 Z903 26) 50),Z2050,Z3645,(R u50 (R u26 Z903 26) 50)⟩,⟨(R u85 Z1168 85),(R u42 Z2340 42),Z3928,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1223,Z2415,Z4067⟩,⟨(R u42 (R u26 Z478 26) 42),Z1584,Z2806,(R u42 (R u26 Z478 26) 42)⟩,⟨Z772,Z1866,Z3351,Z772⟩,⟨(R Z988 u81 81),Z2188,Z3719,(R Z988 u81 81)⟩⟩,⟨⟨Z158,(R (R u26 Z1313 26) u58 58),Z2483,Z158⟩,⟨Z532,Z1627,(R u64 Z2873 64),Z532⟩,⟨Z794,(R u101 Z1933 101),Z3508,Z794⟩,⟨(R u85 Z1060 85),(R u42 Z2224 42),Z3784,(R u85 Z1060 85)⟩⟩,⟨⟨Z187,(R u26 Z1397 26),Z2630,Z187⟩,⟨Z562,Z1770,(R u57 Z3010 57),Z562⟩,⟨Z818,Z2011,Z3570,Z818⟩,⟨(R u85 Z1111 85),(R u124 Z2266 124),Z3875,(R u85 Z1111 85)⟩⟩,⟨⟨Z404,(R u26 Z1517 26),Z2666,Z404⟩,⟨Z619,Z1818,(R (R Z3263 u123 123) u125 125),Z619⟩,⟨Z941,Z2055,Z3656,Z941⟩,⟨Z1187,Z2370,(R (R Z3938 u62 62) u126 126),Z1187⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
