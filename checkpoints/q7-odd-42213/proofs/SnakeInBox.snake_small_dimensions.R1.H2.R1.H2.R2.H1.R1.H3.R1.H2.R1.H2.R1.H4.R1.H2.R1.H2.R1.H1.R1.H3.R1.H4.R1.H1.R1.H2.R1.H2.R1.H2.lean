import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s1885740 : Store4 := (node (node (node (node (node (lf 57349) (lf 116561924391109) (lf 13282196222757368004648) (lf 3424585)) (node (lf 116558702772373) (lf 1712209) (lf 111830139851395718072385586) (lf 3449251)) (node (lf 123705863954585) (lf 66526963769417) (lf 114852675792889672658419772) (lf 1474612)) (node (lf 16510337174) (lf 69825498701911) (lf 3547567) (lf 136354743648356))) (node (node (lf 22541129293831) (lf 1646665) (lf 136904835899561) (lf 3473749)) (node (lf 84628054144109948558278664) (lf 14430150867) (lf 7852433461) (lf 86871082516496)) (node (lf 56628003282983) (lf 136903762026697) (lf 115457101795695841518534718) (lf 136350717116456)) (node (lf 1548349) (lf 1843297) (lf 3162395) (lf 1548349))) (node (node (lf 44531361898505) (lf 181425459019852) (lf 1957999) (lf 3408225)) (node (lf 6936696433977169445004) (lf 8117540287063797563540) (lf 8523800663) (lf 117657945423896)) (node (lf 4094042157) (lf 14967070931) (lf 70926620958785) (lf 123158187999296)) (node (lf 69823350956091) (lf 107598678076773038304280644) (lf 3195179) (lf 69823350956091))) (node (node (lf 46731190509587) (lf 14832738501) (lf 17248919729) (lf 3260777)) (node (lf 53328528793625) (lf 53332287348821) (lf 1121531563521933528) (lf 126454307012636)) (node (lf 12953460905) (lf 139103322218715) (lf 141304224555201) (lf 125358553464916)) (node (lf 1153027620231151776) (lf 108203214755541699262988326) (lf 3326269) (lf 1153027620231151776)))) (node (node (node (lf 1409359877) (lf 1630279) (lf 128108608659657) (lf 3195211)) (node (lf 47830836387863) (lf 12396576851988690042896) (lf 2056439) (lf 3219847)) (node (lf 106113677893777) (lf 123709622509781) (lf 9445872513900345131228) (lf 1753174)) (node (lf 8120705077) (lf 52232909938719) (lf 3326223) (lf 138553901154406))) (node (node (lf 40133852274697) (lf 99135164195684672269221896) (lf 15638012073) (lf 3408215)) (node (lf 720660063086346376) (lf 1744981) (lf 16712114357) (lf 109960827043856)) (node (lf 22542605918217) (lf 123709622395033) (lf 9445881518900173848766) (lf 109963242962996)) (node (lf 35738221912093) (lf 106390194929471083827036192) (lf 3326235) (lf 35738221912093))) (node (node (lf 82209907429028706310520840) (lf 14631420108) (lf 1648386740299874350) (lf 3514795)) (node (lf 34636831121431) (lf 1761367) (lf 16712130775) (lf 136349643374616)) (node (lf 7315234853) (lf 68725718605909) (lf 141304359002305) (lf 138551351017536)) (node (lf 69823216607263) (lf 107598678076773038304034852) (lf 3326251) (lf 69823216607263))) (node (node (lf 46732801155093) (lf 15906480269) (lf 1153051262549885104) (lf 3211631)) (node (lf 53328528777233) (lf 53332287348809) (lf 8523849851) (lf 1294366)) (node (lf 1378133375302656018) (lf 139103322218709) (lf 17248821441) (lf 123159664394326)) (node (lf 46734412161093) (lf 1108016365787996358) (lf 3350935) (lf 46734412161093)))) (node (node (node (lf 1006706695) (lf 56630687948871) (lf 15638257833) (lf 3342667)) (node (lf 10256524826167014998022) (lf 15101206729) (lf 8389599349) (lf 3441021)) (node (lf 123705863905425) (lf 136904298930391) (lf 9445872510601273245884) (lf 2031736)) (node (lf 4362412057) (lf 105785658228184424664121374) (lf 3293461) (lf 139654889193596))) (node (node (lf 92919001391241) (lf 114912455614661) (lf 68726792429645) (lf 3539287)) (node (lf 972865490711117960) (lf 102762974726248130400632900) (lf 16443547861) (lf 85772107743256)) (node (lf 15570698409) (lf 8265118743802991411352) (lf 70927023841377) (lf 125356405981236)) (node (lf 68723570745373) (lf 9445746397716005126304) (lf 3244321) (lf 68723570745373))) (node (node (lf 1543675923) (lf 7315529805) (lf 139654017630414) (lf 3342691)) (node (lf 86441664369572614550798350) (lf 103367511405016791359471638) (lf 16577781975) (lf 1277980)) (node (lf 4228259887) (lf 53332555767837) (lf 17249067233) (lf 123158724870216)) (node (lf 17114325151) (lf 134155989721284) (lf 3375413) (lf 17114325151))) (node (node (lf 46732801122309) (lf 7449731143) (lf 1007735) (lf 3342703)) (node (lf 53330676293649) (lf 48934106505241) (lf 8523833403) (lf 109961766567966)) (node (lf 3557072917) (lf 9298167940976811344076) (lf 3227907) (lf 138552827412566)) (node (lf 55530236715013) (lf 57731273498665) (lf 3522881) (lf 55530236715013)))) (node (node (node (lf 4764852231) (lf 127008023060679) (lf 16712016101) (lf 3342673)) (node (lf 14429708439) (lf 5839167571) (lf 8389566565) (lf 3441023)) (node (lf 8264866511433774596240) (lf 136903762043033) (lf 115457138711704186634747998) (lf 116559507521576)) (node (lf 1405158271601672216) (lf 123710025162911) (lf 3277079) (lf 1405158271601672216))) (node (node (lf 13691486349) (lf 8560262142083443769480) (lf 16980484325) (lf 3342685)) (node (lf 1286173) (lf 102762974726246480931749908) (lf 8523817079) (lf 98966247473176)) (node (lf 127555161366664) (lf 104576584825608357357961242) (lf 70927023611969) (lf 139650057355316)) (node (lf 139101174472861) (lf 194620404039779) (lf 3309863) (lf 139101174472861))) (node (node (lf 3422740499) (lf 7315628109) (lf 16040960177) (lf 3539301)) (node (lf 18144022470681) (lf 8191327264458147414166) (lf 113643749955258445950943320) (lf 109961632350236)) (node (lf 1450033) (lf 51132995575837) (lf 141304224751841) (lf 138551887888456)) (node (lf 96718788228421268288176160) (lf 61029808365639) (lf 3227961) (lf 96718788228421268288176160))) (node (node (lf 117108525703317) (lf 14966989007) (lf 1007699) (lf 3252619)) (node (lf 106113677910173) (lf 53332287332377) (lf 2072701) (lf 126454441230366)) (node (lf 134153036538004) (lf 1826911) (lf 3326211) (lf 136354475212896)) (node (lf 117111747322053) (lf 66527500738633) (lf 3227975) (lf 117111747322053))))) (node (node (node (node (lf 155653) (lf 125358017413317) (lf 13282196222757233557544) (lf 3457353)) (node (lf 116560313385109) (lf 53331750412305) (lf 2023669) (lf 3506553)) (node (lf 123708011454623) (lf 53332287234073) (lf 114852675792889672658288700) (lf 1572928)) (node (lf 2015382) (lf 53332690001951) (lf 3383707) (lf 138553766936676))) (node (node (lf 40133315338247) (lf 44535120453701) (lf 128108474212521) (lf 3490133)) (node (lf 88520954929301) (lf 14698586323) (lf 16980582645) (lf 1179664)) (node (lf 1324083581899038726) (lf 119311307448473) (lf 9445881521099734106334) (lf 138549740404776)) (node (lf 68723839311931) (lf 106390194929471084095537232) (lf 3244315) (lf 68723839311931))) (node (node (lf 44533509398543) (lf 1695949) (lf 69826438291535) (lf 3440993)) (node (lf 8117414157133615890572) (lf 9003002018649834406036) (lf 7986798679) (lf 123155503644696)) (node (lf 3288702989) (lf 9224371956933029675162) (lf 141304359002361) (lf 125357211287616)) (node (lf 69823350956079) (lf 107598678076773038304280612) (lf 3244331) (lf 69823350956079))) (node (node (lf 46732801122323) (lf 15906480325) (lf 1153052362330144976) (lf 3178861)) (node (lf 53328528793617) (lf 48934106603593) (lf 1153058410315186392) (lf 136349911810076)) (node (lf 11879653521) (lf 139103053766869) (lf 17249018081) (lf 126458065109076)) (node (lf 1153027620231053472) (lf 135255904026855) (lf 3211583) (lf 1153027620231053472)))) (node (node (node (lf 1409392645) (lf 47834058006599) (lf 128108608659625) (lf 3244363)) (node (lf 47830433718279) (lf 12396644407632502292496) (lf 2023635) (lf 3375485)) (node (lf 123705863938193) (lf 136903762043093) (lf 9445872513900345131196) (lf 1835104)) (node (lf 3557105689) (lf 69825364418639) (lf 3522833) (lf 139653412798566))) (node (node (lf 40134926016521) (lf 99135754527523827993837576) (lf 136904835670185) (lf 3424599)) (node (lf 972865490711134356) (lf 51133264076821) (lf 16980549861) (lf 125353990062096)) (node (lf 2751782921) (lf 136904298930329) (lf 9408965512754617893054) (lf 116560312827956)) (node (lf 68723839311917) (lf 106390194929469984315408416) (lf 3359007) (lf 68723839311917))) (node (node (lf 97317584773257) (lf 1679437) (lf 17114718439) (lf 3539297)) (node (lf 34636696838159) (lf 103367511432038939215151174) (lf 2040055) (lf 138548666662936)) (node (lf 4094009357) (lf 51133398294557) (lf 17249067257) (lf 139650862661696)) (node (lf 11732417495893935505438) (lf 130307766132933) (lf 3211569) (lf 11732417495893935505438))) (node (node (lf 29139004465157) (lf 5436465223) (lf 974965) (lf 3244399)) (node (lf 53330676293661) (lf 66526963769431) (lf 8389615707) (lf 92369580261406)) (node (lf 1482805) (lf 139103322218701) (lf 3162371) (lf 125358687682646)) (node (lf 55530505183301) (lf 1908841) (lf 3375425) (lf 55530505183301)))) (node (node (node (lf 1543577607) (lf 56630687883271) (lf 136904835915977) (lf 3391821)) (node (lf 10256777027746147745798) (lf 14027399313) (lf 8121131109) (lf 3506557)) (node (lf 123708011454617) (lf 123709622509721) (lf 2089087) (lf 2064508)) (node (lf 8120705065) (lf 123710025195735) (lf 3326229) (lf 8120705065))) (node (node (lf 110511187435657) (lf 110514274869385) (lf 68726792429613) (lf 3391835)) (node (lf 10404224882845128286226) (lf 102762089264516544363790356) (lf 16443547829) (lf 86871619387416)) (node (lf 127555161366664) (lf 9150562459341049888920) (lf 70927023841345) (lf 126455917625396)) (node (lf 95507501207548606221221916) (lf 9445746397715736690848) (lf 3326241) (lf 95507501207548606221221916))) (node (node (lf 1812111379) (lf 6241755205) (lf 16040960233) (lf 3375461)) (node (lf 86441664369572614550765582) (lf 103367511432038939215052822) (lf 2023655) (lf 92369446043676)) (node (lf 7449485359) (lf 68725987057741) (lf 17249067201) (lf 125357748158536)) (node (lf 139650863194270) (lf 134156258156740) (lf 3391797) (lf 139650863194270))) (node (node (lf 83417800140907063963435012) (lf 5302181903) (lf 974931) (lf 3482023)) (node (lf 87045020344130017658339344) (lf 66526426882073) (lf 17114833147) (lf 117658348077086)) (node (lf 93091568025196665124454420) (lf 8265136760400524181660) (lf 3252619) (lf 139652339056726)) (node (lf 55531042086981) (lf 66527500755017) (lf 3547567) (lf 55531042086981)))) (node (node (node (lf 2617434119) (lf 117661570236615) (lf 15638241481) (lf 3375445)) (node (lf 117658348617879) (lf 6107603027) (lf 8389566549) (lf 3506559)) (node (lf 55528894308389) (lf 123709622493385) (lf 115457138711704186634616894) (lf 117659019165736)) (node (lf 4228358203) (lf 140202833862863) (lf 3293463) (lf 4228358203))) (node (node (lf 9961593105863934074886) (lf 8560262142083443753096) (lf 15906676941) (lf 3211615)) (node (lf 51129237069845) (lf 102762974726248130400518164) (lf 8121147495) (lf 105563317338136)) (node (lf 385069) (lf 14967087323) (lf 70926889590881) (lf 109964048269376)) (node (lf 139100905971869) (lf 1876069) (lf 3326247) (lf 139100905971869))) (node (node (lf 1220629) (lf 100344827939109294114897932) (lf 17248936113) (lf 3359079)) (node (lf 35736342749213) (lf 9076798002144061571222) (lf 9445854497302812360920) (lf 116558702215196)) (node (lf 26941055115281) (lf 68725718556701) (lf 141304224751809) (lf 139651399532616)) (node (lf 141300197744829) (lf 61029808136231) (lf 3178813) (lf 141300197744829))) (node (node (lf 117110136316053) (lf 14966972615) (lf 1007667) (lf 3375481)) (node (lf 123705863954589) (lf 66526426865737) (lf 68727732019293) (lf 138549069316126)) (node (lf 16376045716) (lf 53332690034775) (lf 3350935) (lf 138553498501216)) (node (lf 125907840344261) (lf 66527500738601) (lf 3342663) (lf 125907840344261))))) (node (node (node (node (lf 155655) (lf 125358554284229) (lf 15638257893) (lf 3490121)) (node (lf 1237015) (lf 53331750395977) (lf 2056437) (lf 3539321)) (node (lf 106113677893785) (lf 66526963769369) (lf 114852675792889672121417788) (lf 1638472)) (node (lf 4362510377) (lf 69825498701855) (lf 3211529) (lf 139653278580836))) (node (node (lf 40133852209159) (lf 40136939708425) (lf 16712016073) (lf 3539285)) (node (lf 119307280507029) (lf 14698602707) (lf 16712114405) (lf 92368640737296)) (node (lf 1324114368627269638) (lf 136903762026649) (lf 9445881521099733975230) (lf 139649252048936)) (node (lf 68723570860061) (lf 106390194929471084095537184) (lf 3277083) (lf 68723570860061))) (node (node (lf 44532435656713) (lf 1794253) (lf 69826438291503) (lf 3473761)) (node (lf 1302559) (lf 9003002017000365523092) (lf 17114800375) (lf 125354526933016)) (node (lf 7315267629) (lf 1810525) (lf 17249067261) (lf 126456722931776)) (node (lf 69823350956063) (lf 107598678058756990325784612) (lf 3260715) (lf 69823350956063))) (node (node (lf 46731190542357) (lf 13758931085) (lf 1071986469257216176) (lf 3309933)) (node (lf 53330676293663) (lf 66526426882133) (lf 1153058410180968664) (lf 138548935098396)) (node (lf 12953460881) (lf 139103053766813) (lf 17249018049) (lf 136353669906516)) (node (lf 1153027620096835744) (lf 130857454854342) (lf 3244351) (lf 1153027620096835744)))) (node (node (node (lf 2483200005) (lf 56630687899719) (lf 16712016103) (lf 3260747)) (node (lf 47830836371475) (lf 14027432137) (lf 137455464251602) (lf 3391869)) (node (lf 123708011454621) (lf 119311441764505) (lf 9445872513900345000124) (lf 1867876)) (node (lf 8120606761) (lf 52232641437727) (lf 3178773) (lf 138555109113976))) (node (node (lf 40134926082057) (lf 99135754527527676485877768) (lf 9150634525732254580904) (lf 3473751)) (node (lf 972861642219094152) (lf 48933972254741) (lf 16980549845) (lf 126453501706256)) (node (lf 89464347790445215167578120) (lf 136903761928345) (lf 2105473) (lf 117659824472116)) (node (lf 68723839311901) (lf 9445746397716005191888) (lf 3408159) (lf 68723839311901))) (node (node (lf 7674638256168252850312) (lf 5436448837) (lf 16040911055) (lf 3228003)) (node (lf 86441664234464075638292494) (lf 103366625961301253300994070) (lf 17114783975) (lf 139648178307096)) (node (lf 7315365933) (lf 53332555767885) (lf 141304358969569) (lf 116561655005256)) (node (lf 12953575583) (lf 134156258181349) (lf 3309875) (lf 12953575583))) (node (node (lf 46731190509573) (lf 6376005711) (lf 1007733) (lf 3260783)) (node (lf 53328528744465) (lf 53332287348761) (lf 8389615675) (lf 98966650126366)) (node (lf 3557187605) (lf 139103322218653) (lf 3187075) (lf 126458199326806)) (node (lf 55531042054213) (lf 66527500755045) (lf 3408193) (lf 55531042054213)))) (node (node (node (lf 1543626759) (lf 12027736546106405347334) (lf 136904835915945) (lf 3178833)) (node (lf 10671562903) (lf 15101206673) (lf 8121131093) (lf 3359103)) (node (lf 123708011454609) (lf 136903762043081) (lf 69827243663423) (lf 2080894)) (node (lf 8120705049) (lf 140202833862875) (lf 3211543) (lf 8120705049))) (node (node (lf 110512261243017) (lf 119310502125705) (lf 1639370194458083372) (lf 3178845)) (node (lf 10404369013426366930962) (lf 102762974726248130400632852) (lf 16443416757) (lf 1245208)) (node (lf 15570641032) (lf 1794139) (lf 70927023808609) (lf 136351522422836)) (node (lf 106115557138589) (lf 9445746396616225063072) (lf 3326245) (lf 106115557138589))) (node (node (lf 3422724115) (lf 7315497029) (lf 17248936173) (lf 3391845)) (node (lf 88521357615255) (lf 119311441649815) (lf 2023639) (lf 98966515908636)) (node (lf 7449468967) (lf 68725987057693) (lf 141304358772929) (lf 126457259802696)) (node (lf 1581121) (lf 1892455) (lf 3473717) (lf 1581121))) (node (node (lf 83418980732527781374738436) (lf 7449731087) (lf 974899) (lf 3359091)) (node (lf 87046201075363972785569808) (lf 53332287332425) (lf 16980599003) (lf 123155906297886)) (node (lf 12617949332) (lf 9298167940976811344028) (lf 3293443) (lf 125359358771296)) (node (lf 55531042021381) (lf 66527500754985) (lf 3227973) (lf 55531042021381)))) (node (node (node (lf 4764917767) (lf 126457663258823) (lf 15638241449) (lf 3391829)) (node (lf 1253401) (lf 6107619411) (lf 7852564565) (lf 3539327)) (node (lf 55528894341157) (lf 136904298930389) (lf 115457138711704186097745982) (lf 125355600674856)) (node (lf 4228341811) (lf 140202833862815) (lf 3326231) (lf 4228341811))) (node (node (lf 9961593105864873598982) (lf 745549) (lf 16980484301) (lf 3318163)) (node (lf 33537319477269) (lf 119311307415701) (lf 8121147479) (lf 109961363914776)) (node (lf 163831125229612) (lf 16846135515) (lf 70926889590849) (lf 116561118134336)) (node (lf 138551351550108) (lf 59930162520133) (lf 3522857) (lf 138551351550108))) (node (node (lf 46730922074131) (lf 14027432133) (lf 15906709713) (lf 3408231)) (node (lf 53328528793629) (lf 9076798002144061472918) (lf 1153058410315284712) (lf 123155772080156)) (node (lf 35737416605713) (lf 105181121531399715726917660) (lf 17249050849) (lf 117661971955796)) (node (lf 869299194305052832) (lf 108203214782563847118798918) (lf 3195197) (lf 869299194305052832))) (node (node (lf 117110136348821) (lf 16040714439) (lf 811091) (lf 3408249)) (node (lf 88521357598865) (lf 48933972287513) (lf 70926889492573) (lf 139648580960286)) (node (lf 1556630) (lf 69825498701915) (lf 3416479) (lf 139653010145376)) (node (lf 125908377215173) (lf 57731139051561) (lf 3375433) (lf 125908377215173))))) (node (node (node (node (lf 141838207991812) (lf 125358554316997) (lf 136904835916005) (lf 3162443)) (node (lf 47830433718291) (lf 53331750363153) (lf 2007251) (lf 3187075)) (node (lf 123705863938201) (lf 66526426767385) (lf 114852675792886373586534460) (lf 1736788)) (node (lf 4362510361) (lf 69825364451415) (lf 3244303) (lf 136354877866086))) (node (node (lf 40133852209157) (lf 99135754527527676485877828) (lf 16712016041) (lf 3359063)) (node (lf 119307280490633) (lf 119861130461395) (lf 16712114389) (lf 98965710602256)) (node (lf 1384489) (lf 136904298930377) (lf 9445881521099197104318) (lf 105565196386356)) (node (lf 68723839311925) (lf 106390194929471084095471648) (lf 3293467) (lf 68723839311925))) (node (node (lf 82208726765350394861289480) (lf 1794255) (lf 1648378493358686254) (lf 3490145)) (node (lf 34636831121435) (lf 9003002018649834291348) (lf 16712130791) (lf 126454038577176)) (node (lf 4094009381) (lf 53332555817045) (lf 141304359002337) (lf 136352327729216)) (node (lf 69823216705567) (lf 107598678076771388835266596) (lf 3309867) (lf 69823216705567))) (node (node (lf 46730922074117) (lf 15906611405) (lf 1153052362061512880) (lf 3342701)) (node (lf 53328528777241) (lf 48934106603545) (lf 2056315) (lf 139648446742556)) (node (lf 105564995911824) (lf 123709890928845) (lf 141303956119745) (lf 138552693194836)) (node (lf 1613893) (lf 135255501365446) (lf 3309887) (lf 1613893)))) (node (node (node (lf 4630683653) (lf 47833655336967) (lf 15638257865) (lf 3293515)) (node (lf 47830836371463) (lf 15101206733) (lf 2007157) (lf 3416479)) (node (lf 106113677861009) (lf 123709622509769) (lf 9445872513899808129212) (lf 1884262)) (node (lf 8120606745) (lf 69825364418591) (lf 3227925) (lf 139654620758136))) (node (node (lf 79790579942186610048679940) (lf 99135754527527676485861384) (lf 1941613) (lf 3490135)) (node (lf 972865490711134344) (lf 51132995510293) (lf 16980549813) (lf 136349106503696)) (node (lf 11812544648) (lf 9150593986187843240136) (lf 70927023841401) (lf 123157382692916)) (node (lf 68723570810909) (lf 9445746397716005191840) (lf 3522847) (lf 68723570810909))) (node (node (lf 7674638256168252833928) (lf 6241787981) (lf 17114718415) (lf 3309923)) (node (lf 86441664369572614550798358) (lf 103367511432038939215151126) (lf 2089207) (lf 86871887822876)) (node (lf 3288719399) (lf 68725987057749) (lf 141304358969537) (lf 117661166649416)) (node (lf 17114341567) (lf 129757943210180) (lf 3326259) (lf 17114341567))) (node (node (lf 46732801187861) (lf 7449747535) (lf 958547) (lf 3285391)) (node (lf 53330676293657) (lf 66526426882121) (lf 8523833435) (lf 105563719991326)) (node (lf 29140480991253) (lf 139103053717709) (lf 3195139) (lf 136353804124246)) (node (lf 46734143692805) (lf 57731273498697) (lf 3506497) (lf 46734143692805)))) (node (node (node (lf 2617368583) (lf 127007486189767) (lf 128108608430249) (lf 3211601)) (node (lf 14429659287) (lf 1728595) (lf 8121131061) (lf 3383707)) (node (lf 7084274890716363292816) (lf 119311441666201) (lf 69826438225983) (lf 98967321215016)) (node (lf 8120508441) (lf 140202833862871) (lf 3227927) (lf 8120508441))) (node (node (lf 13691388045) (lf 8560262142083443769540) (lf 1639378441399271468) (lf 3277149)) (node (lf 10604478619) (lf 102762974708232082422267924) (lf 2023543) (lf 92369177608216)) (node (lf 127555161366664) (lf 6241869851) (lf 70927023808577) (lf 138550545711156)) (node (lf 139101174472885) (lf 6913040483) (lf 3227943) (lf 139101174472885))) (node (node (lf 1812127763) (lf 5167947789) (lf 16040960209) (lf 3457381)) (node (lf 1318945) (lf 9076798002144061571270) (lf 2039929) (lf 105563585773596)) (node (lf 7449600047) (lf 68725718556749) (lf 17249050873) (lf 136352864600136)) (node (lf 35738356260897) (lf 61029942616103) (lf 3506485) (lf 35738356260897))) (node (node (lf 99516339658901) (lf 14027448519) (lf 1007715) (lf 3391859)) (node (lf 88521357631641) (lf 66526963769429) (lf 139654890217690) (lf 125354929586206)) (node (lf 16376103093) (lf 9298167940976408625308) (lf 3318163) (lf 126458870415456)) (node (lf 11953940561512800755716) (lf 57731273269289) (lf 3211591) (lf 11953940561512800755716)))) (node (node (node (lf 1122313) (lf 126458200178887) (lf 136904835899593) (lf 3424597)) (node (lf 18143619768341) (lf 5839151123) (lf 7852564533) (lf 85771570872336)) (node (lf 10773348927599370608644) (lf 123709622493337) (lf 115457138711701987074490430) (lf 126455112319016)) (node (lf 4228341787) (lf 9371950412022486253726) (lf 3522841) (lf 4228341787))) (node (node (lf 13825720463) (lf 745551) (lf 138554371768524) (lf 3375457)) (node (lf 103914654638235) (lf 9003002018649834406084) (lf 8523800679) (lf 116558433779736)) (node (lf 3288703013) (lf 14832853147) (lf 70926889394241) (lf 117660629778496)) (node (lf 1564735) (lf 59930162274341) (lf 3162411) (lf 1564735))) (node (node (lf 29139004465171) (lf 15906513101) (lf 15906709681) (lf 3457383)) (node (lf 18144022437905) (lf 1777753) (lf 1153058410315284696) (lf 125354795368476)) (node (lf 11215841098488869093392) (lf 105181121517887267174711324) (lf 17249050817) (lf 123159530176596)) (node (lf 1153027620231151792) (lf 108203214782563847118798886) (lf 3309885) (lf 1153027620231151792))) (node (node (lf 98966516727957) (lf 16040714383) (lf 811059) (lf 3424633)) (node (lf 106113677910169) (lf 66526426865689) (lf 114852675792889672658419804) (lf 1376296)) (node (lf 2015422) (lf 53332690001999) (lf 3449251) (lf 126459138850916)) (node (lf 125908377247941) (lf 66527500509225) (lf 3408201) (lf 125908377247941))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4e10682e90595 0x1d7e3ae82eb0ebd 0x1d7c17b82e50ed1 0x1da6274851a8ebf) (w 0xac23cac299059d 0x146a3cbc4ff08f2 0xed23ccc47308f2 0x1a3c32a479b8aaa)) (q (w 0xb4c23982cc8f3b 0x1444242850e859b 0x143e0da817885a7 0x17f4288c6970c4d) (w 0x1e7e347868c8bfb 0xe9427f87a18c82 0xafc21c82028f47 0xa8c25684f50a12))) (q (q (w 0xb1c24382c08f4b 0xb1e27985088583 0x1a5c34a4487895a 0xb6424582dc8f4f) (w 0x128c2a182c685b3 0xb1e39a87370e72 0x2ba16ec4890a11 0xedc1ee47a98202)) (q (w 0xc94196874c8f57 0x1d5c19187648f5b 0xc8435f47ad8f5a 0x1eb63d686c90d7a) (w 0x1ebe196832b0ea1 0x1ebc3bc83290ead 0x1af419386c28f5f 0x19ea3d7c7af0d92)))) (q (q (q (w 0x14323d8c6950d2e 0xb0a3d9c4f30a92 0x1a5c30d47b580f6 0x1e423dcc6270f6f) (w 0x137c24484c50a16 0x139424184e28f77 0x1396344860889c7 0x1eca3dec2910759)) (q (w 0x18fa3dfc1b7095e 0x1f0e34a87c18d2e 0xb2c3e2c7b9056d 0x1f1e14c849505ca) (w 0x19d62c186750901 0x1f262a082eb0751 0x5f23e5c5370a35 0x10ac27147cd83a2))) (q (q (w 0x1f46347861c8f9f 0x1f0431347d38c82 0xf9a3eac2cb0f83 0x1f6610c87d789a2) (w 0x17bc323c6490c8d 0x1d2a3edc1d90752 0x128c26f47dd8f9a 0x1f86340861e8fbf)) (q (w 0x142a3f1c4790a31 0x12d43da47e589e6 0x1f1e25e87c68f6b 0x2423f3c3ed0ee9) (w 0x109427147e98b2a 0x1b5403d86da8fd7 0x1ca419687348fdb 0x1fc614883b48fdf))))) (q (q (q (q (w 0x1fce36c83290db9 0x1d363a6807b0e51 0x1fd625484a30e6d 0x10ac3fbc4cb09c1) (w 0xb4a3fac7f50ff3 0x15dc2cd47fb8872 0x128c25687648aef 0x171c31e860e8b37)) (q (w 0x137a3fec13d0482 0x12a439447ff8996 0x10ac27048018eae 0x77e0b081de9007) (w 0x12bc402c1b70a19 0xacc23782ba900f 0x4f42bd85c88567 0x172615082c28577))) (q (q (w 0x73c404c4cf0301 0x6ec257850c9017 0x203e260878e901b 0x1caa2cbc6790b2d) (w 0x1fb63f6807700f2 0x174a2cec57b0b39 0x19242eb45d38d1e 0xcb43b748118c46)) (q (w 0xc643a74317862e 0x188218bc3170eae 0xadc409c6570ce6 0x134c1f44815878a) (w 0x205e0dd817887d3 0x1372311c6490c45 0x44c39348198a86 0x58409c481b8e5e)))) (q (q (q (w 0x41c0828740903b 0x41c07b86f4903f 0x208e340867e9043 0x196a412c7d10cf9) (w 0x13bc28d465b8d2e 0xd0e27a8342904f 0xeb2414c4290269 0x133c0c1482b86d6)) (q (w 0x171e2e3813c905b 0x118a417c4c509bd 0x984124483184c6 0xecc1da827b0676) (w 0x20ce41284d88767 0x60a41ac16103c5 0x12bc40b483789aa 0x2076214881c9073))) (q (q (w 0x20ee08281b903c9 0x138241ec6810d21 0xcc057483f894e 0x1d6417a87669083) (w 0x21162a586cc9087 0x13820fec1fd07a1 0x136a423c4a70642 0x39435948498aae)) (q (w 0x90427286689097 0x152c26d44e5888e 0x18063408600909b 0x13cc29146818c86) (w 0x214633c8570909f 0x182a429c0070b86 0x2146120800710a2 0x182a3d0c7a10a05)))))) (q (q (q (q (q (w 0xe0416548558cf2 0x1a3c2ff48578982 0x1f0c28d48598c3a 0x15e62bd857890b7) (w 0x1954158847d0781 0x1a2a2bdc57d0c3a 0x1924317485d8a22 0x6fc273851a8c5f)) (q (w 0x140c0eb876890bf 0x18fc3458699074a 0x189c31585830afe 0x13a414c84c10596) (w 0x2ca0ebc34f0936 0x13d424640b380a6 0xd4403782b48b07 0x10bc231462b8942))) (q (q (w 0x218e26384dc90c3 0xf12432c4a909b9 0x2182433c11b07fa 0x128c26e48618502) (w 0x1f563ea83a490d3 0xe92435c2990569 0x1f041d247a18f42 0x21be21f846290db)) (q (w 0x167a302c6490c09 0x7b4158459f8b02 0x21c63f086908c93 0x10bc0f384ff0566) (w 0x21ce24d83cd07a2 0x15c62b98571000d 0x15ce2bf861f0569 0x1cc22bfc28108c5)))) (q (q (q (w 0x19c230fc72903da 0x95427f48758576 0x16062c085bc90ef 0x4f22dec8530279) (w 0x21c415a45c38b86 0xb4115485389fe 0x182e305824090e3 0x1a3415884790a05)) (q (w 0x1e422bec57d0c3a 0xf32346c54b0aae 0x1e742ff48798872 0x119e2ab846690f7) (w 0x180a43ec55709b9 0x216415b46038ce6 0x21fe23d851a90b3 0x15ae2b6856b000d))) (q (q (w 0xe922b6c1cd03b9 0xe040eb488186a2 0xe04436885683af 0x220e14c885690db) (w 0x1682442c30b09c1 0xe0439245a18d0e 0x155c3b348878e36 0x20fe192883e9113)) (q (w 0x111a445c0dd0f41 0x9bc0ab887590ea 0x223e01a80b0911b 0x1382448c08505a1) (w 0x98c1e648938952 0x1a5c329489587a2 0xe3c0e2851a8ca7 0x226604a8180912f))))) (q (q (q (q (w 0x26a442c4a71109 0x159c0e684df0622 0xe3c166489b8996 0x5da44ec2f1041a) (w 0x106426e489f8952 0x228e1ad82b49143 0x137a44dc89b02fd 0x159c452c4a7063a)) (q (w 0x10342b184dc914f 0x226c0c148a9898e 0x1e543dc82b49137 0x22b624e82b69157) (w 0x2243eec7dd0ddd 0x158c26f48af810a 0x12a4265889a9163 0x110c22287fc9137))) (q (q (w 0x8ee148823a9167 0x138a45ac3270fd5 0x17f411548b7881a 0x22e620984e08bfb) (w 0x1974115812b07c1 0x219c32a868f0bfe 0x130c1db81ed05c6 0x195640983c08257)) (q (w 0x197a34ac7b70d29 0x12a4380465f8ce6 0xcac2b384df0f6f 0x4ae106812a90cf) (w 0x1c2445dc097106d 0xfac386812b117b 0x137c252848f10ce 0x1c12095c32b0ace)))) (q (q (q (w 0xe3c37d4867884a 0x60a45fc7710f22 0x2140c148c1812e 0x195e33986569187) (w 0x22da339c4a509c1 0x16c0bc48b78ac6 0x20f433f48c5856e 0x13a429784d90a06)) (q (w 0x144433d467f8922 0x83426c82cd107b 0xd6c33f48c785de 0x1362464c4b905ca) (w 0x20f416747b18f62 0xb9414c883d89b2 0x23360e7817e9197 0x1ec43b448cf899e))) (q (q (w 0xad23d8c4b90a5e 0x142a412c4d9104a 0xa643b6450b8872 0x194c31348d18ec6) (w 0x8340f682d1078a 0x18744514627876e 0xe3c33e86cf0d1e 0xa6417287b109b2)) (q (w 0x187629784bd092a 0xe2329c4bd1195 0x15e4003403984d2 0x15e626683e284d3) (w 0x8ba3ebc4050fad 0x194c3b8402b8056 0x21404a8097117e 0x234e25487fe9197))))))) (q (q (q (q (q (q (w 0x140a46ac4c1112d 0xedc1ef48d786b6 0x2366269818087bf 0xa6417288331145) (w 0x216411548db892a 0x23760df817c90b3 0x17c246dc4bd11b5 0xedc1f045f18be6)) (q (w 0x2386261820d11bf 0x238e27485330a05 0x1ffa458c4cb1161 0x228a472c4a90ace) (w 0x239e24882e50532 0xfac1fd88730e19 0x1c1c46d82e506b6 0x23a60bd805b00f6))) (q (q (w 0x1c3438383fb1191 0x13a447484b3096a 0x6d438986d10a5e 0x233c38a81a1036e) (w 0x1872464c8bb0e12 0x1c1c0df83fb012a 0x60c0bf87130e1a 0x12cc25a805b00ee)) (q (w 0x5dc0ba8483095e 0x1c2446787151192 0xcac472461d9176 0x1876381861d0e22) (w 0x1ad40cb889b0e21 0x6f230ec7030c3a 0x5ec26f80770ab2 0x12a419584cb02ee)))) (q (q (q (w 0x64c0c887110d6a 0x194a30ec61d03aa 0xda41614653892a 0x1ec624887b08587) (w 0x226e250806f1145 0xb2a451c2991155 0x7340be48ab841a 0x1c3c09588669193)) (q (w 0x16ba095c32b116e 0x65c39a45af8be6 0x62c36448678d72 0x1c1a433c867031a) (w 0x132c27188a50256 0x1c0c35a832b0ace 0x6340c2818b0e22 0x203a095c61d0e02))) (q (q (w 0x13a444b461d897a 0x90442a85f4901f 0x2543e641f783ee 0x149c24485288beb) (w 0x1d640f687828a4f 0x1f361c787688a53 0x219242ac4a902f5 0x132444248978996)) (q (w 0x22d62b188b4910b 0x7f2287c0770a1d 0xb8444141fd8962 0x226626588989107) (w 0x1e4a470c3ef11c1 0x12e43e547938986 0x2276044889c8f97 0x19fa407c4c1101d))))) (q (q (q (q (w 0x13043e6467f8972 0x75e17081d68f9b 0x231a429c49b10a5 0x125446548c78986) (w 0x231625788c49197 0x1a313c4c30c4d 0x15bc00345758aea 0x15be2df813c800f)) (q (w 0x4f22dfc5c10279 0x17340b4413d8b8a 0x5a62e781688b83 0x9022e2c6070481) (w 0x183412045cd8c12 0x181e30782408b9f 0x96a120c6110481 0x18cc19c425b8c26))) (q (q (w 0x182632683b88673 0xee2306c6510771 0x19dc24043b98c9e 0x16ae34b85aa8903) (w 0xce212dc68f04b5 0x1a3c24043398d1e 0x162e2f9858a8903 0x17122b7c6870add)) (q (w 0x1a242ee45c58d0e 0x1e34480068bbb 0x17322dfc6890b7d 0x19e42c745cd8d12) (w 0x16de33c85b68b1f 0x17e22ecc6790bb1 0x19e430445f38cf2 0x1826337866c8bf3)))) (q (q (q (w 0x4f2307c66f0cc1 0x19bc2e7413d8cde 0x164631e85908b9f 0x15d22d3c63d0b4d) (w 0x18f430345758c7a 0x16262f485888c0f 0x16a22dac5e90b69 0x17a42dd45a98bd2)) (q (w 0x164e2f485928b77 0x16ca2f0c5e90bc1 0x17a40b445b38bd2 0x14ce299880e82d3) (w 0x1e920ebc53903ad 0xfcc46345e9848a 0x184e1f786268c23 0xf9a313c11b0791))) (q (q (w 0x12cc0bd463389a6 0xa4421482388c7b 0x1e140f6875a8c9b 0x12f417287948c9f) (w 0x69c0d686d48ca3 0x124c24b87308cc3 0x19be22583e28cdb 0x1f44159805b02e9)) (q (w 0x129c18584de8cef 0x13cc29246798992 0x1a260df81dc8d0f 0x148a347c37d104d) (w 0x60234bc44106f2 0x135404c87a5839a 0x209e1a382b0901f 0xdf61a3837d0749)))))) (q (q (q (q (q (w 0x231e0e681cf0df9 0x1f443d387990569 0x23961d286410c7e 0x1432474c3bd0ce9) (w 0x71c28d426784ce 0x176e2ed81b2838f 0x694475c4ed0a05 0x5440a9851e91db)) (q (w 0x1714331843682a3 0x171430a48ef828a 0x74434346158512 0x23ce1db848091e3) (w 0x15ea0a0c1410a0d 0x23aa2bdc43103e6 0x741f048eb8346 0x54c0a783de91eb))) (q (q (w 0x6dc0da86e4829f 0x12bc0db817891ef 0x6e00d88f491f3 0xf0247ac40f0fb1) (w 0x6dc0bb48fb876e 0x1e4247fc4af11fb 0x9641e449019016 0x964477490384a6)) (q (w 0x70427887ca91df 0x15142af874a920b 0x1d242a98790920f 0x9641e04907920e) (w 0x12ec1db801a84b3 0x237e25d88de9213 0x19d2485c42f0a11 0x5140a0490d876e)))) (q (q (q (w 0x14ae225852a8283 0x12bc27985450a19 0x24460db8712921f 0x334069819f0169) (w 0xa8403e82c4833f 0x244e0df851a858b 0x16f2227c44f109d 0x6ec48745bd8356)) (q (w 0xea4340822e922b 0x218622088608d03 0x11c628f84710a39 0x5e20f8c1f10455) (w 0x147625a81b500fa 0x14c428fc4e90f41 0x10343374917870a 0x209e14d88269233))) (q (q (w 0xe9248dc5430fc9 0x6d4368491d869e 0x19dc0d0857c923f 0x248603e86d08cef) (w 0x792491c1b502e9 0x6d40bb492582ca 0x160c12449278da2 0x24a63e982b48b07)) (q (w 0x99c48d492b874a 0x246e19e84f684cf 0x1f0e1d287c30a31 0x121a496c4e90a31) (w 0x21321b7c43d06de 0x10941984487898a 0x7ac21883c0909b 0x98c10141eb8932))))) (q (q (q (q (w 0x9bc13583dc925f 0x24ce33484489263 0x19ba33bc4990ced 0x1254451466f8822) (w 0x132418c84de926b 0xddc1228374926f 0xdde323868286eb 0x20e249cc07b02f1)) (q (w 0xc843f5483980ee 0x3b414383a89277 0x220617b888081db 0x1f7a49ec08502f9) (w 0x153441747df8ab2 0x24fe13d821e8a9b 0x209617282991049 0x10e44a0c55d0a11))) (q (q (w 0x2516153848c9287 0x251e19584cb0fbd 0x1422160c3690581 0x13624a4c4ab0872) (w 0x159c271494b85f6 0x153c417494d8656 0x20be265883e8a9f 0x1f061d287c1059d)) (q (w 0x132c4a7c55709bd 0xdde1bb84d892a3 0x226c0d784790f41 0xe9432087d10942) (w 0x156c26f489b869e 0x128c4a749538946 0x107e20f8672929f 0x253a4aac41909c5)))) (q (q (q (w 0x12d449c49578992 0x25662a981e09273 0x782293c5530a4d 0x6fc49e495b8abe) (w 0x12443d8861112bb 0x114c291495f87e6 0x192624e86488a47 0x22824b0c7930f72)) (q (w 0x3943ea49638a96 0x259e260876892cb 0x1e5248ec2f91239 0x155c45049698986) (w 0x25b632d88e092d7 0x258e26284a512c5 0x137242dc85b0749 0x9a24b7c4c7080e))) (q (q (w 0xcc2045c0870116 0x25c626e84e3094e 0x1372450c4a51141 0xb744b549738996) (w 0x228a4bac4a50872 0xc5445c49778982 0x25e60f688149173 0x25ee24e83b707de)) (q (w 0x221c1c2880f0dd5 0xa4423448878e4a 0xbd40f682b292fb 0xd44075886c92ff) (w 0xd4407583a490db 0x260617083810a72 0x260e1c180dd0f81 0x26162ae82950761)))))))) (q (q (q (q (q (q (q (w 0x142a295c4cd0a55 0x58441d450b8956 0x262601a80ac930f 0x121a161c4ad0585) (w 0xc40544487884a 0x3941d240fd81fa 0x103426d498b8a7e 0x35c068498d898e)) (q (w 0x128c2648848931f 0xc442b184da9093 0x131c48c44db8992 0x25562b189549233) (w 0xec24c8c32d1005 0xe5c1d64993873a 0xd0e1c98342932b 0x138a402c5611009))) (q (q (w 0x26662b18997884e 0x21a24cdc0770155 0x87416b499d884a 0x20ce41982b0933f) (w 0x172603d830d0b91 0xb6a4b5c4a512d5 0x132c33942db854a 0x252e24a894a9343)) (q (w 0x14223fdc55d0ff5 0x12ac27984390a8a 0x11260aa84489347 0x2696251854309bd) (w 0x269e253832509bd 0x242e1e083451215 0x21f24d4c16f0901 0x12b415f487d8946)))) (q (q (q (w 0x12d40bd49ab86d2 0x109c41f49ad80f6 0x103443e49af8996 0xcb4265841e9363) (w 0x26ce01a80ae883f 0xe6c22749b58652 0x1dac261877e8737 0x106418c8672889f)) (q (w 0x134c0bf467389aa 0xf94268821a936f 0x4a411549b987c6 0x1b5a4ddc8e1041a) (w 0x55409149bd8376 0x1f0a4dfc3dd07c2 0x212a4e0c34f09d2 0x1c4134484b81de))) (q (q (w 0xd3c2be49c380c6 0xd8415283428afb 0x150417583a48687 0x2c619180b0938b) (w 0x38c1d449c7806a 0xcc19749c9850e 0x18ca4e5c0a90156 0xa64309440b8816)) (q (w 0xd540d687a08c27 0x1f8e3f182ce939b 0x80249bc4a9126d 0x109c27049cf84c6) (w 0x13a41c0851893a3 0x21ae1a7886a93a7 0xfe433b867d1295 0x9dc4dc467783da))))) (q (q (q (q (w 0x9f410d427787ca 0x102a13ec63307c6 0x4140f043e58412 0x1fc619487f09297) (w 0xcba447c329111d 0x26e605580a9006a 0xed2409c8130c91 0x93c1af427984f2)) (q (w 0x275603d870686bf 0x17224d2c4c51349 0x12d416245c9896a 0x237e1f688de858b) (w 0xf8a484c3ed1211 0x133433749d7898e 0x22e626388b88cdf 0x20124bac55712e9))) (q (q (w 0xd8c2f44805895e 0x17a624f862686c7 0x3b2133c4f304cd 0x14c44e940ed8606) (w 0x184e17186128607 0x20922bdc49b0af5 0x120c0bb4627897a 0x24d625e8934904b)) (q (w 0x1f8a4e9c4af02ed 0xbec33b47e38982 0x257e177895e8cef 0x99a0c9c1930dfd) (w 0x130418142678a86 0x184e24e86128607 0x189a2bdc3570af5 0xb9449a4627892a)))) (q (q (q (w 0x257e29d895e926b 0x27661fa83fb0efd 0x276e1a3834d0481 0xedc08d849f0789) (w 0x12b403e8816893f 0x27764d482b6902f 0x8341ee86970595 0x197431484850906)) (q (w 0x1976213887c890b 0x195c34bc9bb0789 0x186c310865b0c06 0xedc17182990c92) (w 0x98c16949df893a 0x10e425183cc93c3 0x21c16849e38832 0x130c10682f1053e))) (q (q (w 0x27962138972853f 0xebc1d882910665 0xec626788f08667 0xf72478c4210261) (w 0x12321eec3b7041a 0xeb24f3c4f3099e 0x1bea18dc2910636 0x27a636587910bea)) (q (w 0xb2c043821110a1 0x834168408792d2 0x21dc15849698986 0x21de3cf87d106ae) (w 0xac4281800f0b79 0x16f63cf87d1056a 0x15ae2b5858d00e5 0x1dce1c283830ee5)))))) (q (q (q (q (q (w 0x1dcc37983810df9 0x1dce175883c8dfb 0x3a635080e90d9d 0x3a406e80e30d3d) (w 0x9e613c83ae81d3 0x26aa2a1c543109d 0x6ac28146a18612 0x13bc1c38518907b)) (q (w 0x2241c787e2909f 0x2241c482ce8fc7 0x27ae2a383b09357 0x27b61d4824f0749) (w 0x1b2223ac47510fd 0x27be4ab887f9176 0x27bc3b789750ed5 0x11b415f81e7078e))) (q (q (w 0x1dba4bac4ad08ee 0x25d424582a1129e 0x119e213846692eb 0xc36364830d0edd) (w 0xc3418583250d81 0x1e344d786ca861b 0x25d61a2830d12ea 0x1d9c15b86730a51)) (q (w 0x119c294c6cb0ee2 0x4da4d7c22108da 0xc40f68781083a 0x1d9436486af056e) (w 0x111c3c98975135e 0x19a40ae813f0512 0x173447787fd0c2e 0xea44f6828104de)))) (q (q (q (w 0x5642368441074a 0xd4414497582a6 0x128c4eb8788935f 0xd409c49ef8fee) (w 0x129c36588430273 0x27c616f87f70946 0x25d438889f3884e 0x191c2f681d902b2)) (q (w 0x174c28886570c46 0x3942e885d50bae 0x1a3c3b484710f32 0x14e41c2851b09e2) (w 0x1da44f945d1838a 0x5640e28539070a 0x1d7418c86be8ba7 0x15c18680b50c56))) (q (q (w 0x144406980d110ae 0x190431f85af0fa2 0x9c413a83a90c96 0x1e644f784470506) (w 0x1a3c3b484710882 0x15e1c2851b09e2 0xa0e3d687930eb9 0xa0a2eac9db11c9)) (q (w 0x1fda141c3250632 0xc662718889094e 0xa0c3c9830d0d7d 0x14442ea83190f5a) (w 0x110c45989ed0c7e 0x1e64072815f00ae 0x624236868f0ed2 0x172c15d8185030e))))) (q (q (q (q (w 0x4f42d285bf0cd2 0x146c278847102a6 0x109c0e28539070a 0x17440b9813f0ba6) (w 0x6240c381850dfe 0xe1428d846d08ea 0x1bfa02bc1c50a72 0x57e0c2813f884e)) (q (w 0x1b2c141c55713c9 0x25ca186c4a7064a 0xc343b388890946 0x1da40af830d8632) (w 0xe140c286ff030e 0x25ca2e5c1c50a72 0x220a2e9c4a30aae 0xcb43ac85290446))) (q (q (w 0xb7c15b82a90d96 0x61c16f87db0ba6 0x17b43e885eb0a22 0xae2294c53903b2) (w 0xaec3fe89db03e6 0x155c4d08783023a 0x138c4f78443088a 0x11c422087990a52)) (q (w 0x11b4278868f0ed2 0x7642f687d10a36 0x15c2e584270a72 0x61437f85d102e6) (w 0x11d40728189030e 0x14e41c2851b08da 0x15e0c48711038a 0x54134411d82e2)))) (q (q (q (w 0x2ec02f80cf01a2 0x54068405f80d6 0x270c05a8015819e 0x17c1af806300d7) (w 0x9042e285a90c6a 0xe941d489ed04de 0x17bc32385eb0b56 0x2ee0c4871080bf)) (q (w 0x7f215cc1850dfd 0xb7c4ab42bb8836 0xd7c4f1876a86bf 0x15d42dc812286bf) (w 0x172e028801b0a53 0x34c02980170a51 0xf5e1eb85cb019e 0x14e0288053019d))) (q (q (w 0x1d405a85a10b19 0x9042d4806a80eb 0x210c20f878280d7 0x9441e3835f0d96) (w 0x16941d3826f0b9e 0xaa417082ab055a 0xc6203ac075016a 0xc6603782ab884e)) (q (w 0xb7c000801500ea 0x17bc323838500a6 0x24e04980ce874f 0x1c400380750b2a) (w 0xe9c18c82ab05c2 0x1da423885ef0c8e 0x2ec27884770d1e 0x47415c818705be))))))) (q (q (q (q (q (q (w 0x14c29c851b08da 0x7141c280e500ae 0x165405a809280eb 0x24e2b880070b46) (w 0x27c41af842b1085 0x169409e8145078e 0x1c40498015016a 0xaa417082ad00de)) (q (w 0xaac0ac80e500a6 0x11c403a81d902a6 0x13c423b868f0ed2 0xae40c382df0176) (w 0x14e428d846d023a 0xe1407280570b56 0x5644f94053838a 0x19642f8807583b2))) (q (q (w 0x14e41c2876901ca 0x17ac03a40cf838a 0x61c15c80cf00a6 0x14e41c2876901ca) (w 0x1aa029c0bb038a 0x18fc1d489ed04de 0x1bc31885110b5e 0x15c4335406b80c6)) (q (w 0x215c138820f088e 0x9bc4ed40758f26 0x16ac31f83a50752 0x18c03789c30126) (w 0x7b4200409380e2 0x169411682290c1e 0x5406980b50026 0x192c32185af0c02)))) (q (q (q (w 0x9d413784430752 0x1902067c38504e2 0x27b414281e904b6 0x173c4ed81450286) (w 0x4762d285a9027a 0x1b2c3b886730f05 0x23bc14083c708ce 0x18fc1d283a9055e)) (q (w 0x542d685ab0f3a 0x24c067811d016a 0x135c220879900ea 0x18c037815302b2) (w 0xe14238806b00e2 0x18540ae87fc80eb 0x34a067c3a913da 0x100c00d83e10032))) (q (q (w 0x111c15883d703e6 0x182430785cf13b6 0x5405a85a50b52 0x18fc2d787d10cb6) (w 0x394067864b0c82 0x174c365401582a6 0x5422189ee8033 0x11dc2368093062e)) (q (w 0x1c4031806f09ae 0x1a3c28d84f10032 0x1e64238844101ca 0x71429c83850ed2) (w 0x57401d80d0802b 0x168c2e185af016a 0x33c2b8864b0b0e 0x215c1678271003a))))) (q (q (q (q (w 0x1e642138075002a 0x54c23b846d0ed2 0x1ac038806300de 0x11c4347851b09e2) (w 0x71429c838501ca 0x54213830c802b 0x61415c805f03b2 0x1da423880e5030e)) (q (w 0xe1428d84f10d1e 0x2ec02b81c50a72 0x5602b817100a6 0x275a00cc87f0edd) (w 0x11c4220870f082a 0x14e41c28015097e 0x1b22029c2b9038a 0x61c029876f1182))) (q (q (w 0x5425c84c1096e 0x14e018812e802b 0x56415c815f0261 0x71434e85f103b2) (w 0x15e07280150a72 0x6202fc031026d 0x4e400cc75705d2 0x902035c1590d92)) (q (w 0x4e436440759386 0x2ee22884648127 0x1d5c4e4805f0d5d 0x191c1c2806b0126) (w 0xae40ec81590d36 0x61c0c480570d92 0x71400a869d0be2 0x1aba02fc53901ca)))) (q (q (q (w 0x10a43ab828700a6 0x10a400c406b82b2 0x1b2402f806b0752 0x6240c382b900ae) (w 0x1a6c2f8864703b2 0x14e40e280150d3a 0x279200ac0e5070a 0x128c1414019894a)) (q (w 0x10ac18a87f680af 0x1ae18887de80bf 0x24e1c082e111c9 0x2782069c3b712f1) (w 0xbbc165411d84c2 0x4e643386fe825f 0x4f618382fd0ec9 0x50e08983130769))) (q (q (w 0x12e41c5820b025d 0x83c4e1860c825f 0x1c3f44145841a 0x566028856a82a7) (w 0x57e1bf837b0c15 0x60a114c1e910a1 0xd3c4c5425b89a6 0x9d6265894e84df)) (q (w 0x852141c40507c5 0x189a142c60b0be6 0xa844cf42ab8a76 0x14bc27f42ad8992) (w 0x4ac37f42fd89d2 0x244427488d6861b 0xa8435043198342 0x51c0a683c286bf)))))) (q (q (q (q (q (w 0x13142518818874f 0xf1e2ab84e28787 0x6f21ebc09503a5 0xf860bb817b00ee) (w 0xe92200c4b10799 0x277a201c34f05c2 0x7d4043441f87ee 0x26fc2ba85b8810f)) (q (w 0xf0443d82268887 0x12de20e830c88cf 0x257a294c34f0ced 0x341e245758702) (w 0x194c04f86268b0f 0x70c0e085c68b1b 0x78e0e681e28383 0x19322cac29910ed))) (q (q (w 0x740ac45a3806a 0xe761ce89ea8b4b 0x22c134821305a1 0x7cc12c82b08b57) (w 0xb2c138892c84b3 0x18dc1ae45ad8716 0xd1c30545b98b9e 0xb2c4f689c504d6)) (q (w 0xb9414c84bd0f92 0x6dc4de45cb8a82 0x1746487874a8b9f 0x1e922eac19d0b81) (w 0x14bc49645d789a6 0x604269878a8bd7 0x175c37d45ed9016 0x1bfa2ebc7890e92)))) (q (q (q (w 0x13b428045ef832e 0x183e46486fa8c03 0x3e607c810d0de9 0x72a30ac8f90f05) (w 0x17ac3d8819b02ae 0x1654120462b8cfe 0x18de1c3838b09d2 0x17cc02c890d0429)) (q (w 0x9c4120860b04d2 0x743d385eb09d2 0x192e2a883328be7 0x1dea32cc5f50de1) (w 0x1dc491466991fe 0x7bc10588508cd7 0x1d2441c86d68ce7 0x84409087fc8cef))) (q (q (w 0x1a3e41c86e68243 0x17463a485cf0ba1 0x7dc2ce80030121 0xe1a3825313b6) (w 0x1b2a34ec8390d9d 0x1a861a786b911fe 0x274c357c66b0dc9 0x1efc37347a591ee)) (q (w 0x1a7a3d6c66b0dca 0x19a23edc105021e 0x1b0c33586dd06b6 0x19dc35d46698bde) (w 0x19dc3d286a08cef 0x276a350c351069e 0x1bb4138808d04d2 0x740df81cd08e2))))) (q (q (q (q (w 0x1b540dc810512b6 0x1a8409c87270e6e 0x1e9c15b82cb03ea 0x19f433d87d10a22) (w 0x135c29a84d90ca6 0xb9414c84bd092a 0x1c2c1a8834f0bde 0x1ad2350c12b0326)) (q (w 0x252a3d2c6770f5a 0x1b542a481cf0372 0x4e439387370e72 0xd3c1a886a10f4a) (w 0x1c2c2f784d7068a 0x2402350c12b0326 0x1ce23d6c70311fe 0x2143d687271016))) (q (q (w 0x189c49a853b0a6a 0x64c38586a10f5b 0x19ac36f46a18256 0x20662af88068fd3) (w 0x1b92421c4af124d 0x1fa442184b30a1e 0xd3c1a885ef0d6a 0xd3c35085ef0cee)) (q (w 0x4ac0c9870b06a2 0x143442f81e08dcb 0x139c48981808fd3 0x157c3f448438912) (w 0x14d426c867b0f4e 0x6e408287b30e72 0x1cdc39886d50956 0xd4437281390e4e)))) (q (q (q (w 0x125426b8345069e 0x64c38582e5097a 0x1c2c3d686a10256 0x2142350c12b0326) (w 0xd2e036834b06b2 0x20321acc68f0d99 0x1a3e27986b10a8a 0x4ac0c986690e81)) (q (w 0x13bc22385208cd3 0x7a41204521847e 0x5e424181808dcb 0x6840df80850303) (w 0x14bc33f87b10ca6 0x64c3a088f90ef6 0x1a8402d86690256 0x71a334c2e502d6))) (q (q (w 0x13bc12041c789e2 0x1eb6238851b04e2 0x11c427782710b71 0x8da3e5c5370f96) (w 0x8de19482910836 0x7823f4c7fb0e19 0x8dc36c47fb839a 0x6e41b687e8846f)) (q (w 0x1cba11bc70d046e 0xdb6334812b031a 0x220403680dd02a5 0x19dc393466980a2) (w 0x1fa647c86b88cef 0x14642ea82710c0d 0xea223ac47b08ea 0x11ee3d6826b0192))))))))) (q (q (q (q (q (q (q (q (w 0x1756278819b0a35 0x11ee1a6847b13b5 0x244138859d13b5 0x7427881c70a32) (w 0x3cc0a88048838f 0x165c2f385b10396 0x9cc04883a90aee 0x276c23d87ad04d6)) (q (w 0x9ce0e3834d003a 0x1fa44e588f90d4d 0x1cdc35786ca89e3 0x5440aa812c8aef) (w 0xec4c784f082a3 0x8541ed812c8077 0x171c01d89c902b6 0xee1d0847102a2))) (q (q (w 0x5463f487db09e1 0x32c2e3815b008d 0x17dc01d81c90192 0x7404286070b9a) (w 0x38c13583a88077 0x2442bb81510076 0x16242d4859d016a 0xd3c33b81c704e6)) (q (w 0x341588827069a 0x15ac004800f0016 0x1a84334805b00a2 0xb2c00e8193031a) (w 0x1f4428887a70c8e 0x2142c085af0b16 0x1a1433e867b0d06 0xe8429a84d90ca6)))) (q (q (q (w 0x125415484d706da 0xb9414c84bd0592 0xca4055400b8bde 0x11e0e787028077) (w 0x3261ab83490c15 0x1c2a065c0471011 0x1b9415841518256 0x71e2aa899282b7)) (q (w 0x1ce439889a30e6d 0xd663df835884e7 0x16921b6c4b3124d 0x144415882cb001e) (w 0x194c33e867b0fa2 0xa6425e849509b2 0x6dc28543db85ca 0x23e439c44f18c2a))) (q (q (w 0x13cc27887008a17 0x18f43c144f18a16 0x241c38184f10e6e 0xb2c00e866889e3) (w 0x19ec34185110c8e 0x12f424a84d90ca6 0x54a2aac2e50532 0x142c3c8457781ca)) (q (w 0xf6a2d2c703119e 0x2c2d245558aaa 0x64c0c686a100b6 0xd3c29d85548017) (w 0x5440c686a10016 0x83c339400b8bde 0x40436745a583d2 0x185604782d08b8f))))) (q (q (q (q (w 0xa0a334c8cf0e91 0x1492141c4cd0896 0x1cba266c4cf039e 0x14963bd874111fe) (w 0x27a433b835904e5 0x17bc1c1838106a2 0xd140c9818d0016 0x83c30a839084e7)) (q (w 0x42e681f70c76 0x28c40586fc86b3 0x1c040db81e101fe 0x1c0c27886b5118e) (w 0x64c13986270a5a 0x5441c1838113d2 0x63400585ef0592 0x1c9c27984cc84e7))) (q (q (w 0x40401d43918e72 0xd2e030834a8077 0x1dec39788f90e81 0x16c0c6812b0326) (w 0x17d437744cd84e6 0x23e4278c6bb0e96 0x1c9c2a483908c2b 0x64c30a83918e72)) (q (w 0x13341c1838113d2 0xde42f7827300b6 0x8ba139c18d0016 0xeaa266c24f0012) (w 0x9a40758241049a 0x2a22b5c00f0ad6 0x185636686fd012a 0x11e3a280470a55)))) (q (q (q (w 0x185402388c712b1 0x51c092812d003e 0x16ec0d9813b0282 0x8542fb85fb0bba) (w 0xde4164815905a2 0xe041bf838300b6 0x5c02440478342 0x5040a38021025a)) (q (w 0x177c2d881b301e6 0x1403985910b1e 0x13b406b80bd008e 0x16541d5850709ce) (w 0x9340f4825504ae 0xe0c0c685ef0532 0x3c15781270016 0x1e7c342858b0b02))) (q (q (w 0x191c33d85110cfa 0x125429d84d90d06 0x12200bc4bd05ca 0x4ec0a0814b007a) (w 0x52408f40218366 0x11e0a08434807b 0x4b4092813b0869 0x84283803d008e)) (q (w 0x89427683ab01e6 0x15416886750446 0xa64134805100c2 0x162c2c08383031a) (w 0x191c33d85110d0a 0x162400781f70d06 0x16cc2f085bb0b6a 0x19940af85f90482)))))) (q (q (q (q (q (w 0x19f43cf80170c0e 0xb94139853b09b2 0xdec24a82af097a 0x49c2f7800b06fe) (w 0x1f7446385ec8043 0x8410782d1010a 0x19ec288801703ee 0x3c139853b09b2)) (q (w 0xb9425e84950532 0xdec1c0837f0706 0x20ca00bc1270016 0x8624a834f0a76) (w 0x12f414c801704e6 0x54a00bc12705ca 0xa0c387403d80a2 0x542023c70d0e2a))) (q (q (w 0x6c421a4017802e 0x6c23b84ff0a06 0x171413489690cc6 0x141a024c24103ee) (w 0x93412a83ab017a 0xdec1bf80610092 0x3c1a781270016 0x19f43cf82990042)) (q (w 0x191c33d865b0a22 0x125429d84d90d06 0x1ca024c4bd05ca 0x7dc2c9896900a2) (w 0x1ce205ec00f0482 0x5d435c86ed0bea 0x2f412a85070342 0x19ec3cf85110092)))) (q (q (q (w 0x14ec01084d90cfa 0x125414c8273069e 0x6342f782e5097a 0xdfc1c1801700b6) (w 0x49c005837b0702 0x44c36e401782a2 0xc343a04049820a 0x47e1a782aa81e7)) (q (w 0x49c18680170e16 0x232200bc12704e6 0x49635c86ed012a 0x1b9a0a0c4b30a1d) (w 0x5a0a3c6cf0bea 0x1c5200bc1270326 0xe0c2788149919e 0x49c00585ef02a2))) (q (q (w 0xbf40b488e88297 0x23b40a584e90c6e 0x19ec3e8879f0562 0x125414c84d90cfa) (w 0x63400582e5097a 0x5a60308017024e 0x14ec112c30d0e15 0x6ca0b4c12702d2)) (q (w 0x41437341b3874e 0x231c29386cd0c2a 0x4b400f837909e2 0x1ff41ef814f0882) (w 0x141c1df84330242 0xedc33a84ed0366 0x14402a82d1050a 0x163c2f08073000a))))) (q (q (q (q (w 0x1e743cf85110cb6 0x19ec0af82410b02 0x7b40f986850cfa 0x14ec01084d903ea) (w 0xe0c1bf838106f6 0x12f424a82990592 0x2c2f7818d05ca 0x5a402d8017024e)) (q (w 0x47c112401782a2 0x1b7200bc127002e 0x1b0c39787410cd6 0x48627d88e88043) (w 0x82096c56f0bb5 0x5c1a7835b061a 0x64c09385ef031a 0x1a1c37e4017824e))) (q (q (w 0x6dc0f0882501fe 0xe4427888c70d6a 0xb241c1838113d2 0x1524285402186f2) (w 0x14b431384f100b6 0xe0c1c0802113d2 0x49c005818d0bde 0x6340958525002e)) (q (w 0x1e941c84021802e 0xe0c1c0835113d2 0x183a07fc34506f2 0x23fc36586fb012a) (w 0x52c1c780f3024a 0x2c0c685ef01fe 0x2e0108017024e 0x22fc3ac88cb0075)))) (q (q (q (w 0xeba00bc6cb0ef6 0x5ec41680a3014a 0x2a010c4af0a8e 0x1ada005c1270326) (w 0x5fa01dc00b0bde 0x3fe26780f383a2 0x1b403082130ae1 0x144415a860b05a2)) (q (w 0x19f433d87d10af6 0xb9425e84950532 0x1c9c0c786ba824b 0x1d603a82b48297) (w 0x20720a7c00b0dfd 0x1ee44b44151806a 0xd4214823a82bf 0x2b4104889082d3))) (q (q (w 0x6ce19480350c9a 0x23da0f0c1490e05 0x1b3a109c17500ca 0x3e607c86dd0206) (w 0x1ad4112c18f0e01 0x95e31e870c8477 0x12640d806f0091 0x9ce0b0841d0261)) (q (w 0xaae35980690dd9 0x1bb200dc01b137d 0xeae0c483918bea 0x7841dfc1950d69) (w 0x19244d786588867 0x10cc2fa863d0dee 0x16c1c18299029e 0x136433e87d10c4e))))))) (q (q (q (q (q (q (w 0xb9424a81e10a82 0x3cc15544ed897a 0xeac26785410c4e 0xaae0f0838309da) (w 0x18409289090ad5 0x96c07b878b0dce 0x18f404a87851372 0xaac39286cd0dfa)) (q (w 0xb24154816b13d2 0xe0c1d0800b09ae 0x19ec32d862700b6 0xa6415886830c8e) (w 0x150426c867d0fa2 0x6541728495097a 0x3de0f0837f06f6 0x3dc15581890e71))) (q (q (w 0x12f40d940f783c2 0xb9414c867b0a22 0x53c07b870b0e0a 0x1f4414c86490866) (w 0x189c02d84d90cfa 0x12f417281e10a7a 0x2144164125892a 0x16c09282568557)) (q (w 0x4960f0853d0c4e 0xeae0ca81890d71 0x187a276c12503c2 0x12f414c872f0366) (w 0x1bfc0c483bb05ca 0xb441f287328367 0x15c40308051017a 0x12f414c860b06b2)))) (q (q (q (w 0x2f6398800f05ca 0x141c44781070cc1 0x2f40f482550e52 0x1cbc1c8838d0712) (w 0x4940d9809d0e72 0x144414c87d10562 0x136433e879f0cf6 0x16c25e82e5092a)) (q (w 0x78407b853d0c4e 0x624276814f0016 0xca42d140bd83c2 0x2f605e871281ef) (w 0x4963d5844911bd 0x6ce20e8439079d 0x1b3c36c8101111d 0x5a6194816883d3))) (q (q (w 0x5ea12ac3b70789 0x1504313835980b6 0x12bc0bd4389895e 0xd8415389e6871b) (w 0xb24154870b0042 0x10cc1c48715095e 0x2f605e81e106f2 0xe2641085c70db9)) (q (w 0x1c021c8c42912f9 0x78405e83e58312 0x7860ca868e817b 0x10ce3df89150dad) (w 0x174207fc0ff0df5 0xd1407f81e10f7e 0x2f41a8834f0706 0x51c41c89e881ff))))) (q (q (q (q (w 0xd3c1a880ff013a 0x1d6207fc0bd0706 0x51e391877b111e 0x1c4a0f0c1e90db9) (w 0x3fc38541e98f7e 0x1acc0ca86ee8893 0x1ac40ca86d689db 0xd6c07c84ed01f6)) (q (w 0xb24154864b017a 0xde405e834509ae 0x13b604d818281f7 0x3fc22480fb018a) (w 0x1c3a07dc2c9099e 0x20b404289690cde 0x136433d85110e0a 0x19ac44787030a7a))) (q (q (w 0x125414c8077020e 0x3ec36882e5097a 0x112405e835b029e 0x3fe0ca874881f7) (w 0xe76267839d09d9 0x1ad41ce81e901fd 0xca405640ff8592 0x8438941e9806a)) (q (w 0xd1422480fb01fe 0x863808379017a 0x1c0a05ec189103d 0x41c36b40fb919e) (w 0x62407d40ff8226 0x5da010c021073b 0x8438a44498966 0x14ec1bb84028043)))) (q (q (q (w 0xdde17284bd092a 0x15520efc1b903bd 0x14ec08f83770b1a 0x12bc2e7817686ef) (w 0x202c45744038e26 0x19449a84f1810a 0xddc35a87010806 0x742c685768807)) (q (w 0xac416589c5001e 0x1443e885110c8e 0x189c33e867b0d06 0x100c2a084d90ca6) (w 0xb9425e84950532 0xd1421986688807 0x77a219c351069e 0x1cdc36a81cf0a92))) (q (q (w 0xd4401d84330e4e 0x1b2a01dc403069e 0xec0ca86b90d1e 0x100c1a2834f06a2) (w 0x1a435a403b8042 0x100e0c786b483bf 0x1c401e403b8076 0x271407583da807b)) (q (w 0xb9424a8299056a 0x35c4dc43db8a82 0x1a0c02d8647074a 0xb2415484d90c4e) (w 0xb9425e849509ae 0x10ce32980850742 0x9ac11186190511 0xf6c07889c3049a)))))) (q (q (q (q (q (w 0x271431383a30562 0x1a0c323867d0fa2 0x19ec28882cb003a 0x12f4172849509b2) (w 0x88e2a086530532 0x1c4c36889150e01 0x88c1a8834f068a 0x8401d809d01f6)) (q (w 0x1dd201dc0fb0312 0x194a126c72f0c7a 0xefc07d43db8556 0xce627583388a17) (w 0x1b421edc53d07b5 0xc4351450f80ee 0x149619487a88063 0x16c293c38d0e25))) (q (q (w 0x3ec1ed82ab126a 0x922295c7010042 0x13cc257850904be 0xebc1da83950e26) (w 0x149c05180a504f2 0xd1441686530a5a 0xf6c295870b0556 0x8401d80fb0a16)) (q (w 0x3dc39d40218e02 0x97e4da87588077 0x239a010c39d0041 0x8438a42ab80ca) (w 0xe041a783768043 0x1aec3f486ca86ef 0x22c1358240872b 0x19c1d4837d13da)))) (q (q (q (w 0xe52045c381013e 0x194c02d808b06ee 0x215c34186470702 0x14d426c867b0a22) (w 0xa6401084bd092a 0x21c3c1408b85ca 0xb9425e82990bae 0x210c35a80891032)) (q (w 0x21401088f70892 0x19ec3d385110ca6 0x12f4172849509b2 0x144442b801d0e06) (w 0x47c1c086530cf6 0xd1c1a282b704a6 0xa6404582b506a2 0x14d426c867d0fa2))) (q (q (w 0x12f417284950042 0x22446486ec810f 0x21404387270d72 0x8429a83810ca6) (w 0x1c3c20b8632810f 0x27e0e689b68117 0x16ac49186cf0dc2 0x19ec28882990c6e)) (q (w 0xaac033805d00b6 0x136433e87d10d6a 0x12f417284950a5e 0x1763818021071e) (w 0x6d437481610ad9 0x841c780f9029e 0x17446d80870da2 0x1c0438180210a5e))))) (q (q (q (q (w 0x21e488817480bb 0x17407cc8ff0e25 0x18aa02ec7010e06 0x19c2b885e50192) (w 0x194c00e80510d6a 0x13a43d3851904e2 0x136433d85110596 0xb9424a80210a5e)) (q (w 0x1ad2033c299097a 0x14bc32980670112 0x84c1ca40678042 0x19e02e806700b6) (w 0x48433a83d90771 0x14642ea8601033a 0xa1208fc4e90f4e 0x11d42d2867507b2))) (q (q (w 0x7424a81cb011a 0x9c430385e702ae 0x144416587a70a32 0x47c14c84bd05ca) (w 0xb2c28c82710c0e 0x1e7c28887a7056e 0x19ec1ab83490fa2 0x136431386530cfa)) (q (w 0xa6429784e90f62 0x8417284bd092a 0x1c0c02e806701f2 0x254374405d8e02) (w 0x5d418c891e80cf 0x14bc26c867d0f3e 0x8417284bd092a 0xd2c134815a823f)))) (q (q (q (w 0x16c08f80868243 0x236c287811e810f 0x3e404380210a5e 0x184090405d80ba) (w 0x174381406180da 0x7bc114405d8e02 0x19d402a85c0810f 0x7dc47582fd077a)) (q (w 0x14dc24a800f055e 0x1c1208fc60709d2 0xefc02e408b8116 0x56e0dd88c48243) (w 0x20f417e81ed0869 0x12f414c82af023e 0x165430386650f3e 0x13a424a82e50a6e))) (q (q (w 0x9344478752823f 0x1544798214833b 0x95410a4005800a 0x140398001001a) (w 0x2743ce863d033a 0x1c3c033825a800b 0x1444168800512d2 0xe2c2e685f709d2)) (q (w 0xe041c78389070e 0x2440008072800b 0xac41ad800500a2 0x1f4433d8299023e) (w 0xe2c1c3838f029e 0x16742c984e90b2a 0x19f4090809d0c6e 0x8402e853709b2)))))))) (q (q (q (q (q (q (q (w 0x624a82e5097a 0x1c12002c1ed04ad 0x1bc2006c9b903d2 0x3404a86f5111e) (w 0x135c16482a9000a 0x415b88db0712 0x136433e87d10532 0xb9424a805d0a6e)) (q (w 0x841c78381097a 0x1a72000c121029e 0x7c05488cb012a 0x13643418605045e) (w 0x3625e82e5092a 0x340a3883903c1 0x2c1c485b9049e 0x8aa006c0210a26))) (q (q (w 0x144410782d10026 0x4e34186050cf6 0x4c00bc38d002d 0xb24157800d0696) (w 0x14dc26c85130532 0x12f4172849500ba 0xe2c1c3838f0702 0x48404e814f0042)) (q (w 0x1415840138002 0x136433e87d10026 0x12f4010805d0a6e 0x5c17284950532) (w 0x17429b85130592 0x48404e80210702 0x1400b40138002 0xb240008013056e)))) (q (q (q (w 0x19f43e885130532 0x125402e853709b2 0x841c084bd05ca 0x1b42000c121013a) (w 0x4e010853711b6 0x7b438981b30e19 0xadc02ac1e7002f 0x19f43e8829900b6)) (q (w 0xb9425e853709b2 0x40412f4067892a 0xd429240738ef6 0x254382870b023f) (w 0x1bd40b486f0833b 0x4c033819d833a 0x16c03b82b703ce 0x19f43e882990002))) (q (q (w 0x125402e853709b2 0xe3c1c084bd05ca 0x6090814f0042 0x4863a981e90ee9) (w 0xe2436c87f31365 0x165c06485bc8367 0x13a43d880910386 0x1e9c482867d0a66)) (q (w 0x144414c82cb003a 0xb9424a84d90cf6 0x8429b8653097a 0x1eb40ab84468193) (w 0x34304823d109e 0x1b42cc859d0562 0x1f440a9809103de 0x743d3814f0cfa))))) (q (q (q (q (w 0x14406482cb041a 0x144414c812f0ca6 0x125429b84d90cf6 0x27401084bd05ca) (w 0x1f2a006c05d0002 0x1841588159099a 0x23540e284ef010e 0x1e9c33e87d1001a)) (q (w 0xb2c00e86830c0a 0x4bc32980510192 0x136433d85110532 0x12f417284950a6e) (w 0x174000809d0042 0x1a041438030801b 0xabc05680d70012 0x88c19789b902b2))) (q (q (w 0xaa400683a11302 0x1a0c32384d70592 0x194c165801d010a 0x8840a7809d0002) (w 0x136433d85110532 0xb9424a805d0a6e 0xada004c021097a 0x19f43e88009000a)) (q (w 0xb9424a84d90532 0x8402e8537097a 0x1dc0098066800b 0x174002802100b6) (w 0x8440644005829e 0xe240ad808b028e 0x54c007806d0366 0x21433e87d10016)))) (q (q (q (w 0xa64165801d0412 0x125426c867b0a22 0x14404e84bd05ca 0x2601085370ca6) (w 0x161a006c63d0241 0x9641208269001e 0x13bc2388271001a 0x2446a81c508ee)) (q (w 0x1e9c33e879d0fa2 0xb2c00e8085029e 0x136433d85110532 0x1425e82e5092a) (w 0x14dc000865300a2 0x5d2004c02100ba 0x10c007c1d90342 0x71405a828901a2))) (q (q (w 0x173404885a90c2e 0x172c135859713b6 0xd1c4dc80d70f92 0xe844c08223069a) (w 0xb2415480510012 0x1a142d785f109ae 0x1e9c48286830c8e 0xa64165801d010a)) (q (w 0x125426c867b0a22 0x432984bd05ca 0x274010805d0a6e 0x17ca004c005029e) (w 0x1bea009c4950692 0x1eb2021c38d00e6 0x10c0e2808d04d2 0x14dc00681f50026)))))) (q (q (q (q (q (w 0xb2c00e80850f4e 0x144414c84bd05ca 0xe9c0ec400d84a6 0x11c422288b3019e) (w 0x48c1ef4013876e 0x120400981c30a2a 0x2440018059076e 0xe1a382530f3a)) (q (w 0x11c422280cf001d 0x16dc1428003038a 0x1f242e5826b0b2e 0xe841a389b901ae) (w 0x189c15b8253001a 0x135c16482a90012 0x1f4434285f10016 0x1a0c323865b0cfa))) (q (q (w 0x7404287a7120a 0x19ec28882990596 0x12f4172849509b2 0x17429b80010ca6) (w 0x140a7809d0042 0x1d4c25789428007 0x26057832904be 0x2408880f70d51)) (q (w 0x57438580310412 0x7d445981a903b2 0x9c406d8269050a 0x13bc23887cb0f5a) (w 0x23540e2808d09ce 0x1a142f8819d0a66 0x7404287a7120a 0x19ec28882990596)))) (q (q (q (w 0x12f4172849509b2 0xd1401085370ca6 0x1b42004c25303ce 0x189c15b80091302) (w 0x14001805b00ee 0x1a0c323867d0fa2 0x136414c8001029e 0x1254010805d0a6e)) (q (w 0x1741df84bd05ca 0x96c38740018e02 0x1c0a002c20d0007 0xe3c37480951192) (w 0x40c4818f0d6a 0x100c00040098042 0x7342b48834801b 0x4e00f8134801f))) (q (q (w 0x1ba2018c9b50e09 0x25743294043871e 0x84172852f0f62 0x8dc39d40518012) (w 0x964100822f04be 0x1eb423b824b049e 0x2a400f88dd0a36 0x7a4134818901fe)) (q (w 0x1bc0388209003a 0xadc165805b00c6 0x1e7428887a70c0a 0x19ec34180850fa2) (w 0xaa426c86530cfa 0xb9425e84950532 0x14400480010042 0x1762fe82ca80b3))))) (q (q (q (q (w 0x6e43fd4061800a 0x18412f86d90e76 0x223c04a80a9003e 0x14dc381406181fe) (w 0x14840df883500cf 0x18341e484370276 0x199c33884ef0902 0x82c10689c30b72)) (q (w 0x14b424a8299041e 0x5b40b8806f0042 0x1a6c314879d0002 0xb9425e87950c5e) (w 0x11402080cc80db 0x16141ae802f066e 0x18c4e180070c72 0x67a003c07100de))) (q (q (w 0x18e42d085b301ea 0x3d2017c35d0c6a 0xa2c06686190b66 0x44017823f066e) (w 0x8ac11380070046 0x8429b800b00da 0x16bc000806f00c6 0x1e5431686030c62)) (q (w 0x1e22003c2e5097a 0x120420584e71292 0x5143868209041a 0x1c1278903044e) (w 0xd1402884950532 0x40b681710a5a 0x18b430186290f3a 0xb9400484bd0f2a)))) (q (q (q (w 0x223c04e80850e0a 0x1bc03086e901fe 0x24296805b0002 0x14dc14c84bd05ca) (w 0xe84010805900a2 0x1c14106805c800f 0x1c054801f0006 0x16c03780ff111e)) (q (w 0x417284bd0532 0x8402c85370012 0x160428004800f 0x4601881130075) (w 0x19440428005800a 0x1f1c30d82090a22 0x16429b8007056e 0x8417284950532))) (q (q (w 0x2f436e40078012 0x54c134847b0047 0x1bc038801d1372 0xadc165805b00c6) (w 0x1f4428887a70c8e 0x19f433d8683010a 0xb2415484d90ca6 0x12f424a84d70532)) (q (w 0x24000802105ca 0x1c2a017c007013a 0x1c01780318a6a 0x12003c00d0042) (w 0x144416582090312 0x1364329867b010a 0xb9425e84950532 0x1c12002c0090002))))))) (q (q (q (q (q (w 0x1c0288055135e 0x10a40984007801a 0x261a017c161001b 0x1cec3ac86d90abe) (w 0x1062db860a8077 0x624001820d0021 0x194416580850412 0x12f414c861b0a22)) (q (w 0xe004800105ca 0x3fc44780170075 0x16c03780050a6e 0xc15882b503ce) (w 0x1c0288021092a 0xe14c82e50002 0x16c03780231371 0x194c3138433010a))) (q (q (w 0x426b82c90552 0x2401080030062 0x77c3134003800e 0x160018001000e) (w 0x1b1c106800d0d79 0x21428882cb04b6 0x77c15a89350c36 0x1429b814b02c2)) (q (w 0x5ac01084950006 0x4003818f0012 0x1bfc14c84bd05ca 0x215438840018016) (w 0x9f2002c7010007 0xc9c2704007882a 0x15c39b40098856 0x152c4b9400b8e6a)))) (q (q (q (w 0x464a38712801b 0x55c00bc14d0259 0x402d80048043 0x26041a889288047) (w 0x438840318532 0x11603b80048077 0x146077834f0125 0x1c3202ac0010009)) (q (w 0x79c0f6842f07a6 0x1f443cf82b70a02 0x1c1414c89690c52 0x1c2c45480090e1e) (w 0x6fc38984e900a2 0x6840dd86b502fe 0x227c04284a90996 0x401d80450046))) (q (q (w 0x8e01d84cb0306 0xb2438a80f30135 0x11401181830996 0x8e01d84cb0002) (w 0x5ec0bf83d70101 0x12a426581d50552 0x11628980230076 0x60a028c56313c9)) (q (w 0x11601d84cb008a 0x2040de80a51349 0xaa402a871502ee 0x8c01d84a903aa) (w 0xec2658183008a 0x12a449387028047 0x11601180b90076 0x2040ed80a509bd))))) (q (q (q (q (w 0x1c0c0bd817f02ee 0xec25484cb0552 0x11401d84cb0306 0x2742011c7010046) (w 0xb7c01d84cb0952 0x1c4a011c0230e02 0x218a022c4490376 0x15c3c14055882a)) (q (w 0x3ac3e04059808a 0x1b7c3ba838106a2 0x17624e846b0532 0x18f427080a50661) (w 0x214028805d0842 0x1c44265848f0592 0x1640c182a90002 0x126c24e87110996))) (q (q (w 0x11438640598002 0x174040863c80c3 0x1840c182a9010a 0x123c02c80091322) (w 0x126c24e87110996 0x23fc3a140098002 0x11404040598f06 0x108431e84e1014a)) (q (w 0x60c26582a900b2 0x1c44265848f0012 0x26000849b093a 0x1c34210868d112d) (w 0x126c00087110012 0x10843a94009893a 0x1c4426584e10fea 0x400482df05c6)))) (q (q (q (w 0x2c24e849b091e 0x2600080230936 0x1f02005c01f0455 0xfa200fc38301ca) (w 0x57c3244023889a 0x15744a440458532 0x10e420e83cc80b3 0x9ec122839e80bb)) (q (w 0x3dc14883ad040e 0x81a030c55d02d2 0x1860b4806106d6 0x32031c32b1331) (w 0xcac3ef406d884e 0x1ce3e9864880e3 0xf7411384410afd 0x109c1e34087841a))) (w 0x117 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,12147916920),(2,9933094964),(3,9187586561223645790377),(4,6235576014846575681588),(5,99136972084698533400723524),(6,140204444647656),(7,1013416030373150879),(8,136904298406012),(9,15570640905),(10,4685909879624235917343),(11,32945590042491546430193692),(12,140754200338601),(13,7261830582517546880698291272876055),(15,21270041497080061025804663766386991126),(16,274855634311405921422960656412),(17,127558852665542),(21,812120101089506725772176728081),(23,13490462889),(24,2576153251072574496536709065580564),(28,15906078861),(29,136346421878869),(30,25691629156803867679301638),(32,162184005533772),(33,86869942198359),(34,255046176864330880180107681814),(35,8456552548),(36,477899262766580139683649945621),(40,136905574064297),(41,96768365895825),(42,1153058410180960425),(43,16980582569),(44,1139548160047980764),(46,139104597352617),(47,1121530462063894697),(48,345768926251986704783418882359792153903257),(49,136904298537113),(51,105561774350457),(53,1139547611433017559),(54,140204444647593),(56,1139547611433017497),(57,106691430237673463931879497),(58,462803294684619730932875966114635759132678),(67,32704756805979872475730514926900489486625306910788),(69,139104932790441),(79,15503728799),(88,7859218286896569548936),(89,10404224882845128286229),(93,76775497453693314849685680),(101,17113989184),(105,19275915564526236647572706930163220500),(116,711654512695975969),(118,106390194929471082819952657),(121,17114775711),(123,1013420430365892761),(124,12953493628),(125,2089024),(126,6235715653377287422097),(142,1153060606586691772),(143,8301940149613803806870),(146,60819442221795472743220150319228502086),(149,1843241),(156,136351522816152),(158,1117009261793714201),(159,16712015912),(160,1031430429687914649),(161,77379554481079565961142425),(164,1581182),(168,110513871986841),(192,855787295441338516),(201,11275280449),(224,1819524072808636460),(227,77077323026172059369865375),(235,38388006895679902000398401),(241,1153027619291398303),(245,107599010100150317097787465),(248,812120101569158100485777981445),(254,127558718496969),(274,12080586777),(285,12080840825),(298,107598678058758090038738980),(301,1892502),(307,9408979025203169960124),(311,871547570167862407739535269919),(313,15369511081),(314,16980582616),(315,1071984270166859976),(316,9445746396616225054880),(318,1108013067185864904),(321,17114652901),(322,30830929165428868883472390),(335,12618036865012607426579),(342,616563660990074482535658275016),(345,12544200349672429617172),(348,11274821685),(349,15369674953),(352,9335065929974743072916),(353,9335065929974743187604),(354,8117535783463230546077),(355,71334740735372763992096820),(358,12617996333166656798742),(361,1153060608667254972),(364,999917878962077846),(365,9076798003793396162710),(366,9445872512251077689564),(382,114852638899400975483502684),(385,14093884498193632993367),(390,1843368),(395,977365239832690760),(396,7707793551371222192562556990300189),(397,9445746397716005167305),(409,5192910944804581875748044407046296),(412,126035128804232467466305562),(417,1139534415481462938),(428,16376045589),(431,1139534415213011140),(433,9445872496856035664072),(438,125907034873884),(439,1153061709319676109),(442,1135030266232471708),(454,16980025492),(456,9445795938959898312873),(461,9445881522749001441487),(469,98966248038465),(472,1153061709319749791),(473,77379554463061318557016224),(479,10201538625),(481,140204713124072),(491,1144019871287419031),(494,886400735498763035597402202185),(496,1135041259402338457),(498,12080586817),(512,129757943210197),(513,10201538613),(527,255046176864326375480163336233),(545,59485346393230877836646678015892307972),(548,15369470133),(551,1035953272983052388),(563,19275996696640531701773554442528407620),(568,14093889002892771967038),(576,126035018231867610875183154),(578,4638903492812208502608389147501992013629898825),(579,1148554810553467081),(591,107598235332395619655786537),(603,15638241505),(621,1121530463204942039),(625,140754200363224),(626,4095636601008770613294),(630,135254292807832),(632,9408406978977970987031),(648,3383639),(654,117110941851805),(655,21270224108098389977810386484313161760),(657,77380661420849021732069598),(660,3671433088694405910588113956806729),(673,9408979025203304448222),(678,1148554810553540824),(679,1148554810553467073),(697,127243722573444371188432916),(698,38388007003775089955758153),(700,140203706351847),(702,8458081755156015568616188358983740),(705,9335160520959879397580),(717,139104663568468),(719,3547417),(723,3318043),(725,67963718160773255231715762716331360260),(726,63477573699765219866489383506567381071),(735,216057927548972),(737,217707194990636),(740,990910129817165977),(742,216060075294796),(745,16980582632),(746,115457138711701986000478267),(748,3252537),(756,107598382910851808959569961),(757,115457101809208290205089886),(759,11275280409),(769,3481929),(770,3514697),(776,316949224343209240451831373846),(777,31133566489239492302766102),(782,139654620700759),(783,8412616116498780954676),(785,3514709),(791,3514711),(793,15571148998),(798,15369412756),(803,3514721),(804,102762421323925919114084425),(807,9371972920119111884869),(810,103065206253218178899132484),(811,3481957),(813,3383655),(814,139104933036201),(815,3481959),(821,106115020071065),(822,125356406153333),(823,17114652841),(828,140754200223957),(831,38388007003775639376035900),(836,869298093987987519),(842,3137877),(843,32705069114394032561562431790843370025581464289321),(894,1144031963700273247),(934,7379386762146062336052),(943,1008923978503233625),(948,115457138711705835902058558),(953,21270102396309607776060447882478239766),(969,103366958043230825345597513),(970,103367511432038939215175702),(971,63145226135999178799926349408452124740),(972,14093889002891698135102),(973,77077323026176458423279776),(974,3416421),(975,3416445),(976,21270183535851542438757256940415844384),(977,21270183535851542844599138460688384032),(979,3383679),(983,977347096280104984),(984,38388007003775639510253630),(985,9408979022452780179644),(986,8117540287063797440665),(987,16712114228),(989,633900564749459787656670986364),(990,9445746397716005191881),(992,21270041497080665636292930020198055958),(993,21270224100671354684636769964616515616),(994,103669669072943054303297556),(998,115457138711705833821421599),(999,1153058408301666473),(1000,3416405),(1002,21270041497080665636292930020198367264),(1003,127008962699462),(1004,127558852731081),(1008,3449173),(1009,7748727258272121498163080170037273),(1010,9445881522748867313852),(1011,8412724170455587283040),(1013,140754200232137),(1014,689132662241525788),(1015,8006697660043565269044),(1016,9445746396615218036889),(1019,136905574121688),(1020,1121530462131003561),(1023,140754200461528),(1024,1103491867922202676),(1025,9187586568370605596841),(1026,9335178524913699397813),(1027,9445872513898734166197),(1029,17114341526),(1031,14429986975),(1032,2793781),(1033,107900356057288093106585673),(1034,19275915559573569796066474858350149652),(1035,139102516584605),(1041,3449209),(1042,16577429685),(1044,13490266248),(1045,77380587521269540660576461),(1046,2089110),(1047,136904768659609),(1048,9445804950007913750725),(1050,1153027620230996128),(1051,1761430),(1052,139100368904345),(1053,9445872482559699689625),(1055,1121531562716471449),(1056,7969898751338826875025),(1058,1157562003633455128),(1059,1121531562716471497),(1060,1139547610493419735),(1061,711652310518341665),(1062,75264229462674642682151064),(1065,2596457951153457568679633971986452),(1066,16711590036),(1067,103367843486943064869191750),(1068,19275915527383199544317861489042161672),(1069,21270224100671354205007912149505785888),(1070,3121495),(1072,1153049055405645905),(1074,1153058410315186357),(1076,1153060609539883240),(1077,841837009926003066741935742996),(1078,21270224038765284928116369316135837725),(1079,77380550686333686760734924),(1080,812120101089475198925517692953),(1081,40546159957483209542271813303606616084),(1082,4095636594410358423596),(1084,139104597377253),(1086,139104933036264),(1090,136904768676053),(1091,9371815276538021797928),(1093,174245343525695835658299448855886597185565),(1094,4095636596059961507884),(1097,1121531562716496053),(1098,134155989721293),(1099,140754200363189),(1100,136901949644953),(1101,2596457943597154669238087837810717),(1102,103367843513964111937658905),(1103,16711647413),(1104,140754200477925),(1105,2393611563733162676467502080507924),(1106,1153058410315129045),(1107,1121531562246709441),(1109,846786653983331405525146026057),(1110,102762421305909871135719444),(1112,136905574064344),(1113,38387490413869084560539692),(1114,16711950537),(1115,136904701649112),(1116,1121530463137751241),(1117,1761433),(1118,1253462),(1120,16510541977),(1121,2015255),(1124,12953313430),(1126,17114775745),(1127,2089153),(1128,1035945576267300947),(1129,140754200232117),(1130,115457138711704184554004511),(1132,15503704214),(1136,13208332683068834390054),(1137,114852638899398225093468220),(1144,136904567029929),(1146,15503909065),(1147,869298644079050780),(1149,107598678076773038438522948),(1150,139104597057717),(1151,16980123829),(1157,484604630923350162772048779752244475830340),(1163,2576175539736011340464119670374431),(1164,17114800359),(1165,139654890217693),(1166,871548477895258300936567914521),(1168,117110136283164),(1169,106115020071060),(1170,1153027620096704657),(1171,134153372082204),(1173,21270000932261458332952081026183856148),(1175,130307430351045),(1176,108203214755541699263078479),(1177,1765480330611507246),(1179,1153058408234393753),(1180,117110606307481),(1181,140754200207561),(1182,1556503),(1183,126458804224199),(1184,9335178535360133865692),(1186,9224480056518159024340),(1187,139104932864153),(1190,1121523865665151129),(1192,139104933019864),(1193,1139547611432943809),(1194,136904567431384),(1195,139104932790487),(1200,17115859209289541455071325853751853129),(1201,17114800357),(1202,174244179944084812892511682725465024897055),(1203,115457138711705834291388478),(1204,103366958002694580072947734),(1205,139104933036261),(1206,15237474531176885067814),(1207,1153058410180960485),(1208,633900564823228753952791658648),(1209,140754200461544),(1211,2576153250166027710283027342082068),(1213,255046176716743414041964478484),(1215,102762421346446116274118676),(1217,21270041497080061025804663764105273366),(1218,9335065933273747423377),(1220,7969898756286629200020),(1221,871547570167862409938759852063),(1222,1153058410180960472),(1224,9187586568369598701721),(1226,77380661308244735987212496),(1227,140754200232105),(1228,136904298922153),(1229,7969808679346547925142),(1230,1153060609539883209),(1234,140204713124056),(1235,1153058410315030681),(1236,8458066897759923964227587458506773),(1237,846786653540582525608260788249),(1238,14295670937),(1240,139104933036263),(1243,1892542),(1244,5030592243528567645568295047970964),(1245,487338849888236706186831970438570788069413),(1248,21270224108098994920349051613742800928),(1250,871546361242042795309518037024),(1251,7859218291844841676948),(1253,5030592243528567605032049909596305),(1254,21270183535851542438757254739848855581),(1255,130306356609221),(1258,99516071190612),(1259,136905171468519),(1260,1035953266741813289),(1262,4650168178185767948605416452004964240816775205),(1263,2109625644956638050465994297081897),(1265,16980582629),(1266,140754200461481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1885740,get4 s1885740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1885740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2361e889cf0799 0xb8c36188b50d79 0xac2048c2e705c2 0x242c15840938caa) (w 0x1a4c27f40b5893a 0xac4049862308ee 0x2f624e843103e6 0x2792064c10b1309)) (q (w 0x1c4425480cd8a5a 0x1c0a004c0090002 0x10bc04940cf81f2 0x196c0f683b7010e) (w 0x192431086030c36 0x7ec1e740878532 0x2c09a40938876 0x36e27e83c081a3))) (q (q (w 0x1c0207ac32d0f9d 0x1f444ee40098012 0xa644b486130c52 0xedc0f682e30942) (w 0xadc0b783c481ff 0x12843e8879d0902 0x42c2ff80d08217 0x2414c83b7041a)) (q (w 0xea068c1ed05c6 0x61c00441118ac6 0x1e26580068243 0xe04471885d0f29) (w 0x1c2c38a8123869e 0x1c52096c4a1034e 0xf42b9412f8982 0x54471801d0d22)))) (q (q (q (w 0x69c250829903ae 0x1c2c38a813b869e 0x274004812f025a 0x48e09d8122825b) (w 0x262a096c1110259 0xe0c4b2412f8706 0xec2a5812c8277 0x4440c386c2825b)) (q (w 0x48a0a2c12d0012 0x2114091c1a70942 0x21120a3c009030e 0x5140c381470982) (w 0x4b601d8009025a 0x1c4a0a2c29912c1 0xb84385412d825a 0x1d1a088c111025a))) (q (q (w 0x4096c7790ad2 0x158c2b28740828f 0x1a220a3c111028e 0x140c3b4814b8342) (w 0x18bc3cf869b029f 0x1e540b080d70c52 0x130427483810f82 0x1d1c29684a10532)) (q (w 0x1e3a0a9c78d069e 0x2404281530aa6 0x51c00081110e8e 0x1e9c349814e82a7) (w 0x16c15a861b0c46 0xa6416482a91372 0x226c371414f89d2 0x5840a780d7020a))))) (q (q (q (q (w 0x14b4250878f0702 0x154c3c6834f0742 0x240a381530d92 0x53e00081110e8e) (w 0x6fc0d080d703b9 0x1da40b08503123a 0x14b43c784e90702 0x190430d87a70e8e)) (q (w 0xad431186930fa2 0xa643c6834f00d2 0x240a785530942 0x51c00081110e8e) (w 0x51c405861c828f 0x444000874702a6 0x15940888702828f 0xb840964147828e))) (q (q (w 0x4b60008111028e 0x4b42b289990e81 0x4440a382df05c2 0x4b627d83c08223) (w 0xedc0f680ff008a 0x25a4314879d0942 0x61c38141478532 0x266419586b50012)) (q (w 0x3443bb414f8076 0x34600484e90246 0x1df43c5834f010d 0x34600484a101a2) (w 0x34426084c30f15 0x54e0e8889881a3 0xd3c2be8641025d 0x5663bb86f90a7e)))) (q (q (q (w 0x12143ce812d0215 0x5642618087076e 0x25c400380d102a6 0xa64164822103da) (w 0x240d384cb0942 0xec08889e5084e 0x13ac3e88074810f 0x1f543d086410422)) (q (w 0x7e00f812f011e 0x54c378838301ca 0x1d5426181230eb6 0xa641648971000e) (w 0x109c0d384cb0942 0x48a03ac34f0a7e 0xe0c00f408f8982 0x130c07986b31096))) (q (q (w 0x23c36689190d8e 0xd3c05e807501ea 0xa6404387af0a7e 0x69c26584a10002) (w 0xec21384e30012 0x83409d401f8222 0x54c3bf844f0dee 0x3d43c28753000e)) (q (w 0x1b1429f834f011e 0xa64164801f0eea 0x44401d80190012 0x6c0f58040803f) (w 0x196c32b837f06f6 0x51c1db820d028a 0x1d1430d86210986 0xd3c39d80070c92)))))) (q (q (q (q (q (w 0x1aec3a0874301ea 0x49c14c82c9003e 0xec00c814f0012 0x109c4b8401b8222) (w 0xe8a00fc2c90442 0x14c4181885310c2 0xd3c14c84e90702 0x228c1c186ee8083)) (q (w 0x130c3a584f101e6 0x7c39d842b0082 0x186c3d3809d0996 0xd3c15a87d10c82) (w 0x4d200fc2990e82 0x1c2718633046a 0x48400f8745082a 0x1284164801b00d2))) (q (q (w 0x53c01d81110012 0x4444cb401b8e26 0x584098401f8076 0x4da03ac4270083) (w 0x6a043c633046a 0x7a00dc03b00ea 0x1d1a00dc01b05be 0x11fc0b9401f8abe)) (q (w 0xadc40884a1102a 0x6c2ab803a811f 0xec02b801a817b 0x34625189e48037) (w 0x139c3e8879d0169 0xa644b480ff0c52 0x3ce1db81ed0986 0x1e7408584e70169)))) (q (q (q (w 0x2c05440b58fa2 0x3cc05a80850bfe 0x83414c83b703da 0xedc0f680b48017) (w 0x2d605e80d08153 0x34a05ec32d0fd5 0x1c3a068c4a10236 0x34e2518973081a)) (q (w 0x1dfa015c2870055 0x1c12079c40d0832 0x132c07ac953065a 0x1e4c054862881ff) (w 0x42e251829901fe 0x1374088c4190e19 0x128c1c0810b0996 0x34e06986b50982))) (q (q (w 0x34c26580710e15 0x10643a140d38d6a 0xa643c986290152 0x42e1c084c10946) (w 0x1cec085840d0e89 0x1d0426e84df065a 0x34c35d89470996 0x10941e140d38946)) (q (w 0x4ac198410b8d7a 0x1b3408582210a9e 0x128c16482a90d6e 0x138a085c0d3016a) (w 0x6e441d87bb08be 0x13143ad86e7065a 0x48625184f901ea 0x2c091c96b0f09))))) (q (q (q (q (w 0x414206878b0986 0x1bc090805b0dce 0x17a2095c4a309ba 0x1ecc21783451026) (w 0x1b42096c1ed0fca 0x246438f412f8372 0x4dc09680f2826f 0x128c26e812f0946)) (q (w 0x17fc015869e81e7 0x1bfc0248105021e 0xa6400581ed0152 0x1bc02d816b0946) (w 0x117c41d400b8986 0x13cc1b289448057 0x12625186d10f66 0x1240dc896b0dbd))) (q (q (w 0xaa409580f30016 0x1bc09082990592 0x148a005c4cb016a 0x99c3d983730676) (w 0x12627984a30fca 0x10343c580d10245 0x137407f82990e4a 0x46c047406f8946)) (q (w 0x122047c4a103da 0x128c26e87e50056 0x25ac386402b80e2 0xac0d08299011e) (w 0x3fc03786ff0552 0x42c26580b50016 0x1faa005c70301a6 0x6dc024c7290fde)))) (q (q (q (w 0x20944ce86bc80df 0x122047c6b9036e 0x1bc07a84d7104a 0x12600584d7011e) (w 0x1e74301865f0d2d 0x12741db86290c5a 0x1cbc398861f10ae 0x83411082990e2e)) (q (w 0x1bc206873280df 0x6dc39c896b011f 0x1cc430f89de8153 0x23c39c40d18442) (w 0x13744b584a302ee 0x137403880a90946 0x12435a84cb0946 0xaa024c00b016a))) (q (q (w 0x1c02015c2a9098a 0x12435a802b036e 0x2e2ab87030016 0x1372015c18b0dfd) (w 0xb2415484df109a 0x156c005809d0946 0x128c47e40498742 0x124015830d0e5e)) (q (w 0x1c0c265800b016a 0x2c1f588688017 0xaa005c4cb0aae 0x10141e64049824e) (w 0x23e255843900e3 0x1c42054c00b0075 0x63437f400b8016 0x34e2558878816b))))))) (q (q (q (q (q (q (w 0xfac37f83fb0e1a 0x1c1401a813481e7 0x2c07980a881eb 0x3ce1f580408017) (w 0x1ad2005c00b0152 0x12ac02e40a981ea 0x3fe05486fe80bb 0x5fa085c0410dfd)) (q (w 0x2c381411b839a 0x8e10b80228017 0x2a090c1850e69 0x10942e94123830a) (w 0x2c09081230e52 0xd0415341218dfe 0x128c2298543091a 0xd1416384f30996))) (q (q (w 0x1ccc03780d10e72 0x25cc1f5840d0246 0x48427c82c90552 0x1be1d085570946) (w 0x1bc091830d0e5d 0x1c82037c6ff13c6 0x2c0378735030a 0x34626188aa80df)) (q (w 0x24a035c4c900d5 0x103c01140938836 0x4862a3839a8047 0x17aa091c3f1093d) (w 0x124417e412b8972 0x4be14e89aa825b 0xab209ac4c307b9 0xb8c02241378616)))) (q (q (q (w 0xf6034803c808b 0xc209dc49b0af9 0x105c043403185c2 0x51629889c0810f) (w 0x14a20a3c4bd0ee5 0xfbc4dd414f8a76 0x56626185aa82a7 0x80a030c32900c1)) (q (w 0x98c27183cb1276 0x142418e848b057e 0x128c452848906d2 0xfbc09a415b8ab2) (w 0x5760f6841e826b 0x22b20afc4c71361 0x109443e416983da 0x5be265875b02db))) (q (q (w 0x1441680a509d9 0x5ac4d2817f03a2 0x4a44b640a58996 0x5a44bd88590c36) (w 0x1e143278129893a 0xfdc10682210532 0x1e2c392816f12d6 0x1bc16484cb014a)) (q (w 0x644005416982be 0x5c624e803082df 0x5ce265816d0d79 0x5b43a981710db1) (w 0x2c26581731072 0x5b6265816f12d6 0x5b40b787af04e9 0x1b820b6c16900de))))) (q (q (q (q (w 0x5be3bb877f02e2 0x1bfa0b8c5570179 0x14e4436416d82da 0x5ce14c87750dbe) (w 0x8340b981ed0251 0xcc41f5883902de 0xa641648275112e 0x8844f185570016)) (q (w 0x1bfc186815f0552 0x15c037816902da 0x5a60af87328253 0x1d42048c0910251) (w 0xc3417082e302e2 0x22a048c1290122 0x1c44048812905be 0x24402d838c8123))) (q (q (w 0xc3438582e100de 0x2462ab898c80df 0x1be388805700dd 0x4a637583fb0ded) (w 0x276438e83ed0e3d 0x8c412e820082db 0xb940c9800a82e3 0xf94005417380de)) (q (w 0x1dda0bac06f05ca 0x8241f341858fce 0x67e3378714833b 0x6a638783ed0e19) (w 0xfb4363419f833e 0x67c00041b38d8a 0xf8a0cfc17300de 0x18bc34d84710882)))) (q (q (q (w 0x12f414c8381059e 0x2c29b800107d6 0x96c042806f05ca 0x1c2c269817f037e) (w 0xfb436f41bb833e 0x6540d9883902de 0xb9400584950062 0xd640378001030a)) (q (w 0x6ec0cf8175095e 0x2a018c17300ba 0x2e03782e5077e 0x1c3403083f90e09) (w 0xfb43aa416f812a 0xfcc3bf417587f2 0x1820bac1750ea6 0x5bc12d8175023e))) (q (q (w 0xb240cf85130016 0x5cc03780010552 0x112c2bc400b8062 0xfe407a40318e2a) (w 0x2a030c3eb0e1a 0x1ae2005c17300ba 0x1be15c86ff0322 0x7f208fc15f0271)) (q (w 0x15c3a3416f8812 0x61c0b4873482e7 0x5a608f83d502e6 0x1520b9c4d304f9) (w 0x2c2cd87110ab6 0x1c9a02ac11f02d2 0x15602a83ab031e 0x13b208fc25d0405)))))) (q (q (q (q (q (w 0x134c02a811b8236 0x211a02ac6b50592 0x63c38841698826 0xd8c1478248830b) (w 0xda43f883b504f2 0x1c0a0cfc55d063e 0x1c440cf81130312 0x104402041bb80aa)) (q (w 0x1c040dd870a8387 0x6ec19280908377 0x1c1a048c055095a 0x24604881bb8016) (w 0x3ee388854101f5 0x3ec38885350e29 0x924151848c81f7 0x12b419287fe83a3))) (q (q (w 0x76401586b483b3 0x3ec296870103b3 0xac15c86ba83b7 0x22e192808a83bf) (w 0x3ec0ed84ad0199 0x13144d386b4819b 0x1c3a0edc9ad0d9a 0xb2405241e19232)) (q (w 0x23fc38140a589ae 0x294392819103d3 0x14b407d80cd03b6 0x1c0c25688fc814b) (w 0x334052853903b7 0x67a052c0fb00ae 0x29438540cd8226 0x133c09081d0814b)))) (q (q (q (w 0x3ee1b784f3095a 0x12b447e80cd0475 0x1c52090c711014a 0x19c29680fb81f6) (w 0x1ec10182c080cf 0x19c38841d1863e 0x1e6a033c0a50242 0x138a090c31f0226)) (q (w 0x56c05241ef864a 0x19e005870700ce 0x1caa052c18f0d7d 0x1ec0bd41f3831e) (w 0x1aea0fbc4ad03eb 0x1c040fb88ff032e 0x7de0c980b50dfe 0xa120bbc1770e01))) (q (q (w 0x7ee16582cf003a 0x3f20a8c1510e09 0x1a7c36780fd812a 0x8464d68700841f) (w 0x1a8a109c9ad0cd9 0xa1c029c16100a6 0x1a0c32383a90e06 0x12f4033821309b2)) (q (w 0x1c02109c1f705d6 0x84c0c484ad03ea 0x7dc029870283eb 0x1ba2029c1f501c6) (w 0x1c0c2af816103c6 0x14c0fa80d703ee 0x1bb407e86a680a7 0x6243f6820f102e))))) (q (q (q (q (w 0x14c07280eb01e2 0x14e0fb800b03ea 0x14c078c05d03ed 0x14c0a881f680a7) (w 0x108c07a40fd8e06 0x214191898883c7 0x19b4167875300f6 0x7d625e846f0926)) (q (w 0x51a107c0530e09 0x1ed40568297010a 0xc8c01a83e500f6 0x19c28881f5041e) (w 0x3f402981f705d6 0x1364249870c815b 0x19c056867b028f 0x1362056c2eb097a))) (q (q (w 0x190c288882303ea 0x2b41a289c50c7e 0x7dc17584bd00ce 0x18f2056c0fd00a6) (w 0x2b40f187290e9a 0x7dc00580fd0312 0x37437440ad80a6 0x2bc03c80950da2)) (q (w 0x35c1918035138e 0x7dc02980ad0e0a 0x17340aa8932806b 0x1ba2029c13511c2) (w 0xde41c185450762 0xd41c08715006a 0x1c040c780358d6a 0xd40ca81e880f3)))) (q (q (q (w 0x24840bc403580f2 0x1740d4803480f3 0x33c02a40ad83ee 0x2b401a84f900c2) (w 0x1560fb805d03ee 0x15401a8061077d 0xd60fb805d03ee 0x34202ac20d10e1)) (q (w 0x144446a838f08f2 0xd438540ad8f4e 0x1ad40668702815f 0x23f438040d1815e) (w 0x1c0c25680d1031e 0x4d428b861081a3 0x157407d40fd8926 0xc6c49f80f681f7))) (q (q (w 0x1bc449e80fc826b 0x136433d865b026a 0x6fc0e286f70926 0x1ca207ec4bd0592) (w 0x82421e80f703a2 0x62427382cb1282 0xe3c05688d50f32 0xda425e84ad00ce)) (q (w 0x1ba433d87a70a22 0x67c08080d103ee 0x12f403380fd028e 0x15741b480d103ee) (w 0x4d2033c19f0202 0x1c14056c55d06d2 0x7dc164806705de 0x19e05780fb0d6a)))))))) (q (q (q (q (q (q (q (w 0x19c0ba80ad0365 0x19e0fb82c9015e 0x19a056c02703e1 0x110a033c0d1032a) (w 0x19a057c20d053e 0x242033c70f01e2 0x5ea01ac067006a 0x1ec35a4067895a)) (q (w 0xd4068819500ce 0x7e2ab801e806b 0x7bc033c0350e21 0x1cd2048c035003e) (w 0xd404882b9105e 0x10b419289508123 0x762048c4ad0122 0x24409c8035003e))) (q (q (w 0x7e048806f0e02 0x1be288865b015d 0x24600f89ad0d69 0x76c057c1910dfd) (w 0x19a048c01f0122 0xdc2033c09102be 0x135432e4091867e 0x9b423e82ca81a3)) (q (w 0x109c3fb40f19262 0x113416a821a81ef 0x3ee1f183e70306 0x7b432483fd01b5) (w 0xa441b140db8936 0x4d61b087bc81fb 0x119a09cc0fd0ec9 0x7b41f783b7085e)))) (q (q (q (w 0x1e042848787093a 0x16424184d10412 0x1d5c16d82d9027a 0x1dbc1a1813501aa) (w 0x1b2409c82a90016 0x4041d6828109ea 0x138a02cc361075e 0xd84251850908ba)) (q (w 0xeb402c813989ea 0x65439e405986c2 0x4f600580350d7e 0x8720a3c1950d81) (w 0x91c16d82d909a2 0x57e0a3873e82ab 0x4f406a813502aa 0xebc081810100b2))) (q (q (w 0xd0c0af40d586c2 0x40402c813d01aa 0x1661b083af0206 0x16406ac0b70685) (w 0xd841d781070203 0x8720aac00b0e12 0x117422b82d704ee 0x2fc28682d30906)) (q (w 0xebc12382a50686 0x2fe1b084f5075a 0x45c05f800b02bd 0x55409a8059075e) (w 0x4d61b083ad052a 0x4020aac1550d69 0x4061b083af021a 0x4040afc18f0e59))))) (q (q (q (q (w 0x13d409a880702aa 0x45a09ac00b06c2 0xeb41d782950202 0x2fe05f805906c2) (w 0xeb405f81390edd 0xa4409a800b06c2 0xc3205fc361075a 0x41c06a876f00c6)) (q (w 0xebc0058135017e 0x1c1a02cc05906c2 0x1641b083ad01fa 0x1cf401a873e80b3) (w 0x296052872a817f 0x29206ac15f0d81 0x4f2052c0d5006a 0x13d41b080a5100a))) (q (q (w 0x29440280bf028e 0x7ca052c36109ea 0x1afc0ca873d100e 0xd8427a80a50612) (w 0xc7c38340a580b2 0x1c22052c059014a 0x29400580590626 0x2940058147017f)) (q (w 0x1cfc081833281ab 0xaa426b836101aa 0x29605f80a50016 0x1ad42c184af0449) (w 0x91c05282a509aa 0x2da052c0bf048a 0x2fe1a18103021a 0x6e406180c9006d)))) (q (q (q (w 0x1c4404180a5016e 0x13d41b08807048a 0xc2418983110686 0x2fc2b0839300b2) (w 0x63c2658710806f 0x16635a811b0e02 0x1c24041c0350375 0xde01b8708814b)) (q (w 0x6ec05bc15b0e21 0x3343b240bf806e 0xd438340c98d92 0xde01b800b017e) (w 0x2de3838035016d 0xa84184807f0585 0x47413c824880ff 0x1fc1b481b9021a))) (q (q (w 0x1c24383830906be 0x2dc01b88ff0ac2 0x1fe0f688fa806f 0x13e406781850e01) (w 0x1ae35a806b03aa 0x1ac01b800b0e11 0x1ae0dd8708806f 0x1c6c3b783fb0ed5)) (q (w 0xdc45d806a816f 0x32401a88bc80d7 0x251c04e806b0552 0x120c16e4037806e) (w 0x1414236850680d7 0x1c1c16286d0817f 0x3261a2834f06aa 0x3a00ac1a70029)))))) (q (q (q (q (q (w 0x97405d400f8206 0x1f6438440bb8486 0x21540da8080819b 0x35625483e0819f) (w 0x60a07ec54b0179 0x406265817f07ae 0x5ec06a800b13a9 0x35645d87090952)) (q (w 0x1c1c05e808b003d 0xae200fc00b0aae 0x1c1438383ef0036 0x131438080fd134e) (w 0x1c2438181010a96 0x402045c0d51176 0x22e388808b03c2 0x3f625289910571))) (q (q (w 0x98c07e883f0401 0x129420c83d1079a 0x3f4262810081fb 0x1c04381808b0e1a) (w 0x22e35a871101aa 0x35638788bb02e5 0x1c1c07ec1890421 0x1c0c38481018002)) (q (w 0x35645d80d507d6 0x41e20781010199 0x88407ac0f50325 0x1c0c387810707d6) (w 0x103c06640d581aa 0x45e0008706820f 0x3f407a842300c2 0x18638182210326)))) (q (q (q (w 0x18438283f30201 0x22c35a80d50e06 0xfcc0fe870480c3 0x18445e408b87d6) (w 0x22c0d440618d6a 0x104030408b87aa 0xfd407f40d5884e 0x3d600083eb07e6)) (q (w 0x1c1405ec5650179 0x1c2c453870681fb 0x36a07fc2e905c6 0xa6438686ff076e) (w 0x259c38384a501aa 0xcac00888a50ffe 0x1f440bf81bf0ace 0x18bc34d86290f3a))) (q (q (w 0x60c04280ff059a 0x22ec384820d0996 0x1c4a008c6b500c2 0x7c3838045069e) (w 0x159445089a70e1a 0x5ac1ea80110e16 0x60c04288bb0e12 0x3f435a80610996)) (q (w 0x60c04a86e9071e 0x1c2446787150996 0x4635a80611176 0x1ad403081510169) (w 0x7e00887110442 0x6fc0e687cd0dd1 0x254021861081ab 0x1e9c06a817d010a))))) (q (q (q (q (w 0x1c1417784d90cf6 0x1c1c297808b003e 0x125c04180f50e26 0x12fc38480110e22) (w 0x1ad446787151176 0x3d445e401180c2 0x1ad438089ad0e0e 0x12bc0bb401f8022)) (q (w 0x1c42021c701036e 0x1ad4030801f017a 0x1c140ae81108107 0x1c2400486ff0106) (w 0x159c4a6893707d6 0x26b4383892706b6 0x7c38884a90e26 0x18400887010086))) (q (q (w 0x106404640838d6a 0x1a443f0897f0e1a 0x12a424d85310632 0x88402d871306b6) (w 0x249c0bb81490e0e 0x1c44254817b135a 0x1ad40308043003e 0x20c38580110e02)) (q (w 0x1ad400f871101fa 0x24840bd401180c2 0x1e603c8700803f 0x4dc246824709ed) (w 0x1c0a041c2a10992 0x22e0ca818f0086 0x10240b781170199 0x64400d86fe817b)))) (q (q (q (w 0x1c04067889e8037 0x162066c09d0056 0x1c0c066800902d6 0xc8438487070036) (w 0x13da00dc09d062a 0xa8424680830726 0x1f40de40598992 0x1f6380817702f6)) (q (w 0x6840d381ad00f1 0x20e25c814880f3 0x33635a866b00c1 0x33e264831105ad) (w 0x33a06ac3151005 0xc742a640cf872e 0x3d61fd84d881b7 0x9c01284c300dd))) (q (q (w 0x9e2638168804b 0x1be18a84251091 0x147a02ac2f100a9 0x249207fc5310702) (w 0x11cc03941018212 0x126c170897680e7 0xa6449541098702 0x25ba088c34f0936)) (q (w 0x9fc01f4117894a 0x13fc010812a807f 0x19ec0cd879f0f4e 0x13643d8867f0cfa) (w 0x13a010c4b909d2 0x82027c10f02ca 0x191c1d280ef01ce 0xc1424884d90d06))))))) (q (q (q (q (q (q (w 0x80208ec5350972 0x9ac078413584ca 0x3ae07589cc81e3 0x1c2a09bc3f909b1) (w 0x1c0c389871503ae 0x23c09cc7070e12 0x51209ec4d3033a 0x1c2c1c7875f01ba)) (q (w 0x1c4449380830e0e 0x3e438a86e90e12 0x4e2041c4b3027a 0x27c26984f9033a) (w 0x23c38940838106 0xf8a041c083013f 0xc3404140f989a6 0x116411988970266))) (q (q (w 0xf441e6844b08aa 0x3e422083e704fa 0x9f2041c4b309a6 0x20e26980830576) (w 0x65c07cc1310dfd 0x172444b86b50e22 0xa0c48d845508b2 0x1234200808f07c6)) (q (w 0x12cc26980830542 0x18cc10c808c811f 0x10142598083011e 0xa6c1a483388107) (w 0x5e0cd8016811b 0x69c047c4b50e01 0x12ec092407980f2 0x4c60ca8702824b)))) (q (q (q (w 0x20c37c413380c2 0x7e25a801e8273 0x1fa04bc0970e11 0xfdc02a407f893a) (w 0x3d624980f480ab 0x3c205dc2630175 0xb8408840f18986 0x3ae29f80ea8223)) (q (w 0x3ea02cc4a700b1 0xb401240fb89a6 0xb60ca8060804b 0x104381413d83aa) (w 0xc3400083eb028f 0x20c4437413d827a 0x132425480d482ab 0x56e2b2886481ab))) (q (q (w 0x4ac1d188b31119 0x136a095c53b0f62 0xd43b1415f8832 0x1ec05841698016) (w 0xd5444540338066 0x147449c86e10342 0x5340cd887480f7 0x245c42d815704e2)) (q (w 0xe0426081450f46 0x272a058c34f09d2 0x38c37086ad00ee 0x3763bb80d701ba) (w 0x37405888d10fa9 0x124403d8763069e 0x14d4175878909d2 0x130416484d702d2))))) (q (q (q (q (w 0x1ddc405878b0702 0x2c621284da80f7 0x37614c87c512d1 0x1b2a043c08701f5) (w 0x159446941698322 0x1cb4041876c82d7 0x49c0c683f5016e 0x43c420408389ae)) (q (w 0x57e252815e821f 0x396072838510b5 0x2cc495416f838a 0x22cc2d3829b011a) (w 0x19040d181ab0382 0x1e84075885b028a 0x126c274853f074a 0x12c403840b3897e))) (q (q (w 0xe8c12884fe81d7 0x224166414586a6 0x5f641a830c8113 0x62636d834f11ed) (w 0x6241aa83510ecd 0x64e2ae882a8313 0x13620c0c1b50301 0x7ea0cec4bd05de)) (q (w 0x46a0cfc3810b5a 0x5ac38284cb062a 0x1020b5c70101fa 0x1c140b5802b084a) (w 0x4420b5c0fd0d6a 0x1f02088c5310702 0x6d40c480ff08de 0xe0438985310342)))) (q (q (q (w 0x68e017830c8313 0x1c120d4c00f0619 0x31c04641ab8346 0x17541d281450256) (w 0x1e9c27483850f62 0x53434186470cf6 0x136433e879f025a 0xd3c17b84b9092a)) (q (w 0x4742248174811b 0xc1407f83810342 0x462063c7010922 0x5840ee84650526) (w 0x65c0e586ff018a 0x4742df83eb0bc6 0x69421781bf02ae 0x216c22081a10362))) (q (q (w 0x7543e187a10f46 0xc1404e85350972 0x39c05c84e90922 0x3160cb88868173) (w 0x1c140d580b9005e 0x144c06240b98a26 0x5a062c705005e 0x1f0c3d1885b02ae)) (q (w 0x5e27480e1122e 0x47409483f50271 0x1c0208cc7010dd6 0x5b4010411d86da) (w 0xc140ea8491023a 0x4640e689b70a6a 0x2e40628017005e 0x14d425c870503aa)))))) (q (q (q (q (q (w 0x1b4a00bc491060a 0x8600b8355032e 0x1c04010851d0e0d 0x1c140178017069e) (w 0x266c07440178e26 0xfd403d402181ae 0x178c0cc81cb0106 0x170c2df84d90bb2)) (q (w 0x55c0a688d91046 0x1e840df819b0c86 0x216c1d287c30f46 0x14d425c870103aa) (w 0x1d7a017c4e90922 0x1ad445d802f135a 0x26b436d407b8e02 0xd543f680ab020a))) (q (q (w 0x43c010807b069e 0x1c0435a88bb0dfa 0x248c36d40218a26 0x1c041a783550fda) (w 0x1aac07a86a480f7 0x1a64094882301c6 0x6040df851b0f62 0x26e44e580e90282)) (q (w 0x1bf427485350972 0x19fa041c0d70a26 0x1192055c7b10296 0xe405583eb007e) (w 0x594149804f009a 0x20c03b80a701d2 0xc8c03d802f01ae 0x144c37e802105be)))) (q (q (q (w 0x232438086b51176 0x860b581ab0e0a 0x1b441a782991305 0x21404b87070dd2) (w 0x208c07a402f812a 0xa6432187610e32 0x1b6a01cc7c1074a 0x1d7201fc34f06aa)) (q (w 0xe437980b7011a 0x1d7c259803f0f42 0x14d425c893902f2 0x144c37e84e90922) (w 0xbac4d681888073 0xe4384803f8972 0x22ec06b81050146 0xba01cc095010a))) (q (q (w 0xbac01f80e90066 0x14d425c81b50e12 0xba019c095010a 0x24e43af85350972) (w 0x54401c8033019a 0x1c4c35a88bb0042 0x1c140d5816b002e 0x5240d5870b0e02)) (q (w 0x61c38040178086 0x45c22a83cc8043 0xbe20389d7094a 0xce1f1845b010d) (w 0xe624d84990ec1 0x22d418880070619 0x60a003c70b116e 0x2194380403f898e))))) (q (q (q (q (w 0x3ec11a8828809b 0x103426384e307ce 0x21ac34a8302809f 0x61c034874b0e7e) (w 0x8840b581de80ef 0x1c041d084c712e2 0x1034003804f112e 0x1de17c8076809f)) (q (w 0x138c027832d04f9 0x3ea027c40d098e 0x13c20684e3062a 0x13c2b28702809f) (w 0x20e26388c080f7 0x1bcc072807304dd 0x5fc04a81bf0dfa 0xbd41a784e90306))) (q (q (w 0x13c2a5852d098e 0x1d3c041800700f6 0x1ce01780830ed6 0x1ec37f81910d69) (w 0x12a401987f6810f 0xce027840d098e 0xcc380818700c1 0x21c03d804f0aca)) (q (w 0x2214383407380e6 0x1ce039840d0e12 0x155c3b8808302d1 0xcc0104087809e) (w 0x20c36580870e46 0x13c2ab80730ee2 0xb2413e402180f6 0x86010840d098e)))) (q (q (q (w 0x21402d81090e11 0xfc3838003069e 0x135c45c80270e26 0x840278557000e) (w 0xb3c00e803c8007 0xa640eb82e1056a 0x561a780150982 0x135c36083170fed)) (q (w 0x741c08014803b 0x1a2c34885110fc2 0x1c1c1a781870a06 0x1c4c2748039034e) (w 0x8402f82b8802b 0x5403d80030e02 0x14b4003840d005e 0x88403d804f0aae))) (q (q (w 0x211c00187010042 0xe010840d098e 0x56027856500c1 0x23d438980770e0d) (w 0x275c3808441002a 0xc24784a9094e 0x155c003840d0042 0xc4027854b0aca)) (q (w 0x2440604003881a 0x56274816e800f 0x200200ec1910e05 0x1af439d8051030e) (w 0x135c031816b116a 0xb841a782b08043 0x6d438040278532 0x5625f8014805f))))))))) (q (q (q (q (q (q (q (w 0x1c02019c17b0e01 0x12cc380403982f2 0xfe44b8700807b 0x1c02027c8930e01) (w 0x53c380405193aa 0x18e064870080bf 0x1c0200fc01f0e01 0x56c380407381aa)) (q (w 0x1ee25380b080ef 0x1c0c03d802d0e21 0x5841c8402d8346 0x124c09b407b8ad2) (w 0x2e00587128107 0x724044820b09c9 0x4bc44e87e3071e 0x13a043c4bd0f9a))) (q (q (w 0x984003404f8996 0xe2003c375026a 0xbbc041403980b6 0x1fe1f7807e8107) (w 0x1e5a003c0070185 0x42a044c7d10f3e 0x19fa046c3eb07fe 0x68401786d106b6)) (q (w 0x1c3a048c08d05f6 0x58437f40958022 0x28e1ff8016812f 0x2013c0270015) (w 0x29e386870707f6 0x4600880310e1d 0x4055c2110e0d 0x2058c8bd01e6)))) (q (q (q (w 0x2c437f80ab0146 0x1c42002c8bd000a 0x1c4404680fd002e 0x1402888bd0076) (w 0xee0018094800b 0xea002c09d000a 0x11442314051813a 0x28e04780da811b)) (q (w 0x33a055c0990305 0x1641508243043a 0xc0af82050406 0x98c03d813080b3) (w 0x41c04a802d040e 0x1142058c30d0592 0x10940aa83ad072e 0x2c4388856300de))) (q (q (w 0x41c103824304c2 0xa44187802d0592 0x17bc0ca814680df 0x106c05bc7110163) (w 0x41c04a806f02be 0x57c05b406f8592 0x5c422b80ea8173 0x13443eb83e30766)) (q (w 0x25418985690226 0x12dc05c86b500c2 0x6fc26a817e8173 0xe5c18387150f62) (w 0x50c1d686b506f2 0x3061b383090ad2 0x4ca061c5511329 0x16438883f90182))))) (q (q (q (q (w 0x80c386870509f2 0x1bc05c811f040a 0xe640e9817e80b3 0x157403580370326) (w 0xd9c06180590e26 0x80c08f892f0612 0x16603780b9040a 0x19c02bc0570e21)) (q (w 0x3c098406b806a 0x144417780870dd2 0x14bc0ce867b0f4e 0x252007c3f90932) (w 0x3c037c0610386 0xc74458400f861a 0x92c0078711094e 0x1c1403587130e1a))) (q (q (w 0x16438481f903fe 0xc7407b802a801f 0x1ae03084a70146 0x1ac043c1950e21) (w 0x184381800f0e2a 0x26c08181c680d7 0x1ac0ea81210196 0x98412e800f0e2a)) (q (w 0x9cc101400f80b2 0x1ae186800f0442 0x1c1415d843f00f5 0xdc007830d00d6) (w 0x1bfc0cb8094806f 0xc34010808680d7 0x1c0c101822100c2 0xc744aa800f006e)))) (q (q (q (w 0x3e01b81330e22 0x129444a88b50401 0x1c1c09e87110832 0xde02c8709001e) (w 0xed40b3804b0471 0x5ac0108469043e 0x1094121826104c6 0x81c1108291064e)) (q (w 0xc2b18037040a 0x3c383813d0e22 0x132007c0590e12 0x118c22884c5030e) (w 0x1c0c0018095084a 0x1bfa010c22102d6 0xe04384819100e6 0xd3c0c380150166))) (q (q (w 0x155c2a587130e2a 0xbe407780210a5a 0x5ac04a870f0e06 0x1c1c007870b0006) (w 0x90c102828d0442 0x5610382630496 0x1bfc010c4290161 0x8140838095032e)) (q (w 0x2a201bc0150e22 0x29c1f586ff0162 0x81411087070002 0x601b80150e22) (w 0x123200ac08b0e25 0x1f426a88cf09ee 0xde150818f011e 0x13e40008203048a)))))) (q (q (q (q (q (w 0x540cb86ff0042 0x77c03e404b8e12 0x138426f84270aca 0xc2c26484a712ae) (w 0x404e804b0e22 0x22ec35a404b8e12 0x1c42025c7090096 0x144026c6ff031a)) (q (w 0x435a806f0422 0x1ce2f7871080b3 0x884093805902d6 0x1f200ec059003a) (w 0x1e7426581230236 0x129c38780550bfe 0x438681e70006 0x16404e804b0592))) (q (q (w 0x74382806700e6 0x1640258001024e 0xd540638714803b 0x7c467841101ce) (w 0x3c385818f0162 0x1c4c00e86ff00b2 0x84000804b006a 0x4c400e86ff00b2)) (q (w 0x109c009402180b2 0x84388801d0dfe 0x1a8c32280ec8027 0x2340b186030a5a) (w 0x83412180bb0456 0x1c14101811f125e 0x109c02c82ed03ce 0xc387801d0dfe)))) (q (q (q (w 0x144c00980210e22 0x12c007870b0702 0xd619087f88027 0x129c00e86ff0026) (w 0x4e01087110002 0x129c009806d0e29 0x7437f80210e22 0xd437f40138002)) (q (w 0x1c3c1f783f10e0a 0x4c3868003094e 0x4c1f580b70002 0x2c4037400180b2) (w 0x1c141ff80138dfe 0x761f580010576 0x1bfc00c846111e1 0x1c44001870f07ee))) (q (q (w 0xaec2008705003a 0xca00cc00107d6 0xbe4439805b00d2 0x14c400184a5012a) (w 0x1c2c383834f09d2 0x40698713001e 0x1a4c0a2819e803b 0x188c28887a70c82)) (q (w 0xe0419a861b0fa2 0x41c12480270532 0x1c3c38280230126 0x13a429883f507fe) (w 0x4c25c82f70936 0x64383801d0e22 0x1c4c007870b03ce 0x4e00083eb01a6))))) (q (q (q (q (w 0xfac00980b10021 0x444b187108023 0x4600080130e2a 0x10640158187028d) (w 0x4e00180950002 0xcc2b282bd09c5 0x106425280d300fa 0x121a009c0130002)) (q (w 0x7410087150036 0x129404a88950026 0x4400080030832 0x660d080388027) (w 0xd3c3e8813b0566 0x12e425d80468037 0x1a40388094803b 0x22400d82b3085e))) (q (q (w 0xd3c26c867d0fa2 0xbdc1dd801d0a76 0x174035401b892a 0x4010c713013e) (w 0x1a011c0130e22 0x25408280bd026a 0x1a438186d10d6a 0x6840d381af00b6)) (q (w 0x19f43e8813b0566 0xd3c00d84d9007a 0x125401184f90a76 0x1c2c0f3870705ee) (w 0x1c4400e8011001e 0x1e00083bb0026 0x7a00dc0130309 0x1e405f401f86aa)))) (q (q (q (w 0x1041e68703085e 0x7c2f784b1083a 0x14ec00080070036 0x4c388800f0e16) (w 0x2d4108401b8f3e 0x19f400d86b500de 0x74008853b09b2 0xaec38283010776)) (q (w 0x3c3858001000e 0x401080130e22 0x82003c0130e22 0x4c38880070922) (w 0x2bc38140018002 0x22c388400780c2 0x4600a8060801f 0x1c4c00880d10e21))) (q (q (w 0x29402b4011800e 0x1e38980070022 0x132007c075001d 0x274002805100de) (w 0x4e02480428023 0x1ad4009800f0dfd 0x1e38980070022 0x2a007c08f00f9)) (q (w 0x15a40be40118222 0x5625e80828027 0x18a00dc03d07a1 0xb8c06e401d8002) (w 0x8629c816e803f 0x26a2011c3ed0249 0x130c022807f09f6 0x54c37f8009076e))))))) (q (q (q (q (q (w 0x7c316865f0c06 0x25a4314879d04aa 0x126c1f7829905c6 0x1bfa004c1ed0016) (w 0x104437f400b883a 0x63c00b8702803f 0x7c07c4017832a 0x18404b809d012a)) (q (w 0x182013c18d013a 0x1604e8027000a 0x1c42005c00b0035 0x1604e80050076) (w 0x6e002818b0d69 0x1c0a013c0050805 0x1435a81870216 0x9c388801b027e))) (q (q (w 0x9e04c88368037 0x22015c01f0061 0x132c450870d1186 0x1c3c45a87050ac6) (w 0x4fc02740098006 0x1411083310036 0xc600482a90592 0x5743868419009d)) (q (w 0x1411083310062 0xb24001870f0036 0x24385834f0552 0x6407f4031800e) (w 0x1edc00687150022 0xd3c173849b0036 0x3bc3828425000e 0x1c2c018816b0e06)))) (q (q (q (w 0x2600286b50012 0x6c01f8191027d 0x1c0a008c0050d6a 0x132c16480110236) (w 0x15940074011800a 0x13e400487070022 0x2600d8711000e 0x7401080ab0dd1)) (q (w 0xc38784e9097e 0x3438a84e105be 0x132403b8703000e 0x1edc09f84db0e16) (w 0x2438487110036 0x5dc01780808007 0x1edc0c887030066 0xc00d80050d6a))) (q (q (w 0x1c0c2b286790e22 0x1c4400286b50322 0xe00180090e12 0xc1c383802d0e09) (w 0xc00286b505fe 0xafc19e80368013 0x23c1508309091a 0x135400384f90002)) (q (w 0x6c00286b50006 0x2840428836801b 0xd6c15986250b3e 0x1a8c368802900ca) (w 0x1c0c0038115021a 0x3438381ed032a 0x65c005870d002e 0x1435a80030012))))) (q (q (q (q (w 0x1c52004c0010036 0x4c0f281cf0122 0x25c00687070012 0x65c0ca87030ad2) (w 0x1435a8007002e 0x402004c0030036 0x37c36886a3005e 0x6c00286b501b2)) (q (w 0x3440786e8801b 0x1ad409885690012 0xa004c003000a 0x3600286b5032a) (w 0x3e00d808f02ed 0x68448b88cd0e29 0x3438184d5001e 0x1c1c01386e901c2))) (q (q (w 0x1c00d801d0922 0xc004870b060a 0x1c3a006c0050d6a 0x17c25d84b90056) (w 0x5c0cb800b0e1a 0x1435a8001000e 0x2438580030036 0x7c0b98009801a)) (q (w 0xa740ac8670801b 0x196c17980530046 0x3e288829f041a 0x227438581a90dd1) (w 0x2b4078800f0aea 0x9430281eb045a 0x1a0c3ce85110cb6 0xbcc003867d0cf6)))) (q (q (w 0xedc0ca870307f2 0x34387820d0e1a 0x1ad400b81970442 0x243848003000a) (w 0x1c54267811a801b 0x1c0c00680150a5e 0x1c3868017032a 0x1c2400180050d6a)) (w 0x65c00540078012 0x1ad4000801b000e 0x3000a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h81 h91 h120
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1885740 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1760 u66 66) u97 97),(R Z2669 u56 56),Z3654⟩,⟨(R (R Z507 u66 66) u73 73),Z2011,(R u57 Z2929 57),Z3861⟩,⟨Z810,Z2240,Z3180,(R u81 Z3984 81)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),Z2388,Z3339,Z4145⟩⟩,⟨⟨Z147,Z1818,Z2688,Z3712⟩,⟨Z587,(R u121 Z2093 121),(R u57 Z2956 57),Z3897⟩,⟨Z943,Z2263,Z3237,Z4031⟩,⟨Z1500,Z2435,Z3441,Z1500⟩⟩,⟨⟨Z360,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2806,Z3759⟩,⟨Z718,Z2165,(R u57 Z3011 57),Z3930⟩,⟨(R u21 Z1078 21),(R u101 Z2313 101),Z3283,Z4070⟩,⟨Z1557,Z2562,Z3519,Z1557⟩⟩,⟨⟨Z466,(R u101 Z1936 101),(R u120 Z2900 120),Z3797⟩,⟨Z784,Z2224,(R Z3102 u92 92),Z3954⟩,⟨(R u120 Z1226 120),Z2358,Z3306,Z4116⟩,⟨(R Z1655 u92 92),Z2618,Z3604,(R Z1655 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1765,Z2676,Z3663⟩,⟨Z519,(R Z2034 u56 56),(R u121 Z2935 121),Z3868⟩,⟨Z817,Z2250,Z3205,(R u81 Z3998 81)⟩,⟨(R u28 Z1407 28),Z2395,Z3390,Z4152⟩⟩,⟨⟨Z159,Z1840,(R u120 Z2692 120),Z3718⟩,⟨(R Z612 u92 92),Z2117,(R u121 Z2976 121),Z3906⟩,⟨Z992,Z2267,Z3262,Z4038⟩,⟨Z1514,Z2460,Z3449,Z1514⟩⟩,⟨⟨Z376,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2830 u53 53) u56 56),Z3763⟩,⟨Z730,Z2170,(R u121 Z3028 121),Z3937⟩,⟨(R u21 Z1083 21),Z2335,Z3294,Z4077⟩,⟨Z1573,Z2567,Z3525,Z1573⟩⟩,⟨⟨Z475,(R u101 Z1941 101),(R u120 Z2911 120),Z3820⟩,⟨Z792,Z2228,(R u57 Z3106 57),(R u81 Z3962 81)⟩,⟨(R (R Z1256 u17 17) u27 27),Z2367,(R u120 Z3310 120),Z4124⟩,⟨Z1723,(R Z2645 u83 83),Z3613,Z1723⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1782,(R u120 Z2680 120),Z3670⟩,⟨(R Z533 u27 27),(R u120 Z2054 120),(R u57 Z2947 57),Z3876⟩,⟨Z821,Z2255,Z3210,(R u81 Z4012 81)⟩,⟨(R u28 Z1411 28),Z2406,Z3418,Z4167⟩⟩,⟨⟨Z184,Z1845,Z2770,Z3724⟩,⟨(R Z617 u92 92),Z2138,(R u121 Z2980 121),Z3918⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),Z2271,Z3267,Z4042⟩,⟨Z1520,Z2485,Z3471,Z1520⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1908 37),(R (R Z2858 u87 87) u117 117),Z3774⟩,⟨Z748,Z2194,(R u121 Z3039 121),(R u81 Z3942 81)⟩,⟨(R u21 Z1131 21),Z2342,(R u120 Z3298 120),Z4105⟩,⟨(R u91 Z1598 91),(R (R Z2591 u82 82) u113 113),Z3563,(R u91 Z1598 91)⟩⟩,⟨⟨Z479,(R u37 Z1970 37),(R u57 Z2919 57),Z3825⟩,⟨Z797,Z2232,(R u57 Z3118 57),Z3969⟩,⟨(R u28 Z1302 28),Z2376,Z3321,Z4131⟩,⟨Z1728,Z2651,Z3619,Z1728⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1799,(R u120 Z2684 120),Z3696⟩,⟨(R u91 Z557 91),(R u57 Z2067 57),(R u57 Z2951 57),Z3883⟩,⟨Z825,Z2259,Z3232,Z4023⟩,⟨(R u28 (R Z1415 u27 27) 28),Z2415,Z3427,(R u28 (R Z1415 u27 27) 28)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z1869,(R u120 Z2790 120),Z3749⟩,⟨Z671,Z2142,(R u57 Z3000 57),Z3923⟩,⟨(R (R Z1041 u82 82) u92 92),Z2299,Z3274,Z4049⟩,⟨Z1542,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3505,Z1542⟩⟩,⟨⟨(R u1 Z420 1),(R u37 Z1913 37),(R u120 Z2889 120),Z3783⟩,⟨Z778,Z2218,Z3073,Z3949⟩,⟨Z1182,Z2347,Z3302,Z4112⟩,⟨Z1630,Z2606,Z3583,Z1630⟩⟩,⟨⟨Z498,(R u101 Z1986 101),(R u57 Z2924 57),Z3854⟩,⟨Z806,Z2236,Z3158,Z3974⟩,⟨(R (R Z1337 u89 89) u92 92),Z2382,Z3327,Z4138⟩,⟨Z1749,Z2661,Z3645,Z1749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1761 u66 66) u97 97),(R Z2673 u56 56),Z3656⟩,⟨(R (R Z509 u66 66) u73 73),Z2020,(R u121 Z2930 121),Z3863⟩,⟨Z813,Z2241,Z3181,(R u81 Z3988 81)⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92),Z2389,Z3341,Z4146⟩⟩,⟨⟨Z148,Z1819,Z2689,Z3713⟩,⟨Z592,(R u121 Z2096 121),(R u121 Z2973 121),(R u81 Z3899 81)⟩,⟨(R (R Z957 u17 17) u27 27),Z2264,Z3258,Z4032⟩,⟨Z1504,Z2456,Z3445,Z1504⟩⟩,⟨⟨Z363,(R u101 Z1889 101),Z2823,Z3760⟩,⟨Z723,Z2166,(R u57 Z3013 57),Z3931⟩,⟨(R u21 Z1079 21),Z2325,Z3291,Z4071⟩,⟨Z1562,Z2563,Z3521,Z1562⟩⟩,⟨⟨Z469,(R u101 Z1937 101),(R u120 Z2906 120),Z3810⟩,⟨Z786,Z2225,(R Z3103 u92 92),Z3958⟩,⟨(R u120 Z1227 120),Z2361,(R u120 Z3307 120),Z4117⟩,⟨(R Z1657 u92 92),(R (R Z2642 u83 83) u113 113),Z3608,(R Z1657 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1770,Z2677,Z3665⟩,⟨Z521,(R Z2035 u56 56),(R u121 Z2937 121),Z3873⟩,⟨Z818,Z2252,Z3206,(R u81 Z4000 81)⟩,⟨(R u28 Z1408 28),Z2399,Z3399,Z4153⟩⟩,⟨⟨Z160,Z1842,Z2693,Z3719⟩,⟨(R Z614 u92 92),Z2130,(R u121 Z2977 121),Z3910⟩,⟨(R u28 Z997 28),Z2268,Z3263,Z4039⟩,⟨Z1515,Z2461,Z3460,Z1515⟩⟩,⟨⟨Z396,Z1905,(R u120 Z2837 120),Z3764⟩,⟨Z741,Z2191,(R u121 (R u91 Z3029 91) 121),Z3938⟩,⟨(R u21 Z1084 21),Z2336,(R u120 Z3295 120),Z4078⟩,⟨(R Z1574 u27 27),Z2579,Z3546,(R Z1574 u27 27)⟩⟩,⟨⟨Z476,(R u37 Z1959 37),(R u57 Z2914 57),Z3821⟩,⟨Z793,Z2229,(R u57 Z3111 57),Z3963⟩,⟨Z1288,Z2369,Z3317,Z4125⟩,⟨Z1724,Z2647,Z3614,Z1724⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1785,Z2681,Z3672⟩,⟨(R Z536 u27 27),(R u120 Z2056 120),(R u57 Z2948 57),Z3878⟩,⟨Z822,Z2256,Z3211,(R u81 Z4014 81)⟩,⟨(R u28 Z1412 28),Z2409,Z3420,(R u28 Z1412 28)⟩⟩,⟨⟨Z185,Z1848,Z2771,Z3735⟩,⟨(R Z639 u5 5),Z2139,(R u121 Z2981 121),Z3919⟩,⟨(R (R Z1038 u82 82) u83 83),Z2273,Z3268,Z4043⟩,⟨Z1521,Z2486,Z3475,Z1521⟩⟩,⟨⟨(R u1 Z411 1),(R u37 Z1910 37),(R u120 Z2886 120),Z3775⟩,⟨Z749,Z2195,(R u121 (R u91 Z3040 91) 121),Z3943⟩,⟨(R u21 Z1133 21),Z2343,(R u120 Z3299 120),Z4106⟩,⟨(R (R Z1603 u87 87) u93 93),(R (R Z2592 u82 82) u113 113),Z3564,(R (R Z1603 u87 87) u93 93)⟩⟩,⟨⟨Z480,(R u37 Z1971 37),(R u57 Z2921 57),Z3830⟩,⟨Z798,Z2233,(R u121 Z3132 121),Z3971⟩,⟨Z1313,Z2377,Z3322,Z4132⟩,⟨Z1729,Z2655,Z3620,Z1729⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1813 u67 67) u97 97),(R u120 Z2685 120),Z3707⟩,⟨(R (R Z560 u67 67) u73 73),(R u57 Z2070 57),(R u57 Z2952 57),Z3885⟩,⟨Z898,Z2260,Z3234,Z4024⟩,⟨(R u21 Z1449 21),Z2416,Z3428,(R u21 Z1449 21)⟩⟩,⟨⟨(R Z323 u5 5),Z1870,(R u120 Z2791 120),Z3752⟩,⟨Z678,Z2143,(R u57 Z3001 57),Z3925⟩,⟨(R u21 Z1044 21),(R u101 Z2304 101),Z3276,Z4067⟩,⟨Z1545,Z2541,Z3506,Z1545⟩⟩,⟨⟨Z459,Z1931,(R u120 Z2894 120),Z3784⟩,⟨Z780,Z2219,Z3099,Z3950⟩,⟨Z1194,Z2348,Z3303,Z4113⟩,⟨Z1636,Z2613,Z3598,Z1636⟩⟩,⟨⟨Z501,(R u101 Z1995 101),(R u57 Z2925 57),Z3858⟩,⟨Z807,Z2237,Z3166,Z3979⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),Z2383,Z3328,Z4139⟩,⟨Z1750,Z2662,Z3651,Z1750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1762 u66 66) u97 97),(R u120 Z2674 120),Z3658⟩,⟨Z512,Z2022,(R u121 Z2931 121),Z3864⟩,⟨Z815,Z2242,Z3182,(R u81 Z3994 81)⟩,⟨(R u28 Z1405 28),Z2392,Z3352,Z4147⟩⟩,⟨⟨Z150,Z1822,(R u120 Z2690 120),Z3715⟩,⟨Z595,(R u121 Z2102 121),(R u121 Z2974 121),Z3900⟩,⟨(R (R Z962 u17 17) u27 27),Z2265,Z3260,Z4033⟩,⟨Z1510,Z2458,Z3446,Z1510⟩⟩,⟨⟨Z371,(R u101 Z1891 101),Z2824,Z3761⟩,⟨Z724,Z2168,(R u121 Z3026 121),Z3932⟩,⟨(R u21 Z1080 21),Z2329,(R u120 Z3292 120),Z4072⟩,⟨Z1563,Z2565,Z3522,Z1563⟩⟩,⟨⟨Z472,(R u101 Z1938 101),(R u120 Z2908 120),Z3816⟩,⟨Z787,Z2226,(R Z3104 u92 92),Z3959⟩,⟨(R u120 Z1228 120),Z2365,(R u120 Z3308 120),Z4121⟩,⟨(R Z1658 u92 92),(R (R Z2643 u83 83) u113 113),Z3609,(R Z1658 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1773,(R u120 Z2678 120),Z3666⟩,⟨Z525,(R u120 Z2049 120),(R u121 (R (R Z2945 u89 89) u113 113) 121),Z3874⟩,⟨Z819,Z2253,Z3207,(R u81 Z4002 81)⟩,⟨(R u28 Z1409 28),Z2400,Z3412,Z4165⟩⟩,⟨⟨Z161,Z1843,Z2697,Z3721⟩,⟨(R Z615 u92 92),Z2132,(R u121 Z2978 121),Z3911⟩,⟨Z1012,Z2269,Z3264,Z4040⟩,⟨Z1516,Z2482,Z3462,Z1516⟩⟩,⟨⟨Z404,(R u37 Z1906 37),(R u120 Z2838 120),Z3769⟩,⟨Z746,Z2192,(R u121 Z3036 121),Z3939⟩,⟨(R u21 Z1085 21),Z2340,Z3296,Z4103⟩,⟨(R u91 Z1585 91),(R (R Z2589 u82 82) u113 113),Z3560,(R u91 Z1585 91)⟩⟩,⟨⟨Z477,(R u37 Z1960 37),(R u57 Z2915 57),Z3822⟩,⟨Z795,Z2230,(R u57 Z3112 57),Z3964⟩,⟨(R u28 Z1291 28),Z2371,Z3318,Z4126⟩,⟨Z1726,Z2649,Z3615,Z1726⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1788 u33 33),Z2682,Z3689⟩,⟨(R u91 Z544 91),(R u120 Z2057 120),(R u57 Z2949 57),Z3880⟩,⟨Z823,Z2257,Z3226,(R u81 Z4016 81)⟩,⟨(R u28 Z1413 28),Z2411,Z3424,(R u28 Z1413 28)⟩⟩,⟨⟨Z187,Z1853,(R (R Z2776 u53 53) u56 56),Z3742⟩,⟨(R Z643 u5 5),Z2140,(R u121 Z2982 121),(R u81 Z3921 81)⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),Z2276,Z3270,Z4047⟩,⟨Z1538,Z2487,Z3496,Z1538⟩⟩,⟨⟨(R u1 Z414 1),(R u37 Z1911 37),(R u120 Z2887 120),Z3776⟩,⟨Z751,Z2205,(R u121 (R u91 Z3041 91) 121),Z3944⟩,⟨(R u21 Z1142 21),Z2345,Z3300,Z4107⟩,⟨Z1606,Z2594,Z3568,Z1606⟩⟩,⟨⟨Z481,(R u37 Z1974 37),(R u57 Z2922 57),Z3833⟩,⟨Z803,Z2234,(R u121 Z3137 121),Z3972⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),Z2378,Z3325,Z4133⟩,⟨Z1732,Z2656,Z3635,Z1732⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1814 u67 67) u97 97),(R u120 Z2686 120),Z3708⟩,⟨Z565,(R u57 Z2076 57),(R u57 Z2954 57),Z3886⟩,⟨Z901,Z2261,Z3235,Z4026⟩,⟨(R u21 Z1458 21),Z2418,Z3430,(R u21 Z1458 21)⟩⟩,⟨⟨(R Z326 u5 5),(R u37 Z1875 37),(R u120 Z2793 120),Z3756⟩,⟨Z683,Z2158,(R u57 Z3002 57),Z3928⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2310 101),Z3277,Z4068⟩,⟨(R (R Z1550 u86 86) u93 93),Z2547,Z3515,(R (R Z1550 u86 86) u93 93)⟩⟩,⟨⟨Z463,(R u101 Z1932 101),(R u120 Z2897 120),Z3786⟩,⟨Z781,Z2221,(R Z3100 u92 92),Z3952⟩,⟨Z1196,Z2353,(R u120 Z3304 120),Z4114⟩,⟨(R Z1653 u92 92),Z2615,Z3599,(R Z1653 u92 92)⟩⟩,⟨⟨Z504,(R u101 Z1996 101),(R u57 Z2926 57),Z3859⟩,⟨Z808,Z2238,Z3172,Z3980⟩,⟨(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92),Z2385,Z3331,Z4140⟩,⟨Z1752,Z2663,Z3652,Z1752⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1763 u66 66) u97 97),Z2675,Z3661⟩,⟨Z516,Z2029,(R u121 Z2933 121),Z3866⟩,⟨Z816,Z2243,Z3184,(R u81 Z3996 81)⟩,⟨(R u28 Z1406 28),Z2394,Z3385,Z4151⟩⟩,⟨⟨Z156,Z1839,(R u120 Z2691 120),Z3716⟩,⟨Z606,(R (R Z2112 u73 73) u97 97),(R u121 Z2975 121),Z3901⟩,⟨Z989,Z2266,Z3261,Z4035⟩,⟨Z1513,Z2459,Z3447,Z1513⟩⟩,⟨⟨Z374,(R u101 Z1895 101),(R (R Z2829 u53 53) u56 56),Z3762⟩,⟨Z727,Z2169,(R u121 Z3027 121),Z3933⟩,⟨(R u21 Z1081 21),Z2330,Z3293,Z4076⟩,⟨Z1569,Z2566,Z3524,Z1569⟩⟩,⟨⟨Z474,(R u101 Z1939 101),(R u120 Z2910 120),Z3817⟩,⟨Z790,Z2227,Z3105,Z3960⟩,⟨(R (R Z1229 u86 86) u87 87),Z2366,Z3309,Z4122⟩,⟨Z1712,(R (R Z2644 u83 83) u113 113),Z3611,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1774,(R u120 Z2679 120),Z3668⟩,⟨Z530,(R u120 Z2051 120),Z2946,Z3875⟩,⟨Z820,Z2254,Z3208,(R u81 Z4004 81)⟩,⟨(R u28 Z1410 28),Z2401,Z3415,Z4166⟩⟩,⟨⟨Z162,Z1844,Z2753,Z3722⟩,⟨(R Z616 u92 92),Z2135,(R u121 Z2979 121),Z3915⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),Z2270,Z3265,Z4041⟩,⟨Z1519,Z2484,Z3467,Z1519⟩⟩,⟨⟨Z405,(R u37 Z1907 37),(R u120 Z2840 120),Z3773⟩,⟨Z747,Z2193,(R u121 (R u91 Z3038 91) 121),Z3940⟩,⟨(R u21 Z1130 21),Z2341,Z3297,Z4104⟩,⟨(R u91 Z1586 91),(R (R Z2590 u82 82) u113 113),Z3561,(R u91 Z1586 91)⟩⟩,⟨⟨Z478,(R u37 Z1961 37),(R u57 Z2917 57),Z3823⟩,⟨Z796,Z2231,(R u57 Z3117 57),Z3966⟩,⟨Z1296,Z2372,Z3319,Z4130⟩,⟨Z1727,Z2650,Z3618,Z1727⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1797,Z2683,Z3690⟩,⟨(R u91 Z548 91),Z2064,(R u57 Z2950 57),Z3881⟩,⟨Z824,Z2258,Z3231,Z4017⟩,⟨(R u28 Z1414 28),Z2414,Z3425,(R u28 Z1414 28)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z1865,(R (R Z2777 u53 53) u56 56),Z3746⟩,⟨(R (R (R Z665 u69 69) u73 73) u93 93),Z2141,Z2999,Z3922⟩,⟨(R (R Z1040 u83 83) u92 92),(R u37 Z2285 37),Z3271,Z4048⟩,⟨Z1539,(R u57 Z2490 57),Z3501,Z1539⟩⟩,⟨⟨(R u1 Z417 1),(R u37 Z1912 37),(R u120 Z2888 120),Z3780⟩,⟨Z777,Z2217,Z3052,Z3946⟩,⟨(R u21 Z1144 21),Z2346,(R u120 Z3301 120),Z4111⟩,⟨Z1609,Z2601,Z3569,Z1609⟩⟩,⟨⟨Z497,(R u101 Z1985 101),(R u57 Z2923 57),Z3835⟩,⟨Z804,Z2235,(R (R Z3155 u93 93) u117 117),Z3973⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),Z2381,Z3326,Z4134⟩,⟨(R Z1735 u33 33),Z2657,Z3644,(R Z1735 u33 33)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1817 u67 67) u97 97),Z2687,Z3710⟩,⟨Z566,(R u57 Z2080 57),(R u57 Z2955 57),Z3896⟩,⟨(R Z908 u17 17),Z2262,Z3236,Z4027⟩,⟨(R u21 Z1461 21),Z2434,Z3439,(R u21 Z1461 21)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),(R u37 Z1879 37),(R (R Z2804 u86 86) u117 117),Z3758⟩,⟨Z700,Z2164,(R u57 Z3010 57),Z3929⟩,⟨(R u21 Z1077 21),(R u101 Z2311 101),Z3280,Z4069⟩,⟨Z1553,Z2560,Z3517,Z1553⟩⟩,⟨⟨Z465,(R u101 Z1934 101),(R u120 Z2898 120),Z3789⟩,⟨Z782,Z2223,(R Z3101 u92 92),Z3953⟩,⟨(R Z1205 u56 56),Z2354,(R u120 Z3305 120),Z4115⟩,⟨(R Z1654 u92 92),Z2616,Z3603,(R Z1654 u92 92)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R u101 Z2000 101),(R u57 Z2927 57),Z3860⟩,⟨Z809,Z2239,Z3179,(R u81 Z3982 81)⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92),Z2387,Z3333,Z4141⟩,⟨Z1755,Z2667,Z3653,Z1755⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
