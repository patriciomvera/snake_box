import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16040452239) (lf 123709890928797) (lf 3424599)) (node (lf 1225023080250851336) (lf 581699) (lf 130857454854310) (lf 125354795368476)) (node (lf 1253401) (lf 7315496973) (lf 9372026984762365821102) (lf 125356405981236)) (node (lf 55528894308389) (lf 118761685827734) (lf 8523817073) (lf 15772450916))) (node (node (lf 10000375941) (lf 12685058197) (lf 105785658228184424664121374) (lf 3359079)) (node (lf 46731190509573) (lf 8412634141899923931268) (lf 66527500738633) (lf 12080930868)) (node (lf 17044376608787) (lf 16040714439) (lf 974947) (lf 139650191573046)) (node (lf 100616656707719) (lf 48933972287513) (lf 3293443) (lf 138554572243056))) (node (node (lf 13355901063) (lf 450601) (lf 9371950412022486253726) (lf 3219847)) (node (lf 117108525670533) (lf 8486466157489704943750) (lf 136905372803273) (lf 1335403)) (node (lf 88521223397525) (lf 132505178579089) (lf 1876149) (lf 16644595832)) (node (lf 8560081976655523119240) (lf 136903762026649) (lf 3522847) (lf 8560081976655523119240))) (node (node (lf 110512261111941) (lf 139100906021021) (lf 1876069) (lf 116558433779736)) (node (lf 100615985504407) (lf 8560262138234951729288) (lf 139104396091565) (lf 117659019165736)) (node (lf 88521357631641) (lf 990910679573102740) (lf 68727732019293) (lf 138552693194836)) (node (lf 12684992677) (lf 68725718605909) (lf 3162443) (lf 12684992677)))) (node (node (node (lf 1597573) (lf 132503030833321) (lf 121510330736797) (lf 3277149)) (node (lf 1812111379) (lf 1630403) (lf 1908841) (lf 138548935098396)) (node (lf 119307280507029) (lf 15906480325) (lf 13577312605488510992464) (lf 131953475846196)) (node (lf 95119098552453) (lf 53332287348821) (lf 8389599345) (lf 139653278580836))) (node (node (lf 7231862348606289805445) (lf 3691307031) (lf 123710025162959) (lf 3506535)) (node (lf 86321931657363) (lf 47834058006599) (lf 66528037642281) (lf 13422362659)) (node (lf 102815008792731) (lf 53331750412361) (lf 1007699) (lf 14228676692)) (node (lf 127005875298439) (lf 123709622509781) (lf 3358983) (lf 139654889193596))) (node (node (lf 40133852209159) (lf 434217) (lf 12986944728738600517712) (lf 3383707)) (node (lf 47830433718291) (lf 99135754527527676485861384) (lf 9150666052579048063144) (lf 16643981347)) (node (lf 8117414157133615939732) (lf 8855378520966094717072) (lf 8523800679) (lf 17047249022)) (node (lf 10994736881380318609442) (lf 136903761928345) (lf 3309863) (lf 10994736881380318609442))) (node (node (lf 24740957921293) (lf 1135011022429847708) (lf 13134568226422339960868) (lf 126454038577176)) (node (lf 118209782161559) (lf 1695949) (lf 8855504637150434525356) (lf 15771959336)) (node (lf 123705863938201) (lf 103367511432038939215151174) (lf 139104060407996) (lf 131955757547606)) (node (lf 15906218125) (lf 53332555767837) (lf 3293515) (lf 15906218125)))) (node (node (node (lf 1335443) (lf 3691421747) (lf 53332690034775) (lf 3408225)) (node (lf 10403111059) (lf 55531042021381) (lf 57731273498665) (lf 123155906297886)) (node (lf 88520954912905) (lf 5436465223) (lf 132507192074417) (lf 12214362166)) (node (lf 125905424130181) (lf 53332287348809) (lf 1024097) (lf 139653412798566))) (node (node (lf 2617434119) (lf 12752183462) (lf 123710025097375) (lf 3285391)) (node (lf 117108525670547) (lf 56630687883271) (lf 132506789404841) (lf 14362001443)) (node (lf 120409073885339) (lf 101553901350691461298487368) (lf 2072825) (lf 15033983072)) (node (lf 2751782949) (lf 136904298930391) (lf 3358995) (lf 2751782949))) (node (node (lf 79791760605864921497911300) (lf 8120606745) (lf 123709622460577) (lf 10200834072)) (node (lf 47832446984211) (lf 119310502125705) (lf 1958123) (lf 17046683683)) (node (lf 1288046537603203086) (lf 1744981) (lf 7986667575) (lf 126457259802696)) (node (lf 1532079) (lf 6241869851) (lf 3506485) (lf 1532079))) (node (node (lf 112710479093893) (lf 105015642808479) (lf 108203214782563847118798886) (lf 138548666662936)) (node (lf 100615985488007) (lf 1794255) (lf 69826438291535) (lf 139649252048936)) (node (lf 1008894837821505680) (lf 103367511432038939215052822) (lf 140203773386943) (lf 126458870415456)) (node (lf 11879702695) (lf 105181121531399715726917660) (lf 3375445) (lf 11879702695)))) (node (node (node (lf 2483200005) (lf 3557072917) (lf 52232909938719) (lf 3391845)) (node (lf 46731190509587) (lf 125907571875973) (lf 66527500754985) (lf 138549069316126)) (node (lf 972865490711134356) (lf 14027448519) (lf 1085498367919587504) (lf 126456051843126)) (node (lf 56628003266567) (lf 53332287332425) (lf 3162371) (lf 16912449643))) (node (node (lf 11208302727) (lf 450613) (lf 140202699579599) (lf 3391859)) (node (lf 99516071190661) (lf 127007083520135) (lf 132506789388489) (lf 15301640227)) (node (lf 981886983952621714) (lf 123709085556937) (lf 2072805) (lf 15436636262)) (node (lf 128104447402149) (lf 136903762043033) (lf 3522845) (lf 128104447402149))) (node (node (lf 110512261111943) (lf 12819341499) (lf 1013431976714698912) (lf 100065759117336)) (node (lf 87421443301523) (lf 128107132035209) (lf 110016824881924623630434348) (lf 11274838056)) (node (lf 122606352326811) (lf 12544182333624451366932) (lf 8523849851) (lf 117661971955796)) (node (lf 7315234853) (lf 14967070875) (lf 3408201) (lf 7315234853))) (node (node (lf 43432789811215) (lf 860289795624386718) (lf 131407277777063) (lf 98966515908636)) (node (lf 6715326495144419672198) (lf 1679437) (lf 140203907735759) (lf 109963242962996)) (node (lf 811043) (lf 122609976533143) (lf 140203706269886) (lf 136354475212896)) (node (lf 11745419407) (lf 121510733455517) (lf 3490133) (lf 11745419407))))) (node (node (node (node (lf 1106053) (lf 97318524493969) (lf 139103322218701) (lf 3473751)) (node (lf 7674638247921714299016) (lf 680003) (lf 1071984270166769830) (lf 126454307012636)) (node (lf 10330573011789929414664) (lf 14027432133) (lf 1974385) (lf 126455917625396)) (node (lf 55528894275589) (lf 999917878962077846) (lf 1040505) (lf 131956697071716))) (node (node (lf 11074183301) (lf 12148056213) (lf 123710025195735) (lf 3408231)) (node (lf 46732801187861) (lf 8412670170696942895236) (lf 66527500738601) (lf 12215148598)) (node (lf 32437673631771) (lf 16040845519) (lf 974931) (lf 13422362691)) (node (lf 127005875314855) (lf 66526426865689) (lf 3326211) (lf 139654083887216))) (node (node (lf 13356032135) (lf 450585) (lf 1843297) (lf 3416479)) (node (lf 6641530511650192507012) (lf 1646665) (lf 136905372803241) (lf 1925283)) (node (lf 103914654638235) (lf 132506252353737) (lf 1745077) (lf 16912449603)) (node (lf 1044928033423917192) (lf 136904298930377) (lf 3178789) (lf 1044928033423917192))) (node (node (lf 110512261243017) (lf 103915996946589) (lf 13134568226422340206660) (lf 117657945423896)) (node (lf 118208171548823) (lf 8560262142083443769480) (lf 132507057627309) (lf 123156577386536)) (node (lf 123705863954589) (lf 1761367) (lf 8389501021) (lf 139652204838996)) (node (lf 15906218149) (lf 51133398294557) (lf 3195211) (lf 15906218149)))) (node (node (node (lf 1204359) (lf 132503030800529) (lf 139103053652125) (lf 3211615)) (node (lf 82814444134824463330082835) (lf 1613893) (lf 62129454243941) (lf 92369580261406)) (node (lf 88520954929289) (lf 13758931085) (lf 132507192107217) (lf 136351522422836)) (node (lf 125905692598437) (lf 48934106603593) (lf 1024121) (lf 131956831289446))) (node (node (lf 1105927) (lf 30239992635415) (lf 140202833862871) (lf 3539303)) (node (lf 99516071190675) (lf 56630151028807) (lf 66527500509225) (lf 13423108168)) (node (lf 120407194837147) (lf 62128917192777) (lf 811091) (lf 14362001475)) (node (lf 8486285992611741450374) (lf 119311441764553) (lf 3383707) (lf 8486285992611741450374))) (node (node (lf 40133315338245) (lf 434201) (lf 123710025212065) (lf 3506559)) (node (lf 17044108140551) (lf 114912455614661) (lf 9150634525732254580904) (lf 16644333688)) (node (lf 8117414157133615890572) (lf 5839167571) (lf 8523800663) (lf 117661166649416)) (node (lf 1433773) (lf 9150593986187843240136) (lf 3244331) (lf 1433773))) (node (node (lf 42333143965709) (lf 105015911309471) (lf 1062977070777794724) (lf 15771828248)) (node (lf 100615985488019) (lf 1679555) (lf 9298226494919463764140) (lf 131952670539816)) (node (lf 123705863938193) (lf 103366625961301253300994070) (lf 2089087) (lf 136353804124246)) (node (lf 8707709976289488437388) (lf 68725718556749) (lf 3342667) (lf 8707709976289488437388)))) (node (node (node (lf 1597587) (lf 3557187603) (lf 53332690001999) (lf 3440993)) (node (lf 84672462880915) (lf 117111747322053) (lf 66528037642343) (lf 125354929586206)) (node (lf 119307817394325) (lf 7449747535) (lf 132507057856721) (lf 13087719478)) (node (lf 99517413499013) (lf 66526963769431) (lf 991345) (lf 16108052592))) (node (node (lf 4764917767) (lf 12752183446) (lf 140202833862815) (lf 3457393)) (node (lf 86321931657349) (lf 118211393167559) (lf 136904835915945) (lf 14362632278)) (node (lf 837756402579759250) (lf 123709085573321) (lf 2040037) (lf 15301640259)) (node (lf 22542605918217) (lf 123709622509721) (lf 3178773) (lf 22542605918217))) (node (node (lf 84122371432583) (lf 335897) (lf 1013431976714764496) (lf 10939990040)) (node (lf 47830836371463) (lf 128107132035269) (lf 1941613) (lf 17046986878)) (node (lf 1288081172555055126) (lf 51132995510293) (lf 2039929) (lf 131954818023496)) (node (lf 1532067) (lf 6376087579) (lf 3522869) (lf 1532067))) (node (node (lf 112711552966797) (lf 140200551833775) (lf 108203214755541699262988326) (lf 139648178307096)) (node (lf 118208171532423) (lf 1925327) (lf 140203907735783) (lf 100067638165556)) (node (lf 303139) (lf 103367511432038389123694614) (lf 17114710238) (lf 15033262176)) (node (lf 12819243183) (lf 123709890978005) (lf 3391829) (lf 12819243183)))) (node (node (node (lf 10000343173) (lf 1387137825643986964) (lf 69825364418639) (lf 3424613)) (node (lf 46732801122323) (lf 117111747289221) (lf 57731273269289) (lf 11274616867)) (node (lf 972861642219094152) (lf 14966989007) (lf 1085498367919390896) (lf 131953610063926)) (node (lf 56628540137479) (lf 66526963769429) (lf 3187075) (lf 16913358972))) (node (node (lf 13355786375) (lf 3691421737) (lf 122609976598687) (lf 3252619)) (node (lf 117108257235077) (lf 127008023109831) (lf 132506789388457) (lf 15302156388)) (node (lf 51129237069845) (lf 132505178579145) (lf 2072789) (lf 16107044931)) (node (lf 128104447402121) (lf 123709622493385) (lf 3359007) (lf 128104447402121))) (node (node (lf 84122371432581) (lf 12685107355) (lf 1013431976446263456) (lf 10201096216)) (node (lf 100615582834835) (lf 8560262142083443769540) (lf 132507057823949) (lf 13087604776)) (node (lf 8191075032088930599054) (lf 12544200348022960848916) (lf 8389615707) (lf 123159530176596)) (node (lf 11879686309) (lf 122060556427418) (lf 3424585) (lf 11879686309))) (node (node (lf 43433863667727) (lf 1144019321196232862) (lf 128108608413863) (lf 10469531676)) (node (lf 7895918115861830975622) (lf 6241787981) (lf 140203907735727) (lf 116560312827956)) (node (lf 1351843) (lf 122060287959238) (lf 140203706269886) (lf 138553498501216)) (node (lf 16040452263) (lf 139103053766813) (lf 3539285) (lf 16040452263))))) (node (node (node (node (lf 1204357) (lf 132503030849705) (lf 123709890863261) (lf 3490135)) (node (lf 1204243) (lf 811075) (lf 127558852591782) (lf 131951865233436)) (node (lf 88520954929301) (lf 15906513101) (lf 7584211053) (lf 12080472116)) (node (lf 88253503491431971867082756) (lf 122060220711062) (lf 1040497) (lf 136354743648356))) (node (node (lf 13221666949) (lf 103366241058964) (lf 140202833862875) (lf 3424615)) (node (lf 46732801122309) (lf 8412670172895966150788) (lf 57731139051561) (lf 1335363)) (node (lf 50029859676187) (lf 8781650092566125265038) (lf 974899) (lf 13423370312)) (node (lf 127004935774343) (lf 66526963769369) (lf 3350935) (lf 138555109113976))) (node (node (lf 1122313) (lf 991287) (lf 6510338141) (lf 3441021)) (node (lf 7822230220957683957892) (lf 99135754527527676485877828) (lf 132506789159081) (lf 16107044899)) (node (lf 121506840682637) (lf 123709085524113) (lf 8121147495) (lf 16913031292)) (node (lf 1044931881915957384) (lf 123709622395033) (lf 3227941) (lf 1044931881915957384))) (node (node (lf 7379454313395251101828) (lf 139100905906333) (lf 13134568226422340206628) (lf 123155503644696)) (node (lf 100615582834823) (lf 8560262142083443753096) (lf 139104127393965) (lf 125355600674856)) (node (lf 123705863954585) (lf 52232775721031) (lf 1711436586065690716) (lf 123159664394326)) (node (lf 12684992653) (lf 53332555767885) (lf 3244363) (lf 12684992653)))) (node (node (node (lf 1335431) (lf 797232803100295312) (lf 9298154428528259072156) (lf 3318163)) (node (lf 10134659219) (lf 55531042054213) (lf 66527500755045) (lf 98966650126366)) (node (lf 119307817394327) (lf 15906480269) (lf 132507192107185) (lf 138550545711156)) (node (lf 99517145063557) (lf 66526426882133) (lf 8389533793) (lf 136354877866086))) (node (node (lf 4764803079) (lf 105015642742935) (lf 123710025162911) (lf 3178861)) (node (lf 117108257235091) (lf 56630687899719) (lf 136905372803303) (lf 14227767331)) (node (lf 102814874558611) (lf 53331750363153) (lf 811059) (lf 14362894422)) (node (lf 8486322024707295297670) (lf 119311441764505) (lf 3178761) (lf 8486322024707295297670))) (node (node (lf 40133852209157) (lf 991285) (lf 123710025179345) (lf 98965710602256)) (node (lf 47830836387863) (lf 119311039013063) (lf 893035) (lf 16912449571)) (node (lf 1302559) (lf 6107603027) (lf 7986798679) (lf 123158724870216)) (node (lf 1417379) (lf 9150593986187708924056) (lf 3309867) (lf 1417379))) (node (node (lf 112709673787525) (lf 140200551866551) (lf 1892455) (lf 131951596797976)) (node (lf 118208171532435) (lf 1794253) (lf 1957999) (lf 136350717116456)) (node (lf 123705863905425) (lf 103367511432038939215151126) (lf 8523833455) (lf 138552827412566)) (node (lf 7449468967) (lf 51132995575837) (lf 3490127) (lf 7449468967)))) (node (node (node (lf 873787397950718084) (lf 1482805) (lf 69825498701911) (lf 3514795)) (node (lf 1220629) (lf 112713432342661) (lf 62129454243913) (lf 131951999451166)) (node (lf 720660063086346376) (lf 7449731143) (lf 132507057660081) (lf 123157516910646)) (node (lf 8412526040113556504708) (lf 66526426882121) (lf 991329) (lf 16643981419))) (node (node (lf 79187223900077411688054791) (lf 12282282134) (lf 140202699612375) (lf 3482023)) (node (lf 99516339658901) (lf 127008023060679) (lf 128108608430249) (lf 15033172003)) (node (lf 981871590655615122) (lf 132505178595529) (lf 2040021) (lf 15302418532)) (node (lf 2751766537) (lf 136903762043081) (lf 3408153) (lf 2751766537))) (node (node (lf 92919001325703) (lf 991273) (lf 8302034753247350751392) (lf 92369177608216)) (node (lf 47832447049751) (lf 114912455598217) (lf 68727060930661) (lf 98967321215016)) (node (lf 1288081172555022350) (lf 12544200349672429731908) (lf 991337) (lf 136352864600136)) (node (lf 1053944579064430754) (lf 14967087323) (lf 3547567) (lf 1053944579064430754))) (node (node (lf 17043571204103) (lf 140200551833759) (lf 108203214782563847118569510) (lf 86871887822876)) (node (lf 118209782210711) (lf 1794243) (lf 132507192058063) (lf 12080144436)) (node (lf 319523) (lf 122610110881991) (lf 17114710206) (lf 15772418144)) (node (lf 16040468655) (lf 139103322218715) (lf 3424597) (lf 16040468655)))) (node (node (node (lf 11074084997) (lf 103915996881045) (lf 52232641437727) (lf 3457381)) (node (lf 46731190542357) (lf 8412670172896167502018) (lf 66528037642341) (lf 11275624488)) (node (lf 972865490711134344) (lf 16040730831) (lf 1085498367650955440) (lf 136351656640566)) (node (lf 88858040197222780681601030) (lf 53332287332377) (lf 3227907) (lf 17047576702))) (node (node (lf 11208351879) (lf 3691421721) (lf 140202699579551) (lf 3449251)) (node (lf 117110136316053) (lf 7896134315035445444742) (lf 136904835899561) (lf 15435874339)) (node (lf 1279072873654468628) (lf 114912724066449) (lf 2072757) (lf 16107724912)) (node (lf 792726454291169416) (lf 123709622493337) (lf 3408159) (lf 792726454291169416))) (node (node (lf 92919001325701) (lf 104466222637210) (lf 1013430876934635680) (lf 13087473688)) (node (lf 118207768879251) (lf 7969930299079227113608) (lf 132507057823917) (lf 109962437656616)) (node (lf 8191210140627843104918) (lf 12544200349672429617172) (lf 8523833435) (lf 131955623329876)) (node (lf 12685025453) (lf 1810525) (lf 3457353) (lf 12685025453))) (node (node (lf 783713206245908614) (lf 1597507) (lf 131407143297191) (lf 109961632350236)) (node (lf 7896026202252887867526) (lf 6241755205) (lf 140203773452495) (lf 117659824472116)) (node (lf 1368227) (lf 999917878962077846) (lf 8523849849) (lf 139653010145376)) (node (lf 12819226767) (lf 123709890928845) (lf 3359063) (lf 12819226767))))) (node (node (node (node (lf 1335429) (lf 97318390276241) (lf 139103322218653) (lf 3539287)) (node (lf 1543675923) (lf 1614019) (lf 1071984270166769830) (lf 136349911810076)) (node (lf 84122774184073) (lf 14832738501) (lf 7584194641) (lf 15772057652)) (node (lf 99517413531813) (lf 1777753) (lf 1040481) (lf 138553766936676))) (node (node (lf 13221798021) (lf 1499191) (lf 123710025195679) (lf 3457383)) (node (lf 83417800140907063963435012) (lf 1630279) (lf 66528037642313) (lf 1597603)) (node (lf 87421711769747) (lf 1712209) (lf 1007715) (lf 14227767363)) (node (lf 127005875364007) (lf 66526426767385) (lf 3547567) (lf 139654620758136))) (node (node (lf 40133315338247) (lf 8120623145) (lf 6510321745) (lf 3473789)) (node (lf 1237015) (lf 99135754527523827993837576) (lf 136904835670185) (lf 16107462768)) (node (lf 8117288054694580748428) (lf 132506252353681) (lf 8121147479) (lf 17046683715)) (node (lf 1044931881915941000) (lf 136904298930329) (lf 3309861) (lf 1044931881915941000))) (node (node (lf 15944059559941) (lf 851282596235411612) (lf 13134550210374361710628) (lf 125354526933016)) (node (lf 118207768879239) (lf 12175328519692063703106) (lf 9298240007368016167084) (lf 126455112319016)) (node (lf 88521223381137) (lf 48934106488855) (lf 16980353213) (lf 15772336214)) (node (lf 15906349229) (lf 68725987057749) (lf 3260747) (lf 15906349229)))) (node (node (node (lf 1597575) (lf 1080961229026328720) (lf 1826911) (lf 3375457)) (node (lf 10403094675) (lf 55531042086981) (lf 57731273498697) (lf 10603749406)) (node (lf 119307280507017) (lf 8707854109071898083468) (lf 132507192074449) (lf 139650057355316)) (node (lf 125906229469349) (lf 48934106603545) (lf 1024113) (lf 138553901154406))) (node (node (lf 2617368583) (lf 104465886920854) (lf 140202833862863) (lf 3309933)) (node (lf 99516339626131) (lf 56630687948871) (lf 132506789404873) (lf 14228414548)) (node (lf 120407060603027) (lf 62127843385361) (lf 13651140118577370775602) (lf 15033172035)) (node (lf 1384489) (lf 123709622509769) (lf 3375377) (lf 1384489))) (node (node (lf 40134926082057) (lf 3557105689) (lf 123710025113761) (lf 136349106503696)) (node (lf 47830836371475) (lf 114912455614601) (lf 1941739) (lf 16912769148)) (node (lf 52228882915351) (lf 5839151123) (lf 7986798647) (lf 125357748158536)) (node (lf 1532077) (lf 1794139) (lf 3359023) (lf 1532077))) (node (node (lf 112711552868493) (lf 140200551866527) (lf 108203214782563847118798918) (lf 136349643374616)) (node (lf 118209782145171) (lf 1695939) (lf 69826572574823) (lf 138549740404776)) (node (lf 725166411895472272) (lf 103367511405016791359471638) (lf 14093884496544902529118) (lf 125359358771296)) (node (lf 1360147563759845390) (lf 68725718556701) (lf 3178833) (lf 1360147563759845390)))) (node (node (node (lf 1089541) (lf 29140480991253) (lf 53332690001951) (lf 3375461)) (node (lf 29139004465171) (lf 117111478853765) (lf 66527500755017) (lf 136350046027806)) (node (lf 7969714099905612644488) (lf 100949364644900102929432590) (lf 1085498367919587536) (lf 125356540198966)) (node (lf 1368103) (lf 48934106505241) (lf 925793) (lf 16644923512))) (node (node (lf 10134560903) (lf 104465886920854) (lf 122610245099679) (lf 3359091)) (node (lf 117108525703317) (lf 118210990497927) (lf 136905372803301) (lf 15033720928)) (node (lf 981886983952629915) (lf 132506252353743) (lf 2039989) (lf 15435874371)) (node (lf 92919941079177) (lf 119311441666201) (lf 3440925) (lf 92919941079177))) (node (node (lf 110511187370119) (lf 991257) (lf 1013431976714764448) (lf 98966247473176)) (node (lf 47832446984199) (lf 128107668971721) (lf 68726792429645) (lf 100066832859176)) (node (lf 88521357615255) (lf 12544200349672429731860) (lf 16712007896) (lf 138551887888456)) (node (lf 1417261) (lf 14832853147) (lf 3375433) (lf 1417261))) (node (node (lf 25840603766799) (lf 140200551768223) (lf 131407277777095) (lf 92369446043676)) (node (lf 118209782145159) (lf 1053962173398220994) (lf 132507192058031) (lf 13087703092)) (node (lf 417827) (lf 119311441649815) (lf 17114579134) (lf 131956428636256)) (node (lf 12819226791) (lf 123709890977949) (lf 3473749) (lf 12819226791)))) (node (node (node (lf 13221568645) (lf 12685058213) (lf 69825364418591) (lf 3506533)) (node (lf 46732801155093) (lf 7822338331541218279556) (lf 62129454227529) (lf 12080021539)) (node (lf 972865490711117960) (lf 14966972615) (lf 1085497268139327664) (lf 138550679928886)) (node (lf 100617059377319) (lf 66526426865737) (lf 3252619) (lf 136355548954736))) (node (node (lf 11208417415) (lf 8120623157) (lf 8265145767599913156766) (lf 3187075)) (node (lf 99516339626117) (lf 8486430125394151096454) (lf 128108474212521) (lf 15436374118)) (node (lf 1279072873654419468) (lf 132506252353741) (lf 1876181) (lf 16643981379)) (node (lf 1044931881915957412) (lf 119311307448473) (lf 3440927) (lf 1044931881915957412))) (node (node (lf 110511187370117) (lf 103916399665309) (lf 6913040483) (lf 109961363914776)) (node (lf 87421443301511) (lf 8560226109437932765320) (lf 139104396091597) (lf 116559507521576)) (node (lf 8191210140627843072142) (lf 121510330671253) (lf 2072701) (lf 136353669906516)) (node (lf 15906250925) (lf 53332555817045) (lf 3490121) (lf 15906250925))) (node (node (lf 927837191354310790) (lf 565315) (lf 130857454854342) (lf 123155772080156)) (node (lf 7896026205551422750854) (lf 7315628109) (lf 8855513644349823500462) (lf 123157382692916)) (node (lf 1351717) (lf 122060287959190) (lf 1040509) (lf 126459138850916)) (node (lf 16040583343) (lf 139103322218709) (lf 3408215) (lf 16040583343))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe46156839106d1 0xe4e3ac83930eb5 0xe4c1cd838d0ec9 0x14c02d80148727) (w 0x2fc0c6822480a7 0xe6e1a5836c80b7 0x1eae02b805f0029 0xdaa3d6c6430c31)) (q (w 0xa921b5c3710a46 0xdea1b8c5410a86 0x19242fe45238872 0x8da3d8c5d70f5f) (w 0x754139857503f6 0x8de2b4826104ca 0x23e0a0808f0265 0x51c0a5825b0271))) (q (q (w 0xd2c1c583568273 0x1ece071837e8283 0x1ed605580b90029 0x1ede21482b306f9) (w 0x1e923dcc5310e19 0x1ef629b87bb8a7a 0x11ba3dfc1650239 0xf1c3a647c188be)) (q (w 0xf143aa47c38792 0x19923e1c7c30ef2 0x1f0c337865f0786 0x17f432485f08f8b) (w 0xda43e4c3590f8f 0x16ac31b852e8f97 0x18de26385568b57 0x1f363a686e30ef2)))) (q (q (q (w 0x189c3e7c6350c05 0x1f4e13a822e8fa3 0x17ca3eac2750465 0xad41c047d78c86) (w 0x1f6e31e85f48fb3 0x1f7609f835b0b6e 0xe0a3efc42d06fd 0xb8a1c1c43d056e)) (q (w 0x13042ab47e18686 0x1f9614983608fc7 0x1ee20adc16102b5 0x2f43af47b98a6e) (w 0x14ec3af47e78e16 0x1bea3f5c5310fd3 0x17a23f6c53d0a76 0x72417385cd0c1a))) (q (q (w 0x14f4298870a8b9b 0x1fc60d082348fdf 0x8923f9c2b70029 0x10c0e147f5830e) (w 0x1fe62a587a68fef 0xb8a3d9c43d0f65 0x7523fdc2e10606 0x1d0400a47fd83b6)) (q (w 0x137c2b447ff8d96 0x1742401c40b1003 0x1daa2e8c5f90c2a 0x1d2a402c3b70792) (w 0x1d2e40287550772 0x201630e86350bed 0x199a403c46706b2 0x752404c66d093a))))) (q (q (q (q (w 0x18542fc480b84da 0x1fce14487f28bf3 0x20360b481610d21 0x203e0bd817d0385) (w 0x185c408c6490c41 0x203c26286c69027 0x20562018452901f 0x1e9c40bc5850f3d)) (q (w 0x594219845a9033 0x207618485169037 0xbda40fc1db041d 0x117418f83d5060e) (w 0x9cc40f43d588b6 0x207e11781c50386 0xf6a410c4b50346 0x8240e34823825e))) (q (q (w 0x1384104851e904b 0x5f411a86a2904f 0x71c0f185189053 0x36c00a482b898a) (w 0x18f4322482d81ca 0x20c620487e4905f 0xad429885910ed9 0x1d5c1cc87609067)) (q (w 0x20cc29885350b22 0x14c42c887609067 0x20de059811e906b 0x14d441983891069) (w 0x20d631e86009067 0x16722edc63d0bb5 0x42e588398c76 0x441c85e49077)))) (q (q (q (w 0x10541b4483985ce 0xfec1ed483d8a96 0x9940ea483f8256 0x604233484184c2) (w 0x168e2d285a29087 0xd5a2d2c6150c09 0x19c2302c3e90146 0xda2422c5310b22)) (q (w 0x145a423c34b0aa2 0x15ca424c51d03be 0x13aa1bac55706ea 0x177a275c5171092) (w 0x90c37948498c2a 0xa341aa484b8496 0x19163ed8644909b 0x167e2cf859d0001))) (q (q (w 0x5723edc3270a2d 0xa3438041298252 0x169c2e9484f8df2 0x174e41d81c88b4f) (w 0xb9a0e4c5cb0391 0x97c0ea45cb8bca 0x18d4319425f84c6 0x20ee31a85dc8c67)) (q (w 0x22dac7d70b69 0x1bba2ccc59b0b32 0x8f4127871f0346 0x1ee40c087868b37) (w 0x161c3d441818a66 0x21142cd87b890a3 0x214e2da83568b37 0x20f22cdc5910b35)))))) (q (q (q (q (q (w 0x14c42cd48558696 0x16442cb87a08b37 0x216632485d690af 0xcac26985170f41) (w 0x175c30b82c508d2 0x129442a85fd0c92 0x1e1c3d48181051a 0x1d843b687570dde)) (q (w 0x60629885330ae6 0x602195c2490dbd 0xee415e831f0632 0x10c14482a70aae) (w 0x68c419847d08f6 0xf242ab41818b36 0x60423d859b1067 0x8e43dc41818a6a))) (q (q (w 0x60629881810e3e 0x47a2cdc3b90aad 0x16440c0485b80c6 0x21761e385568303) (w 0xc7c15e485f8efa 0x155c1ba83c90ae6 0x217e021885f0512 0x1da2430c58f0eed)) (q (w 0x10ac2b948638b1e 0x68c12786e290cb 0x219c11e871490cf 0xb0c1e187c50dfe) (w 0x14dc2b9831f057a 0xa242a9855706ea 0x60423e847b0086 0x219e29b870e86eb)))) (q (q (q (w 0xdd43398721047a 0x11ec23e818110be 0x1bc4127886690d3 0xdd433988690346) (w 0x60423e847b10be 0x217e324861686eb 0x1462433c0e10465 0x1fa434c51d060a)) (q (w 0x6c423941f983f2 0x185430f862908ce 0x1c04163845f0bbe 0x177e37c849b109e) (w 0x15be23785270add 0x1732435c3ef06ad 0x13222e6c123024a 0x21b616e82e10686))) (q (q (w 0x16d4081486f875e 0x72c0e7827a8b6b 0x1400180fa84f7 0x20be417861a81f7) (w 0xe02438c42306f5 0x3bc3ff487381de 0x146c23c851e90eb 0xe6c3e3835688f3)) (q (w 0x21e6219857690ef 0xdba081c8530205 0x1f3c1b748538fa2 0x190c31145dd8bba) (w 0x10402182348f9f 0x21f6295847290f7 0xb1a2eec5dd058d 0x7dc0d5487f8f62))))) (q (q (q (q (w 0xe0411a823310f6 0x5a4062488181d2 0xc01c811d0236 0x8cc0fb81ab0016) (w 0x1f1c1b74883846a 0xab41c58141110b 0x1172443c34b0a9a 0x1592444c4030672)) (q (w 0x186a322c35b0c8a 0x2014231461b8c7a 0x2236092813c9117 0x223e193840f08b5) (w 0x17ca313c6350c4d 0x224623987cf8f9e 0xd2c427838b06b1 0x3a441448938586))) (q (q (w 0x116a440c881112b 0x20da44bc3370852 0x1dc2e6489980be 0x1d403b85d29137) (w 0x54c0aa81230242 0xe0423d82348ba7 0x19244ec0e908f7 0x46411a80390036)) (q (w 0x18d430e489f823a 0x47400d81189143 0x229625685569147 0x47408c80ab00a5) (w 0xea41bf48a782da 0x6c00e82249153 0x119c42f85fc9157 0x117c156828d06de)))) (q (q (q (w 0x1ff60f987fc90bf 0x25405a886b0d0d 0xee01d8484915b 0x22be43687fb0549) (w 0x2197c32f0591 0x1a42e645a38b46 0xdf2034c13d027e 0x1dc03448b18856)) (q (w 0x16dc2df815500f2 0x12a4251878280d3 0x13ec27981aa80ef 0x202254c5750462) (w 0x1674198800100ea 0x179431f863b0bde 0x135c20e82e70bc2 0x118c2e98099036a))) (q (q (w 0x185c2df835b08ce 0x192431e85af0be2 0xfbc1a586210c4a 0x174c1b283548103) (w 0x190c31a85bd0bee 0x6c423386190c3a 0xf3c040846f08e2 0x1e3417b854d08be)) (q (w 0x13b427984f9052a 0x110c16183430a36 0x1cfc3a087970f2a 0xd2c00b85030d92) (w 0x114a040c28b07de 0xcfc183851b0ae2 0x7940148081053a 0x96413481d703ce))))))) (q (q (q (q (q (q (w 0x150410f87850952 0x90438e8741035e 0x2063af86870abe 0x2020d8c26d0951) (w 0x3a4416876b0a86 0x1d04063810501ca 0x1e9c0b6864f0d2e 0x1c740b281690afe)) (q (w 0xc1c15240818482 0x147c2b884b908a6 0x87e1a182dd0a36 0x16dc1b4814f0279) (w 0x17d4321863d0bfe 0x50415683318be6 0x87c3aa838b110e 0x79c3b5854d0696))) (q (q (w 0xfbc13488b10f1a 0x1f9c12c887b0352 0x25405c80bd0f6a 0x20408d8233046a) (w 0x1a5c2af8741042a 0x5a4343857f0f4e 0x206120871d02ca 0x79c28d844f0ae5)) (q (w 0xe40d5826909e6 0x8cc11a825904e6 0x15fc3d380810216 0x157c120871d035e) (w 0x9cc405408182d2 0x15fc3d384a90973 0x39441682250326 0x16763a08797020a)))) (q (q (q (w 0x1940d5834308f1 0x46c0c981e30072 0x138c1b84065844a 0x87e2a0821f10da) (w 0x1d540a082ad1121 0x1e1422f821f0283 0x1e342a687410a82 0x6a41f788b10ed6)) (q (w 0x4443da87e710f6 0x19404a80b9017a 0x9cc136819703aa 0x15fc3d38233046a) (w 0x8540d780810b3a 0x90438e87410f2e 0x2060b681690d0e 0x150c19f83430539))) (q (q (w 0x79428f80290a82 0x6c413481e103ce 0x20b42ce857f0f4e 0x1d04082810b01ca) (w 0x1d5205ec1690abe 0x13cc1a1878d0936 0x9a40f385190a3e 0x15fc3d3823304b2)) (q (w 0x87e24481690abe 0x1e3424d87e10ea9 0x4443da887b0352 0x9cc13681d500ca) (w 0x15fc3d38233046a 0x20424480bd043e 0x1c743a08797035e 0x9a2032c16d0482))))) (q (q (q (q (w 0x2060ee820d03a2 0x33c18a81251071 0x1a42388473027a 0x190c31e86230b6e) (w 0x17cc2fa8067081e 0xd6c3ee82f90ae6 0x22bc14583710a22 0x1cfc3a0879510da)) (q (w 0x15341f785430d92 0x15043c2878d08be 0x153422f81410696 0x22c43c6876b0922) (w 0xac43d81a907de 0x4443da87e70f0a 0x8942a080950172 0x8d413687fd032e))) (q (q (w 0x16742bf87a70466 0x8540d780650102 0x90438e87410f2e 0x193c0b286970abe) (w 0x1960b4868702da 0x1e7a034c4ed0ae9 0x19603280818b1e 0x17642e9888f0591)) (q (w 0xd542f986430b7a 0x97c0eb868707de 0x12a40d8827303aa 0x1b2439f87970f2a) (w 0xa342bf87a70102 0x1d541a584a50716 0x14c3d5875f0c9e 0x47c2a18785008a)))) (q (q (q (w 0x1ed43b580170a82 0x3a406d882d0d2e 0x6bc06380e101ca 0x15fc3d340538e82) (w 0x2ac3d5889e817b 0x44608c811d114e 0x14e3a081af00a6 0x20b43da88ab023d)) (q (w 0x194029811101ca 0x90438e8741035e 0xd5409d815280a7 0x18f42f885bf06b2) (w 0xdb42fe86010c92 0x1961a5838b051a 0x15d4088c1fb0461 0x7dc11a414184e6))) (q (q (w 0x14c3de41b18466 0x7ee22f847080a7 0xab4443814f06d1 0x836215837e829f) (w 0x3fa029c25500a5 0x14a07fc0050006 0x90438e40538a6e 0x12e4119421f84aa)) (q (w 0x11e4226857284d3 0x117c239431589e6 0x4521b8c2ad06db 0x15c422c444d88a2) (w 0xa7419f83070a36 0x7940ee81e70052 0x12a425c8193044a 0x15fc3d380810a82)))))) (q (q (q (q (q (w 0x424087810d105a 0x1e5c1e281af01ca 0x95410f87bd0e82 0x64e02983bd078e) (w 0x20214ec54d06e1 0x188c14e878d062a 0xfbc1aa85f30c86 0x97c0ee81e70d0e)) (q (w 0x65c1a58797070e 0xdc62a08785051a 0x6ac28f80390899 0xf141e383150996) (w 0x8940ed81e30102 0x15fc3d384b906e2 0x8d40d88785094a 0x1e5c0d785410466))) (q (q (w 0x1dac08084430f8a 0xf1c3af87bd0766 0x15340a74315877a 0x1a5c0d4878d027a) (w 0x15fc3d387d5046a 0x190c31e85ff0b6e 0x1a1c2f985f507de 0x25405a87b5115a)) (q (w 0xd2c3de8193062a 0x1d043e2875f0ed6 0xef41d9821f04aa 0x4040298387078e) (w 0x12bc17140538886 0x16d41ae414f8686 0x188442c82c68327 0x87e14e828d0353)))) (q (q (q (w 0x19ba18ac38b0735 0x14c12a82530a6e 0xdc6113889480a7 0x14c12a85370d95) (w 0x1136051886a80a7 0x1c2a228c34b10ed 0x95402984718492 0x153415685de88f3)) (q (w 0x217a252c6f90716 0x1534252838b036a 0x229426087030df2 0xd2c02987010912) (w 0x12962c78708836b 0x1c342ab80c7036a 0x14d437d85330a62 0x6d60298479078e))) (q (q (w 0x6d444188a50949 0x14c402981af0e1a 0x92423c83c70a6a 0x12a62ea85c0836b) (w 0x89c2ab889d1101 0x14c0d786fd078e 0x6d612481b508f2 0x1bca23cc4770ae5)) (q (w 0x92402981b50482 0x132e1e187e2836b 0x14c0da82530cad 0x92435041b58492) (w 0x1fe2029c053036a 0xae40a741b58a8e 0x160c2c987a2829f 0x162c2c987a084a7))))) (q (q (q (q (w 0x144607087d48573 0x16062c485810f51 0x16763ab828d0f0d 0xb0201ec03d03f1) (w 0x134427f41f98512 0xafe14482be8583 0xa9215ec2890579 0xa1c14f42a5850e)) (q (w 0xa8614382a0853f 0x1eda151c2870545 0x5f40d644ff875e 0x6ae0be81aa835b) (w 0x13a2268c4d10a01 0x133c27344e9899e 0x6560bd8194899f 0x1362273c17b0ff9))) (q (q (w 0x5d40ce44d9899a 0x6160b98184833b 0x2152079c0f30705 0x123c14e43838712) (w 0xe462a68390853b 0xf52280c2091055 0x15242b743d5850e 0x16be11388808adf)) (q (w 0x22dac54d10bd 0x16a401a40018b42 0x22e2d8808a806b 0xb9a0f7c5cf03dd) (w 0x178c17345a18bc2 0x16c62f382e68b53 0xb9a2dbc5e905cd 0x17b418b42e78bd6)))) (q (q (q (w 0x14be31c852e862f 0xd22ddc6490b75 0x192404540358c92 0x7be32481ee8117) (w 0xc5a297c6430a5d 0x17542dc43178c2a 0x168631f85a08b73 0x17122d4c6410b51)) (q (w 0x18c42d845c18c76 0x630680008b63 0x522dbc60d0b6d 0xa1c00a42ef85de) (w 0x9f613e8014850f 0x52144c2890029 0xbd400a42eb85d6 0x171636d801485eb))) (q (q (w 0x522e7c7350029 0x1ca400a45d38e4a 0x177e3a280148bab 0x522f0c7490029) (w 0x1cb400a45e38e7a 0x179e38980148bcb 0x522f4c7390029 0x1cc400a45eb8cba)) (q (w 0x5637b80148bdb 0xbda009c01305ed 0x2417b45ef8d4e 0x3e00782f68013) (w 0x9f217bc6c30bdd 0x1a742e2427d8d4a 0x173e35d85ce8b8b 0x17522e9c6ab0ba5)))))))) (q (q (q (q (q (q (q (w 0x1b3c2ef45d58d5e 0x178636985e08bbf 0x17922f1c6c70bc5 0x1a8c2f345e58d66) (w 0x17a635f85e88bcf 0x17b22f5c6530bd5 0x1a8400a45ed8d6e 0x16d624785b4802b)) (q (w 0x1d3a0a7c057029d 0x1ffa2f7c4ab0946 0x1e5c004800f0026 0x39406d87fe8be7) (w 0x17f60d184848beb 0x28c2268331110d 0xcc61f782ad0696 0x652107c1f3041d))) (q (q (w 0xb8a226c1c303b6 0x1bca300c343098a 0x1c0a306c245049a 0x146230ac6f9055a) (w 0x9e230cc4b109e6 0x9e62b9857703fe 0x18762c5824d0e19 0x16de20e84190b6d)) (q (w 0x188638b849d0e35 0x129e24e84a70e9d 0x18962c585830f51 0x18c6246849d0f15) (w 0x10bc31ac33708a5 0x84c090808a8c73 0x8c413684e68117 0x68c25881c50386)))) (q (q (q (w 0xe2c2a683308427 0x54c44d81548663 0x171231dc15500f2 0x5231ec0e501b6) (w 0x120231fc0e501b6 0xd72320c4f30346 0x103c2b94643813a 0x10dc41f464989da)) (q (w 0x19761ef8354886f 0x17ca351c43d0aed 0xacc29146a5886a 0x2400785e08d4f) (w 0x13bc23746ab8f3a 0x119435c44ef88be 0x118a232c17302f2 0x1ccc3a186c389aa))) (q (q (w 0xdf236dc27f050a 0x3dc43a443b8876 0xa0c13f83548def 0x168431684d88e27) (w 0xad41bd44cd899a 0x1c5e1d5837e8c5b 0x15da392c4f30ae5 0xcc239472984ea)) (q (w 0x9d435140318062 0x1a8e22f84628067 0xbf617e82ff08d1 0x11fa17fc2ff08c5) (w 0x11a627984af056a 0xa1a1b6c54506d9 0x3c2e7472d804e 0x1f62398c0090026))))) (q (q (q (q (w 0x15140fd47358756 0x121e27984868a8b 0x15ca0bdc17b0e59 0x4c144472d89f2) (w 0x1cf627984808e73 0x69e27b81a70901 0x4c004800f0bc9 0x1fc04147418ece)) (q (w 0xadc07b83808e8b 0x1d3e25c85768e93 0x1d9e20583fb0be5 0x1ef23d5c5870f4d) (w 0x1ede2ca87b58b22 0xb8a3f0c3ab0c59 0xcec2f947e7856a 0xd3432e47f9866a))) (q (q (w 0x1e7400986aa869b 0x1aae3d684628cbb 0x1ce615982b70e71 0x1e4c009800f0bc5) (w 0x1ff614a82e48f3b 0x202e3fd82a505c1 0x20ae171801f05b5 0x15cc416c1ff0581)) (q (w 0xdc16e48398aee 0x215627c84ea907f 0x216627d82770ae9 0x11ba42fc09d10d5) (w 0xdea188c3130622 0x7640c24313886a 0x1906258864090d7 0x15ac23f83750901)))) (q (q (q (w 0x11dc19082be86eb 0xc7c1bc82bc90db 0xb6422e43798082 0x116a16cc11d0aae) (w 0x21de21888758666 0x15d2440c5310ddd 0x14dc36a488f8582 0x22562c786ea9123)) (q (w 0x226e29886ef0996 0x227602f80b9023d 0x14f444fc58b0ddd 0x1bb2453c89b0dda) (w 0x229c36a48ab8b16 0x226e44d86ed049a 0x1b54298824d0dd9 0x12b444a48a78a7a))) (q (q (w 0x16ba456c3310dce 0x1b84074847b88f6 0x1b5411c86d7115a 0x1b741e385570a6e) (w 0x1a2c45386ef1136 0x22ac0b4867702ca 0x1b522d7c8a70dde 0x16bc36f824d0a86)) (q (w 0x1a2c29a86ec8d17 0x227a2d7c5af0dbe 0x229444a468b914e 0x18f429a8883112b) (w 0x224410a83c70d3a 0x153415685dc8c7b 0x163c37588a50dce 0x1b941a5838b051a)))))) (q (q (q (q (q (w 0x14d424485330dbe 0x17761e380450aae 0xfbc44388950dcd 0x2cc05d86770dbe) (w 0x1b842ee811f012a 0x18f445180c701d2 0xf1c44882390dae 0x226c36e868b0dda)) (q (w 0x16be2d788a70dde 0x149e293852b0c89 0x191c1ad85290ac9 0x118c30f88a10bf2) (w 0x187c2fc835a8a57 0x149c2b284630a52 0xecc07187de8a4f 0xee01c803a8a53))) (q (q (w 0xe611a80390235 0x1baa2b2c0e906fd 0x22022eec6e5093a 0x1b8c2ca86ed0b22) (w 0xdc08f45af8b5e 0x21f41c8463d8232 0xc563d783148c8b 0x1eb41ac821908cd)) (q (w 0x7fc08846478fae 0x7fe2a6839a8223 0x190a33bc1970539 0x7642664643851a) (w 0xdac3e8846e83b3 0x1a7622f86c28d17 0x123c361c28d100d 0xd0c28f46d788be)))) (q (q (q (w 0x1b8644583588dbf 0x95c376824b1121 0x190a2d7c5af0caa 0xa341ae46438742) (w 0x14d439346558732 0x1f7e02e88368dd7 0x20de26384b3057d 0x1d0a389c3e70e25)) (q (w 0x14d439387130a62 0x14dc11c86f490fb 0x8040af48818e22 0xebc229415f8af2) (w 0xa5c1b042018686 0xd1c22c40c18182 0x1cfc12287109107 0x162c39f47119102))) (q (q (w 0xeb61d687b29103 0x4e2443c58b0e85 0x59409a407180e2 0x14f43a1413982d2) (w 0x13e421785789123 0x17c43d783828af3 0xe1c1dc83550e56 0xe0e13f82830502)) (q (w 0x210e142827f1085 0x22561bf831f0701 0xdfa44dc849058d 0xe0244fc37b0082) (w 0x10ac44f403f807e 0x127c45086da9147 0x13cc389873b0bee 0x14cc1ba87430e66))))) (q (q (q (q (w 0x14e444347138a62 0x229e2158452910f 0x146a455c4f30a2d 0x108c1ed48ad83e6) (w 0x22c621283da915f 0x1cea459c33308a5 0x130c2ab48b58986 0x147619a851c916f)) (q (w 0x8d245cc2bf06f5 0xd0c17248bb8346 0x22fe0d181c2917b 0x221e44385330e7d) (w 0x46201cc0e50071 0x1f4c34748c182d2 0x1d1c20b80c7032e 0x1f4e2f8887c8d1f))) (q (q (w 0x11ca43ec2170a5d 0x20f41b4836f0d1e 0xa043e987af1022 0x153438882850506) (w 0x1a3e1c486ea850b 0x1b64375c3c90c6d 0xa1424784910e46 0x229439b42858d1e)) (q (w 0xe0c38987468923 0x1c8c298874307ce 0x14d439384910792 0x1a3c1428737095a) (w 0x165c39d85950e7e 0x8ca142c8870e66 0x6aa1c1c71101d2 0x21ec0c082bf0c6e)))) (q (q (q (w 0x3a41bf8381063e 0xe0c0fb87110772 0xa1439585950e7e 0x1cac38880e9046a) (w 0x21743974181850a 0x20dc23d41f78302 0xe04214887b03ee 0x60439783c706fe)) (q (w 0xb620fbc71101d2 0xe2c33d872302d2 0xd6c1ac83dd07de 0x1d0c1e3827f0506) (w 0x22d436c42858a62 0x122439988430db6 0x4640b4867a85b3 0xf1c14280950146))) (q (q (w 0x1c8c1c582c6850b 0x5a408f8899008a 0xd6a1c1c27f0502 0x9fc14180a307de) (w 0x19ec059838284ff 0x39406d827d04fe 0x187c42485f9050a 0x1d0c1e3848905b2)) (q (w 0x1c440c0872f0a62 0x1bd40fb872b110e 0x155c29a87270a6e 0x6060c0872f078e) (w 0xecc10641f79102 0x93439f427d81d2 0x7dc44841818302 0x46a0c0c1810dea))))))) (q (q (q (q (q (q (w 0x15a200fc01f004a 0x18c08e41f784b2 0x13cc432427f878a 0xa16217872c8507) (w 0x1d82097c12f0125 0xb663ab876d0716 0x1e921c1c58f0ec1 0x215223dc79f0b1e)) (q (w 0x15d2248c2e9066e 0x7d4268467b8972 0x13dc102851883eb 0xa92268c5691082) (w 0xb1a1afc02506be 0x6ce14e82ad0366 0x11bc23981ed0339 0x26c05285a2833b))) (q (q (w 0x1a3e1fa88ae83db 0x1b661998339001d 0x1e7236dc25903a9 0x6f2388c7930012) (w 0x16d2389c0230036 0x1f441b545b58696 0x6f2391c2ad053a 0x214c239472783ba)) (q (w 0x153415684728e57 0x119a399c17902ea 0x5e40b98737851a 0x162c29e86cc8e77) (w 0x15da3a3c5370d92 0x13cc2ba479d8856 0x120419082bc8fa7 0x39402a8114906f)))) (q (q (q (w 0x119426a86c4907b 0x122425e84c30d72 0x147627c851c88cb 0x210e3a382490d3d) (w 0x1ab42c585350d91 0x206e1a1881a8d5b 0x1a7a0d2c1a50579 0xdd2429c747049a)) (q (w 0x1af4368837589e6 0x20442d5829d0ab2 0x1ae4354884d0be2 0x5d42ab85330792) (w 0xf9c1a5817902ee 0x1cea0bcc6ad0712 0x1ae435e829d1026 0x130425b84ad0d52))) (q (q (w 0x206a0bac48902ea 0x204439944b7878a 0x12cc30b86a90d7a 0x11962448465098e) (w 0x155c23282490d35 0x5e2399c7470d3e 0x1ad42c686c502ea 0x1b243568733078e)) (q (w 0x93c34f41758b16 0x169c10d41798e8e 0x5dc1ac858d8bf6 0x1cce3a3869f02e6) (w 0xd5a39dc3c30aad 0x1cec35a83e70b1a 0x1194399828d0d52 0x14cc35c81790d36))))) (q (q (q (q (w 0x27c1a5817302ee 0x19441c787470d3e 0x1b220b9c6ad02ea 0x5d4328817304a2) (w 0x22f20b9c7470d3e 0x7a42744175878a 0xf1442d4177861a 0x45403183ca82f3)) (q (w 0x214c364430d8232 0x5cc366853108cb 0x45e031811682e7 0x14ba18dc31b08b9) (w 0x12b41ba455d8aba 0x14c42c786cc86eb 0x1b241ba858d8d8a 0x1af42a586d10a8e))) (q (q (w 0x19420b9c1730a9a 0x1a7c12585570772 0x5ce0b986b10e8e 0x5cc26188430d35) (w 0x1f620b9c4650b1a 0x13842b4446581ba 0x6060c0865a8b1b 0x11921afc30706bd)) (q (w 0xf140a74465876e 0xdb6246836c829f 0x22a2a2c48d0a89 0x122c277408b812e) (w 0xbce1798490812f 0x1142248c38b0b69 0x12c426844ef8a8e 0x95612a85ae89a3)))) (q (q (q (w 0x13ba04bc549012d 0x9440544ef871a 0x128c3bf402585c2 0x1643ff44998932) (w 0xf9417345498dda 0x21f41ac43df87be 0x11bc32483688b6b 0x192631185ff055a)) (q (w 0x5de2b481770295 0x194627e842f0ae5 0x20ec45081b308cd 0x21342f885f71022) (w 0x6ce22f838b0696 0x21341ac81ed07bd 0x3241b7465b82e6 0x15341568397069e))) (q (q (w 0x151c2a6878c8193 0x117c156846e869f 0x1e842be87a2872f 0x1e0439845818b02) (w 0xd0c1dd84528d37 0x1ea428886988d3f 0x70a354c6710e3e 0x1bc2356c0550342)) (q (w 0xc06246b18946 0x182c21046b58016 0xab41b744218b52 0x16cc05345a98a9a) (w 0x462053c1730b32 0x1d4a2d9c0dd0156 0x129e25387830942 0xe1218dc31b08ad)))))) (q (q (q (q (q (w 0x101422c460b8856 0x79436d46b9867e 0x56c0a3814903fa 0x3b41bf414782ba) (w 0x52615a887081db 0x16620adc1730b99 0x5cc2d1415d82e6 0x16660b9859e83fb)) (q (w 0x18ea000c1730001 0x5cc0e4459f82e6 0x5ce0b981ec8393 0x7b602a81a10389) (w 0x168e25984bd0efd 0x173605480b30ffd 0x22fc02e85f50469 0x9242d7463b8346))) (q (q (w 0x21c04481528d7b 0x1440ae85ac810f 0x226299878680a3 0xa342d6c6470c45) (w 0x191e2a6845f072e 0x17d43ff80550239 0x117c36146c58fbe 0x2400785ec8d87)) (q (w 0x145a364c7750026 0xb9a366c4df0676 0xaa416246d183fa 0x3bc1bf46db8652) (w 0x71400e81be8e63 0xe561ca8368803b 0xe9e1d383a10ebd 0x52e0f481e70295)))) (q (q (q (w 0x79e0e581d104cd 0x104620984110b95 0xd82209c4b90af5 0xefe14b80bb077e) (w 0xa5c1b0801b05b9 0x1cce07482348af7 0x1cee08e808d023d 0x14ae1f784d50a55)) (q (w 0x4523a3c0bb023d 0x14c2d747818166 0x206e074811c8fb3 0x1efa421c5310f35) (w 0x18c1e2885381c2 0x93429e870690ab 0x1dd242dc58b0f36 0x92c33547758b22))) (q (q (w 0x155c29b83c70e0e 0x19ae298879b0eea 0x22e2383c5370e0d 0xab43224775913e) (w 0x1e6e13a88788c8b 0xfa383c6bd0e0d 0x2044322403f8086 0x10c15f46458f5e)) (q (w 0x6ce24d81b290f3 0x126e3c9858f1085 0x674000c0010b91 0x19ac261849a8b93) (w 0x6bc383449b8dd2 0x21ac231449b8936 0xea422a466b88ce 0x1e5a374c401085a))))) (q (q (q (q (w 0x1e0224dc49b10b6 0xbfc1aa470780ba 0x14f43bd42ff851e 0x16c430483f08f03) (w 0x16c629e86ee87e3 0x182629e85410b39 0x1a3437f879b0e1d 0x14e4386468d8de6)) (q (w 0x14f433847938e02 0xb6a421c6570f2f 0x1c2216dc4af0686 0xfb4368485b8b26) (w 0x1c7a435c0a107c6 0x22062c5887d846a 0x19d2443c5950ef5 0x3942f6467582ca))) (q (q (w 0x226629e87989123 0x1e1a457c0e50bbd 0x22e638688b58a82 0x75204cc09910d5) (w 0x126c11b41d58936 0xf5624d83d4846f 0x97a420c49b1081 0x126c275425f8936)) (q (w 0x139e24d84e689d7 0x9a225cc49b0971 0x126c10942698936 0x2624d80088427) (w 0x4a007c49b001d 0x126c39c40138936 0x1d3e24d874e8e73 0x134233dc49b0cf5)))) (q (q (q (w 0x126c36c44d18936 0x51e24d81468db3 0x2242209c49b0825 0x220c326449b81b6) (w 0x220e004801490d7 0x98c12f81110825 0x1c5433f80b5044a 0x199435b86ff0efa)) (q (w 0x98e0d782548223 0x17a2448c0130bbd 0x230e0048013001e 0x23162b984f310b5) (w 0x68c463c4b1090d 0x232e3e385a89193 0x233603184c51179 0xd0c45e835f08a5))) (q (q (w 0x3c44148cf898a 0x137423548838026 0x9a2468c4bb0316 0x4c2e248d381c2) (w 0x61c3a748d58012 0x15cc285817691af 0x5de22c85690a72 0x142c08488bb0581)) (q (w 0x116422b8569063a 0x676018819c8213 0x2246004800f1121 0x162c46cc2450e3d) (w 0x45e1e2811691b7 0x1d3a46ec16902f1 0x634014822503ca 0x46c06d85df000e))))))))) (q (q (q (q (q (q (q (q (w 0x237e03183c50072 0x18c46f88cf0571 0x1bbc145859d078a 0x23243c748df84c6) (w 0x1e3a464c2a7055a 0x220445d819706da 0x89c2a3836f018e 0xf14031860086db)) (q (w 0xa9c464875711c3 0x1ebc40882b906da 0x19c446f83550be2 0xe341a5846104ae) (w 0x1ea413186ef081e 0x236c2ca858b0ef6 0xdb630e858b116a 0x119a30ec3c51199))) (q (q (w 0xf1446748b588be 0x10840908598919b 0x57a1e9c3d30b96 0x14f41b6415f84ee) (w 0x1c0404f866684ef 0x203433a867e91b7 0x203613b860c8ceb 0x195a471c8410ad1)) (q (w 0x239e12688e584ae 0x1be41aa87cf072d 0xe342a3834b109e 0x131436f48e988c2) (w 0x82438188e911d7 0x1c2425c84f309c2 0x1b5437f86a10f26 0x934276855f04c6)))) (q (q (q (w 0x20342ca85730aee 0x164c207836d04ee 0x2036126870e86db 0x111413bc27706da) (w 0x23a629e871e86db 0x1bbc3bd81790ead 0x23be2c5877a91db 0x16c2478c58b11d1)) (q (w 0x14f434445b184c6 0x23c612288f091e7 0x23d61b682570cc9 0x61c0c6849b04d1) (w 0xfbc3c0449b8d6e 0x23d4080849b0222 0x9dc20782630dc6 0x446478822706da))) (q (q (w 0x9cc25c825f0fe9 0x1c9e39382248937 0x8c408584b9030e 0x17439347f5846a) (w 0x3943f84727830e 0x210e12b884291eb 0x46a47bc22d0aed 0x61247cc063078a)) (q (w 0x1eb41ac84670142 0x167414e86230fae 0x9a40eb88f90eae 0x68c3c7845f11ee) (w 0xe341a587f5032e 0x1b3c45c854104c6 0x4143f885de8143 0x171c05080ab0172))))) (q (q (q (q (w 0x5a447983ed0b6e 0x14f435481810b62 0x4442c588430202 0x23c4113840f04ee) (w 0x12e439385de8143 0x1b3c11a823101b6 0x18a4022889a820b 0x23dc14e82ad022a)) (q (w 0x4140cb81a30f1e 0x22e441e88ed051a 0x177a088c263071a 0x44405580b911ea) (w 0x16c4421853d0142 0x103c1b688f10b16 0x4461e286008143 0x5420bbc84102ed))) (q (q (w 0x26409d80d300ea 0x118c30d85be8133 0x192204cc3530132 0xd2c449813b8fae) (w 0x1c0422f838d0a8e 0x61447586f8830b 0x1c94381845f0132 0x1c2426c84e10412)) (q (w 0x75c13186d50dea 0xfb438685390e02 0x16dc31785930133 0x5b433c864d07da) (w 0x107437a840f02d2 0x21040848176830b 0x4262bb82730ae6 0x164c384809910d5)))) (q (q (q (w 0x19e41f685b70c5e 0x12e447281850212 0x1c34346841d0aee 0x1bcc1b686ff0b16) (w 0x1bd436a86a1048a 0xf7420782630142 0x8240ea409984ee 0x28626281c1040a)) (q (w 0x1d4a04cc24d0131 0x9ac0ea41858b1e 0x14f43d441c184e2 0x9c604c826b8b16) (w 0x9de03188cd11f1 0x26604c82711019 0xc7c138c3210ae5 0xc8c21f435383f2))) (q (q (w 0x8da1b6c5770aea 0x13ec471443f89c2 0x126c11944d98a16 0x1c7c344870d016a) (w 0x15a22dbc6ef0d9e 0x82427081c703c2 0x12d40fc41e1898a 0x113c16e82e50082)) (q (w 0x49c0a345c7885e 0x162c12b8796824f 0xf143df461b91ca 0x16742e388de8c5f) (w 0x42c086828b06c6 0x23e447485410a7a 0x1f5c1aa860902f2 0x95412285ff012a)))))) (q (q (q (q (q (w 0x151c1a5839b09de 0x23243ab410d871a 0xda4474853d0572 0x18241aa85f10f5e) (w 0x23e41c685470696 0x14f42ef4255818e 0x2e447482350342 0x16c412a84ef8156)) (q (w 0x1e04122810d018e 0x2642ca861b0b16 0x213c145861c821b 0x1e4c3eb846106aa) (w 0xe6c2c985ff0e12 0x1b541c685470696 0x1e4a12ac6ff04c6 0x1be41c6834b109a))) (q (q (w 0xda445d86148c13 0xd2c30485f10f5e 0x98c36a838d0a8e 0xda415386008c13) (w 0x17c42c987af0e12 0x23e41e2809506ae 0x954063860900c6 0xe342a3834b0de6)) (q (w 0x91437f82630daa 0x165430d858b021a 0x1a42a2410d8132 0x65c11681a30f1e) (w 0x1c7c45c80e5020a 0x180c31385b10a7a 0x4161c685470736 0x2e429e88af0e3d)))) (q (q (q (w 0x1d5a082c1050156 0x1aa42db88b900ca 0x16c447c853d0202 0x95613181050a8e) (w 0x1c7c44081a10bbd 0x95405580b90a7a 0xe52082c5b1020a 0xab412ac6290b4a)) (q (w 0x65c0d1878f053a 0x1c7c45c887d0eae 0xd2c47c853d0a8e 0x1e0408280c70b62) (w 0x186c04c85950b16 0x16c408280c709de 0x165430d858b0f02 0x29a082c2450132))) (q (q (w 0x224c3918087005e 0xd4c08886f900ca 0x5c02e82130e06 0x6041b1863f01ca) (w 0x5542ff87d70202 0x151c1cd86070952 0x18c0f0402f871a 0x19e403286f9010f)) (q (w 0x14e40178269087e 0x164c34687090f26 0x1b542a382450c1a 0x1bfc38686a104c6) (w 0x185412a829c805f 0x21c38185470df2 0x1e4c30c8235032e 0x9a442d84e10412))))) (q (q (q (q (w 0x98c36a834b0de6 0xbc063870d0d42 0x162c08683dd020a 0x91404c85950c36) (w 0x101c0af8176805f 0xbe126802e810f 0xccc22782c10ae5 0x26617082dd096a)) (q (w 0x416203814b046d 0x1462043c433010d 0x43625884f30412 0x9aa088c00f11a9) (w 0xbe017880d005e 0x4520a5c1a30461 0x49a0aac05501be 0x18c317412781b2))) (q (q (w 0x1f5c22f82fe82bf 0x19d408a41778f5a 0x116212ac0950146 0x21fc1b44263866e) (w 0x5a408b426b855a 0xbe2c1802e822f 0xbc382858b1131 0xbfe05a88dc805f)) (q (w 0xe3620381690211 0x9a2017c24d005d 0x59408c4105820a 0x1f4414e439581c2) (w 0x20dc24244ef8b52 0x27433745458966 0x24412e409d8d0e 0x16c0c387ff03aa)))) (q (q (q (w 0x67c0d0825f044a 0x1e9c24d82330462 0x151e01785370937 0x4622d8c3c30c6d) (w 0xb7a2dbc169078e 0x77425c46098516 0x177a30ac231037a 0x186607280db0a62)) (q (w 0x186e19c829505b9 0x9a209dc13b1099 0x1ac3ee462f8bea 0x18ba147c3ed051e) (w 0xfb63658187031a 0x36606c80df0ffd 0x152206fc3f70be5 0x6bc11281c3015e))) (q (q (w 0x114163405b80b6 0x131410281c68a93 0x59444e80d88c5f 0x1d54221866f0f8a) (w 0x1936121866e81b3 0x3663aa80d902bd 0x3620afc43104c5 0x232c42640d98202)) (q (w 0x1743ff42638696 0x145a0aac155022a 0x70c0fc830908fa 0x131417982a50082) (w 0x1e7c30e88e10686 0x18c47c80ff0b1e 0x1fda218c4610abe 0x11f603188e1098a))))))) (q (q (q (q (q (q (w 0x2ac05c87ff0102 0xd442bf87a70862 0xe2c3aa80d906c6 0xe3c33783890ef2) (w 0x7e418488aa8863 0x131417982a50082 0x1e7c30e88e10686 0x11842af88f90b1e)) (q (w 0xd6c3e383728a2f 0x233c14582a7081e 0x18c1a5861d11c2 0xbb42204675812a) (w 0xd0c22982a5063e 0xa92220c61d11c2 0x110630e84410806 0x177a346c4b50f19))) (q (q (w 0x892354c05d00aa 0x70a379c0b504be 0x6b438946f5832e 0xb1427687da8e0b) (w 0x6521cbc2ad072e 0x1c4e0ed85450006 0x1244277817f0de9 0x1c4c0e244ef8696)) (q (w 0x101400946f58386 0x222c1aa471387ee 0x113622681c48e47 0x126a2ebc5d70db5) (w 0xfbc34380b50afe 0x192c2b7449b8d96 0xda430185a50c4e 0x106e157841b09e2)))) (q (q (q (w 0x126e017849b0f79 0x4ee22f834b0275 0x1d54470847d06a5 0x19041a7878d0276) (w 0x1e9c1f685410f0a 0xbc1b1857f08f6 0x1de424d87bd0abe 0x11f6017871d0cde)) (q (w 0x22da24dc58f0cd9 0x14dc23e44f1878e 0x9b4050875488fb 0x8d4118828d006e) (w 0x88c3c6845f0dc2 0x1b2c2a087850c82 0x2fc3ff81a1012a 0x15fc3d38547015e))) (q (q (w 0xfbc2b1868708f6 0x157c01786cb0696 0x16c0d087fe8143 0x88c11080af017e) (w 0x16e01786cb0a8e 0x103c02288250e9d 0x8861a584510206 0x31c06687d50d2d)) (q (w 0x88420788d68a8f 0x131402d809d08a2 0xd3c3c682630eaa 0x1b2c2a086410f0a) (w 0xbc3d385470202 0x157c050857f08f6 0xbc38e87bd005e 0x2862c786c680b7))))) (q (q (q (q (w 0x16e23e853700b5 0x84c1f686ad06a5 0x11ec3d384c511c2 0x1eec2af80630afe) (w 0x1c7433787790eaa 0x16c1c7838b0a6e 0x1ed202dc02f06c6 0x1aaa02dc05b005e)) (q (w 0x4ec32482218ac6 0xfb6146834b08be 0x194423f81a50901 0xfb43c684f30962) (w 0x157c23d83630eaa 0x696017857f0f4e 0xfbc06a888506a9 0x1a1c14582a70d2e))) (q (q (w 0xbfc30e88e101b2 0x193416185510696 0x15442a08785034a 0x696017855f08f6) (w 0x117c1cb84d30e45 0x20ec2f88811051a 0xe5e1a5884d0bee 0xbc3bc81a500b5)) (q (w 0x10c40c68516834b 0xd8c1a887850cea 0xbfc34383ef070e 0xe2c3aa838f0cde) (w 0x36434b80d50a82 0x6941c7838b0cde 0x89c2bf847b0f4e 0xbc3bc805b0aa2)))) (q (q (q (w 0x3fc00f405b8abe 0x16c01787bc81b3 0x37e20280de80b7 0x3fe212842f0be5) (w 0x16e01787b500b5 0x1e1c2ce854909dd 0x16a4301883b055a 0x17fa0d2c34b0eae)) (q (w 0x14dc02d42218442 0x1c0c2a683ec80b7 0xe2c299870106ea 0x15fc38785b10df2) (w 0xbfe252802f0e16 0xbfc1f6c5910dfd 0x16a217fc05b0e1a 0x88622f82630442))) (q (q (w 0xbc385853105fd 0x100c441405b80b6 0x1f5c2da42ff87ea 0xd2c2d484910bfe) (w 0x10c622f828d0716 0x14bc1ac821708cd 0x1b0a10bc7d70f5a 0x70c173817f02e6)) (q (w 0xc40228311032e 0x188c16382c5053a 0x10c415682170bb2 0xe2c02d834b08be) (w 0x38445d4031851a 0x124611c871c88fb 0x5a43ef811d0bea 0x1d5422187c300c6)))))) (q (q (q (q (q (w 0x8f611e871a89df 0x5a43ef86190b6d 0xf1c04a80a30d12 0xb9418c81f88a2f) (w 0x36c2e7452f85c2 0x5a43ef85b70c7a 0x28c46d8681078e 0x5522a3c215012a)) (q (w 0x1512093c6cb024e 0x22fc29741558346 0x17d407281910532 0x1a1a14cc063097e) (w 0x45e04a80a3022e 0x65c0d1829d0f19 0x14be2bf877c897f 0x152625984c70ea1))) (q (q (w 0x104436d87b10735 0x2940b9859907be 0xe421efc3e50136 0xf961a5828d0f92) (w 0x6b2208c7b10589 0x135437041f183e2 0x158e2bf87a489ab 0x1584231456f805e)) (q (w 0xa3421882630ac3 0x16a42ff87ad08be 0x1a423a42638696 0x6440e18197045a) (w 0x189c13187850976 0x1e3415685a90c06 0xbc1a58213069e 0xbcc0fc4069818e)))) (q (q (q (w 0x1d5414c84c511c2 0x11ec10980690f8a 0xd8c07285f500ba 0x1e9c3bc87a500b6) (w 0x1a6017866f0ade 0x12ec0bf86c30f09 0x1ffc0d081ed037a 0x1c1c08a80950152)) (q (w 0x1e34198868702d2 0x9a4104834b0426 0x12fa0f6c02f0d96 0x6a6017828d0352) (w 0x234428f833f053d 0xab40d4878509ba 0x22ec11a878d0376 0x8240f6804500ba))) (q (q (w 0x1a5c365826906a2 0x11ec161802f0a22 0x15bc3d387a500b6 0x7e20d4c02f0ef2) (w 0x238410981ed8a3a 0xa660318209098a 0x13bc47c86b508f6 0x1a413481a90eaa)) (q (w 0x1b2c10a836306a2 0x15bc3d3877900b6 0x16a034c02f0cde 0x6a6017871d0472) (w 0xd0c47083d50c39 0x6a223ac47b07ab 0x9bc094406980d2 0x4ac19b85f28253))))) (q (q (q (q (w 0x1ae4365814708b2 0x1644034412b82d2 0x16a034c02f0f4a 0x1a603481478496) (w 0x11d20d4c4250be5 0xe3c337838702ca 0xe2c3aa83890ef2 0x103417881f884df)) (q (w 0x114c1e983070056 0xae1b1840f083a 0x9a447c86b50531 0x4f40158373018e) (w 0x84c2dc87af069e 0x1ac03385fb0be2 0x1f741ad87a70e3a 0x28c1f7857f0472))) (q (q (w 0xa9c14586870c9e 0x18741a1816902da 0xd8c1a883d511c2 0x1b2c39f82150696) (w 0x11ec3d280630ef2 0xe1c02d826f0d2e 0x19bc1c587550712 0xae0178069071e)) (q (w 0xf1c125857f0ce5 0x19e015805b116e 0x192401887ad0ac1 0xe5c22f83eb07c2) (w 0x197c334828d0a9a 0x14cc2d883750cce 0xac27884c30696 0xc60a380670302)))) (q (q (q (w 0xc4033c24b0ce1 0xc6015805b09e2 0x1a62bf858f0f45 0x144424d426f8062) (w 0x17413185e88533 0x46408f80c701b6 0x5a42c7868486e7 0x16c051809506e6)) (q (w 0x1f7c06d85d286e7 0xdcc33e85b702d2 0xf1c2ab84b30072 0x25405185470936) (w 0xac02d85330b62 0x1e2c22f864886e7 0xa341ac87d70b1e 0x3942e743d38696))) (q (q (w 0x8d21f0c11d0e76 0x1540dd85cf01b6 0x1a040b487df07c2 0xf4c34985a30662) (w 0xf1c2ab84b30a66 0xdcc24d85b1030a 0xa66015805b0532 0x1f7c2db80db0bd1)) (q (w 0x12cc01c868302d2 0x28c24d83c70aae 0xa3426a4039812a 0x15242d1878b06e7) (w 0xdcc33343e18966 0x155c1e387c50cda 0x14842a6803907c2 0x16c017834b0532)))))))) (q (q (q (q (q (q (q (w 0x9bc01585330886 0x31c2db40398062 0x2543c5868504c6 0x98e0c2858f0146) (w 0x98c137c58f0f05 0x154438c426380b6 0xf4c13742998a9a 0x12cc14c8263030a)) (q (w 0xf1c29985b10aae 0xe4034849b0056 0x25c3d440398062 0x17c43eb88110c92) (w 0x16741a5851706b2 0x16c43ab82ad0a9a 0x1e1c259878f08be 0x25e1e38557097a))) (q (q (w 0x19c404b82390e3d 0xac02d80390f42 0xec37a40318062 0xc201cc1a302aa) (w 0xe2018c05b0496 0xe5a01cc5330966 0x15fc3be879107ce 0x152c2a687908077)) (q (w 0x16443b8403b8076 0x1eb42b08216812f 0x15341cb845f0c92 0xa3401c803b012e) (w 0x8541a583630586 0xee01584c300b6 0x65c0ff87d103f5 0x8c4063840f09da)))) (q (q (q (w 0x9d43ea85770aea 0x16443e240978a9a 0x130c2ab802f0076 0x16443b7403b8056) (w 0xee01585330076 0xc401d859110c1 0x7fe13684e68077 0x1c5201dc1470075)) (q (w 0x164402d82178472 0x9be299876e84c7 0xee01d803104c5 0xec01885870ef5) (w 0x196c32285d684c7 0x1f5c0cb841701a6 0x192406382350d32 0xd2c26181a5012e))) (q (q (w 0x1d5c3a180310ef6 0x1e3c22f854d0b3a 0x16c10a86eb0072 0xac299878706c6) (w 0x215c01d82630f52 0xec33880310ef6 0x111c2088390812f 0x161c3d4813b088a)) (q (w 0xc43bd834b055a 0xa3404b871f0aa2 0xac33886eb0eae 0xdd43d440978076) (w 0x25c3c7858710ae 0xac01d80310ef6 0x51c01d802b0112 0xee1ba87208063))))) (q (q (q (q (w 0x68c2fe82d10389 0xac415786d08113 0x155c2618184812f 0xe1c1c5802b0c6e) (w 0x1bac338413b8062 0xc41c7813b05b2 0xae1b183510056 0xc6153828b0f95)) (q (w 0xfec1aa87f90c11 0x80c0ea413b87ba 0x16143d34147840e 0x1a5c0708126830b) (w 0x1b2c08487a7083e 0x49e0b48407081e 0x107c02e82130f4d 0x11f445d86970bea))) (q (q (w 0x17c43d785a90f1a 0xd2c3aa828d06b2 0x70c47b87a6834b 0x17d434b8027083e) (w 0x131413b88550c3a 0x103c23081a500c6 0x22ec0488132834b 0xce42f982c11162)) (q (w 0x1d543e284530666 0xd641ab828d07ba 0x9b413985730a22 0x19bc3bc838d0aee) (w 0x14b410d42038d96 0x49c2484207900e 0x16c04a80a30d0e 0xbc3bc866f0056)))) (q (q (q (w 0x134c30a856884c7 0xc9c45d8509021e 0x15cc276845908ae 0xfd420185f2821f) (w 0x1e3427e810f04eb 0x1b2c1a58647097e 0x43e2b984ed005e 0x116c1fa831d0be5)) (q (w 0x1d543e2888908ae 0x43c3d342778ef2 0x81c0bf802f0b0a 0x15cc1a58277051a) (w 0x19bc3bc85850f4e 0x12c0fe4299805e 0x11e146832f008e 0x65c0cc868d0385))) (q (q (w 0x1d40a8815b03de 0x1cfc0bf818303fa 0xdbc15380988097 0x86c10385250516) (w 0x1d543e280630096 0x193c14782e7008e 0x18cc0eb829902da 0x169c3d788111076)) (q (w 0x13b413984b90952 0x17dc20c841d0116 0x15dc34385fb0be2 0xe3410186970ae6) (w 0x1e7c2c287a70f36 0xac02d834b034a 0x103c33786cb0e7e 0x1244131802f0ef2)))))) (q (q (q (q (q (w 0x2062023c02f00b6 0x35434b80870256 0x101c0b481270e3a 0x1b2c04a80a30d0e) (w 0x12e063840f005e 0x60c1ac85d1040d 0x33c17381fd0522 0xa3c20c841d01a6)) (q (w 0x594343864f0d2e 0x1cfc1a5816902da 0x12fc11a4075805e 0xa341ac85f11022) (w 0x22e1a5827f0eaa 0x19bc3bc804b018e 0xfd42f94127805e 0x1f14444845710ee))) (q (q (w 0x49c24841518eaa 0x1de4023804b00ea 0xbc337802b00b6 0x12e2cb879e808f) (w 0x10543d387290921 0x16c20784170d2e 0x952023c047005e 0xbf203ac14d01c2)) (q (w 0x54c1e883f10432 0x8e438e80750d2e 0xb1416482a9008a 0x1f5c3d6883b109a) (w 0x181c2ff86030952 0x157c1a581b50736 0x116419380470e7e 0x101c22b87c5051a)))) (q (q (q (w 0x28c34381690056 0xbc3bc866f00b6 0x1d41c6849080eb 0x28c343802b0d96) (w 0xbc337877900b6 0x22ec135878c80eb 0x14342414127808a 0x13442fa8379003a)) (q (w 0x54e36588bb0962 0xab4345856d0861 0x1e7c0a9878d08be 0x5e43aa84bf0b0a) (w 0x180c31382390e3a 0x2540da87a70736 0x1a1c0b4802b080e 0xbc3bc805b0146))) (q (q (w 0x36c03885f482b7 0x5a420386cb020a 0x10bc21285f30922 0x1a1c03a815b0866) (w 0xac02d80950146 0xbc3bc80470cde 0x56e30e881680eb 0xd64145828d0eaa)) (q (w 0x1e9c1cd85ff0fae 0x666017834b036a 0x18cc0bf810f0f3d 0x17dc40387251022) (w 0xd64290834f0be2 0xd2c13b828d00ca 0xe34343805b0ae6 0x664015879b0d2e))))) (q (q (q (q (w 0x19bc023877900ea 0xd3a032c02f0d96 0x20d4101839b09e6 0x167c2de85bf0fae) (w 0x1940b6864f051e 0x15dc34384b903ae 0x1cfc1a5838d0ae6 0xac3cd86970d96)) (q (w 0x19bc02380750332 0x2222032c02f0ef2 0x43e3bc87550f8a 0x22ec30a805d0be9) (w 0x1b840bf84d30ad2 0x12fc290834f100e 0x17c43d788110736 0x1b2c1a5828d06b2))) (q (q (w 0x12d445f41a5805e 0xe6c0bf834f03df 0x17c42d387af040e 0x7f61a583590bf6) (w 0x23e425a86b503f1 0xa2c2e382e505ba 0x18c19c816903fa 0x6943aa87c5021e)) (q (w 0x10bc21285f30806 0x8541b1835100ca 0x1d40cc802b00b6 0xbc33780470ef2) (w 0x196017805b0922 0x17fa03ac1270229 0x106c42382e70aba 0x13443c6845f055a)))) (q (q (q (w 0x109c2f982f909be 0x16143cf815f0256 0x35406b869702e6 0x1e9c03a871d0422) (w 0x1b2c39f834b036a 0xac2038095008e 0xa34051868702d2 0x19406381170eaa)) (q (w 0xbc02d866f0ef2 0x354082871c80eb 0x31c36580870d2e 0x28c343807502d2) (w 0x19bc015805b012a 0x1d6032802f0ef2 0xda415688bb0f19 0xa341ac85f10f5e))) (q (q (w 0x205a043c1b50696 0x1ebc1b482a711c2 0x6d41a583590be2 0x56a082c02f0f4e) (w 0x21c3aa81050516 0x41601787a7018e 0x45e43b84270be5 0x19bc02d81050921)) (q (w 0x1940178779008e 0x13942f9410580ea 0x42411b842f084a 0x1b2c134840702d2) (w 0x31c03a808a8213 0xbc3bc866f00ca 0x4941f1813c8117 0xd3c3c68369012e))))))) (q (q (q (q (q (w 0x81c0c182350346 0x17c42d385b90f5e 0x16c1a583590bf6 0xd4a093c02f0e7e) (w 0x187404c86b51042 0x1d543e2806311f2 0xa3c093828b051a 0x1a1c045816d0c9e)) (q (w 0x1a5c0e580cf0212 0xd8c1a8879b04d2 0x1b2c02d82150696 0xbc3bc80470cde) (w 0x41403a8065018e 0xbc02d84910056 0x1d601787aa80cb 0x1e3427680970f81))) (q (q (w 0x1cfc0f082130cf6 0xf3c1b6408b8d96 0x4ec0f0808b0972 0x180c3eb862702ee) (w 0xd2c1b1839b0bfe 0x29404d86cb0056 0x131402d80a30d0e 0x22e01782130f1a)) (q (w 0x1e7c1098353069e 0x1b1402e83cb0b2e 0x20f406d80e10bea 0x110c1b18351061a) (w 0x28c343809500ea 0xb1204dc02f00b6 0xcb41ef82c9005a 0xb61a5828d109a)))) (q (q (q (w 0x1e7c10983530115 0x20ec01687550b2e 0xe6c2ff86030fae 0x1d4221873f06c6) (w 0x1a1c0b3864f02c2 0x42c017805b0146 0x12a082c0e50136 0x4141a781098426)) (q (w 0xbc04d80750216 0x22c1668826820b 0x46c025802b098a 0x20ec016875500c6) (w 0xe6c2ff86030fae 0x193c04a84430e7e 0x1a1c04d816102ce 0x414134805b0146))) (q (q (w 0xb601786cb00ea 0x41401688bb069d 0x19ec26c82de805b 0x131410981e106a6) (w 0xd8c07285970f3e 0x1ffa045c0630d96 0xc3438380a90fe2 0xd643aa828b0116)) (q (w 0x17fc1ee87d7034a 0xd8c1a8839b08a2 0x26e221802f0696 0x22ec2fa805d0211) (w 0xbc04d834f020b 0x9a40f0804a8137 0x1d5414580630116 0xf743eb81a506b2))))) (q (q (q (w 0xd2c1cd84510bfe 0x422045c02f0d96 0x22c1a788bb0216 0xac03a802f0136) (w 0x231c3cf408b805a 0xdac0d182a70b2e 0x17c422887af069e 0x22c343860507d2)) (q (w 0x16c017834b005a 0x16c017849100ea 0x194023802f0cde 0xd8c1a8830c805b) (w 0x22e04a80c70886 0x13e411a81b90a31 0x5141fd85f303d6 0x10fc27082091006))) (q (w 0x9a413285970f3e 0x58434b80d50e3a 0x16c05186870116 0x31c01786cb0056) (w 0x8b80ea 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1328598175166021636),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,810728206269186100),(14,1044931881915957381),(15,972885831676248197),(18,574473094970082794893888102536),(21,9297920179767735935061),(22,41209495859030133318768932082313003030),(23,66527433515093),(24,4036687295168940917075832979734548),(25,140202162446495),(26,124824173590529663033212935),(28,75264155630653003640766633),(29,9187564043223360847926),(30,113260906135695),(31,118761685573767),(35,41209495859030133318800457829595127832),(37,136355548954721),(40,178283314408939000453610389508),(41,1843241),(45,761165517469425716),(50,41209495859030133318804961429222498328),(51,138548666662965),(52,17047617661),(56,4462669916623847844076646281920645),(58,9372062939333155020885),(59,1080989263015518249),(64,136355548995704),(67,23204104034147477193949535437466491275976632770580),(68,70126220910802178286157993),(69,41209495975397101585225482076321669141),(71,837758051981418645),(75,2150190460839210870385628521054212),(76,347127895663307791883254572548600777416840),(78,9150287705672744869909),(80,16107462781),(83,163423802254450952530827460612),(94,139654620749944),(96,8117540287063193264261),(100,12618036865012607426579),(108,65289890352962715876794501),(111,9150598491985956544632),(118,999917878961758355),(121,9408812373322373521543),(125,963857191877664901),(127,9408956494009484279928),(129,227807566732857293868722454536),(130,631424381959580060912007970913),(134,9408924974859943256233),(135,626472620843104238246224789528),(136,981897982156013608),(139,5030594722128877042062877581893752),(148,77077212197062438848536726),(151,986374640124461203),(156,8302016706409154158738),(160,17114259631),(163,837766848812695697),(164,8523409192380991725769),(165,127006345191593),(167,8892371098750474723463),(168,42041865961419789059932014728436056088),(169,23112760260770107885050380755566574761462436405368),(170,75264155630653003640676486),(174,1751936540138848260),(186,72846340934452039239540872),(188,8301940149613870915732),(189,108312969494662),(192,548888),(194,139654620708977),(201,227807566732794243473939267592),(202,1026919682631049348),(206,59488916131983744046680402108340305943),(211,1085495069048758447),(212,77078171598925695356076152),(213,1035923583082487942),(214,1035927981531652230),(216,12282355862),(217,255046176864326375480163336233),(218,139654620700759),(224,860288145685758111),(228,1783483730447679532),(234,102266259734690),(236,307042983687519092713074475045),(240,76473450412171253855363208),(243,103915929854108),(246,5172611206156295515202283514495110),(247,8523301086195570999432),(248,1035927981732978822),(250,1144046262788145329),(251,1139540462862327995),(252,1035945575865442438),(253,108203214782563847118823462),(255,1148522920622301349),(256,8892344075504718635209),(262,1148541614534877334),(263,1080968925809049744),(265,9408924972107942928520),(267,123157516910645),(271,17282053283483569983597810652654387208),(272,170158465513752715301670901531484764012566),(286,1080963973643673625),(297,17047617657),(298,378854991757508693059210297365),(303,851279847053607069),(308,1148518521837469846),(311,136904230862944),(312,140202632405191),(314,9335169517714511872120),(316,1148539963253899422),(317,139650795937950),(318,1148541614467506329),(321,1148550411634614487),(322,140203907621071),(323,887298196832829572),(324,896305396087570564),(327,30528513261099419873476625),(334,13208332683068834390054),(335,954875284611965060),(336,1026932878649892996),(337,1026937276696404100),(338,1026937276964839556),(348,16913399929),(350,963883583378350214),(351,1035941177416278150),(352,1080995317645164718),(364,9298122900031526633561),(365,72846304040972138493558980),(373,923326993851793540),(375,932334193106534532),(377,77078319244940828349309135),(378,986377388634980484),(379,119860593524899),(383,9335065932723052249140),(392,108203214755541699263078479),(393,1148538315999994054),(394,124825944730198057176080406),(395,129661352860747545828704270),(397,1013430876934627488),(405,116559507521589),(408,309516142871316460355549650973),(422,12544222869320035377220),(423,136354877857879),(425,1148544363179597958),(431,125359158239381),(438,9408848403769532596382),(440,118209782243481),(442,140204444623079),(444,122608969900183),(449,138552693104724),(457,1008923978503233625),(458,8302007711304795758740),(467,1117009261793714201),(470,1148536116774953113),(479,990909029500002437),(490,72846082639502608847601817),(498,2089338282383977210387313057144852),(502,123157382930484),(521,9408911456361258516642),(528,2555846082366163931527589801771038),(539,1139531116677685405),(541,7969961827575153287318),(544,23204159864965787224052465472754166873457077461124),(550,70126110063686956488917124),(552,292182262422707962826025254932),(562,1040449724912705683),(564,1148550411634532553),(568,136351522422825),(572,1148546013588078791),(573,138555110064248),(574,1040432130579226777),(579,9408924972660920205478),(584,136351656640565),(588,1035953266741813289),(594,131953475952692),(595,1080989268317249641),(596,3547423),(603,9408924968810615922841),(604,1148522920622260386),(613,136905372737737),(614,307042983687519092713074475052),(615,1135039063399366828),(616,626470506366937855769185632413),(628,1080994217999302828),(629,76171219038349435975893196),(632,1121528813467279513),(639,1013428127551529110),(640,8892402610751847866504),(648,140200014766233),(657,1148536666665377990),(659,7707625167042290613445145177653268),(660,123709487833241),(661,2535581006341135292618278774743060),(663,139653010137184),(674,75264155630653002701127814),(689,138555109138552),(690,999917878961954969),(700,1148550411231813822),(701,66498890031625530464845957),(704,139654890127481),(710,1139543211641372845),(716,1787965337157812228),(717,136904768675993),(719,47522051017484428944768603606655090705),(720,14352044320389790793794),(725,15237560108916392214578),(726,7281642569768113944765577919234101),(727,1376296),(728,136904298799273),(729,7969961813278951940243),(732,3547421),(733,3383583),(736,3252517),(738,756685010740740136),(740,3991994021096221501340137090413146846458331140),(741,14610298737421724516418),(742,9150292209824074612856),(745,900800198816596040),(746,954843394345042004),(749,3449161),(750,8855464068462723014696),(751,1134987379439861884),(752,1143994578694602878),(753,1080944183911415920),(754,963850593599782998),(755,819735405523927094),(757,684627416702812184),(758,1008886589873487968),(759,1026930674324283433),(761,1117012568181407864),(762,9150409303414520447096),(764,3514709),(766,1044962120432017577),(768,72846082639502610793832584),(770,102762273731957281459183645),(773,1148541614467629206),(774,12215287929),(778,631406548532790262012252012680),(781,68010047270111171421732997),(782,8892344063958235553945),(784,8855464076159304409142),(786,17047715961),(790,1040453574210543817),(791,8892235963271715520648),(792,1080990362527146085),(794,8892344075504718643407),(795,136903694819497),(796,9408924968811891458255),(797,614088385706306278547459874936),(799,6752319063033396625460),(801,102762421323924269040902169),(810,102762421346446116274118676),(814,1144034165945630846),(821,7221260807318735326679160785797124),(827,13208620914545437368393),(829,1148548759145513122),(839,1139534415481462938),(845,1026940575633997924),(846,107599010140684363347304516),(847,8892344075504718618825),(849,13134568226422474448964),(850,77078171589914098054824056),(851,1148536666665377993),(852,9297920205609078169724),(856,9371702663459204046949),(858,954862087519248519),(862,1376309),(868,1008926177124515936),(870,9335137999664684048585),(875,255046176716743414041964478484),(876,1013429776953188487),(879,8892393620598513279152),(884,68010010412655666762342557),(889,6678505071188846551193),(891,9150553435095270719608),(898,569507430690105025280703774853),(904,1080983771162443888),(905,1013431426018943123),(907,999917329072070806),(914,140203907670238),(917,19608222563471558921442954922405707798),(918,140203907596495),(920,999917878961954963),(921,118209782268057),(922,1040449725718405270),(923,107598235323386772274618404),(924,65894390187793823386845316),(925,972865490711109768),(926,1148550411701772454),(928,981902380337037398),(930,4219251282054889266484086431613062),(931,7969952794534355206277),(932,972895730502393991),(933,977365239832690760),(935,1148539963052490914),(947,9335169515514481582200),(954,8486502191785355886792),(974,140202833797310),(981,139654620708961),(982,3416421),(983,3383639),(985,1148536666664984729),(987,1482849),(988,16711122996),(990,12147720312),(993,977365239832772680),(994,977347096280104984),(998,8265114188518531858472),(999,2941269),(1001,140203907670206),(1002,140200014766230),(1003,3416405),(1004,1843368),(1008,1040453574143418569),(1009,136905372664009),(1010,8117540287063462060180),(1011,70126220906306276918108296),(1012,139104864895060),(1013,16979525716),(1014,16979230772),(1015,16979525684),(1017,7933005284632488460420),(1021,8560262140434176327816),(1022,70125667467949770584162437),(1023,1116972980930379896),(1024,1139543211641512124),(1025,1139543210634739869),(1026,2924885),(1028,8855464059666629992472),(1029,574473094970082794893887996036),(1030,139650057355385),(1031,905316444773875824),(1032,3383655),(1033,2941285),(1034,9335065933273479381197),(1035,136355549012088),(1036,139654621692024),(1037,7969961814378463568008),(1038,8892402627796627202245),(1039,5172608730274482747817577044639880),(1041,999920078253432979),(1043,9335137996364538290345),(1044,10939973686),(1045,8560262142083443769477),(1046,1080995317645164735),(1047,3121509),(1048,7969952819276588228756),(1049,136904768561305),(1052,1148549861811667150),(1053,3481929),(1055,65289669010057028514799751),(1056,1139514621251829917),(1058,136899399000088),(1059,103366625961301253502320695),(1060,3514697),(1061,12215287833),(1062,102762421323925919114084425),(1064,139654889177185),(1065,8302007711304795758728),(1066,8301940157311056339097),(1067,16913399905),(1068,140203907211423),(1070,136904768757913),(1071,102763306749625409193877529),(1072,131956428742752),(1073,131955757654102),(1074,140203706294487),(1075,104465886863513),(1076,1085498367650930864),(1078,1076488417469587590),(1079,41210733388109899868707539066578862216),(1080,1013430327178879174),(1081,972895730301067411),(1082,8302034751047723458720),(1084,1035941177416278183),(1085,13356163207),(1089,981897982156111924),(1091,138553498501241),(1094,10478165015062603079700),(1095,9408920467960103420078),(1096,1135026966690889852),(1098,118761685901462),(1099,8892344072205848141984),(1102,7969898762884168753285),(1103,122060287959175),(1104,3481957),(1105,1148541614534877319),(1106,136905372786904),(1107,9408852908468806017232),(1108,1013431976379195542),(1110,8892402629995650343087),(1113,8302034753247350743241),(1114,13134550211474074664996),(1115,136905372663977),(1117,127005875314838),(1118,72846340934460285912645768),(1119,8560329682331811217544),(1120,8302007697010741919892),(1121,1035947774888738918),(1122,9408879931163665178676),(1129,9408663730892553052313),(1132,138550679928953),(1136,8892344063958369771673),(1139,12080840825),(1143,138553498476640),(1147,1148539963052449943),(1148,8301940149613401129108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65c1ab87cf03f5 0x14040e283dd09da 0x1d5403184c503c2 0x4341a7878d07ca) (w 0x1c7413484e10412 0x8e401786cb0696 0x1d4063802b00b6 0xb4017804b0116)) (q (w 0xbc337804700ca 0x19bc0b28150805b 0x43c08b40478ef2 0x5943aa87c5008e) (w 0x1e12023c7790cde 0xac01680658a72 0xb602d824b005e 0xae01685310055))) (q (q (w 0x1d62ba83230aed 0x1be2045c24f0b5d 0x26e37f87090996 0x1dba084c327104d) (w 0x1772085c6e30946 0x1ac43c4407780ee 0x1ddc24e876e822f 0x4ae1ec825c824f)) (q (w 0x4ee3c184930efd 0xf6a086c4e10219 0x13ec33d41458262 0x11c20a8c84104ca) (w 0x14c4376415b8a62 0x5a422e415b82b6 0x1d4447415f878e 0x5ce12c826682cf)))) (q (q (q (w 0x21040ea84e50ad1 0x6660e0886682ef 0xce4172847705b9 0x1d42ba84250be6) (w 0x6a422b40758aee 0x5261d78148834b 0x1ba20d4c4350709 0x604053416382c6)) (q (w 0x6061e283d4814f 0x25a044c4b50111 0x28c29540978502 0x7ae1e284408373) (w 0x6ca04cc6010131 0x165c38a41b3851a 0x80e146835883fb 0x11ca103c29f08d5))) (q (q (w 0x92c337421186ce 0x86e298870b0433 0x1de42c387d50f4d 0x8de10d80e10a62) (w 0x194247847d0f19 0x86c11b88550eaa 0x14c43ca815b005a 0x8de298870b0922)) (q (w 0x93e3d385870ef1 0xc430e42638a62 0xc52018c34b11c2 0x80c04385f1018e) (w 0x205a043c1b50696 0x98c04387550062 0x6d40ad821b0e3a 0x8dc34b87a7083e))))) (q (q (q (q (w 0x1c2c11c80650a62 0x13e43b340318a62 0xdb2043c50103c2 0x12e43a781d50256) (w 0x1b2c0a88141010e 0x9a408484488257 0x11443eb80c70c22 0x4ac34383e90c0a)) (q (w 0xd8c0318213069e 0x122438586cb0696 0x1de420b8795005a 0x14c438e82370d2e) (w 0x426018815b0436 0x68c3928379090d 0x1d54247878d1176 0x1e5401684890212))) (q (q (w 0x56c298871d0062 0x19429887790096 0x426298870b0472 0x209c0fc804104d1) (w 0x18c1a188e10426 0x7fc31d41b5850a 0x68c3e985f5003a 0x1d54247878d1176)) (q (w 0x1b2c29c8785036a 0x1d20f0c71d0912 0x12e40ca8075804e 0x68c45f81c503b6) (w 0x1b2c230848b0f1a 0x18c1e280650912 0x7fe0f0879f0e3a 0x1d54109c49f00c9)))) (q (q (q (w 0x7860f0879f03fe 0xb401881090472 0xd8c385815b0436 0x22018c5310f2a) (w 0x1e12084c3390666 0x7fe29c878d091e 0x1de2018c53d0061 0x14c401883890fb2)) (q (w 0x69618d81a48437 0x9d411bc42f10e9 0x1de43aa810f034a 0x1de40c08818821f) (w 0xe2433787550436 0x14c4018838b071e 0x114c2b3825c8303 0x754178831f0272))) (q (q (w 0x70c31781f9045a 0x14001801f03de 0x18740f58827004e 0x18c26286010686) (w 0x60411c871d102e 0x1b2c1a88363008e 0x86c1c48779070e 0xe3c337838b0eaa)) (q (w 0x14c438587a70062 0x14f4298806508c2 0x4e626281b480cb 0x76c2fa84b900e9) (w 0x68c45f81c5103e 0x1d603186cb096a 0x5ec2bb822d0385 0xb8c170811b089e)))))) (q (q (q (q (q (w 0x140018353004a 0x68440f418180c6 0x60440585f506a6 0x2620c0c16d00c6) (w 0x18c134801f0396 0x11bc1b2859e834b 0x17c427684a91022 0x112c1ad83250bf6)) (q (w 0x77c2b483dd04ea 0xb4c0bd81d7037a 0x1f425c822d0516 0x1e540a081670132) (w 0xd3c0f080630e7e 0x117c1a5864f051e 0xd440c087850f1a 0xd4c0d280c7000a))) (q (q (w 0xd8c09c80750006 0x1a1c11c871d02da 0x1c2c023869702d2 0x1d5410d8065021e) (w 0x19bc1c487790716 0x1b2c0188387071e 0x5ec30a407d8a62 0x79c0b38099045a)) (q (w 0xc1a981a500fa 0x4e403a8063000a 0x8e438e83630d96 0x43c0b6870b02d2) (w 0xe2c3aa821b00ca 0xe3c33783890ef2 0x1f62988031070e 0x16ec40882110b3d)))) (q (q (q (w 0x172c03c83168283 0x12a42cf80d30b32 0x25c0fd862b0c52 0xf8c0c185050a0e) (w 0x185c1ad846708c6 0x114c20781410be2 0xa2c169835f032e 0xd4c0428099046a)) (q (w 0x1ad406281cb03ae 0x1f42fa88f904d2 0x1e14147845f0302 0x18c39f87950696) (w 0x193c3cf835103c2 0x4e403a834f0f1a 0x8e438e83630d96 0x11c34b81690d0e))) (q (q (w 0x194087816d0e16 0x1de41c587550436 0xe1c1c7866f0712 0x14f429c85310062) (w 0xe241c5874c8063 0x1962cb8710808f 0x56a03ac1fd0e35 0x234c09540798a7a)) (q (w 0x124403180870d96 0x28c343807906c6 0x14c4018809f0cde 0x1c2c3aa87790f56) (w 0x14c43bc804b0a62 0x4143bc407d8a7a 0x123c3c6809f0cde 0xc412785390f0a))))) (q (q (q (q (w 0x1f43ca8079005a 0x1f629884910a62 0x14c403e853d0e15 0x216109879e80fb) (w 0x54c00e851508b1 0x134445d81a30bea 0x7fc20381690d96 0x5a40bc87550912)) (q (w 0x1a1c3ca802d0922 0x25403c807d0146 0x14c4018809f0cde 0x5a40bc8755010a) (w 0x28c04f86870cde 0xb401880950e16 0x1f4298879500f2 0x28c3f7401d8a7a))) (q (q (w 0x1d540bc81690d0e 0xe241c5866f0ef2 0x1e4298801d071e 0x1b7200ec031012a) (w 0x1234373402d8bde 0x1b92018c4990dca 0x45a03cc4a10956 0x165400e407d8b06)) (q (w 0x1a6c2518110810b 0x2140858285084a 0x122427987250d9a 0xbc03c802d0062) (w 0x74017807d003a 0x14e403b402d8a72 0xb600e802d005e 0x1c3c3e9810d0971)))) (q (q (q (w 0xb4306824d0d42 0x12343814031803a 0xbc018824d0e02 0x14e400e8583003a) (w 0x18c409d40318a7a 0xbc12b880880ef 0x94a03cc01d0062 0x5b4227820f0aee)) (q (w 0x49c1e2817905ca 0x65401180270b2a 0x122445f81c503b6 0x1dc0d184a700c6) (w 0x7401780790062 0x1882011c53d005a 0xbc0188023048a 0x12e41184023803a))) (q (q (w 0x16543bb402d8346 0x14e401140318b26 0x1b2c29a85d48047 0x1de0088007001a) (w 0x12cc0aa80410bf9 0x1f60f981d480f3 0x22fa042c2890bf9 0x3ac04281c10312)) (q (w 0x544401408581e2 0x12e2ca804a810f 0x1afa04ac5950f55 0x1094392409986ea) (w 0x3162c1877c813f 0x30a082c0310ef1 0x164c3ae40c3811a 0x8c12687ec8217))))))) (q (q (q (q (q (q (w 0x14c4011853b0ebe 0x1c0c24b86f8821b 0x6000819c821f 0x44619a833b0011) (w 0x32615680c90b91 0x11fc24080430579 0x1ebc40880c8822f 0x10ac1d7837a8193)) (q (w 0x4ae1d88556824f 0xb0209cc42b0fc1 0x9cc190886d0996 0x15dc2b9837b113e) (w 0x4ee1d8842b0aae 0x6e20a0c3a906f5 0x14c41c14153851a 0xddc43d82bc82ab))) (q (q (w 0x1204242823509ea 0x96c0a1813282b7 0xa20b3c1570122 0x73c0f481e3011e) (w 0x13a416582cf0512 0x15a429c837b113e 0xa6048815702ce 0x5e6347808f86fe)) (q (w 0x1dac347815706fd 0xfd422b87eb0046 0x164c3b441818a62 0x67612b86628307) (w 0x4341ed815706fe 0xfd422b81650302 0x73404781828303 0xf6c0a1856909d2)))) (q (q (q (w 0xd0c29c802305da 0x115c229834502de 0x4ca047c18107ea 0xdfc048802903a6) (w 0xd0c0c082ed0d1e 0xfd422b816908a6 0x8c04781830053 0x23e1fa84530686)) (q (w 0x696128823f0cb1 0x114c1a2816f08ad 0x6e644f82be836b 0x1c9429e85831019) (w 0x115c0b683490eea 0xbb41fa82f108a6 0x14f437e41c1811e 0x70601181c1049a))) (q (q (w 0x12040d3817d03a9 0xdec44f80f9057e 0x1384289850b06fe 0x1a3c09881430ad2) (w 0x604229845705e2 0x672098c3f51046 0x115c0b781310046 0xd1c0e0808f0302)) (q (w 0x60a0bec3f508a6 0x14e427441838046 0x59c0998569039e 0x60c347837f0122) (w 0x23c0be834902d6 0x115c22982ed05e2 0x5ba047c18107ea 0x73c29c84e9068e))))) (q (q (q (q (w 0x2440b381330ad2 0x114c22b82ed06fe 0x4ce347818107ea 0x4cc0b581310691) (w 0x114c22b82ed05e2 0x14c43b5413187ea 0x23c01181310267 0x1b2c0bc876a82cf)) (q (w 0xbb40b383430a62 0x8c1fa845308ae 0xa43b54167811e 0x59c04780230a62) (w 0x229424887ee8053 0x4cc3ba837f01d2 0x59c0b680290692 0xbb41788023011e))) (q (q (w 0xa61fa845308ae 0x1c943b185830fd5 0x5b43ba853b0692 0x114c17682f10262) (w 0x23e01483f508ae 0xa429d810d0eb1 0xd0c085408f811e 0x114c047853b0fd6)) (q (w 0x1faa014c02907ea 0xdea00ec76b003a 0x10a4459408f8566 0x4c614686a28217) (w 0x23a0b3c3210a35 0xb6a047c429075e 0x1c4446182870e72 0xebc00780130012)))) (q (q (q (w 0x179c11d801482d7 0x5b606e80e70b8a 0x22920bcc4230051 0x16443ad417d878e) (w 0x1bec45b832a8303 0xf1c0c041838a6e 0x14c43b041818306 0x5543ae41818302)) (q (w 0x14dc01c41558302 0x60629888568073 0x1bf20c1c4b3117d 0x1304419419d821a) (w 0x7062bf86ce834f 0x736298858f0d9d 0x541b882390bcd 0x3400380110a6e))) (q (q (w 0x78629986ba83a7 0x123c1c5802b0d79 0x69c29a85d30d5e 0x1c00680150d82) (w 0x14dc0e986b30022 0x1dc01181c083cf 0x1acc0f380990da6 0x1b2c0f086cb03a6)) (q (w 0x28408686ce80ef 0x1b2c0e986b300ee 0xdc42f340778ca6 0x340038011048a) (w 0x4342c586ce8133 0xaac16240a180ee 0x17920e9c3110383 0x3400380110132)))))) (q (q (q (q (q (w 0x1de32980770142 0x22a204cc2bf0709 0x164c3ff40a18856 0x4400681cd03c3) (w 0xfcc17b41cd800e 0xec41bd41e787fa 0x7ae2c785de83d3 0x782032c0650d91)) (q (w 0x734144842b03d2 0xbd417582ef00ca 0x1782032c503039a 0x7aa032c0650b0a) (w 0xbbc0328741021a 0x1960e682f505d6 0x227a0f0c429113d 0x43423d41e98846))) (q (q (w 0x14f42c5876c83d7 0x1920f7c24d0dfa 0x4c0f9c7110012 0x10940fdc3390db2) (w 0xf0c22b831b08ba 0x1242a680c883fb 0x16443d4404d809a 0xfe400440c9821a)) (q (w 0x108c1bf41ff8812 0x84615a82da841f 0xec409d847906f5 0x84e095813b8856) (w 0x86e0ce858b0e19 0x2211fc0dd0701 0x1c3a129c7390566 0x163c38642638afe)))) (q (q (q (w 0xbb4202807084cb 0x99e2c787b880e3 0x6cc436837b0df9 0xf1c29a86fb0ae6) (w 0x217400185330e02 0x1c0c27886d50df2 0x15fc3dc426b82fa 0x1bec0d986fc84ef)) (q (w 0x1c3c13585350856 0x5f436a870304ee 0x1c04133870909e2 0x9ae37c83dd0a66) (w 0x9ac13fc4c10949 0x2172135c7b910ba 0x15ca13fc7b904fe 0x6ca140c4530a1e))) (q (q (w 0x19e429a86fb07de 0x220c37e833f02be 0x18e414084250856 0x1b5438182770e1e) (w 0x99c38484f1095a 0x1ee4135827f0df2 0x14cc38083c710ba 0x9ae27887d882bf)) (q (w 0x1c242c7819d0e19 0x14c4132427f84d6 0x6cc37c42658e12 0xa0625684c10e06) (w 0x15fc387842b04fd 0x18fc0b6427f8f72 0xfbc14086fd041e 0xa438685350df6))))) (q (q (q (q (w 0x5a419f86791106 0x1c0422b84530c6a 0x1b5413f815f0a66 0xf1c2ab826509e2) (w 0x227c06e801482db 0x9fc0af83c706fe 0x6cc29a86fa802b 0x5b41ee80150dfa)) (q (w 0x110c04d817d0e06 0x1b5428185330e02 0x220a00ac26509e2 0x20e20afc337067e) (w 0x10ac1bd82b3056a 0x3d4454416d875e 0x6ce0dc831281eb 0xef437e802f0df5))) (q (q (w 0x14fc15041b98766 0x9961b0830305aa 0x148a13fc3b70ac9 0x76c01642818632) (w 0x1ee42c9870a805b 0x1c2a145c58f03b7 0x1654385428f8b06 0xa66129837c8523)) (q (w 0x20e20edc55f03b5 0xbfc229429f8856 0x67437f8343075e 0xa3a150c1db0e12) (w 0xa82153c55f0f72 0xa9c38782850856 0x76c384819d0dfe 0x157c3dc870b0b2a)))) (q (q (q (w 0xa8621c857283b7 0x57c22942a789f2 0x6e417f842b0052 0x157c3dc870b033a) (w 0xaa607782348373 0xa3a157c3fd1105 0x10a4441428f84ee 0xfcc15742bd8846)) (q (w 0xb2629a870a855f 0x5a400280b300e1 0x9640ee807c80e3 0xc02a844c80fb) (w 0xf241dc85370a8a 0x1b418742598966 0x160423d406d8536 0xb362c887648597))) (q (q (w 0x1b1a032c0650bc5 0x7ac3b542cf839a 0xae615c847a85a7 0xb563af80230ed5) (w 0x1a8216dc08302e1 0x17ca128c53d04a2 0x203a16fc3f307fa 0x161c06441cd839a)) (q (w 0x3d621680f48193 0x842085c3af0215 0x102c0bb4211875e 0x5ae17b816a82ef) (w 0xba026c04f0099 0x2074275402f8aaa 0xb86215837a809f 0x104a173c4e3061d)))))))) (q (q (q (q (q (q (q (w 0x7460e781d10582 0x26600580ef0131 0x17b2160c39f0e99 0x155a17ec0dd01ce) (w 0x1ee411c871f0276 0xb64015413b8762 0x16143d442d98eda 0xb6426187a10276)) (q (w 0x1d843cc8489098e 0x2174338413b8a6a 0x3f4042814a85b3 0x1ee2002c00501f6) (w 0xe2c10140858496 0x21416c40fb8696 0x14c042c6ef0276 0x4ee20080c081fb))) (q (q (w 0xbc3b680e911b1 0x68c044815a8297 0x1d5c0d380668407 0x14cc3dc8787091e) (w 0xb6601787a480cf 0x16543d242ff81fa 0x1dea188c77b061b 0x1caa18ac2ff10ae)) (q (w 0x35e2a882b101ae 0x1bbc12487b905b1 0x19c1ba878e862f 0xe243cc802b0192) (w 0xc5c16c82ff0ef6 0x12bc0fc402b862a 0x39c06e85de80cf 0x5641ec81368193)))) (q (q (q (w 0x24c12d814306fe 0xac3b6811b0d52 0x52c11285430ec2 0x1aa20a1c5430ec2) (w 0x1db40a1811f0b66 0x50e2a187610056 0x1db40a183b3110d 0x50e2a187610056)) (q (w 0x1dec1d9820d0c49 0x50c0c680c90b2a 0x150c3b0802b0eda 0x52e29b87a48287) (w 0x14dc18641438286 0x1db4451862482b3 0x2e405585df0056 0x14dc3d281430226))) (q (q (w 0x5643bd85430ec2 0xecc1dc83108227 0x3243548113023a 0x1db40a180b90156) (w 0x3262a187610056 0x44e1d980dd0419 0x52c44380c90fb1 0x22e0d7808a8193)) (q (w 0x50e44182bf10e1 0xd820a5c3b11149 0x212c32b41598536 0x123c3814015802a) (w 0x16c404d87010072 0x1bec02d80150a66 0x99c1b184430a6a 0x1cb438740158fb2))))) (q (q (q (q (w 0x114c1fb888304ee 0x5437e83b1057a 0xbc4164840c8073 0x114c3dc855f0aa6) (w 0x5437e83b1057a 0x52c0a140398072 0x1bf41d8888303d2 0xe4265805b802a)) (q (w 0x1dd421582628073 0x1bf41d887b90296 0x132c01c82e9002a 0xcfc19b805a802b) (w 0x1ee425280150686 0x1c3a00ac7b907da 0x541484039851e 0x114c15d82ae80b7))) (q (q (w 0x10ac0af81410752 0x1c2402d86ff013e 0x1c2c37d821b0516 0x10ac462409b802a) (w 0x16c37f802f0dfa 0x5438580390136 0x43c0dc88e6805f 0x1bfc0ed819d054e)) (q (w 0x1654384870d0e1e 0xbc2c9858b0b06 0x94a00ac0150e16 0x14f400a402f85ee) (w 0x7a40f0800e8073 0x26e21c86a480b7 0x1d82087c3fd02b1 0x1fca0a0c76d0056)))) (q (q (q (w 0xdfa0a1c4351046 0xff43f2414b886a 0xad426482e482b3 0xff4087857b0036) (w 0x57e14b83af0672 0x3be07b80ef00c9 0x67625782b51055 0x17c45e80670c35)) (q (w 0xa541748003078a 0x79c211820080cf 0x5620dcc08f05ee 0x4343b241598776) (w 0x78607e877a83b7 0xb40c141e990c2 0x22419082d103ea 0x12cc16785fd0902))) (q (q (w 0x155a016c6370346 0x17f445d807906ee 0x1d4016c02d0966 0x14c42c7808480eb) (w 0xb438d8075035e 0x1d6298871e805b 0x3f203cc5370029 0xb43ec40858a62)) (q (w 0xb442b8776805b 0x7d62cb80898a62 0x78210dc7b70029 0x14c43bd425b8b1e) (w 0x1d6a133c58f04c7 0x99c04442778a6a 0x98a016c02d03ea 0xb41ba877d0afe)))))) (q (q (q (q (q (w 0x7d62bf80848113 0xee0fa803b0059 0x68c45284cb02b5 0xb425683750de2) (w 0x19ca01dc03b03ea 0xec1ba817d0116 0xb40fa8537002a 0x1d401dc5910112)) (q (w 0x60c002819480eb 0xad41688209039a 0x80c0ad88bb0082 0x68c2ab8259090a) (w 0x12b403a85370a66 0xec0a04005805a 0x19c203ac5310a6a 0x1bbc04580898b36))) (q (q (w 0x5429880750076 0x1401684ad0a6e 0x14dc11c8014800b 0x192002c005005b) (w 0x14c412d403b81ce 0xec1bf40758eee 0xec06e837e8077 0x56e071843a8077)) (q (w 0x7ca084c1091055 0x1c4c1fb817d801e 0x4c0be4183880a 0x3f603480fc82fb) (w 0x5020e6c4fd0541 0x218c3b641418b22 0x8dc0c141f38a62 0x1dd20c1c3c303fa)))) (q (q (q (w 0x7f6215837b04e2 0x114c22d81690819 0x7f2101c2f105d2 0xa7a11bc0050762) (w 0x122c34e42598d4e 0xeac06080ee84e3 0xacc0ad40ef8e2e 0xa2e2a1801482b7)) (q (w 0x2052147c4290c69 0x22b42ba4291867e 0x2d400a429b89f6 0xbc421a81b2816b) (w 0xef405d810e8367 0x61e0c38014821f 0x52112c2250029 0x2bc00a40bf817e))) (q (q (w 0x2ae0558014815f 0x5205cc0b90029 0x88c00a42a18a82 0x6360c680148447) (w 0x6520c7c18f0029 0x87400a4195842a 0xabe3de8014843b 0x5212fc25f0029)) (q (w 0x1bcc00a42b3913a 0x5ce10a8172857b 0x52061c2150185 0xc0c23540158192) (w 0x7ea064c4db0a3e 0xebc3f341fb8666 0xe3c1a5885e842b 0x170c090815c8593))))) (q (q (q (q (w 0xb661eb813685a3 0xbde351882f0a4d 0x1e9217fc3ab0d4d 0x43608683038b22) (w 0xbaa186c42b0d3d 0x1d12188c0c10162 0x21c40fd43158396 0x1e9a0fdc3af0af6)) (q (w 0x14d431283178ac6 0xebc398842b0a76 0x72c0ef87448637 0xc3422a84cf02de) (w 0xc3c2c187a90856 0xc441df801b0042 0x3d429f86cf0bbe 0xce418d808f0e92))) (q (q (w 0xebc14981590a76 0x51c18a84ce8623 0x74400d802100da 0xb3c032815f02de) (w 0xc34077827f08aa 0x3d429f842b0272 0xc6c04783af0e92 0x14d40ac853b0672)) (q (w 0xc5c2c583108037 0x6e29d85350036 0xefc00484230369 0x23c1d780f50276) (w 0x6e4143401b8036 0x15f429d85de80db 0xc342f085350ffe 0xebc3a4801b00ca)))) (q (q (q (w 0x140c0be401b8636 0x15fc3c840ef82d6 0x1e2a07ac149061a 0x14ec3c780f50b12) (w 0x3d60a485350f1a 0x4e629d857d0f1d 0x4e43c8830d04b1 0x3d40774139875e)) (q (w 0x4e43c640ef8216 0xdc03240f58a6a 0xad40fd808d05ba 0x56407a82110e6a) (w 0xebc07783390526 0xadc41f8380806f 0x72c0ef870481df 0x840af830f099e))) (q (q (w 0x6c29f808d00ca 0x56429d803708da 0xce414980ef0a6a 0x2841654021875e) (w 0x8629a853b0042 0xefc05680770511 0x1dc17540a18202 0x3d608083bf015a)) (q (w 0x3d4145801b0349 0xebc19c829301de 0x14d429d831702b2 0x22010c021061a) (w 0x22a4061815707b6 0x30e22b8021011e 0x3e4107802f0701 0xbe1d7808f00b6))))))) (q (q (q (q (q (q (w 0x4a077c0210036 0xebc04684ff041e 0x30c145408d8042 0xebc04680ef085a) (w 0x14d4083886e811b 0x194143838111c2 0x14fc1d7805b0142 0x2b41df802108da)) (q (w 0xde01b810100ee 0xbc032834302c5 0x23406080b100b6 0x8400d83af006e) (w 0xa5c03680648037 0x8400d805b06c2 0x2441ed401b875e 0x6c009842306fe))) (q (q (w 0x6e1d78021011e 0xff41f9808f0025 0x15f432e40218036 0x244488289024e) (w 0x23c16f800f03ce 0xfcc1fe80210a6a 0x83200dc01b07fe 0x8c0154021875e)) (q (w 0x225c13a845c8057 0x2cc05482ea805f 0x1f6427881f2806f 0x125422f815280b7) (w 0xb3402d876a80db 0x16c099876c80b7 0x15d403e851880b7 0x23e05a811e811b)))) (q (q (q (w 0x1592050c1db11dd 0x15fc01540b18766 0x200c14d88408187 0x2002077c33b09be) (w 0x108c2f940f58806 0x41e0f7876a81f3 0x4c202dc05b0cc5 0x71c2d7410b891e)) (q (w 0x49e0c785ae823f 0x16ba04dc09b0ae5 0x70c2d7405580aa 0x1cc19f82e68263) (w 0x4ce050877880e7 0x1b2a09cc5910bd9 0x9442ef413b8a62 0x1de2ef813b00ee))) (q (q (w 0x17ca09dc4c50b5d 0x177c17a824d0a62 0x1de03b82ef05d6 0xaa0a3c3b702b5) (w 0x10e431641538592 0x566002883882af 0x35a0adc3310055 0x20a413440d78336)) (q (w 0xe2c110415f844e 0xa34015848f0696 0x5ae26185ae82c7 0x16ba0b7c2090b5d) (w 0x61c2d7417d8312 0x62626385ae830f 0x16ba0c7c4bb0b5d 0x82c2d7419b8962))))) (q (q (q (q (w 0x6d610285ae834b 0x16ba031c0630b5d 0x1642d7405d80ba 0x6360c685ae80b3) (w 0x16ba0dcc1bb0b5d 0x68c2d7419f833e 0x62e0c585ae8347 0x16ba0c8c1910b5d)) (q (w 0x6dc2d7406180c2 0x6860d085ae836f 0x16ba0ddc1bf0b5d 0x7142d741bd837a) (w 0x6ae0d781aa837f 0x1de2ef80770071 0x204c39b41af8b16 0x21720e1c45f053a))) (q (q (w 0x19409c81c582d6 0x1960d787ff00ee 0x9240d780790ffd 0x66c39e406580ca) (w 0x92c2f540778346 0x1ffc03c813980ca 0x18c09841af835e 0x7461a18214838f)) (q (w 0x76e343809d1119 0x6d60b781b503a9 0x1b2c3aa874b0531 0x79e17882e906c6) (w 0x7be031813b05c5 0xbda0dcc1b90469 0x3e20f9c3ef051a 0x3940d740f98852)))) (q (q (q (w 0x23ba0fdc73b023a 0x7fc0604205874a 0x7fe2af82048183 0x30418983f90285) (w 0x14ec3bd40c185fe 0x50e1d1875b03fe 0x1adc06082ff0d91 0xe1c05b88310142)) (q (w 0x6aa050c1430cca 0x1194154823304e6 0x17c0318057035e 0x24a02bc0e90236) (w 0x6d428f40b7825a 0xc2417e81af016e 0xadc1728037052a 0x18c35b87fb0676))) (q (q (w 0x94c11f40b78276 0x1adc17e81af0296 0x94c08881ee8183 0x3a412287148223) (w 0x1adc06081110296 0x2841c98031016e 0x3061c381430cca 0x52c0f783350d91)) (q (w 0x2dc06080e7056e 0xe4c0a18665070e 0x1b2205bc0310142 0x91c38a40c18d4e) (w 0x23ba073c14b01d2 0x1adc1238715010e 0xe1c05b80e70182 0x2841c981430cca)))))) (q (q (q (q (q (w 0x14ec47740a18062 0x1cca088c75b016f 0xe7c088412d8346 0xafa050c0a10e9a) (w 0x14074838110f6 0x155c11d816a8223 0x3a444a81108287 0x1ddc03c81430e2a)) (q (w 0x2843bc838704ce 0x1c5411d80788223 0x17c059811b01d2 0x90402b871480bf) (w 0xe0436482b7006e 0x1a9c02f82fd0296 0xb0c3e687790d6e 0xde05083870222))) (q (q (w 0x218202bc1890aad 0x14c42ab877b0982 0x2843bc838700bf 0x3060a580c08167) (w 0x9da088c16b10c1 0x1994059874d0742 0xde0508779006e 0x50e2c781a70eed)) (q (w 0xdc3b2804704ed 0xde05087790166 0x28629a80b70ef1 0x1de2059c5350265) (w 0x1b3205bc0050b16 0x1de401884af09e6 0x1b2405b877b000a 0xe7c3a680e702ae)))) (q (q (q (w 0xe1c00287790726 0x6aa05bc0a10eb6 0x3a411a81b1007e 0xe1c1c982470e2a) (w 0x1e201fc0b70142 0xfe01f87790492 0x155c3bc87b30725 0x1de205bc351070e)) (q (w 0x2dc0b5813b0582 0x39e43080b7807e 0x39c3bd85310209 0xeb405940b7816e) (w 0x2ce34880b70eb6 0x85a05bc3410105 0x5ac2ab40e781d2 0x1d34036877702af))) (q (q (w 0x1dc43b7877b00be 0xe1c00285330a62 0x1d6c01b867f007e 0xc2c041406d8142) (w 0x6940df82e5007a 0x20e19e82e90276 0x30408e81710062 0x1de41cf874d00c6)) (q (w 0x53401f838700da 0xdc059875b01ce 0x20c0b840318142 0x1b603180c1023a) (w 0x6340b881a5023d 0x4ec03682fd0566 0x1de41cf874d00c6 0x53401b838700f2))))) (q (q (q (q (w 0xfc050875b0166 0xdc03c8104806f 0x50c3bc40318062 0x1d941c980470056) (w 0xc6050875b0062 0xe843bc805f0e99 0x1994050875b0746 0x314018c3870062)) (q (w 0xfe3a381fa806f 0xde01b82630ef1 0xda023c31f10f1 0xc6018877d0afe) (w 0xde05c818d0449 0x14d40cb821f0eb5 0x1742f680db046a 0xab4018804500aa))) (q (q (w 0x17e0028771091e 0x1d6c01581110aad 0x7c4098406d8a6a 0x58c1374083823e) (w 0x1d340028771018e 0x28603683c10eb6 0x58c3b782390541 0x143b8874d01aa)) (q (w 0x2ce03683c10eb6 0x185c05288110001 0x5fc0c387370dae 0x47a000c48f08be) (w 0x21840b580a582de 0x34c06780010183 0x14cc3b7805f02c6 0x1c542bf877d04d2)))) (q (q (q (w 0x1adc39786910166 0x1d34156854d0062 0xd2c01580050ee2 0x28403683c10eb6) (w 0x6b402a80c08003 0xf043ad802b000a 0x6ea02fc1cb00da 0x17c430816b02de)) (q (w 0xf043ad802b0faa 0x14bc00080a100da 0x1b41e0875b0056 0x664016871480bf) (w 0xb602f80010d6e 0x108202fc2350e29 0xb140e9884d05f6 0x17e442385590ab6))) (q (q (w 0x1ebc40885ab1092 0x70c30b861f0456 0x123c0b1828d0e6e 0x8e4093876f08be) (w 0x153401887730e5e 0x143b8874d055a 0xf043ad802b0696 0x5fc000814d00da)) (q (w 0x1b5c3b740b3805a 0x6640c3818b04aa 0x2cc38a805f036e 0x40a6802d02fe) (w 0x143b880310d6e 0xf043ad834b0e9a 0x15a000c0a100da 0x924000802d8792))))))))) (q (q (q (q (q (q (q (q (w 0x66c0df400180f2 0x409940578346 0x68411a400186c6 0x1b618c816680bf) (w 0xfec21b814504f1 0x93401c40a1886a 0x22d40e981d88167 0x6a2060c45f0216)) (q (w 0x10d413f80e9057e 0x21cc0238730818b 0x3c00981ae808f 0x100c1fa800f8012) (w 0xaec1d9837a8027 0xc140fb40cf8852 0x5e4229800904f2 0xecc01d85290162))) (q (q (w 0x10ac0e680130f3a 0xee2c6874e8013 0x52058c2570ce1 0x2c4059858b049a) (w 0x20a00ac0b30b16 0x5ec14a840d018a 0x18c15b87f3117a 0xd0c1d7813b03de)) (q (w 0x3a058c1690226 0x17409c40b3866e 0x78c08f40c580aa 0x3dc11a40d383be) (w 0x43b240d58342 0x3061a680c08003 0x2194203831d08b1 0x3a073c42b053e)))) (q (q (q (w 0x340d740f78522 0x81a003c011000e 0x3bc007400d89ba 0x3a008c2a70142) (w 0xedc0a380e30296 0x10d41fd803a81df 0xa9c0438151001e 0x4e15380128077)) (q (w 0xd0c22d82030161 0x10ac1008013075e 0x21e0c380a48027 0xf140318169011d) (w 0x4c40218082811f 0x600086648087 0x9b406281b500ad 0x68c11a823101b6))) (q (q (w 0xa1401480f680af 0x2ec03240298856 0x20e298804a80cb 0x14c404a803b0921) (w 0x1e32041c0070106 0x123c420808d09ee 0x1e142f984df1006 0x122429c82a70142)) (q (w 0xfa43f4408d800e 0x20e29880830d0e 0x20c42b40a58606 0x5ac12580888163) (w 0x20c05280b10b22 0x164429d87a48107 0x1c01d80108113 0x16443f587a48023))))) (q (q (q (q (w 0x20e1248082814b 0x10ac229828102b1 0x20c12586648163 0x3de1dc81568177) (w 0x78405d824910c2 0x2c205dc0830a62 0x55a034c0690762 0x2ec12480690762)) (q (w 0x20c1ee853103c2 0x3e2058c21900d3 0xbe0178457067e 0xbc3d2842b0179) (w 0x5a422b83b302d2 0x1de405880bb8766 0x2f603483dd0106 0x20c3bc842b0309))) (q (q (w 0x115c03480bd0f3e 0xf7405883b302d2 0x2f604180690ef2 0x3a082c27b02e5) (w 0x42e1488179051e 0x1242088c2330921 0x414088811381d2 0x42c21680f901ea)) (q (w 0x205c07ac56b0766 0x1de405880bd07ba 0x1a42b1808300d2 0x3c04f81b2817b) (w 0x229c31c8343067e 0x24190882c801f 0x10ac2b9879d05c2 0x3c15c83b3001e)))) (q (q (q (w 0x2c41d980bd0f4e 0xf7404180690ef2 0x12e0258778801f 0x2102034c00703a9) (w 0x1c12f4083800e 0x2f600384b88163 0x5da07cc0070579 0x1c03e4105800e)) (q (w 0x42e003874e80fb 0x4a088c0070fe5 0x1c02b4013800e 0xee003803a80af) (w 0x1e9a003c0070369 0x2b4062412782da 0x4e621c81e68267 0x1e7c2c281fd0f4d))) (q (q (w 0x50e02582190766 0x161415c80090f4d 0x12c10c81430f3e 0x2440b81268013) (w 0x1bc05b41278096 0x206c0af817102de 0x2243bc406f81d2 0x133419481c08113)) (q (w 0x4fc35181250602 0x16e441d88a1027a 0xa3424785fb0bee 0x1a5c29c87850caa) (w 0x140c39f855f0066 0x75c3bc87550732 0x1e3418180e902be 0x22404a875f0146)))))) (q (q (q (q (q (w 0x49c11c871d0ef2 0x22600782190d0e 0x1e9c07a889504e9 0xecc07481270052) (w 0x86411c871d0112 0x15fc13e87a68147 0x8e438e80a30f4a 0x1c72051c2190112)) (q (w 0x22410c8239025a 0x9d407a40898492 0x3d40678274816f 0xecc09380290f4e) (w 0x158c05182190112 0xa414187a68053 0xa609380890146 0x3b419d87fd0ffd))) (q (q (w 0xedc21e80f301de 0x17ca044c0630276 0x4e40a5803d00de 0x8e438e80e90e66) (w 0xb0c09380630112 0x25410c8029076e 0x49a01ec2490ef2 0x86408984ff016e)) (q (w 0x1e9c2b18029007a 0x8ec13f871c80df 0x864037842b0026 0xa401e801b024e) (w 0x53c0ce87fe8027 0xf41a1801308ca 0x8640938029076e 0x46405480c48027)))) (q (q (q (w 0x4142f94029823a 0xc0c153843710b2 0x584071843d0252 0x20442ed80c0807b) (w 0x183c30987d70f5a 0xc9c20784490c22 0x20c130829b04f2 0xbe440184df051a)) (q (w 0x14e42f9854f0f0a 0xec050871d011a 0x140c39f87a5054e 0xf410c403b8b22) (w 0xe6401d403d8026 0x4c007803d014a 0x12c04a87550f1a 0x44181400f8ef2))) (q (q (w 0x12c3bc8013049e 0x39c15c400f801e 0x3c0b488170f4e 0xba008c0130432) (w 0xecc0b48563080e 0x37a017c0130432 0xecc00880bb112e 0x864009800f02d2)) (q (w 0x4601787a6801f 0x26c401807d10d1 0x25418184f30fa6 0x12c3bc819b0026) (w 0x42009c249001e 0x4c004800f0506 0x53c08487fe8013 0x12bc234824f0292))))) (q (q (q (q (w 0xedc23282b5024e 0x2610c800f0012 0x4642b800f8a62 0xa341ae880504e1) (w 0xbe00880748027 0x2201dc57f0f45 0xec008800f04b6 0x24008800f03c2)) (q (w 0x1ddc109823c8077 0x78401d858f0cda 0x3e0088009001e 0x24298818103d1) (w 0x7f429880fc8023 0x241dc80050022 0x5b4017400f801e 0x3e004800f0076))) (q (q (w 0x46298859110a1 0x7842bf812b0ef9 0x460b580110a62 0x19cc2c381f50cc9) (w 0x3c0458010805f 0x46004802f0012 0x92c42282370cc9 0x1f8a008c0090022)) (q (w 0x240078011076a 0xbe12480f68023 0x4201dc24902ad 0x26004800f005e) (w 0x2400e400f85a6 0x1b7a00ec3030023 0x42c09d816f01a6 0xf60d18234805f)))) (q (q (q (w 0xfa025c0ad00c9 0xef40b283950266 0x46c02f804a807f 0x743bc8491077a) (w 0x23dc0de40658432 0x3fc085816f02fa 0x17d4087857f0f4e 0x3c00887a500ca)) (q (w 0x86400e87790922 0x109413284528023 0x57c0e7813705b2 0x1e940b4857f0f4e) (w 0x36c29d80930232 0x44062805d015a 0x743bc83bd007e 0x1d7a008c2190922))) (q (q (w 0x243b580110186 0x45402f85cc807f 0x1a5c0ad868702d2 0x1e3401f87a70a22) (w 0x124400e8779007a 0x1d54008875f0432 0x42a032c0090ed6 0x1c408f80ff02de)) (q (w 0x1e14343818f0322 0x15c3c6816302b6 0x17d434b857f0f4e 0x1de403280c701c2) (w 0x3c10c8491003a 0x1d54008875f0056 0x3202bc0090ed6 0x1cc2f9400d8192))))))) (q (q (q (q (q (q (w 0x3415182f301be 0x56c34385cd025e 0x8d434b816f036e 0x1e9c288815f0372) (w 0x36c01e878d007e 0x15c062805500ba 0x1d54008875f05aa 0x743bc80090ed6)) (q (w 0x3600782190922 0x71c117827b0329 0x1d7c29f804b0342 0x243b587a70186) (w 0x124400f811b10a6 0x86403183c5117a 0x3409d801d0ef2 0x5bc0f64011801e))) (q (q (w 0xf4008815f00be 0x7bc09d84910012 0x341e2800f0686 0x4600e87790432) (w 0x8b43d3857903f1 0x1d7c09880c30346 0x17d40728297004e 0x4ec45e81ef0022)) (q (w 0x341e2834300c6 0x243b58491001e 0x14c00e87790432 0x14c4006c01d0ef2) (w 0x7a2008c857001f 0x46008800d001e 0x762c7800d010a 0x1e8a00fc0850019)))) (q (q (q (w 0x56c2bf86950a22 0x8e438d85350eba 0x1e2c3a9866d003e 0x24125805b003a) (w 0x7e008800d000a 0x74125802d0cd9 0x3200fc01f001a 0x14c00f40278a6a)) (q (w 0x74342401f8022 0x1644000401f803e 0x1f5407581ae805b 0x198201ec7d501e2) (w 0x134163403f82aa 0x1d4c0b187828097 0x30c3d181830a66 0x143c58029018e))) (q (q (w 0x14c3368169078e 0x743b4875d0496 0x2400f80270022 0x14cc0064011801a) (w 0x9c0078140803b 0x9c01f400f8012 0xa7200fc24b001a 0x196411a81970b5a)) (q (w 0x58c24780c70472 0x74333828d08be 0xd2c00281c50cd2 0x3c000805b003e) (w 0x4400680090496 0x92c007800100a6 0xb401540018012 0x24125805b003e))))) (q (q (q (q (w 0x432f84cb000b 0x6125800d0022 0x34000826b0009 0xe1c01d40018022) (w 0x5400680110002 0x160cf82308003 0x742004c33f0165 0x1e2006c19b00c6)) (q (w 0x4150400f8002 0x76121871c8023 0x1d7a00fc0010515 0x41124027802a) (w 0xb600080aa8053 0xe201dc0010171 0x411140398002 0x136000821c807f))) (q (q (w 0x2c202ac001055d 0x405340578002 0x17e00080f880b7 0x19aa032c0010435) (w 0x4057406f8002 0x1ce00080b480e3 0x63203ac001017d 0x40c340798002)) (q (w 0xde000803680fb 0x21a041c001011d 0x543bc40018002 0x1d603a81ae810b) (w 0xc2043c0390571 0x4440124031873a 0x18c08d802d0076 0x9600883b70276)))) (q (q (q (w 0x1d201dc079035d 0x543c2407180e2 0x10c06e803a80eb 0x4ec0318025056e) (w 0xecc00d834303de 0x15fc02a400d801a 0x9603988c08037 0x64a00dc0150035)) (q (w 0xe9c04e83ef051a 0xee34381010ebe 0x1d200ec2570039 0x5402a40738022) (w 0x7f4006808080ab 0x1dac03280850766 0x11b400a87a70cde 0x212006c01b00aa))) (q (q (w 0x7400640758b22 0x31c0b18754801b 0x7c0128083004e 0x15c412e40258cde) (w 0x1a4026813508a6 0x13ec08d82ed060e 0x13c0058041054a 0xb940fc804301b2)) (q (w 0x4ec0f782f30002 0x18c15c84b70686 0x7c013838b0eaa 0xe1c0328085004a) (w 0x1542af807308da 0x19bc3d3800d06c6 0x600d8011002a 0x46a005c07500a9)))))) (q (q (q (q (q (w 0x10c0fc8041007e 0xd0c09d81ef05e6 0x157c040801100c6 0x1f0c00d866f0f4e) (w 0x11b41618065010a 0x19bc006836300aa 0xfbc02d4025802a 0x1f5c07d884d0032)) (q (w 0x8a414e81c30c46 0xd2c0b180d701a2 0x1d54247801f004e 0x1cc22f8001004a) (w 0x5438e800d00aa 0x9cc0024001803a 0x19bc13e8074800b 0x43d380390f4a))) (q (q (w 0x57a006c01b002a 0x1e9c03e80790dee 0x15c01440198036 0x834018402580e2) (w 0x840424031870e 0x1b404c40218b22 0x1e7c215860b02de 0x7cc00983cd09a6)) (q (w 0x843aa8047091e 0x6bc11a815f0062 0x40404e87850dee 0x9434383ef001a) (w 0xe43d280d50032 0x7c0138005020e 0x11b400080150f4e 0xae2009c0110036)))) (q (q (q (w 0x2142158021805e 0xe43d280610b22 0x543d38013020e 0xd2018c01b0002) (w 0x1ec15580cb0092 0x17040e485a102ba 0x1bc09081230b86 0x16e445081db027a)) (q (w 0x17ec2f885f709ae 0x123c146864303e6 0x65c0eb80310eaa 0x1cfc3ca823502be) (w 0xcc34b878508be 0xfbc0068101013a 0x35400c80250d0e 0x1408380390f4a))) (q (q (w 0x543d3801f004e 0x6c00980170002 0xb4403740358022 0x1242dc88a1027a) (w 0x190c01d85fb0bee 0xc43aa848f051a 0x4c00b8035018e 0x94343809d07de)) (q (w 0x1e9400681010032 0xcc06a86970072 0x1422f873f020e 0x43d3801f004e) (w 0x4400d80150f0a 0xf1416b82da801b 0x18c08d8115023e 0xa743e7884c8027))))) (q (q (q (q (w 0x1fc00987550716 0x7740f2813705e2 0x1a1c014809307de 0x1f40d7805f005a) (w 0x57c13681970342 0x1e142fa8233046a 0x9c1a5802b000a 0x6c3d38511003e)) (q (w 0x19c07f40138022 0x6c02e87a7005e 0xd8c2c880850572 0xac33780130046) (w 0x5400f8027001a 0x204433b40198002 0x213406385f1046a 0x643aa838b02c6))) (q (q (w 0xdc02b868707de 0x143c2866f0026 0x9c006834b0056 0x400a87a7003e) (w 0x92009c0110036 0x57c11a807d0342 0x1c15c4019800a 0x9b405e807d037a)) (q (w 0x8c0d080590462 0x1e1400681630eaa 0x43d3801f004e 0x1e008801b002a) (w 0x1f405e825d00d1 0x1c0d780250122 0x33400280570032 0x43d3803d0d2e)))) (q (q (q (w 0x6c0068013002a 0x103c0228020800f 0x2741f784510206 0x58c3aa80070d0e) (w 0x1a5c2c880cd0ef2 0xac1a78785007a 0xe3c080834b0046 0x1e9c00f80270026)) (q (w 0x342368001002a 0x142003c0110036 0xdbc04b82b100d6 0x3340ed81210206) (w 0x11b41a7873f0f2a 0x17c43d7838f0696 0x17ec2dc813f027a 0xac34383ef02a6))) (q (q (w 0x1de200cc101013a 0x103c08681eb005e 0x1a5c3ea80c708a2 0xd3c16180610032) (w 0x40404e8017071e 0x94343802b07de 0x14003800300f2 0x543d3801f004e)) (q (w 0x4c006846d0002 0xa3402540178036 0x5c3aa848f055a 0x54c2f885f71076) (w 0xc03c80250d0e 0x34009838f000e 0x117c002801f004e 0x5439f87850f4e)))))))) (q (q (q (w 0x4400d8001044e 0x21401c83028003 0x1e9c000878d0506 0xe00d80150ed6) (w 0xc3cf858f00a9 0x540868003802a 0x45c0318174800b 0x27c00482f3009e)) (q (w 0x1e9c3c6819b09e6 0xb5400080050ef2 0x19bc0018363003e 0x7ac00d8011002a) (w 0xe00e8003002a 0x1e9c3c68077010d 0x6c0008003002a 0x14c0054001801e))) (w 0xf0002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h64 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u31 := (R u64 (R u32 (R u28 Z1613 28) 32) 64)
  have u30 := (R u64 (R u32 (R u28 Z1619 28) 32) 64)
  have u24 := (R u64 (R u32 (R u28 Z1624 28) 32) 64)
  have u16 := (R u64 (R u32 (R u28 Z1625 28) 32) 64)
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1171 85),Z2368,Z3719⟩,⟨(R (R Z378 u16 16) u24 24),(R u37 (R u1 Z1672 1) 37),(R (R Z2642 u113 113) u123 123),Z3953⟩,⟨Z565,(R u37 Z1915 37),Z2856,Z4042⟩,⟨Z898,(R (R Z2220 u105 105) u123 123),(R u64 Z3269 64),Z4143⟩⟩,⟨⟨(R u65 Z66 65),(R u122 Z1333 122),Z2406,Z3784⟩,⟨Z477,Z1761,Z2661,Z3984⟩,⟨Z619,(R u101 Z1996 101),(R u57 Z2920 57),Z4064⟩,⟨Z970,Z2238,Z3325,Z4163⟩⟩,⟨⟨(R u65 Z129 65),(R u32 (R u28 Z1399 28) 32),Z2434,Z3868⟩,⟨Z503,Z1817,Z2690,Z4007⟩,⟨Z698,Z2053,(R u122 (R u121 Z2981 121) 122),Z4098⟩,⟨Z1038,Z2265,Z3467,Z1038⟩⟩,⟨⟨Z183,Z1536,Z2541,Z3929⟩,⟨Z544,Z1868,Z2794,Z4024⟩,⟨Z804,(R Z2165 u105 105),Z3166,Z4122⟩,⟨(R u85 Z1107 85),Z2335,Z3661,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1221,Z2373,Z3746⟩,⟨(R u1 Z411 1),(R u101 (R u65 Z1698 65) 101),Z2647,Z3959⟩,⟨Z595,(R u101 Z1937 101),(R Z2882 u24 24),Z4046⟩,⟨Z921,Z2224,(R u64 Z3275 64),Z4147⟩⟩,⟨⟨Z87,(R u28 Z1349 28),Z2413,Z3791⟩,⟨Z486,Z1770,Z2665,Z3993⟩,⟨Z647,Z2016,(R u57 Z2924 57),Z4082⟩,⟨Z982,Z2250,Z3340,Z4167⟩⟩,⟨⟨Z150,(R u32 (R u28 Z1405 28) 32),(R Z2457 u16 16),Z3881⟩,⟨Z516,Z1844,Z2695,Z4011⟩,⟨Z720,Z2060,(R u57 Z3010 57),Z4102⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2269,Z3505,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z261,(R Z1550 u96 96),(R Z2567 u58 58),Z3933⟩,⟨Z548,(R u101 Z1889 101),Z2802,Z4029⟩,⟨Z816,Z2191,(R (R Z3208 u125 125) u128 128),Z4129⟩,⟨(R u85 Z1112 85),Z2342,Z3668,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1239 57),Z2383,Z3759⟩,⟨(R u65 Z443 65),Z1732,Z2651,Z3972⟩,⟨Z602,(R u37 Z1959 37),Z2892,Z4051⟩,⟨Z925,Z2228,(R u64 (R u32 Z3280 32) 64),Z4153⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2417,Z3823⟩,⟨Z492,Z1785,Z2680,Z3997⟩,⟨Z654,Z2032,(R u122 (R u121 Z2973 121) 122),Z4086⟩,⟨(R u28 Z991 28),Z2255,Z3401,(R u28 Z991 28)⟩⟩,⟨⟨Z164,(R u28 Z1410 28),Z2479,Z3920⟩,⟨Z528,Z1853,(R u101 (R u85 Z2742 85) 101),Z4015⟩,⟨(R (R Z745 u16 16) u31 31),Z2117,(R u57 Z3015 57),Z4107⟩,⟨(R u85 Z1066 85),(R u37 Z2285 37),Z3569,(R u85 Z1066 85)⟩⟩,⟨⟨Z291,Z1596,Z2616,Z3938⟩,⟨Z555,(R u101 Z1895 101),Z2823,Z4033⟩,⟨(R Z827 u96 96),Z2195,Z3257,Z4134⟩,⟨(R u85 Z1156 85),Z2353,Z3707,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u28 Z1302 28),Z2395,Z3776⟩,⟨Z466,Z1754,Z2656,Z3979⟩,⟨(R Z614 u92 92),(R u101 Z1985 101),(R Z2907 u128 128),Z4058⟩,⟨Z955,Z2234,Z3317,Z4158⟩⟩,⟨⟨(R u65 Z117 65),(R u32 (R u28 Z1395 28) 32),Z2425,Z3835⟩,⟨Z499,Z1801,Z2685,Z4001⟩,⟨(R Z670 u69 69),Z2048,(R u122 (R u121 Z2977 121) 122),Z4090⟩,⟨Z1019,Z2259,Z3458,Z1019⟩⟩,⟨⟨Z177,(R u85 Z1475 85),(R Z2485 u128 128),Z3924⟩,⟨Z539,Z1863,Z2777,Z4020⟩,⟨Z754,(R Z2141 u58 58),(R u57 Z3106 57),Z4114⟩,⟨(R u21 Z1083 21),(R u101 Z2317 101),Z3653,(R u21 Z1083 21)⟩⟩,⟨⟨Z309,(R Z1600 u96 96),Z2627,Z3944⟩,⟨Z559,Z1905,Z2840,Z4038⟩,⟨(R u21 (R u1 Z849 1) 21),Z2214,(R (R Z3261 u125 125) u128 128),Z4138⟩,⟨(R u85 Z1167 85),Z2362,Z3713,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1214,Z2369,Z3721⟩,⟨Z402,(R u37 (R u1 Z1677 1) 37),(R Z2643 u113 113),Z3954⟩,⟨(R Z587 u16 16),(R u101 Z1932 101),Z2859,Z4043⟩,⟨Z903,(R Z2221 u123 123),(R u64 (R u32 Z3271 32) 64),Z4144⟩⟩,⟨⟨(R u65 Z69 65),(R u122 Z1334 122),Z2409,Z3786⟩,⟨Z478,Z1762,Z2662,Z3986⟩,⟨Z621,(R u101 Z1998 101),(R u57 Z2921 57),Z4079⟩,⟨Z971,Z2239,Z3327,Z4164⟩⟩,⟨⟨(R u65 Z130 65),(R u32 (R u28 Z1400 28) 32),Z2435,Z3875⟩,⟨Z506,Z1818,Z2691,Z4008⟩,⟨Z700,Z2054,(R u122 (R u121 Z2982 121) 122),Z4099⟩,⟨(R Z1039 u92 92),Z2266,Z3488,(R Z1039 u92 92)⟩⟩,⟨⟨Z187,Z1543,(R Z2562 u58 58),Z3930⟩,⟨Z545,Z1869,Z2795,Z4025⟩,⟨Z807,Z2170,(R u64 Z3172 64),Z4123⟩,⟨(R u85 Z1109 85),Z2336,Z3663,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1227,Z2375,Z3752⟩,⟨Z429,Z1712,Z2648,Z3963⟩,⟨Z596,(R u101 Z1938 101),Z2888,Z4047⟩,⟨Z922,Z2225,(R u64 (R u32 Z3277 32) 64),Z4150⟩⟩,⟨⟨Z88,Z1355,Z2414,Z3792⟩,⟨Z488,Z1771,Z2667,Z3994⟩,⟨Z648,Z2028,(R u57 Z2926 57),Z4083⟩,⟨Z985,Z2251,Z3341,Z985⟩⟩,⟨⟨Z154,(R u32 (R u28 Z1406 28) 32),Z2465,Z3885⟩,⟨Z517,Z1845,Z2697,Z4012⟩,⟨Z723,(R u57 Z2067 57),(R u57 Z3011 57),Z4104⟩,⟨(R u85 Z1060 85),Z2270,Z3521,(R u85 Z1060 85)⟩⟩,⟨⟨Z262,Z1591,(R Z2590 u113 113),Z3935⟩,⟨Z550,(R u101 Z1890 101),Z2804,Z4030⟩,⟨Z818,Z2192,Z3211,Z4130⟩,⟨Z1128,Z2346,Z3670,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1245 57),Z2387,Z3760⟩,⟨(R (R Z455 u89 89) u105 105),Z1749,Z2652,Z3973⟩,⟨Z604,(R u37 Z1961 37),Z2897,Z4052⟩,⟨Z926,Z2229,(R u64 (R u32 Z3282 32) 64),Z4155⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2418,Z3829⟩,⟨Z496,Z1796,Z2682,Z3998⟩,⟨(R Z665 u69 69),Z2042,(R u122 (R u121 Z2974 121) 122),Z4087⟩,⟨Z992,Z2256,Z3412,Z992⟩⟩,⟨⟨Z172,(R u32 (R u28 Z1411 28) 32),(R Z2482 u128 128),Z3921⟩,⟨Z530,Z1856,Z2753,Z4016⟩,⟨(R (R Z747 u16 16) u31 31),Z2135,Z3052,Z4110⟩,⟨(R u85 Z1069 85),(R u37 Z2291 37),Z3570,(R u85 Z1069 85)⟩⟩,⟨⟨Z293,Z1597,Z2618,Z3939⟩,⟨Z556,(R u101 Z1896 101),Z2837,Z4034⟩,⟨(R u21 (R u1 Z836 1) 21),Z2196,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4135⟩,⟨(R u85 Z1157 85),Z2356,Z3708,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1313 u30 30) u58 58),Z2399,Z3778⟩,⟨Z469,Z1756,Z2657,Z3981⟩,⟨(R Z615 u92 92),(R u101 Z1986 101),(R Z2909 u128 128),Z4061⟩,⟨Z956,Z2235,Z3318,Z4159⟩⟩,⟨⟨(R u65 Z118 65),(R u28 Z1396 28),Z2426,Z3854⟩,⟨Z500,Z1808,Z2686,Z4002⟩,⟨Z678,Z2049,(R u122 (R u121 Z2978 121) 122),Z4095⟩,⟨Z1025,Z2260,Z3460,Z1025⟩⟩,⟨⟨Z178,(R u85 Z1481 85),(R Z2486 u128 128),Z3926⟩,⟨Z541,Z1865,Z2791,Z4021⟩,⟨Z772,(R Z2142 u58 58),(R u57 Z3111 57),Z4115⟩,⟨(R u85 Z1103 85),(R (R Z2325 u105 105) u125 125),Z3654,(R u85 Z1103 85)⟩⟩,⟨⟨Z320,(R Z1603 u96 96),Z2630,Z3947⟩,⟨Z560,(R u37 Z1907 37),Z2841,Z4039⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2217 u105 105) u123 123),(R (R Z3263 u123 123) u125 125),Z4139⟩,⟨(R u85 Z1168 85),Z2365,Z3715,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1215,Z2370,Z3722⟩,⟨Z406,(R u37 (R u1 Z1678 1) 37),(R (R Z2644 u113 113) u123 123),Z3957⟩,⟨Z592,(R u101 Z1934 101),(R u64 Z2861 64),Z4044⟩,⟨Z904,(R (R Z2222 u105 105) u123 123),(R u64 (R u32 Z3273 32) 64),Z4145⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1335 u89 89) u92 92),Z2411,Z3787⟩,⟨Z479,Z1763,Z2663,Z3991⟩,⟨Z622,Z2009,(R u57 Z2922 57),Z4080⟩,⟨Z972,Z2242,Z3328,Z4165⟩⟩,⟨⟨Z141,(R u32 (R u28 Z1401 28) 32),(R u64 Z2438 64),Z3876⟩,⟨Z510,Z1839,Z2692,Z4009⟩,⟨Z712,Z2055,(R u57 Z3001 57),Z4100⟩,⟨(R Z1040 u92 92),Z2267,Z3491,(R Z1040 u92 92)⟩⟩,⟨⟨Z190,Z1546,(R Z2563 u58 58),Z3931⟩,⟨Z546,Z1870,Z2799,Z4026⟩,⟨Z810,Z2175,(R (R Z3183 u30 30) u58 58),Z4124⟩,⟨(R u85 Z1110 85),Z2340,Z3665,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1229 u96 96),Z2380,Z3756⟩,⟨(R u65 Z434 65),Z1726,Z2649,Z3964⟩,⟨Z598,(R u101 Z1941 101),Z2889,Z4048⟩,⟨Z923,Z2226,(R u64 Z3278 64),Z4151⟩⟩,⟨⟨(R u1 Z92 1),Z1384,Z2415,Z3810⟩,⟨Z489,Z1773,Z2678,Z3995⟩,⟨Z650,Z2029,(R u57 Z2927 57),Z4084⟩,⟨Z988,Z2253,Z3351,Z988⟩⟩,⟨⟨Z156,(R u32 (R u28 Z1407 28) 32),Z2466,Z3901⟩,⟨Z519,Z1849,(R u37 (R u21 Z2710 21) 37),Z4013⟩,⟨Z724,(R u57 Z2070 57),(R u57 Z3013 57),Z4105⟩,⟨(R u85 Z1061 85),Z2275,Z3524,(R u85 Z1061 85)⟩⟩,⟨⟨Z286,Z1592,Z2594,Z3936⟩,⟨Z551,(R u101 Z1891 101),Z2806,Z4031⟩,⟨Z821,Z2193,(R u64 Z3213 64),Z4131⟩,⟨(R u21 Z1142 21),Z2347,Z3686,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1288,Z2388,Z3763⟩,⟨Z459,Z1751,Z2653,Z3977⟩,⟨(R Z612 u92 92),(R u37 Z1970 37),Z2901,Z4056⟩,⟨Z934,Z2231,(R u64 (R u32 Z3283 32) 64),Z4156⟩⟩,⟨⟨Z113,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2420,Z3830⟩,⟨Z497,Z1799,Z2683,Z3999⟩,⟨(R Z666 u69 69),Z2043,(R u122 (R u121 Z2975 121) 122),Z4088⟩,⟨(R u28 Z1003 28),Z2257,Z3433,(R u28 Z1003 28)⟩⟩,⟨⟨Z175,(R u32 (R u28 Z1412 28) 32),Z2483,Z3922⟩,⟨Z531,Z1857,Z2764,Z4017⟩,⟨(R (R Z749 u16 16) u31 31),(R Z2138 u58 58),(R u64 (R u28 Z3070 28) 64),Z4111⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2304 101),Z3620,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z305,Z1598,Z2619,Z3940⟩,⟨Z557,(R u101 Z1898 101),Z2838,Z4036⟩,⟨(R u21 (R u1 Z842 1) 21),Z2201,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4136⟩,⟨(R u85 Z1159 85),Z2358,Z3710,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1331,Z2400,Z3780⟩,⟨Z472,Z1759,Z2658,Z3982⟩,⟨(R Z616 u92 92),(R u101 Z1987 101),(R Z2910 u128 128),Z4062⟩,⟨Z957,Z2236,Z3321,Z4161⟩⟩,⟨⟨(R u65 Z126 65),(R u28 Z1397 28),Z2427,Z3861⟩,⟨Z501,Z1813,Z2688,Z4003⟩,⟨(R (R Z694 u16 16) u30 30),Z2050,(R u122 (R u121 Z2979 121) 122),Z4096⟩,⟨(R Z1036 u92 92),Z2262,Z3462,(R Z1036 u92 92)⟩⟩,⟨⟨Z181,(R (R Z1496 u89 89) u125 125),(R Z2487 u128 128),Z3927⟩,⟨Z542,Z1866,Z2792,Z4022⟩,⟨Z773,(R Z2143 u58 58),(R u57 Z3117 57),Z4120⟩,⟨(R u85 Z1104 85),Z2329,Z3656,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z347 u69 69),Z1659,Z2639,Z3949⟩,⟨Z562,(R u37 Z1910 37),Z2849,Z4040⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2218 u105 105),(R u64 Z3265 64),Z4140⟩,⟨(R u85 Z1169 85),Z2366,Z3716,(R u85 Z1169 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1220,Z2371,Z3724⟩,⟨(R u1 Z408 1),(R u101 (R u65 Z1692 65) 101),(R Z2645 u123 123),Z3958⟩,⟨Z593,(R u101 Z1936 101),(R u64 Z2873 64),Z4045⟩,⟨Z920,Z2223,(R u64 (R u32 Z3274 32) 64),Z4146⟩⟩,⟨⟨(R u65 Z71 65),Z1341,Z2412,Z3789⟩,⟨Z480,Z1765,Z2664,Z3992⟩,⟨Z645,Z2011,(R u57 Z2923 57),Z4081⟩,⟨Z980,Z2243,Z3339,Z4166⟩⟩,⟨⟨Z148,(R u28 Z1403 28),(R u64 Z2449 64),Z3877⟩,⟨Z512,Z1842,Z2693,Z4010⟩,⟨Z719,Z2057,(R u57 Z3002 57),Z4101⟩,⟨(R Z1041 u92 92),Z2268,Z3495,(R Z1041 u92 92)⟩⟩,⟨⟨Z258,(R Z1547 u96 96),(R Z2565 u58 58),Z3932⟩,⟨Z547,(R u37 (R Z1888 u5 5) 37),Z2801,Z4027⟩,⟨Z814,Z2179,(R u122 Z3203 122),Z4128⟩,⟨(R u85 Z1111 85),Z2341,Z3666,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1232 u96 96),Z2382,Z3758⟩,⟨(R u65 Z437 65),Z1729,Z2650,Z3967⟩,⟨Z600,Z1957,Z2891,Z4049⟩,⟨Z924,Z2227,(R u64 (R u32 Z3279 32) 64),Z4152⟩⟩,⟨⟨(R u1 Z100 1),(R (R Z1388 u89 89) u92 92),Z2416,Z3816⟩,⟨Z491,Z1782,Z2679,Z3996⟩,⟨Z651,Z2030,(R (R u57 Z2929 57) u58 58),Z4085⟩,⟨Z989,Z2254,Z3392,Z989⟩⟩,⟨⟨Z161,(R u28 Z1408 28),Z2470,Z3915⟩,⟨Z525,Z1851,(R u101 (R u85 Z2736 85) 101),Z4014⟩,⟨Z737,(R u57 Z2080 57),(R u57 Z3014 57),Z4106⟩,⟨(R u85 Z1062 85),Z2276,Z3536,(R u85 Z1062 85)⟩⟩,⟨⟨Z289,Z1595,Z2615,Z3937⟩,⟨Z554,(R u101 Z1894 101),Z2811,Z4032⟩,⟨(R Z824 u96 96),Z2194,(R Z3237 u31 31),Z4133⟩,⟨(R (R Z1154 u24 24) u31 31),Z2348,Z3689,(R (R Z1154 u24 24) u31 31)⟩⟩⟩,⟨⟨⟨Z35,Z1296,Z2389,Z3775⟩,⟨Z465,Z1753,Z2655,Z3978⟩,⟨Z613,Z1983,(R Z2906 u128 128),Z4057⟩,⟨Z936,Z2232,(R u64 (R u32 Z3284 32) 64),Z4157⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1393 u89 89) u123 123),Z2421,Z3833⟩,⟨Z498,Z1800,Z2684,Z4000⟩,⟨(R Z668 u69 69),Z2045,(R u122 (R u121 Z2976 121) 122),Z4089⟩,⟨Z1018,Z2258,Z3454,Z1018⟩⟩,⟨⟨Z176,(R u32 (R u28 Z1413 28) 32),(R Z2484 u128 128),Z3923⟩,⟨Z532,Z1861,Z2770,Z4018⟩,⟨Z751,(R Z2140 u58 58),(R (R (R Z3103 u92 92) u123 123) u128 128),Z4112⟩,⟨Z1076,(R u101 Z2311 101),Z3652,Z1076⟩⟩,⟨⟨Z308,Z1599,Z2626,Z3943⟩,⟨Z558,(R u101 (R Z1904 u69 69) 101),Z2839,Z4037⟩,⟨(R u21 (R u1 Z847 1) 21),Z2205,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4137⟩,⟨(R u85 Z1166 85),Z2359,Z3712,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u122 Z1332 122),Z2401,Z3782⟩,⟨Z475,Z1760,Z2659,Z3983⟩,⟨(R Z617 u92 92),(R u101 Z1995 101),(R Z2911 u128 128),Z4063⟩,⟨Z967,Z2237,Z3322,Z4162⟩⟩,⟨⟨(R u65 Z128 65),(R u28 Z1398 28),Z2430,Z3866⟩,⟨Z502,Z1814,Z2689,Z4004⟩,⟨(R (R Z697 u16 16) u30 30),Z2051,(R u122 (R u121 Z2980 121) 122),Z4097⟩,⟨(R Z1037 u92 92),Z2264,Z3463,(R Z1037 u92 92)⟩⟩,⟨⟨Z182,Z1532,(R u57 Z2490 57),Z3928⟩,⟨Z543,Z1867,Z2793,Z4023⟩,⟨Z775,Z2161,Z3158,Z4121⟩,⟨(R u85 Z1106 85),Z2330,Z3658,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z352 u69 69),(R u37 (R u1 Z1666 1) 37),(R (R Z2641 u113 113) u123 123),Z3952⟩,⟨Z564,(R u37 Z1913 37),Z2855,Z4041⟩,⟨Z883,(R (R Z2219 u105 105) u123 123),(R u64 (R u32 Z3268 32) 64),Z4141⟩,⟨(R u85 Z1170 85),Z2367,Z3718,(R u85 Z1170 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
