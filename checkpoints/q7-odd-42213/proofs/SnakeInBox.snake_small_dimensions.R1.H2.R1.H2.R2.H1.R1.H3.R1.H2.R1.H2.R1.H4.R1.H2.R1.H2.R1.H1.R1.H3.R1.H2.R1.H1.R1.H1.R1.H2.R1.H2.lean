import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15302098972) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 6375989319) (lf 9445818464107210014896)) (node (node (lf 112711552966797) (lf 16912810024) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783057) (lf 6510288969) (lf 141304359002353)) (node (node (lf 10330573011789929414664) (lf 16644636744) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1423171021246398492) (lf 106389051217826615441096736) (lf 3522871)) (node (lf 18143888220177) (lf 125907840344261) (lf 136904835915945) (lf 3457393))) (node (node (node (lf 4630814725) (lf 109961766567966) (lf 4630814725) (lf 4630814725)) (lf 1925293) (lf 62127843434569) (lf 17114800375)) (node (node (lf 6493974569610265067656) (lf 105565330604086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550856883) (lf 14832853147) (lf 9482770504547611443392)) (node (node (lf 120407060603027) (lf 2064612) (lf 120407060603027) (lf 120407060603027)) (lf 35738356244535) (lf 9445746397715736690848) (lf 3375433)) (node (lf 123705863954577) (lf 1646665) (lf 1941739) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 1335363) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 114912724066449) (lf 16980598971)) (node (node (lf 1677893637) (lf 123158187999296) (lf 1677893637) (lf 1677893637)) (lf 9076653868811560468630) (lf 139103053766813) (lf 3457297)) (node (node (lf 6936696433977169445004) (lf 16913399920) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140200551866551) (lf 61029808136231) (lf 3473749)) (node (lf 1351717) (lf 8560262142083443769540) (lf 9298240007368015970476) (lf 16644177936))) (node (node (node (lf 79791760533807327459983364) (lf 2064419) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226767) (lf 1531274456746983444) (lf 1720445434923302974)) (node (node (lf 30238247673863) (lf 15436636262) (lf 30238247673863) (lf 30238247673863)) (lf 16711688345) (lf 6375989279) (lf 3326247)) (node (lf 122608365592731) (lf 17248559295) (lf 9076870067985174806694) (lf 3490145)) (node (lf 56627600613383) (lf 7315497029) (lf 140203773255855) (lf 10201423896)))) (node (node (node (node (lf 1597573) (lf 131951865233436) (lf 1597573) (lf 1597573)) (lf 10920940888539839889416) (lf 14027448519) (lf 9445818463007429755056)) (node (node (lf 1171471) (lf 1474627) (lf 1171471) (lf 1171471)) (lf 106114751766673) (lf 136904298930377) (lf 141304358969569)) (node (node (lf 10268893321) (lf 126458870415456) (lf 10268893321) (lf 10268893321)) (lf 139100906021021) (lf 123710025212121) (lf 3350935)) (node (lf 53330676293661) (lf 1630279) (lf 132506789388457) (lf 3252619))) (node (node (node (lf 10000375941) (lf 131951999451166) (lf 10000375941) (lf 10000375941)) (lf 1053944579064430754) (lf 62128917192777) (lf 17114783927)) (node (node (lf 7674638256168252850312) (lf 123157516910646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685058213) (lf 14698569883) (lf 3227907)) (node (node (lf 981871590655615122) (lf 16644882534) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823350956087) (lf 130307766132963) (lf 3490121)) (node (lf 106113677893777) (lf 44535120437257) (lf 1941613) (lf 10939924496))) (node (node (node (lf 13355901063) (lf 15033172003) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488437388) (lf 123709085524113) (lf 141304224653533)) (node (node (lf 99516071190675) (lf 15772155968) (lf 99516071190675) (lf 99516071190675)) (lf 16711606453) (lf 139103053652125) (lf 3375385)) (node (node (lf 8117414155484147122316) (lf 17047715966) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 140200551833759) (lf 13208364209916567142438) (lf 3424599)) (node (lf 125905692598437) (lf 8560262142083443769480) (lf 69826572574799) (lf 10200834072))) (node (node (node (lf 110512261111943) (lf 12080971816) (lf 110512261111943) (lf 110512261111943)) (lf 1450033) (lf 188022797303878) (lf 9445881521099734106334)) (node (node (lf 3691241495) (lf 2031683) (lf 3691241495) (lf 3691241495)) (lf 4228358203) (lf 123710025195679) (lf 3506473)) (node (lf 8191210140627843104918) (lf 9445602264933595480224) (lf 57731273269289) (lf 3408231)) (node (lf 88859811120685952352403462) (lf 15906513101) (lf 62129856913489) (lf 16912678936)))) (node (node (node (node (lf 1597587) (lf 10603487262) (lf 1597587) (lf 1597587)) (lf 11879653543) (lf 16040714439) (lf 2023603)) (node (node (lf 96217938911367) (lf 1867956) (lf 96217938911367) (lf 96217938911367)) (lf 7084346957107568115856) (lf 136354476007624) (lf 141304224751809)) (node (node (lf 14563942553) (lf 16644833376) (lf 14563942553) (lf 14563942553)) (lf 139101174472861) (lf 123709890961617) (lf 3506497)) (node (lf 53330676293649) (lf 6912860231) (lf 136905372803273) (lf 3416479))) (node (node (node (lf 13221666949) (lf 11274616867) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 101553901283135817486237712) (lf 16712130777)) (node (node (lf 10403094675) (lf 15772074038) (lf 10403094675) (lf 10403094675)) (lf 34638307581975) (lf 6510321755) (lf 3350935)) (node (node (lf 33537319477275) (lf 16108052592) (lf 33537319477275) (lf 33537319477275)) (lf 96114251522628260181950494) (lf 1062977070778040516) (lf 3244363)) (node (lf 123708011454617) (lf 99135754527523827993837576) (lf 132507057823917) (lf 105562780467216))) (node (node (node (lf 22541666164743) (lf 15435874339) (lf 22541666164743) (lf 22541666164743)) (lf 7449600047) (lf 8855446076609906966672) (lf 1153060609606779068)) (node (node (lf 99516071190661) (lf 139650862661696) (lf 99516071190661) (lf 99516071190661)) (lf 12953493673) (lf 69825498701915) (lf 3490073)) (node (lf 86441664369572614550765582) (lf 1581121) (lf 128108608413863) (lf 3391835)) (node (lf 125906229436549) (lf 1794253) (lf 132507192058063) (lf 100065759117336))) (node (node (node (lf 110511187435657) (lf 13087604776) (lf 110511187435657) (lf 110511187435657)) (lf 35737416605737) (lf 188022797156374) (lf 9445881518900173848766)) (node (node (lf 87421443301511) (lf 17046683715) (lf 87421443301511) (lf 87421443301511)) (lf 12819325107) (lf 140202699612319) (lf 3260715)) (node (lf 1318945) (lf 1614019) (lf 132506789404901) (lf 3539303)) (node (lf 127004935774343) (lf 13758931085) (lf 111225898279995991999184944) (lf 10940022812)))) (node (node (node (node (lf 2483101701) (lf 100066161770526) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318609442) (lf 16040714383) (lf 1859795)) (node (node (lf 82209907429036952849055752) (lf 16107602032) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8855301943827363070096) (lf 6376104027) (lf 141303956250849)) (node (node (lf 10404369013426501156891) (lf 1867883) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139100905906333) (lf 9445746397716005191888) (lf 3227973)) (node (lf 123705863954589) (lf 113812943986823) (lf 8855486620552901755048) (lf 3441023))) (node (node (node (lf 1543577607) (lf 12214255651) (lf 1543577607) (lf 1543577607)) (lf 11879686285) (lf 132506252353743) (lf 16712016089)) (node (node (lf 1220629) (lf 139650191573046) (lf 1220629) (lf 1220629)) (lf 1396149973036613654) (lf 53332555702301) (lf 3514795)) (node (node (lf 121506840682651) (lf 2064619) (lf 121506840682651) (lf 121506840682651)) (lf 106115691307167) (lf 1062977070777794724) (lf 3359055)) (node (lf 1351843) (lf 119311039013063) (lf 139104127590573) (lf 123154966773776))) (node (node (node (lf 22541666230281) (lf 16107044899) (lf 22541666230281) (lf 22541666230281)) (lf 16040468655) (lf 761925) (lf 70927023595583)) (node (node (lf 30238247673875) (lf 15033983072) (lf 30238247673875) (lf 30238247673875)) (lf 16711590057) (lf 6510338079) (lf 3522847)) (node (lf 105014032031895) (lf 11806492703664705503264) (lf 9076870068535266394278) (lf 3375457)) (node (lf 1368103) (lf 1053962173398220994) (lf 132507191861423) (lf 109961363914776))) (node (node (node (lf 95118293082253) (lf 126455112319016) (lf 95118293082253) (lf 95118293082253)) (lf 62125695639569) (lf 729113) (lf 70927023743041)) (node (node (lf 18143619768341) (lf 126457259802696) (lf 18143619768341) (lf 18143619768341)) (lf 9224227824150620029082) (lf 1144036915530023070) (lf 3408183)) (node (lf 35736342749209) (lf 1613893) (lf 136905372803303) (lf 3285391)) (node (lf 127005875298439) (lf 8707854109071898083468) (lf 111225898279994892218925104) (lf 105563585773596))))) (node (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1106053) (lf 1106053)) (lf 57727112241161) (lf 5302181903) (lf 8892402629997261095088)) (node (node (lf 774704907479523460) (lf 139649252048936) (lf 774704907479523460) (lf 774704907479523460)) (lf 132504104607919) (lf 6510288921) (lf 141304359002337)) (node (node (lf 10330573015638421454856) (lf 16913072200) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 139101174472891) (lf 106390194929471084095537184) (lf 3277117)) (node (lf 35736342732825) (lf 125907571875973) (lf 128108608430249) (lf 3482023))) (node (node (node (lf 9463472261) (lf 123155906297886) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 62128917192783) (lf 16712130791)) (node (node (lf 7674566190327676371080) (lf 12214362166) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282388627) (lf 14967070931) (lf 3162371)) (node (node (lf 120407194820755) (lf 17047519358) (lf 120407194820755) (lf 120407194820755)) (lf 69823350956091) (lf 9445746396616225063072) (lf 3408201)) (node (lf 123708011454623) (lf 44535120453701) (lf 1958123) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 1597603) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 132506252353741) (lf 17114816731)) (node (node (lf 1946329093) (lf 15302393920) (lf 1946329093) (lf 1946329093)) (lf 12953510069) (lf 139103322218701) (lf 3490067)) (node (node (lf 8117288054694580748428) (lf 139654083887216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140200551866527) (lf 1612349146718330950) (lf 3539285)) (node (lf 10773096719422698307588) (lf 7969930299079227113608) (lf 9298226494919463764140) (lf 16912613392))) (node (node (node (lf 84122371432583) (lf 2064547) (lf 84122371432583) (lf 84122371432583)) (lf 16040583343) (lf 6376071239) (lf 14093889002892771967038)) (node (node (lf 1677910023) (lf 1925187) (lf 1677910023) (lf 1677910023)) (lf 16711491737) (lf 8523603999) (lf 3375401)) (node (lf 122608365592719) (lf 12953559201) (lf 1908841) (lf 3514795)) (node (lf 56628540203047) (lf 7315628109) (lf 8855513644349823500462) (lf 15771828248)))) (node (node (node (node (lf 1204359) (lf 16644276252) (lf 1204359) (lf 1204359)) (lf 10920940892388331929608) (lf 14966989007) (lf 2056439)) (node (node (lf 87420906365063) (lf 1597620) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607917) (lf 123709622395033) (lf 141304358969537)) (node (node (lf 14563877015) (lf 15033262176) (lf 14563877015) (lf 14563877015)) (lf 106115557138589) (lf 123710025212065) (lf 3375425)) (node (lf 35736342700049) (lf 5302198343) (lf 136904835899593) (lf 3449251))) (node (node (node (lf 11074117765) (lf 16644292638) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 53331750363153) (lf 16577781943)) (node (node (lf 7674638256168252833928) (lf 15302311990) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148056213) (lf 16846119067) (lf 3252619)) (node (node (lf 981886983818403986) (lf 16913317990) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823350956079) (lf 130307497681093) (lf 3539273)) (node (lf 123705863938193) (lf 99135754527527676485877828) (lf 1639370194860736556) (lf 92368640737296))) (node (node (node (lf 13356032135) (lf 15033720928) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 132505178546321) (lf 139104127525053)) (node (node (lf 99516339626131) (lf 131954281152576) (lf 99516339626131) (lf 99516339626131)) (lf 16711688375) (lf 1008927827197264028) (lf 3408153)) (node (lf 8117414157133615890572) (lf 140200551768223) (lf 1612349146650951718) (lf 3473751)) (node (lf 125906229469349) (lf 8560262142083443753096) (lf 69826438291535) (lf 10939990040))) (node (node (node (lf 84122371432581) (lf 100066832859176) (lf 84122371432581) (lf 84122371432581)) (lf 35737416622121) (lf 1540282755513368598) (lf 9445881521099734106302)) (node (node (lf 3691175943) (lf 2031811) (lf 3691175943) (lf 3691175943)) (lf 4094124059) (lf 140202833862863) (lf 3522857)) (node (lf 8191210140627843104910) (lf 1597507) (lf 62129453998121) (lf 3424615)) (node (lf 96218610196615) (lf 14027432077) (lf 62129856716849) (lf 139648178307096)))) (node (node (node (node (lf 873787397950718084) (lf 10940039198) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879653541) (lf 13893165199) (lf 2056419)) (node (node (lf 113810124955783) (lf 15436513382) (lf 113810124955783) (lf 113810124955783)) (lf 8855301943827497320616) (lf 123159866572952) (lf 141304224686305)) (node (node (lf 14563877001) (lf 16913268832) (lf 14563877001) (lf 14563877001)) (lf 103915996946589) (lf 123709890961569) (lf 3522881)) (node (lf 88521357631641) (lf 6912794631) (lf 136905372803241) (lf 3359103))) (node (node (node (lf 13221798021) (lf 11275624488) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 123709085573321) (lf 141303956185305)) (node (node (lf 10403111059) (lf 131953610063926) (lf 10403111059) (lf 10403111059)) (lf 170428463505446) (lf 6241869853) (lf 3416479)) (node (node (lf 33537051025429) (lf 2031723) (lf 33537051025429) (lf 33537051025429)) (lf 106115691405471) (lf 1062977070778040484) (lf 3260747)) (node (lf 1335331) (lf 99135754527527676485877768) (lf 139104396091597) (lf 9664225296))) (node (node (node (lf 40133852209159) (lf 15436374118) (lf 40133852209159) (lf 40133852209159)) (lf 11879702695) (lf 14698569875) (lf 1139548160517701820)) (node (node (lf 99516339626117) (lf 13422362691) (lf 99516339626117) (lf 99516339626117)) (lf 12953493657) (lf 53332690034719) (lf 3522841)) (node (lf 105014166282395) (lf 11806208975238779502624) (lf 127008828350631) (lf 3178845)) (node (lf 6641602578041397330052) (lf 1925325) (lf 132507192058031) (lf 105563317338136))) (node (node (node (lf 110512261177481) (lf 109962437656616) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446957) (lf 1777753) (lf 9408965512754617893054)) (node (node (lf 100615985488019) (lf 17047249022) (lf 100615985488019) (lf 100615985488019)) (lf 12819325083) (lf 140202699514015) (lf 3309867)) (node (lf 18144022470681) (lf 1630403) (lf 136904835916005) (lf 3178857)) (node (lf 100617059360903) (lf 15906611405) (lf 111225344864161882050265136) (lf 92369446043676)))) (node (node (node (node (lf 4630585349) (lf 105563719991326) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 8781650092566125265038) (lf 1859763)) (node (node (lf 79724190736521) (lf 2031796) (lf 79724190736521) (lf 79724190736521)) (lf 12282405043) (lf 1558297154291458074) (lf 141303956250817)) (node (node (lf 87421711769747) (lf 1925348) (lf 87421711769747) (lf 87421711769747)) (lf 7084401006900703232156) (lf 8302034753247350751392) (lf 3162439)) (node (lf 88521357598865) (lf 127007083520135) (lf 9150666052579047833768) (lf 3473791))) (node (node (node (lf 4764803079) (lf 12215148598) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 123709085573265) (lf 1153058410315186392)) (node (node (lf 1677893651) (lf 12885450816) (lf 1677893651) (lf 1677893651)) (lf 1396149973036613654) (lf 6241755165) (lf 3547567)) (node (node (lf 121506572230797) (lf 17046683755) (lf 121506572230797) (lf 121506572230797)) (lf 140200686117039) (lf 1892455) (lf 3178833)) (node (lf 1368227) (lf 119310502125705) (lf 130307497500845) (lf 15302000656))) (node (node (node (lf 40133852274697) (lf 16107462768) (lf 40133852274697) (lf 40133852274697)) (lf 12819226791) (lf 6241689621) (lf 69826438225983)) (node (node (lf 1677910035) (lf 1867843) (lf 1677910035) (lf 1677910035)) (lf 16711590041) (lf 69825498701855) (lf 3227941)) (node (lf 122606218076311) (lf 11806492703664571285536) (lf 8781695141208057757862) (lf 3408225)) (node (lf 30239724216359) (lf 1679437) (lf 140203773452495) (lf 123155503644696))) (node (node (node (lf 112710479126669) (lf 15771959336) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446929) (lf 6510288969) (lf 70927023611969)) (node (node (lf 13745439023113) (lf 13422649416) (lf 13745439023113) (lf 13745439023113)) (lf 1548349) (lf 1843297) (lf 3424567)) (node (lf 53328528793625) (lf 5167980613) (lf 132506789404873) (lf 3342703)) (node (lf 6715398561535624495238) (lf 1695823) (lf 141303419363565) (lf 10469531676))))) (node (node (node (node (node (lf 1204357) (lf 10469859356) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 7449862223) (lf 9445818464107209818288)) (node (node (lf 918828891648401540) (lf 12215287862) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030849681) (lf 5973286937) (lf 141304359002305)) (node (node (lf 10330573015638421438472) (lf 139651399532616) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 103916399665309) (lf 106390194929471083827036192) (lf 3326269)) (node (lf 53328528777241) (lf 918844288368394372) (lf 136905372803301) (lf 3506545))) (node (node (node (lf 11074084997) (lf 15302115358) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 62127843418185) (lf 16712130743)) (node (node (lf 7674638247921714299016) (lf 13087719478) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 6863008549520194945170) (lf 16846151899) (lf 3187075)) (node (node (lf 120409073901723) (lf 15772467302) (lf 120409073901723) (lf 120409073901723)) (lf 35738356211759) (lf 15504023779) (lf 3424585)) (node (lf 88521223381137) (lf 40136939708425) (lf 1925347) (lf 86871082516496))) (node (node (node (lf 11208351879) (lf 13422362659) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 123709085556881) (lf 17114816699)) (node (node (lf 10182728842672787832836) (lf 126456722931776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12282405033) (lf 123709890863261) (lf 3178773)) (node (node (lf 8117414157133615939732) (lf 2064632) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015642808479) (lf 1612349146718330918) (lf 3359063)) (node (lf 1315075282931302404) (lf 8560226109437932765320) (lf 1957999) (lf 85772107743256))) (node (node (node (lf 110510650499207) (lf 17046683683) (lf 110510650499207) (lf 110510650499207)) (lf 16040452239) (lf 6376071191) (lf 141304358887647)) (node (node (lf 3691192343) (lf 16107044931) (lf 3691192343) (lf 3691192343)) (lf 864791196094234776) (lf 105785658228184424664121374) (lf 3424553)) (node (lf 7010483411371519295630) (lf 17248559281) (lf 62129454243913) (lf 3539297)) (node (lf 56628540137479) (lf 14027432133) (lf 9372026984762365821102) (lf 131951596797976)))) (node (node (node (node (lf 1597575) (lf 16912711708) (lf 1597575) (lf 1597575)) (lf 10920940892388331913224) (lf 16040730831) (lf 2023651)) (node (node (lf 96217938927759) (lf 13423247432) (lf 96217938927759) (lf 96217938927759)) (lf 132503030833297) (lf 136904298930329) (lf 141304224751857)) (node (node (lf 10805780629) (lf 15772418144) (lf 10805780629) (lf 10805780629)) (lf 139101174472885) (lf 123710025179345) (lf 3440961)) (node (lf 53328528744465) (lf 6912811079) (lf 136904835899561) (lf 3187075))) (node (node (node (lf 13221601413) (lf 16912728094) (lf 13221601413) (lf 13221601413)) (lf 7315267629) (lf 62127843385361) (lf 17249018103)) (node (node (lf 1543675923) (lf 126456051843126) (lf 1543675923) (lf 1543675923)) (lf 846776247694688404) (lf 9224371956933029675162) (lf 3293443)) (node (node (lf 981886983952621714) (lf 139653412798566) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823350956063) (lf 130307766132901) (lf 3162443)) (node (lf 123708011454621) (lf 99135164195684672269221896) (lf 139104396091621) (lf 12080775184))) (node (node (node (lf 7305658333200028598407) (lf 1867811) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228243495) (lf 132506252353681) (lf 1153060609606910172)) (node (node (lf 86321931657349) (lf 16644571200) (lf 86321931657349) (lf 86321931657349)) (lf 16711606441) (lf 1826911) (lf 3424537)) (node (lf 1302559) (lf 7084410014100092207262) (lf 131407277777095) (lf 3490135)) (node (lf 125905424130181) (lf 12175328519692063703106) (lf 110621361574202983892762670) (lf 92369177608216))) (node (node (node (lf 110510650499205) (lf 105564391079976) (lf 110510650499205) (lf 110510650499205)) (lf 62125695688745) (lf 188022797303830) (lf 9445881521099733975230)) (node (node (lf 84022336846697872777953286) (lf 2064451) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12819341499) (lf 123710025097375) (lf 3195179)) (node (lf 8191210140627843072142) (lf 565315) (lf 1621357445551800392) (lf 3457383)) (node (lf 127005338443943) (lf 14832738501) (lf 62129454063665) (lf 86871887822876)))) (node (node (node (node (lf 1089541) (lf 92369580261406) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 16040845519) (lf 2056403)) (node (node (lf 113811198828687) (lf 1474667) (lf 113811198828687) (lf 113811198828687)) (lf 8855234388183685070992) (lf 136354476007576) (lf 141304224686273)) (node (node (lf 7969714099905612644488) (lf 139653010145376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100905971885) (lf 141302345441489) (lf 3547567)) (node (lf 88521357631633) (lf 98531217785703672605851654) (lf 132506789159081) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 1474595) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686309) (lf 132505178595529) (lf 17249018089)) (node (node (lf 12013756563) (lf 16644489270) (lf 12013756563) (lf 12013756563)) (lf 170428463505430) (lf 6510321741) (lf 3449251)) (node (node (lf 33537319477269) (lf 2031851) (lf 33537319477269) (lf 33537319477269)) (lf 140200686117051) (lf 1044961022799544484) (lf 3293515)) (node (lf 303139) (lf 99135754527527676485861384) (lf 139104396091565) (lf 13087408144))) (node (node (node (lf 22541666164741) (lf 1925155) (lf 22541666164741) (lf 22541666164741)) (lf 12819243183) (lf 119860928987282) (lf 1153060608667254972)) (node (node (lf 810733705035423890) (lf 13423370312) (lf 810733705035423890) (lf 810733705035423890)) (lf 16711688373) (lf 6510338127) (lf 3277083)) (node (lf 122606352326811) (lf 11806492703664705601584) (lf 131407143297191) (lf 3211615)) (node (lf 8412526040113757855906) (lf 1794255) (lf 140203907735759) (lf 10201096216))) (node (node (node (lf 42333143965709) (lf 123156577386536) (lf 42333143965709) (lf 42333143965709)) (lf 35737416572945) (lf 794713) (lf 2105473)) (node (node (lf 100615985488007) (lf 123158724870216) (lf 100615985488007) (lf 100615985488007)) (lf 12550824091) (lf 1144037465621479630) (lf 3326251)) (node (lf 35736342749213) (lf 1728707) (lf 128108608659657) (lf 3178861)) (node (lf 127005875364007) (lf 14832738445) (lf 111225898279995991998988336) (lf 12080873500)))) (node (node (node (node (lf 2483200005) (lf 10603749406) (lf 2483200005) (lf 2483200005)) (lf 1417379) (lf 1712209) (lf 1728691)) (node (node (lf 114908697043081) (lf 2064564) (lf 114908697043081) (lf 114908697043081)) (lf 12550840499) (lf 14967087323) (lf 141303956119745)) (node (node (lf 102815008792731) (lf 16107995248) (lf 102815008792731) (lf 102815008792731)) (lf 9298023808194401697964) (lf 9445746397716005191840) (lf 3211591)) (node (lf 123705863954585) (lf 927851487757353094) (lf 893035) (lf 3506559))) (node (node (node (lf 2617434119) (lf 12885426211) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 123709085556937) (lf 17114833147)) (node (node (lf 1946329107) (lf 13087801408) (lf 1946329107) (lf 1946329107)) (lf 12282388647) (lf 12839366271999406604316) (lf 3383707)) (node (node (lf 121506572181645) (lf 17047576702) (lf 121506572181645) (lf 121506572181645)) (lf 140200686117023) (lf 61029942616135) (lf 3375445)) (node (lf 1466531) (lf 119311039013061) (lf 139104127393965) (lf 126453501706256))) (node (node (node (lf 40134926016521) (lf 2031651) (lf 40134926016521) (lf 40134926016521)) (lf 11745419407) (lf 761877) (lf 1720445434923434078)) (node (node (lf 30238650343447) (lf 1867971) (lf 30238650343447) (lf 30238650343447)) (lf 12953395353) (lf 8523604059) (lf 3309861)) (node (lf 105014032031887) (lf 12953575613) (lf 9076843046387410583718) (lf 3440993)) (node (lf 30239321546759) (lf 6241787981) (lf 140203773452463) (lf 15302066200))) (node (node (node (lf 95118293049477) (lf 131952670539816) (lf 95118293049477) (lf 95118293049477)) (lf 97318524493969) (lf 6510288921) (lf 70926084087873)) (node (node (lf 18143619751945) (lf 15772221512) (lf 18143619751945) (lf 18143619751945)) (lf 35738222026781) (lf 53332690051153) (lf 3473719)) (node (lf 35736342749201) (lf 4899512325) (lf 132506789404841) (lf 3375473)) (node (lf 8486322024707362447522) (lf 5436465223) (lf 132507057856721) (lf 109961632350236))))) (node (node (node (node (node (lf 1335429) (lf 15771861020) (lf 1335429) (lf 1335429)) (lf 10920940892388331929636) (lf 100949364644900102929432590) (lf 9445818464106941382832)) (node (node (lf 918828892453707908) (lf 12886376512) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030833321) (lf 53332287234073) (lf 141304358969585)) (node (node (lf 10268893333) (lf 15302656096) (lf 10268893333) (lf 10268893333)) (lf 139100906021045) (lf 106390194929469984315408416) (lf 3326271)) (node (lf 35736342732817) (lf 1026932878448541828) (lf 132506789388489) (lf 3539313))) (node (node (node (lf 13221568645) (lf 126454441230366) (lf 13221568645) (lf 13221568645)) (lf 1925307) (lf 62128917192781) (lf 17114783975)) (node (node (lf 7674638256168252850316) (lf 109963377180726) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170901) (lf 14967070875) (lf 3195139)) (node (node (lf 837756402579759250) (lf 131956831289446) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356211743) (lf 8634112179769926238370) (lf 3457353)) (node (lf 123705863938201) (lf 44535120453641) (lf 2056427) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 13423108168) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 132506252353737) (lf 141304224768237)) (node (node (lf 86321931657363) (lf 12885778496) (lf 86321931657363) (lf 86321931657363)) (lf 12282405017) (lf 139103322218653) (lf 3211543)) (node (node (lf 8117414157133615939724) (lf 17047683198) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 140200551833775) (lf 1612345848116068390) (lf 3408215)) (node (lf 99517413531813) (lf 8560262138234951729288) (lf 69826572574823) (lf 86871619387416))) (node (node (node (lf 110511187370119) (lf 17046986878) (lf 110511187370119) (lf 110511187370119)) (lf 8781505959783715618958) (lf 6375923735) (lf 141304358887615)) (node (node (lf 3691175955) (lf 16107724912) (lf 3691175955) (lf 3691175955)) (lf 1116998272919339160) (lf 140202833862875) (lf 3457321)) (node (lf 8191075032088930599054) (lf 17248559265) (lf 62129454243881) (lf 3359079)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 1974385) (lf 16644243480)))) (node (node (node (node (lf 1335443) (lf 139648446742556) (lf 1335443) (lf 1335443)) (lf 11342766245) (lf 14966972615) (lf 2023635)) (node (node (lf 113810124972175) (lf 15033860192) (lf 113810124972175) (lf 113810124972175)) (lf 132504104607889) (lf 136903761928345) (lf 141304224751841)) (node (node (lf 10805780617) (lf 131956428636256) (lf 10805780617) (lf 10805780617)) (lf 139101174472877) (lf 141302345490593) (lf 3473729)) (node (lf 53330676293657) (lf 4899528711) (lf 128108474212521) (lf 3219847))) (node (node (node (lf 11074183301) (lf 139648580960286) (lf 11074183301) (lf 11074183301)) (lf 4094009381) (lf 62128917192721) (lf 16712130793)) (node (node (lf 1234000593027235859) (lf 12214689846) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1499191) (lf 1810525) (lf 3326211)) (node (node (lf 1286173) (lf 16107044971) (lf 1286173) (lf 1286173)) (lf 69823216672799) (lf 128108474179749) (lf 3195211)) (node (lf 123705863905425) (lf 99135754491495030974873608) (lf 132507057823949) (lf 100065222246416))) (node (node (node (lf 1122313) (lf 1867939) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 8855378520966094717072) (lf 1153060609606910140)) (node (node (lf 99516339658901) (lf 16913006656) (lf 99516339658901) (lf 99516339658901)) (lf 16711606425) (lf 6510338139) (lf 3473689)) (node (lf 86441664369572614550798358) (lf 9371810785588751548590) (lf 131407277777063) (lf 3539287)) (node (lf 125906229502117) (lf 1695949) (lf 140203907735783) (lf 12080840728))) (node (node (node (lf 110511187370117) (lf 11274838056) (lf 110511187370117) (lf 110511187370117)) (lf 62126769446959) (lf 188022394503190) (lf 9445881521099197104318)) (node (node (lf 87421443301523) (lf 2064579) (lf 87421443301523) (lf 87421443301523)) (lf 12685107355) (lf 140202833862815) (lf 3244331)) (node (lf 8191210140077751713934) (lf 581699) (lf 1621353597059530792) (lf 3506535)) (node (lf 127005875314855) (lf 15906480325) (lf 111225898279995991999184976) (lf 10469269532)))) (node (node (node (node (lf 1409359877) (lf 12080889886) (lf 1409359877) (lf 1409359877)) (lf 385069) (lf 14966972559) (lf 2056371)) (node (node (lf 927837190414786694) (lf 1925300) (lf 927837190414786694) (lf 927837190414786694)) (lf 8855301943827497287824) (lf 136354006106264) (lf 141304224555201)) (node (node (lf 1269787) (lf 15436906598) (lf 1269787) (lf 1269787)) (lf 139100905971869) (lf 141302345375905) (lf 3178821)) (node (lf 106113677910173) (lf 127007486189767) (lf 136904835670185) (lf 3408255))) (node (node (node (lf 1105927) (lf 1474723) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 114912858284177) (lf 17249018073)) (node (node (lf 14161240211) (lf 16912924726) (lf 14161240211) (lf 14161240211)) (lf 170427993604118) (lf 6510321693) (lf 3482023)) (node (node (lf 51131384602653) (lf 2064491) (lf 51131384602653) (lf 51131384602653)) (lf 140200686117047) (lf 1062975421309026468) (lf 3342667)) (node (lf 319523) (lf 119310502125765) (lf 139104127590605) (lf 109960827043856))) (node (node (node (lf 40134925950981) (lf 1925283) (lf 40134925950981) (lf 40134925950981)) (lf 11879702671) (lf 729109) (lf 2089087)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 12148088985) (lf 8523620447) (lf 3490079)) (node (lf 122608365609119) (lf 11806492703664705601568) (lf 9076870068535266394310) (lf 3318163)) (node (lf 8412490009117514285188) (lf 1794243) (lf 140203907735727) (lf 13087473688))) (node (node (node (lf 86321394720901) (lf 15302197288) (lf 86321394720901) (lf 86321394720901)) (lf 62126769446953) (lf 729161) (lf 70927023743073)) (node (node (lf 1253401) (lf 15302459464) (lf 1253401) (lf 1253401)) (lf 16845856923) (lf 1008928926708908190) (lf 3359031)) (node (lf 53328528793629) (lf 1859779) (lf 128108608659625) (lf 3309933)) (node (lf 127005338427527) (lf 15906480269) (lf 111225898279995991730552880) (lf 100066027552796)))) (node (node (node (node (lf 4630683653) (lf 13087522846) (lf 4630683653) (lf 4630683653)) (lf 1532077) (lf 53331750412361) (lf 1126035161941164210)) (node (node (lf 97317584773261) (lf 17047126142) (lf 97317584773261) (lf 97317584773261)) (lf 12148170899) (lf 14832853203) (lf 9482770506746634698944)) (node (node (lf 120407194837147) (lf 2031844) (lf 120407194837147) (lf 120407194837147)) (lf 1564735) (lf 9445746397716005126304) (lf 3342663)) (node (lf 106113677910161) (lf 1035941177349128326) (lf 909419) (lf 3539327))) (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 132505178579145) (lf 16980599003)) (node (node (lf 1946361877) (lf 109964048269376) (lf 1946361877) (lf 1946361877)) (lf 12819292327) (lf 139103322218715) (lf 3326217)) (node (node (lf 121508719730829) (lf 16644964464) (lf 121508719730829) (lf 121508719730829)) (lf 105015911309471) (lf 57731273252903) (lf 3391829)) (node (lf 1859747) (lf 128107668906181) (lf 8855504637150434525356) (lf 15771762704))) (node (node (node (lf 40134926082057) (lf 2031779) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 565269) (lf 1720445434923434046)) (node (node (lf 2080579607) (lf 15435874371) (lf 2080579607) (lf 2080579607)) (lf 16711688361) (lf 8523604047) (lf 3309863)) (node (lf 122606218076303) (lf 12953575601) (lf 9076870068535266164902) (lf 3473761)) (node (lf 56628540153895) (lf 7315529805) (lf 131407143362735) (lf 126454038577176))) (node (node (node (lf 112710479093893) (lf 16644374568) (lf 112710479093893) (lf 112710479093893)) (lf 132503030849705) (lf 5973286937) (lf 141304359002361)) (node (node (lf 10330573015638421454868) (lf 131954818023496) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 35738221912093) (lf 106390194929471084095537232) (lf 3506487)) (node (lf 53330676293663) (lf 11953832472922519257092) (lf 136904835915977) (lf 3441009)) (node (lf 8486285992611741450374) (lf 6376005711) (lf 9445818464107210014928) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252e1c6847b08d1 0x25361c884d508d1 0x253e366878b0eb9 0xcd619a833b0451) (w 0x13b40b680490835 0x88c12a8259025a 0x25461f880848677 0x254e26c847d08d5)) (q (w 0x1c844aac7950e89 0x1adc3b6854692af 0x77c23586b78e96 0x1bda4acc38d0ad2) (w 0x2576364895b8f2a 0x257e308861b0ab1 0x2586072847901fd 0x258e33c85c70cbd))) (q (q (w 0x11b44b2c9550d91 0x16c23f810312cf 0x1ad43cc866092d3 0x13a41ec46b58e92) (w 0x18f4326496b89da 0x25be3ca879292db 0x25c608d80cb0281 0x11dc4b9c0e908dd)) (q (w 0x25de35a846c92eb 0x11dc4bcc0e909c6 0x254e06f895292f7 0x25f646682e310d9) (w 0x227444f867f12d9 0x16b4448496d9136 0x23024bfc899113a 0x8a24c0c6910d1e)))) (q (q (q (w 0x23d2199c3330672 0x240219cc48f091a 0xce619c89110916 0x1f9c3ec84890fb5) (w 0x1a1432849838672 0xb8c43449858c7a 0x1e5439e49879136 0x262623484610e8a)) (q (w 0x244441581a31199 0x2636170897c9317 0x263e345867f119d 0x263c4a4869111a1) (w 0x263416e887e931f 0x18f432842dd92fa 0x2636186898492fb 0x1e4c4c8c7950eb1))) (q (q (w 0xb5c16d887e9327 0x265e1a58228932b 0x23324ccc67f0c75 0x263c4a289470d0a) (w 0x1db43c1874a9337 0x267e3c8873e933b 0x1f643ee858b0fcd 0x268e4c887449343)) (q (w 0x1d8c3b049a588d2 0x14144d3c7110ec3 0x1f4c16f87e69353 0x261a16ec2dd0f9a) (w 0x11d423049ab932a 0x26be31e864e935b 0x71c0e5891b0451 0xca433041c78372))))) (q (q (q (q (w 0x26ce3ca870a9363 0x3b24dac68312f9 0x256c38540ed8d8e 0x2234247889a8d8f) (w 0x26e60c98166936f 0x194a4ddc6f70565 0x1df24dec4af0b52 0x27063b389bf8f2a)) (q (w 0xd624e1c5ad0ca9 0x1d5c39a49c58d8e 0x271e10c83cd0de6 0x11a24e4c5d70451) (w 0xc3432844038806 0x86435886f49397 0x273618b86508deb 0xd624e7c6410451))) (q (q (w 0xf941e449d1863e 0x23ac00949d3878e 0x16cc32a48eb90be 0xa8c00949d58992) (w 0xd061a082288547 0x19424ebc9b30f25 0x1e543b3450f8a1e 0x276e26083d893b3)) (q (w 0x8624eec679127d 0x13bc29046f38de6 0x26fc3c949df833a 0x26fe250851c8f27) (w 0xf624f0c4c71399 0x148c207849d07da 0x48425649e38a42 0xa1c304412188a6)))) (q (q (q (w 0x1d1423649e58b6a 0x4a4f3c7590d7a 0xd5a409c813103e 0x1c408a481f8d8e) (w 0x27ae0cd816c93d3 0x27b63e782c90fa1 0x27b416782db1109 0x27be19482b293db)) (q (w 0x207e194881f0565 0x27c6372878b0e19 0x59420784a709e9 0x70410349f382da) (w 0x1ae43a6846893eb 0xca426b82b30dfe 0x1d263c5874893ef 0x27ee23489f98f32))) (q (q (w 0x27f60bf832d06b1 0x1d744ffc78b0e49 0x280628283b30ebb 0x1bea501c63d0cd1) (w 0xacc37dc7990f16 0x1e82503c661140b 0x1e243544a0980ba 0x14d412085c09417)) (q (w 0xc541144a0d8a62 0x1b963c586e4941f 0x1cc2507c307141d 0x282e1e680011416) (w 0x1cc24c8c9910ded 0x135c2344a118f12 0x1fac4fb89ec9427 0x1fa4348867f0fa6)))))) (q (q (q (q (q (w 0x285623a81d90712 0x14ca50bc5b70a61 0xc641144a198b6e 0x13244ed4a1b8612) (w 0x16f401883f893b7 0x2c41ec82290026 0x52c0a3811f023a 0x482058c9db1436)) (q (w 0x1dc1ec80130c7e 0x6544ed80b100f6 0x59c179834e943b 0x1ac4357434f82da) (w 0x1ac611e82288d5f 0x13fa50fc2a10c3d 0xde42984a218ec2 0x28963b1874c9447))) (q (q (w 0x18fc30f4a278dfe 0x128e27a84a31453 0x19041ec85bd0451 0x286c32a86510c7e) (w 0x27dc3e944f593b6 0xe243e782d513da 0x16f63f5847503b2 0x276e28189a706ad)) (q (w 0x96c0fd82d90f9d 0x6ec31e866b057e 0x28542de87e90096 0x140a2dec5550c46) (w 0x10a428349a5934a 0x181c11d85fe942b 0x28b64d185029457 0x170a517c27706b1)))) (q (q (q (w 0x7ea2e1c5ff1456 0x8a2518c2530422 0x289c15b46458c8a 0x28d63b187289467) (w 0x82c1d98a378dd2 0x28e613b856b0852 0x40a369c6bb0da5 0x10bc2824a3b81ae)) (q (w 0x28fe05f87f4947b 0x2520c41d0a0d 0x26ea354c6ab0d52 0x94c1b446ab8d7a) (w 0x4740b449bb84b6 0x291602c81029487 0x1c02375c6bb0dd5 0x7b411446bb8d76))) (q (q (w 0x10a42b583b28e03 0x292605f8104948f 0x14d23aec75d0a0d 0xeaa525c1c106f2) (w 0x1bbc10c4a4d8852 0x1cc639883cc8ddf 0xc1618983050451 0x1d7c189c7830f01)) (q (w 0x293e28385f90f03 0x294633f86871281 0x29444a4868d1285 0x7ec3208a1e94a3) (w 0x28ac12982110452 0x12b2529c1bb0c0e 0x295632184f1023e 0xeaa52bc05f1471))))) (q (q (q (q (w 0x2fc3fe4a59946a 0x297627a880894b7 0x1b3c393c7830e4d 0xa9605a82a494bf) (w 0x27ba52fca5f0209 0x14143ac86bd0dee 0x1cfc2304a61831e 0x1c341ac46b38d66)) (q (w 0x17c52f8a468e7f 0x297e2dc8532948f 0x1fe2531c0dd0571 0x1b2a532c18f030a) (w 0x1a8c0004a67933e 0x47c0b746a38d4a 0x298e1978a628d4b 0x394534ca3308dd))) (q (q (w 0x7641c488b714d7 0x29b62de82c908ea 0x1b3c373c7830dcd 0x25844b2846e94df) (w 0x29b444e4a7181ca 0x19162d3864494db 0x29ce0dd82d903f5 0x221a070c0e10205)) (q (w 0x39415b4a758592 0x16f40ec88a114ef 0x284c3a686b90dfe 0x11d45368691131e) (w 0x29b43488a750712 0x29ee08f83d894f3 0x65405881470882 0x1e2c36640b19436)))) (q (q (q (w 0x3fc53ec70d0d9b 0x1dc15184a294ff 0x1fd43d680b1143a 0x10742178397102e) (w 0x223419684af096e 0x9dc1ac85030a0a 0x21a4385875914ae 0x1d140f781f50d7a)) (q (w 0x27dc26b8a13110a 0xdcc44f88971132 0x7640dd84fb0712 0x2c60c785530096) (w 0xa8e3fb89f7101d 0x2a44f9804f1475 0x107421787af032a 0x1af436487590a0a))) (q (q (w 0x284c45988190e8a 0x13ec1c484d713ee 0x29ac45c4a1d831e 0xae250ec389143a) (w 0xcb45174a3b864e 0x28ec45c88b310d6 0x1af435c870b0dfe 0x254c06f87450e9a)) (q (w 0x94c517ca1d031e 0xb640fd825d04b6 0x6ec1c482c90546 0x29e4058804b03b2) (w 0x29b433a867f0d1a 0x295e31184750b7a 0x28b626b8a2d1425 0x29c451682c91171))))))) (q (q (q (q (q (q (w 0xe2452b84b7017e 0x1a3453c80b1031e 0x16f453686750cfe 0x19aa52bc62308ea) (w 0x3942de4a6b8c7a 0x7ec16c888494f3 0x22e431e866b04b6 0x6ec1c48a791426)) (q (w 0x295c23a85550096 0x29e63a2862314da 0x250a518c1bb1461 0x19f40584a819426) (w 0x20ba058c3891502 0x27c0b48a1312a6 0x114c00980d5006a 0x294c1ec81d50952))) (q (q (w 0x16842d985ad09ea 0x181c51585ff0522 0xaf453584a30162 0x7bc0fa82c9057e) (w 0xe241b980d714f2 0x154c2aa804b0376 0xedc1dd83b908ea 0x295c31d8493072e)) (q (w 0x13ec2a8862314da 0x27e3a285bd06a2 0x11ba058c31f0571 0x11d41c48745013e) (w 0xafc535889e813f 0x1fda06ac6230592 0x19f427a8503096e 0x280c459825b099a)))) (q (q (q (w 0x22e4458860714d6 0x188c0dd80d51462 0x96c0f68a2e81ab 0x12dc15184f504ba) (w 0x28c44588607145a 0x7640dd838906e6 0x63c2aa85510096 0x28b20eac67b0cae)) (q (w 0x16842d3864d095e 0x12dc26b850283df 0xb240f784f50fea 0x35433d81d503ea) (w 0x12c0dd838906e6 0xe5c1dc84750aaa 0x29b452b863b0926 0x63c27d85510c46))) (q (q (w 0x27c35e87590b7a 0x29cc12e8a1c81ab 0xc7c535889f0546 0x1ae437f82b91476) (w 0x258423780bf0e9a 0x27dc364818f01ca 0x12c1578a310c0e 0x13ec31d84930772)) (q (w 0x27c35e80d50aaa 0x29b42a8862314ae 0xe240ec84750b7a 0x2fc12d8a5c83ab) (w 0x24c44a1896114d6 0x181c4fb81d50cfa 0x1b2406a82af1462 0xdcc0c7809f0d7a))))) (q (q (q (q (w 0x12c0ec81bb0712 0xee42de84750aaa 0x295c31d8493072e 0x13ec2a8862314da) (w 0x227c16a88d0813f 0x1bfc15c831f14d6 0x394237874d0d72 0x96c53540d583b2)) (q (w 0xb7c16581fb1172 0xafc53541d58376 0x3540ea88d11142 0x75653a88a081ab) (w 0x7be16a82cb1109 0x28cc50941d583aa 0x3540ea81d901ca 0xe245368a57013e))) (q (q (w 0x11d42aa804b0c46 0x26cc3a2409f8b7a 0x7563a2846e81ab 0xada151c3490ce5) (w 0x1eba1ddc6bd0dee 0x268c2824453832a 0x27dc44f446b88d6 0x2274443867f0947)) (q (w 0x7644f682db05c2 0x27c07b84750712 0x103c50184a289eb 0xb841ce889d110e) (w 0x18ec24789ed05b6 0xe2431181d909ea 0x15542a8804b06e6 0x27e04f80f708ea)))) (q (q (q (w 0x1bdc251c7950dc5 0x154e346860689eb 0xe722dec32f12f5 0x268c27f46b9891e) (w 0xc76177831c8d7b 0xaee15d8a2708dd 0x1bde32e87930be1 0x19c420786b90c75)) (q (w 0x123431d46b986e6 0xb8c0fd474d922a 0x1d3435c825b059e 0x244a35cc04b0376) (w 0x103c31d839d0912 0x96c3a6ca6b0ce2 0x12c1b981bb03f6 0x254e31e889c905f))) (q (q (w 0xae24bdc4790f9d 0x18ea363c3590d8e 0x103c1ce89b38912 0x20bc16c89530cd2) (w 0x15543118551013e 0xb64447804b06e6 0x15442aa809f105e 0x257407f482f8c46)) (q (w 0x20bc15f874c92a7 0x154402583730c46 0x26ca15fc09f0aaa 0x15ac105474d8c46) (w 0x250c371882f84ee 0x10240ea86070f2a 0x11cc468839d01ca 0x18ec129805f05aa)))))) (q (q (q (q (q (w 0x227c16c81fb1106 0x24141b983890376 0x1fac48a88b90e9a 0x1ae415f81d90096) (w 0x188c2a88555013e 0x754164889e83ab 0x104c53d41d5857e 0xdcc4b5816d02d2)) (q (w 0x24543478948857f 0xec2209c1d5013e 0x60c5384551946e 0x29fc1ad46b9817e) (w 0x1ae623c86b88e9b 0x104c33f86891225 0x19820eac09f03aa 0xaea209c4e3065a))) (q (q (w 0x29bc082496b81d2 0x287602f856b0416 0x29c2515c3970925 0x17c1054a2f88f2) (w 0x2fc3fb4a538ad6 0x297630d853694af 0x2a2536c42d0765 0x171c32e4a71811a)) (q (w 0x1e4e3c985f694e7 0x157253ac78b0f31 0x29e631185730a4a 0x1d1253dc5dd0451) (w 0x1643db47458946 0x1d8c3b74a7f80be 0x2a0e2b988909503 0x11ba542c4ef0cd9)))) (q (q (q (w 0x1ca2543c549133a 0x161446147299502 0x2a2620885e49503 0x1562545c9570761) (w 0x1e2c3bf4a8d8a4a 0x1e2e3b585f10eff 0x1512547c77d0bed 0x13a4095478b8f16)) (q (w 0x10f42914a9182ca 0x162c4484a938986 0x22aa54bc88d152b 0x1daa54cc8a70b16) (w 0x1d2c234476b94ea 0x1db63c1876c94eb 0x1d9a54dc4390a41 0x1dfc39244a38946))) (q (q (w 0x10b41da85f90e4b 0x47417c476780ba 0x2a764fc846c8eff 0x193a54fc5c50aad) (w 0x1a5c4f04aa18b5a 0x2a96021855c9547 0x1572553c4cd02d9 0x10b41da4aa98c4e)) (q (w 0x2ab61f485229557 0x2abe2c384470c0d 0xaea357c6af0001 0x2340b64ab1871a) (w 0x2ad604580a89567 0x198a1a0c3470681 0x1c941d949d793ae 0x10b42e385f7156f))))) (q (q (q (q (w 0x2aee2c288aa9573 0x19ca55ec7250bed 0x1c543894abf8b8a 0x138c54e84128e27) (w 0x2b06047841a953b 0x2a1e2e3838d150d 0x11b2561c76b0cc5 0x10b43d04ac588ee)) (q (w 0x2b26266851c958f 0xc0e18783030451 0x155a565c389153d 0x255c1d94acd8a4a) (w 0x1d603a8098959f 0x29b204cc38d08d1 0x9e44654a6d80ba 0x1b6638a86d895a3))) (q (q (w 0x19c433685d70c89 0xf3450887188e2b 0x265c38a471986fe 0x19343098536932f) (w 0x8a41a1866c9423 0x182c3384ad38c8a 0x8fc0eb466f8cde 0xb44a846718056)) (q (w 0x19c60dc867092a3 0xe7a0fec1bb03f9 0x168c2f1439f86e6 0x149e1bb85268bc7) (w 0x11521cec3730739 0xdc41c3437586ea 0xe161b88384870f 0x7fa0fdc1bb03f5)))) (q (q (q (w 0x168c2f241ff8376 0x16fe2d085be88ab 0x75a2e0c5a10b81 0x6e40e941d78372) (w 0xa9617a82a483a7 0x16aa2f2c5a31511 0x6dc0f445ab8b3a 0x79e0db81e683d3)) (q (w 0xe521bfc36d06fd 0x167c2e6439586de 0x70e0da81c28b9b 0x284a0e2c1b50389) (w 0x3a451d4a8988ea 0x278e1b889e295ab 0x100a15fc199057d 0x19ec530440389be))) (q (q (w 0x1d9e13c876694c3 0xcea543c565150d 0x159455c433b84ae 0x1ab635680009573) (w 0x2ba000c6a70001 0x1bb410c40af8d86 0x86637882188d4f 0xf32361c72d0799)) (q (w 0x1ccc1e646ed8e5e 0x1cb639a83cc8de3 0x101a1e6c7370799 0x1d4424d44078e72) (w 0x101e3ca84068937 0x1b0224dc7910935 0x1d8c36846c18f06 0x1b5e3b186d68da3)))))))) (q (q (q (q (q (q (q (w 0x1c6a057c763015d 0x1e34361471b8f1a 0x63c780008d87 0x1bb2353c78f0d4d) (w 0x1e2436d46ed8f1e 0x8663bc82188db7 0x1ab2378c7790de1 0x1d5c39646ad8eae)) (q (w 0x1c1e38487068e5b 0x1afa370c7090dc1 0x1c2438246bf8e12 0xdc61b880128e0b) (w 0x4a1b5c36b0025 0xddc009437386e6 0xf5e1eb801286ef 0x4a384c8710025))) (q (q (w 0x2354009472f91ba 0x1cd645e80128e67 0x4a39bc8ef0025 0x239c009473991e6) (w 0x1d5e45280128ea3 0x4a3b1c8e10025 0x236400947798fae 0x1e2644580128f07)) (q (w 0xf62009c7b50025 0x210c1ec40118022 0x2600483d88f1b 0x1e32006c00d07b1) (w 0x6fc29343d990ae 0xa960de82a48a4f 0xdda1b5c84106d5 0x20cc3844377837e)))) (q (q (q (w 0x1cbe427872e8e13 0x1cd2399c8470e65 0x218c39b4735907e 0x1ce643387388e6f) (w 0x1d5a3a8c85b0ea1 0x214c3b147579076 0x1de63e587788ec7 0x1e223c1c84b0f05)) (q (w 0x1ea40094789906e 0x1d9e2b587668027 0x23aa19dc00b0675 0x24d4004800d0022) (w 0xc9c07482b48f1b 0x1e4635d82b48f1f 0x182432082870635 0x16242d686550c9a))) (q (q (w 0x139c275800c8f2b 0x16fc12286508f53 0x22341c688928f6b 0x19b4131834c8faf) (w 0x224a421c63d1406 0x193242bc8990b8e 0x91c05547b58f6a 0x63c2438a1490e3)) (q (w 0xbec1ad488b8cfa 0x22f65338460914b 0x1d741da48d5820a 0x194411d89ce8ebb) (w 0x18f433648d98caa 0x16a42e285f091bb 0x239e0ec820691c3 0x23be14482810451))))) (q (q (q (q (w 0xf32479c4d10cc1 0x194a4e7c423084e 0x1ec15685bf0c2e 0x28560a5867100f2) (w 0x299e28389bd0bf1 0x1dfa269c4d30a05 0x23bc3208ad7853a 0xac41054ad986d2)) (q (w 0x13343344adb8206 0x9dc1ad4add8b8a 0x16742cf85f095bf 0x6dc0da82068b3f) (w 0x2b8e03288ea95c3 0x2b6e37586d315b5 0x1dde39687770b55 0x134447989930a05))) (q (q (w 0x36415a48f38962 0x12c4268850281b3 0x134e25884d289a3 0x2b9632783f30b7d) (w 0x1c0a573c1c10559 0x21a10cc3010432 0x77c2a3470387e2 0x2bae1f9865095d3)) (q (w 0x2400680110e69 0x2bb60ee82b68e6b 0x24f4004800d0e71 0x1dc03680aa8e73) (w 0x1960328ab480db 0x40a055c4270a0d 0x37415a4ab580be 0x2bc636c814e95df)))) (q (q (q (w 0x196036806511d5 0xb9a036c685135d 0x1cea579c2ad0536 0x2372218c4310d86) (w 0x97c507473b8692 0x41257ac1bb0b46 0x1aa257bc0550182 0xcca57cc7310176)) (q (w 0x185c3284afb8b6a 0x17c1d94afd855a 0xdc6019837095ff 0x382580c05f0209) (w 0x3439740e180a2 0x82a397c0090022 0x29bc1064b038dce 0x6e41b84b05820a))) (q (q (w 0x1cd6464873486e3 0x26ba583c5d51405 0x25f218ac3150b6a 0x2bec3044b098d02) (w 0x9c43794afb86d2 0x7d42ac4b0b84d6 0x1a0418a4b0d8ba6 0x1960ca8064862b)) (q (w 0x27c61ac89f10415 0x26c2587c6130ce5 0x1c341ab4b119326 0x29f40824b138d9a) (w 0x275e4eb8358962b 0x2c5e26484c10f19 0xad258cc6410ca5 0x1b4c0814b1b92b6)))))) (q (q (q (q (q (w 0x128e251820a963b 0x2c7e36787270769 0x2bea590c96f0cc1 0x1a54147844b033e) (w 0x2bee2e2865c833f 0x2c8e21a843f0f19 0x193a592c9d50f19 0x2c541ac4b278c82)) (q (w 0x283c2da864e962b 0x341b84b298452 0x2cb630985589657 0x15e434385cf0cd2) (w 0x19a43098556965f 0x15e459785cf013e 0x1aec3b84b2f8d0e 0x40c4ae82b89663))) (q (q (w 0x2cce3cf865e92bb 0x2bf2355c6ab0dc5 0x4439c4b35862e 0x269c2814739927a) (w 0x1a3418b89d4966f 0x2cee33f89ae9673 0x29be1058a6f0205 0x2cf614582830451)) (q (w 0x168c2d386691279 0x4144a78504967f 0x4400687509683 0xa7415647519262) (w 0x2d163b285069687 0xdcc0de8a2907b1 0xca458d437786ee 0x155c12f81fa9453)))) (q (q (q (w 0x1b3439f4b478aba 0xf244e984508e7f 0x2d26293861e88a3 0xf02293c5a50a4d) (w 0xf025a5c3c9004e 0x1c2c1ac4b4d870e 0x2b425a7c3291452 0x256c15c4ad184ea)) (q (w 0x27c60ef89f096a3 0x25024fac6e513e9 0x2d564678b538cfa 0x2cea5abc2630bc5) (w 0x27343fb4aeb95d6 0x19725acc4af096e 0x19aa4c9c5031326 0xa1432282290686))) (q (q (w 0x2340534b5b851a 0xd2c3354b5d850a 0xcb44eb4b5f8bae 0x2d6c30344db89b6) (w 0x1884343863a96b7 0x19c414f82ac96c3 0x4ee09d80a296c7 0x8225b2c49f0c3d)) (q (w 0xc9c15a4b6789ea 0x5425b5c0dd16d3 0xaca0a8c0dd064e 0x234a0f1c32503c6) (w 0x2db61b7836d0756 0x151206ec0dd1475 0x7542ac4a3b8b8a 0x188432b81d58aae))))) (q (q (q (q (w 0x124207839c96df 0x2dce059812c96e3 0x21a5bac0e908d9 0x2dde05380a90046) (w 0x13b45bcc4330a41 0x59c130809696f7 0x25e1ea84e902d2 0x2df631085e30cd5)) (q (w 0x21a044c0890151 0x8e401483f5027a 0x29aa014c0a30152 0x142c287413d8c52) (w 0x142e1ba861e87eb 0x17ba287c5ad0c99 0x198a5bfc74b0626 0xe3455c4b818f3a))) (q (q (w 0x2a960208aa49573 0x28025c1c5af0c11 0x279c2814a01871a 0x97c2aa81fe93cf) (w 0x1a1453545558096 0x2e1e4aa894a970b 0x2e2613d842f149d 0x264a5c5c5c70cc5)) (q (w 0x1e042834b8d8b8e 0x96414a4b8f8bee 0x2e4e2928aa49723 0xe344a58add0a85) (w 0x1a8c38b837e95bb 0x1c5e2dc865286ff 0x2e562d881cf0a65 0x15625cbc5ad10f9)))) (q (q (q (w 0x2e0204fc557013e 0x2e064a585c7144a 0x2e660bf84d90a09 0x14ca5cdc67b1459) (w 0x14942984b9d8a4a 0x1dac2a24b9f8ae6 0x15cc292809e9743 0x3942364ba38c46)) (q (w 0xe2c2018406974b 0x2372201c9550b92 0x1a2c33644078c42 0x2ae602d8ab88d17) (w 0xeca5d3c95508dd 0x111c30443b38e42 0x2eae22385209753 0x1eca5d6c0e508dd))) (q (q (w 0x107422683ad00b6 0x187a5d7c36d06de 0x1a7428e4bb18a4a 0x22f645e80fe8d3b) (w 0x2fc0c284b70906 0x2ed616a88889767 0x2ede44482d910dd 0x22ec0c7810300be)) (q (w 0x1b4c5dcc0e5176a 0x234c23f8bad0e9e 0x47c40e4bbb86de 0x63c07f4bbd8ff6) (w 0x5ec0c28bbc977f 0x40c02f886e9783 0x10741d64bc385b2 0x5c402f851b075b))))))) (q (q (q (q (q (q (w 0xdb416c8bc310de 0x1b4c07284a1094e 0x2eb43a587270e9e 0x147a5e2c36f08fe) (w 0x21bc0b8805f075a 0xdbc16c86371786 0x1a3c47643ad86da 0x129c1d68bc4978f)) (q (w 0x1d3c36980e50942 0x11fc5d6874b0e4e 0x2eec44488d706de 0x62c3d943ad91a6) (w 0x146c34e84491176 0x14725ddc48902e2 0x129c2508489178e 0x22244f088ec978b))) (q (q (w 0x145c51780bf0ff6 0x12845dd84ab06de 0x2f1c28c4517894e 0x129c25084890a2e) (w 0x1ad42384517978a 0x2fc5174bbb89c6 0x2fc25b8460978b 0x135c19486b49793)) (q (w 0x1a4433f88bb11e2 0xdbc23e8bad0cea 0x2f2c4e688889797 0x267c5e488ed0ff6) (w 0x235c23e8bad0e8e 0xdb41b783ad0a2e 0x21ba1d6c4a10956 0x15e42c988df15d2)))) (q (q (q (w 0x158c1d5842911ca 0x1db4393836d06de 0x2f3616d88888a2f 0x228c1d68bcf8faa) (w 0x2f4633f88ec875b 0x2f1c46b4bd391e2 0x2f5e2e28ba297ab 0x14725ecc66311b6)) (q (w 0x11e45d64bdb833a 0x12345ed4bdd86de 0x6242814bdb8d1e 0x11d426b867b096e) (w 0x2f8605f896097bf 0x19ba5f1c30d1111 0x9940b64be58bae 0x5dc4f34be78cde))) (q (q (w 0xab20bbc0e909b2 0xeb44744a5d94ba 0x5fc0c48bbc875b 0x1a4c226851e977b) (w 0x2fae22388d297d3 0xab24b9c36f12e5 0xe5c2ab4bed83a2 0x2fc631385db17df)) (q (w 0x2fce31385cf0cd1 0x4a2578caf10e9d 0x146a5fac1a7033a 0xdbc5dd4bf78866) (w 0x2bc42384bbb81d2 0x241b54af186de 0x2fee21c8bf98022 0x23b25fec8e307ce))))) (q (q (q (q (w 0x9040e94bff898e 0x300e18886549803 0x2ba2602c11b0ff5 0x110c5fd4ae986de) (w 0x1754279866e97f7 0x2d365a58b4c980f 0x16e431e830f0c9d 0x2ebe5d78bea9813)) (q (w 0x1d3a5f5c63d13c1 0x301440e4c0b8f22 0x303635c87fa980b 0x2b4c57584f30011) (w 0x4a410f822305de 0x188447188410256 0x1ad2607c63d0cfe 0x30461b78a1309ae))) (q (q (w 0x304e07484d915e1 0x1f54608c4831821 0xca433d888905b6 0x305645d8c0f11e2) (w 0x34c15681d111b5 0x305660a8889062e 0x3340a580230229 0x14142f586628047)) (q (w 0x1c4c3ac879d06b2 0x135c3a78955144a 0x2d7a60bca8908ea 0x30541b54c198c7a) (w 0x305645183ad11d2 0x188431e834b1509 0xfa40044c1b8d1e 0x12345ed852309da)))) (q (q (q (w 0xc5c4444bdb8d1e 0x2f7260ec2ef0256 0x2f6c3ea80e51816 0x1904194812d0332) (w 0x26d432a865111e2 0x307434788e3098e 0x60c05f88bc97b7 0x11cc24687d501ca)) (q (w 0x12143b34c1f86da 0xb6416d886f0faa 0x23943d986791112 0x14844698bfd0876) (w 0x307c276836d16f6 0x2f143ea4485895e 0x242428171033a 0x194432784c30b52))) (q (q (w 0x4a460782f711e2 0x30745ed87fb0256 0xdbc60a88d70d1e 0x23a41d688a311c6) (w 0x2782242c8bb06d6 0xdbc5cd4bdb8d1e 0x16e446d4b9b831e 0x13cc46e834b0452)) (q (w 0x21042418b9b11e2 0x1f525cdc64f11c6 0x245cd8bfd85b6 0x238c4e684af0992) (w 0x2e6e5ed88d7062e 0x235c16d8bcb0fa9 0x185c17a8b9b17b6 0x4b409588bb0c22)))))) (q (q (q (q (q (w 0x228c24282a505ea 0x2ed41b588e9075a 0x10ec29042a591d2 0x23c433a8a2c85eb) (w 0x1fec59d864f0312 0x130c26483f311ae 0x236a1b5c36f095e 0x235a242c6530b6e)) (q (w 0x1214261836b08ea 0x12160cd89e886d7 0x188433f84f30cd9 0xca419388f1103a) (w 0x16445b049e9863e 0x2d842bc8b489737 0x23c447286210b5a 0x19d433d867d0c9e))) (q (q (w 0x176c2934b4991c6 0x187c31d86690a52 0x23c4310867f1676 0xdbc4d28a2d099a) (w 0x14a60c48c048a4f 0x2d242938bcb82fe 0x12bc05a80b708ea 0x1ecc27682f4816b)) (q (w 0x5c40ba8187103a 0xbd45e28bce85eb 0x235c34784c70ff6 0x305a05ac36f016a) (w 0x23944788bbb0a52 0x1a3c346867f11ae 0xdbc05a86510cea 0x132c32840b593d2)))) (q (q (q (w 0x1e440728bce85eb 0x19fc17a45278e9e 0x46c2938a1311e2 0x235c5e58c13103a) (w 0x11cc4f4811706de 0x238c1b58011016a 0x131c60f87fa85eb 0xbd43478651095e)) (q (w 0x22ec1b58011016a 0x1f5205ac8e3176a 0xdbc44482db0d72 0x1134246852285eb) (w 0x5e447287b30faa 0x2bc433c817102fa 0x207407484e31776 0xbd43fd811b098e))) (q (q (w 0xdae3478329022e 0x149e4788bbb1039 0x149c08d82f50ff5 0xca41b588d70cf6) (w 0x2ed445d42f591e2 0x2d431e82f506d7 0xbd61a5816c816b 0x18ea203c67f080d)) (q (w 0x14a62bf85278c46 0xdbc44483171819 0x2d245f188ba9693 0xa9405a8bcd0faa) (w 0x2d647483ad1146 0x2fb2152c56915d1 0x21044cb43ad81a6 0x9d41ac499791c6))))) (q (q (q (q (w 0x2f2e4718bfa9777 0x2f3e17b82f30cd9 0x171c4b1876b0a85 0x15e431d476b86de) (w 0x2bc25f6c62317c7 0x149a5fdc32f09c6 0x2d44764c058ae6 0x303e0d08520816b)) (q (w 0xdb41b784811499 0xc9c0bf83588903 0x1dae2b3876a949b 0x4ac0cc8bff0a39) (w 0x188c3448bcf0016 0x19b40a9851c982b 0x188c60a84ab0942 0x6b41a64c158d12))) (q (q (w 0x19a4336851d0bba 0x4b409384ab0942 0x2d40058bcf182a 0x22ea093c6890c46) (w 0x5c40d68af1064e 0x5f40a74af181d2 0xb7c14a4c15864e 0x1ecc60a88bb06d2)) (q (w 0x1b645788523088a 0x11c4335874f0b9e 0x88c17782f705e6 0x4a426280e9043e) (w 0x13bc3d4881d025a 0x238c1b784cd094e 0x1a24311800b022e 0x305620388ec85df)))) (q (q (q (w 0xbbc0934c1d82b2 0xec2093c0b51146 0x9dc23d8429157a 0x13443788d3009e) (w 0x15342b185810afe 0x280c31d85c50a9e 0x239433e836d06de 0x22ec4768623165e)) (q (w 0x307460a815d067a 0x1f5417088ba85df 0x4b46098bc1177a 0x3054177831f103a) (w 0x45c4518bd1179e 0x235c31180b50016 0x145c53a42ef824e 0xdbc2bf88d308f6))) (q (q (w 0x15345e8863a8a9b 0x49c46b82ef099a 0x157a093c6231146 0xca40ec86630b8a) (w 0x23b2177c4d713ee 0x26c445d454d8d22 0x19d4512879d0a9a 0x15361b78a8909ae)) (q (w 0xec42a7c9571759 0x17c53ac47f12af 0xb6c43787d50ad6 0x2af61b6836f05b2) (w 0x2ef6478854d17a9 0x14725e0cabd1111 0x2f8c4724c138332 0x2ef429488d31782))))))))) (q (q (q (q (q (q (q (q (w 0x49e31188a3024e 0x14a627d8bcd0925 0xb5415a83291175 0x2f743a786bb1112) (w 0x235c24687d501ca 0x19ec17745298a52 0x1e7444482d51176 0x1f5446b8bdd144a)) (q (w 0x15fc1cd848f0912 0x11cc311836f0a52 0x344f482b485df 0x194416a84a11176) (w 0x23b418b863d15d6 0xdb44718bc90ff6 0x1aec07282ef11e2 0x2eb43a3899f0e9e))) (q (q (w 0x2d6a5dec47306de 0x20743d985cf175e 0x22ec0bc818b11ca 0x18e416a8bc3157a) (w 0x39431188e31082 0x1d2c393874f0da6 0x234c239836f175a 0x2ef446b4bc38912)) (q (w 0xbbe17788f11786 0x2ff25dec57311b5 0x2f44177c88905de 0x22ec1948bd89787) (w 0x28943ce88ed0d22 0x2f0c47884d71426 0xbbc33a847306de 0x2f0e45180b5024e)))) (q (q (q (w 0x2f525e4c68d11d9 0x2d409382ef1786 0xa945db41279146 0x234c5ee874b0eda) (w 0x235c24684890faa 0x2af655e88e485df 0x193c5e1c2a90a65 0x16b431d860b0c1a)) (q (w 0x2f1c55e858517ab 0x1f5460688ba97b3 0x182c16d82d517b6 0x236a5eec36f0c76) (w 0x2f6646b82ef17b2 0x129c20584430019 0x22225f1c51d0a46 0x5b25ecc8df17b2))) (q (q (w 0x2fd60058bf501e2 0x88c17b82f316f9 0x129c205812d09f2 0x2c28e852317c6) (w 0x129c578812885ef 0x2bc640e8117099a 0x19b25becbd911d9 0x2d5e310866916ae)) (q (w 0x12ac5ab8bfb11e1 0x10f42198447001a 0xbdc0b88af10a32 0x235c005811711c6) (w 0x2df446988df05de 0x4a208bc81d01d2 0x2c08b84a117fe 0x45e46b8bc711ae))))) (q (q (q (q (w 0x2f72094c3290ed5 0x22ec09488e50b22 0x222416c886f05aa 0x2df44698bc711da) (w 0x49c46f88d705de 0x2dec5ab42f79146 0x18ec0a985910943 0x13bc310863d080e)) (q (w 0x2f1c17b88f111da 0xbbc5be88d3022e 0x237c45180b511ae 0x11d44fb4117824e) (w 0x1f54171886f03be 0x22ec33d83291822 0x18ec31088f1176a 0x11f45d6415386de))) (q (q (w 0xe6402642ef86de 0xd2c0ae8b5703fa 0x133447884070c7a 0x49c1b784691426) (w 0xbbc3ea80f100ce 0x11d405a88a3022e 0x21bc574876f144a 0x54c2b185910b2e)) (q (w 0x49c46f88a311da 0x2b5445d41fd822e 0x1d3c35d81df176a 0x3a41b784d908e2) (w 0xe6616c888885ef 0x7f440e82f7176d 0x45c09388df1146 0x21bc0ef8a6883fb)))) (q (q (q (w 0x1f54072888905b2 0xdbc0fe8473091e 0x7f609388df1146 0x2a45e78239132d) (w 0x1884045819b0146 0x1f5447887b311ca 0x10a402784cd103a 0xbbc509841d0856)) (q (w 0xeac1d8894b12e6 0xa943b78a35144a 0x11ec1b6836f0ad2 0x2b7431e88ec85ef) (w 0xb8c3ea442b93b2 0x39408144ab85de 0xb8c5dc87d48ed7 0x21bc255874f0da6))) (q (q (w 0x7f4469847b05ee 0x49c46f88a3016a 0x1a4445d40b5822e 0x171c331832911da) (w 0x284c4fc867509ae 0x2f244728bd111e2 0x45c05a847506de 0x2d6451812711be)) (q (w 0x23a208bc41d09fd 0x7c455440b5816a 0x1952093c39b0a4a 0x129c4df41fd955a) (w 0x6b4185814485ef 0xc9c0bc83568957 0x265e0068bca92e7 0x2c9a4dfc00d17f1)))))) (q (q (q (q (q (w 0x238c4cb4aa98b5a 0x238c4df49978872 0x2ab625f84ac937f 0xe7e1e58575073d) (w 0x237a56ec5250a69 0x228c5748af1977a 0x2edc2b189d911d2 0x77c5db4b2791d2)) (q (w 0x23c446f85c70a96 0x18ec1b786210c46 0x23a445189d9164e 0x2c9e29388e88a97) (w 0x21bc094c1291175 0x23a444482d905aa 0x228c59388df16fb 0x2c9c31088f0964f))) (q (q (w 0x303a593c8e90c76 0x3743d9881d09de 0x1dc410586bb00b2 0x22ec0ef8ae904ee) (w 0xb6416a87d510de 0x228c478888905b6 0x152c59385630dc6 0x2df4451454b91d2)) (q (w 0x23a45938af10a96 0x2bc62c288da8a97 0x22245788bdd11d9 0x228c474854b11ca) (w 0x236a2a5c8e9178e 0xa940ec88df14f2 0x1c8437589d90416 0x9e402e83af0e56)))) (q (q (q (w 0x102447288d30f66 0x26fc4cb84330876 0x10741b6836f097e 0x2bc6347863b0ac6) (w 0x29e42b086130f69 0x82c15281d911be 0x1cac39086eb13b2 0x1ecc13c805d075e)) (q (w 0x103420488e511a6 0x26fc4cb84330876 0x1a3c20e836d06de 0x1f540d7844e964f) (w 0x22ec2df8b490b16 0x19341b182450bfa 0x2c9c1ea863f0ca2 0x18ec2b18af10a3a))) (q (q (w 0x23b4347854b1146 0x27042f9436391d2 0x15ac13c85c7054a 0x10ec47288d30f66) (w 0x16a44df89970866 0x2d4451864d095a 0x2d6474868f083a 0x9e4152805d0945)) (q (w 0x239446987b30ad6 0x26fc4cb84330876 0x237c0ef80b5097e 0x183c310862311e2) (w 0x228c47683630c16 0x11c205ac54b11d2 0x2074074832f1816 0x26fc27384e911e2))))) (q (q (q (q (w 0xdbc05a84cd0816 0x23a45db854b1146 0xd8e1cc88e8816b 0xf941f38a1111b5) (w 0x8340e088ed07d2 0x9e41d7872b0dd6 0xd8c437856b00ba 0x234c20e836d06de)) (q (w 0x1ecc22188e5087a 0x2f1c2a580b5088a 0x8d452f40b591d2 0x2aa432782290c26) (w 0x17fc3048259141e 0x21045d785ad0b0a 0x236c55e868f11c6 0x1d2c393888911da))) (q (q (w 0x12243ea88d3175a 0x23a405a8473091a 0x235a05ac8a306de 0x1c9c2b180b50902) (w 0x21bc57488de84f3 0x9e446985970afe 0x9e62b188a30eda 0x12021b1c58b11b5)) (q (w 0x237c152876f146a 0x158c45188db0ae6 0x2d446b836311a6 0x1c84310842a875f) (w 0x11ec5098b6d11e2 0xebc437858111be 0x1d2c1b188d30852 0x235c1b7856304f2)))) (q (q (q (w 0x4a446f4279816a 0x188431182e111e2 0x26fa094c48f0c76 0x101c57589e909e2) (w 0xc9c478881d0c7a 0x63c1ac831f0652 0xc5c45d867d04ee 0x22243fd88ed05aa)) (q (w 0x2d446b836d1766 0x3943a787131146 0x235c09487d505de 0x21bc4518279016a) (w 0x2f0446941298732 0x17da094c8a30252 0x153446b427984ee 0x2f4c4518129016a))) (q (q (w 0x27642a341298252 0x54c31188de86c7 0x2d446b88a30c76 0x4a4472868d0b22) (w 0x18f455088da82a7 0x19ec35a43af8d1a 0x23c2215c4d70652 0xbbc5a4842b075e)) (q (w 0x23b40a9848f0faa 0x239405a88d71146 0x23c20a9c36b0252 0x2e8c31d85cf0a52) (w 0xa9446f88db0c46 0x1db428b839910de 0x228c5e482ef0e96 0x1f54243812911ca))))))) (q (q (q (q (q (q (w 0x235c0a988d3179a 0xc5c4e140b5816a 0x18f418b8aa08253 0xa9621a860682a7) (w 0x452177c6811831 0x1364281406780ce 0x2d605a88e886d7 0x14c21ccc1d90415)) (q (w 0xebe30c85351802 0xb02227c2c71111 0x1a4c4e1448193a2 0x16b4340864c8947) (w 0x10441ce44ad8c7a 0x2c1a28bc55d0ab2 0x113c05a452989d6 0xa8e31482a2889f))) (q (q (w 0x152e31483490581 0xf045a583ef070d 0x17f61a18ad68a9b 0x1866262807b0285) (w 0x286c2e9827f0c01 0x189c2ab47b38caa 0x20763158a1e8ff7 0x21062e786270abd)) (q (w 0x19344e186410d61 0x97c019838507da 0x16b42ab85310a66 0x18ec244852514f2) (w 0x1ac62bc86990c46 0x2fc3fc89cd110d 0x228e33b8a3c90df 0x8f445dc03303a5)))) (q (q (q (w 0x184c469c5330a62 0x1a342d689c30c9a 0x236e18b87f891af 0x2c6246fc4371581) (w 0x1de2471c2291436 0x1f8c004800d0022 0x8ec12380a68ef3 0xd2c1a1840d0452)) (q (w 0x13cc31084071406 0x1c5c11448e5811e 0x1c5e1a2833f141e 0x32179c2f30255) (w 0x4f2478c433087a 0x25545d2413d8682 0x26fe1768228932f 0x2746328864d048a))) (q (q (w 0x1d4649880090ea1 0x70a179c2f302cd 0x1ab436d80eb15da 0x178a0e1c6f30dde) (w 0x218236dc2650832 0x29da377c8650cfe 0x2b844f4c6e312b6 0x158c2c8885904ee)) (q (w 0x28945d64a11836e 0x2184348883c943f 0x1e7c33a84d71362 0x2132377c6ef0d76) (w 0x2c4c07f4a3d8b1a 0x16413a8b1494ef 0x2b06164885c957b 0x412546c1f51519))))) (q (q (q (q (w 0x16b45ce4ad780b2 0x1bf43b6854495c3 0x2bb616d885c95d3 0x2172578c68f10b9) (w 0x7441c24b0785aa 0x16b429985310986 0x216442685251386 0x21142b4856b10a2)) (q (w 0x2bc42b182d91062 0x159c42c4b1390ba 0x188c5508851162b 0x122431d884d0c16) (w 0x158c16c88311626 0x2c52589c85d15e2 0x188c29988510b5a 0x122431d884d0c1a))) (q (q (w 0x2c4c15482d91062 0x2c56578885d0ac6 0x214442c8ae11099 0x2c5442285690ad6) (w 0xb644188b130552 0x2922428c85d0ac6 0x18ec3f784730306 0x219431e862117b6)) (q (w 0x1ba44ad86d113de 0x6d40db82090dc6 0x1f2416c883110a2 0x2bc4583883d15da) (w 0x216642e8ac11072 0x2f6c0b88bc50fdd 0xf2c305838913c6 0x1224224863b0792)))) (q (q (q (w 0x17c02c88450f4e 0xb644188859009e 0x1f24560883910aa 0x216642e8af115da) (w 0x217416a8a111079 0x20e457687c910b2 0x27a410449e39582 0x6dc4f1884500be)) (q (w 0x1f245608839036a 0x20c2428c85115da 0x217442c8851147a 0x2166519846c90a3) (w 0x239459d49e381ca 0x65431e815316ae 0x1fbc4328811062e 0x2fc26684d709b2))) (q (q (w 0x11f442a81b308da 0x20e407288511092 0x40c02c87a71582 0x1bfc3688a2501fe) (w 0x6dc23e80e5056e 0x1f2416a883d031e 0xb64418884d05b6 0x2b0441c88511092)) (q (w 0x23960e78a5e8f4f 0x177459d85b915a5 0x1fbc4328811062e 0x2fc26684d709b2) (w 0x3fc4268ba308da 0xadc37f86d1144a 0x188c31d847301ca 0x1f2441e818f0f4e)))))) (q (q (q (q (q (w 0x6cc0db82db05aa 0x2124560883910aa 0x162c42641b390a2 0x1b9c104805f108a) (w 0x6dc07282b70dfa 0x158c16c8831036a 0x6ce56088390366 0x6ce0d982db0f91)) (q (w 0x6d62e7862714d5 0x198a0d9c1b310b9 0x1a4442e47a789ae 0x19fc42e47c98366) (w 0x1e9e2e387a68fdf 0x6cc42886ef1091 0x2b0441c81b713de 0x20f43f7886510ba))) (q (q (w 0x15120d9c1b30f92 0xfbc1c241b79586 0x6ce0d988608ddf 0xa921b5c17b06d5) (w 0x173c5b742a58baa 0xfdc12385be8f93 0x1c7638e83948fdf 0x1942055c4b50155)) (q (w 0x6cc41a4811898e 0x20c613e8a708367 0x2a32205c40b0a45 0xa843bf48358c56) (w 0x1f262bc87c89073 0xe121e3c389078d 0x14c4264883d8066 0x1822422c6550a66)))) (q (q (q (w 0x7f2424c5b30886 0x113429041fd8986 0xc444ea484d835e 0x1714134860090a3) (w 0x113c3ea485586b6 0x1f563428c08889f 0x21420dac6810369 0x189c59748518d2a)) (q (w 0x27e311809e90bb 0x2ec2345c6210d15 0x1a040a948618c46 0x18660d5861882a7) (w 0x2baa0a8c17902a1 0xf5419d48658c7a 0x16762ce87768677 0x2a1a26dc17f09b5))) (q (q (w 0x62c55e477788ee 0x284633b8b8093d3 0x305a201c4df0805 0x15f43d94a3d8cfa) (w 0x1ece0cb8ad88afb 0xa5e14b821b0531 0xa662ad860d0abd 0x136a2adc67f10c9)) (q (w 0x161446b44db8cf6 0x219626b8a108abf 0x1eca201c4210805 0x1cc3e047b38622) (w 0x1a447548d790fe 0x12d41e6406990fe 0x131c0944a118962 0x29260088b2a8253))))) (q (q (q (q (w 0x282653f8a090fb1 0x1fbe32a87ef0295 0x7860f080510411 0x280a1bfc1b306fd) (w 0xa343044a718d06 0x2b4a53fc5b5051b 0x206c310831505de 0x133426b84d911a2)) (q (w 0xada546c8c9107e 0x23140e5886d03be 0x230c2d68b9f0a72 0x1d3c35d846106f2) (w 0x3942368747133e 0x1ec255ec8a10fa6 0x17640c68607050a 0x16d421a822901fe))) (q (q (w 0x18fc32086550e6a 0x1fe44e68b39062e 0x20fc55e84af096e 0x11b43a786d31192) (w 0x39424488c1151a 0x2284239848f0fa6 0x4b2142c5910592 0x5240a580050332)) (q (w 0x1fe2338c67103ae 0x174404f4ac1898e 0x77c26088c50e6a 0x185c30d82b7139a) (w 0x2732561cb390d1a 0x230a56cc63f0982 0x2b8618b868d1386 0x120c1648a8d1579)))) (q (q (q (w 0x230425782db0fa6 0x2e43468ae1098e 0x2bae1de85fe957b 0x18ec29888450bb2) (w 0x73c30586130452 0x1a342d68aa91542 0x2b0c15688c3062e 0x394236874f0d76)) (q (w 0x232441f8abd151a 0x228416c886d062e 0xb6c3e984830592 0x1cd457084c71182) (w 0x21163468ad91672 0x22fc54680e512b1 0x21142bc8591118a 0x21b43e988a10906))) (q (q (w 0x230416c82db0592 0x120e3468ae1098e 0x2eb21f7c3ef0ca9 0x17c1c6810112ca) (w 0x1124291484581ca 0x28ce0728a3292cb 0x13c1bc817111a9 0xf241e08521095e)) (q (w 0x2a3446084470a32 0x2eb42368389099a 0x211445f82851466 0x120c3fc80bf03be) (w 0x228407282d910da 0x11e43468a810592 0xe243584a338fa6 0x1b244aa88c3175a)))))))) (q (q (q (q (q (q (q (w 0x124c45f805f0202 0x2314311863b050a 0x20fc07284791466 0x1fe405f88a11192) (w 0xb6443687d30906 0xa163468a810592 0x120e29983ed1079 0x11ba142c2db0509)) (q (w 0x1ac61c6847f01b6 0x147428f8447092d 0x1cee314873a9467 0x150a4b3c96701fd) (w 0x3940804a81871a 0x1cbe48d872e951b 0x1c5255ec4bf0986 0x280c2eb824513a2))) (q (q (w 0x19342d9872f09ce 0x246c2948abd136a 0x282a55ec63d109e 0x11b423480db0722) (w 0x1d542724a0b8366 0xe3423744e58dda 0x5bc0c9812a8ddb 0x39c15b475582da)) (q (w 0x1a8c36280c49587 0x177433940c58366 0x15842d18a7a8d47 0x4400946c58c4e) (w 0x4e3df800d0012 0x280a205c40b0a39 0x3ac0624a7b8cfe 0x194a570c0e501ce)))) (q (q (q (w 0xcf45424aed898e 0x17dc116859c95e3 0x90c4df422d8bde 0x26e40a1814504c2) (w 0x1e4c331424382d2 0xcbc07482b884c3 0x26fe26e865c8f27 0x271a38fc71f0729)) (q (w 0x2c1e0d984dd09be 0x1932589c6830e75 0x40a58ac7b50b72 0x140a58cc0df02f2) (w 0x2593c50507ba 0x6cc35740018366 0x1aa60d986a88d5f 0x1bca356c1b30d59))) (q (q (w 0x6cc37a46f38366 0x1a9e0d986a68deb 0x2c2a4e3c1b3138d 0x6cc10c4b0b8366) (w 0x2be60d98af88433 0x79a0d9c1b30385 0x5220e1c6ad0dbe 0x14017802b025a)) (q (w 0x79e3108a7a8057 0x17da595c42904c1 0x188c4964b2f8852 0x3944b34b498c42) (w 0x250a5b6c0bf1697 0x243a5bec9150cfa 0x2df65be86790cf6 0x44004800d0f05))))) (q (q (q (q (w 0x10fc2ff4783921a 0x1abc1e64b818b66 0x127420a8778974b 0xfcc3428b8511ba) (w 0x1b6186806d131a 0x1b603686210fcd 0x1b419a87d50fb9 0x52a036c7e30f96)) (q (w 0xfba0a4c14902aa 0x18fc265415587da 0x1f621f7c64f0caa 0x52a563c7e5158e) (w 0x1c025d7c247048a 0x11e423647018376 0x91411d83689763 0x600080ec848b))) (q (q (w 0x3b60bc80df12cd 0x2ed610d82230635 0x1cc25dbc0ad0189 0x19ca398c4d5099e) (w 0xdec5d24bb98682 0x16842d3864e977b 0x14c441e85329783 0x16942d083d3178f)) (q (w 0x2f26021839c87a7 0x11825e5c5710ab1 0x1a4449c4bcd86f2 0x2f463698100979f) (w 0x1e125e9cbcf1269 0xc3444b4a219442 0x2f4c5ecc9391782 0x2f763488bc097a7)))) (q (q (q (w 0x2f624cec99d1295 0x2f7449c4be38d22 0x1c7e357871e97bb 0x14ca5fcc3891759) (w 0x169c3264bfb8382 0x22ec2984bfd8b42 0x16841108bff8a66 0x189c5c24c018b4a)) (q (w 0x1a6422685fe970b 0x168c04f8c09921a 0xa4c49a85a50b42 0x2f4c11282210522) (w 0x63c0728b4e981b 0x30342b8891a969f 0x8945e982210526 0x246c0e38532981b))) (q (q (w 0x16942d08227044a 0x16041088558838f 0x16942d189350c46 0x71c44b4c0d981a) (w 0x303e3468938838f 0x17fc23e844d1219 0x30462d085a30c5a 0x19d434c8b4f1219)) (q (w 0x1f8c6088c158c76 0xa441348c0105b6 0x232411282210526 0x2982608c91b17a6) (w 0x1074226890d09ae 0x16842d1862d0bfe 0x300416d87e3182a 0x9a40ef8c111236)))))) (q (q (q (q (q (w 0x21ec60689251192 0x2f4c11082930522 0x303c1494a61844a 0x18ec1128bd30442) (w 0x71c53088b10c4a 0x17fc257811694c3 0x24e43ac868d17fa 0x23f426b894b12aa)) (q (w 0x24942d085a3091e 0x232433d8473181a 0x135c500411797a6 0x23240c7867b08e6) (w 0x3034492856917a6 0x45c3f188fd00be 0x280660785fe822f 0x16842d18117083a))) (q (q (w 0x71c1498a6110f6 0x45e5e982250442 0x168c08b844b1401 0x88414982910b42) (w 0x30240e3822517a6 0xa4c14885a10b46 0x8945e98221038e 0x35c1604117926a)) (q (w 0x3ac2374a01863e 0xf4c48d4a618726 0x24d434385ff0896 0xa441498117127a) (w 0x8942d18221038e 0x246a08bcbd30b42 0x63c1ac41c78b0a 0xf4e2c6891a8523)))) (q (q (q (w 0x24d41e981c70525 0x45c5e982250442 0x1a1e0ef89f6822f 0x246a3bdc6f50ef5) (w 0x27de16482cd1802 0x201c089813f0141 0x6440c487e30f7e 0x58c33e89db031e)) (q (w 0x11cc48688c902ae 0x142418f835d069a 0x29ec335863b099a 0x24c411382250c42) (w 0x27dc2d181170c02 0x19342578bc105f6 0x225a09fc5a70b42 0x1e9c492415785b6))) (q (q (w 0x180449885a5013e 0x58e2d085a3022e 0x24342638be1100d 0x1b340ab87e302c6) (w 0xd5c385870d12de 0x16843268bc105f6 0x2f6446483290b4e 0x4fc49e89f71162)) (q (w 0x131c40341639272 0x1f8c0c78183121a 0x232433c816302ae 0x193409f893d17b2) (w 0x180449885a71272 0x45e2d085a3022e 0x169c31084ef0cd1 0xe3435c413f8b46))))) (q (q (q (q (w 0x16965e7811682c7 0x11b2334c9d91501 0x11f4072842b8856 0x9cc4e346b989ae) (w 0x22c416488968f4f 0x232433f893d0d72 0x24340ab87e30b4a 0x1bb208bc1170d1e)) (q (w 0x135c21545a592aa 0x45e08b89388857 0x1dde0ef80e50eed 0x45a3dfcbe31271) (w 0x135c27f43d387a6 0x45a23dc42908f6 0xd6a0e3c931038e 0x1a2409f4897966e))) (q (q (w 0x169c263864c827f 0x27ec53949318b42 0x1c963928afe93ef 0x2f724fbc38d13ed) (w 0x18bc49e866b06ba 0x168c2d381170c6a 0x63c23e89da86bb 0x19ac18f8b3f099a)) (q (w 0xd7446485a30c5e 0x12bc49e89af05f6 0x18d42d385a10c9a 0xb2418d4aff822e) (w 0x4fe09f8931069a 0x8844d78aff121a 0x19ac2d08227044a 0x45c31a862f127a)))) (q (q (q (w 0x24e41ae85a30b4e 0xd340ab87e2869b 0xd7619489f0869b 0x22c416f877710f5) (w 0x162c49288fd0596 0xd3408b891b0ae6 0x2cba4f8c1c70fc6 0x22c257fc88b0f02)) (q (w 0xc6c0c182c906ba 0x2bfc4868931100e 0x249447e85c700be 0x9dc48d85730b16) (w 0x193425783d310f6 0x89c2d382211782 0x45c31a85630b42 0x23240e387e3069a))) (q (q (w 0x55e0ab893913e2 0x24f44d7813f14d5 0x19f433c8939121a 0x8942d182211192) (w 0x18bc31a85a1044e 0x1efc0e38157022e 0x1640c6876a822f 0x45e08b8934827f)) (q (w 0x146a0abc05f0769 0x38c35741c78892 0xf742fc422181b6 0xcac19186f2844b) (w 0xd362e38548844f 0xd7634b84c71805 0xae21e9c4af0c99 0xb40a545a183b2))))))) (q (q (q (q (q (q (w 0x169e26c8b748b47 0x1512317c4231421 0x2eea126c24d04a2 0x1d4c25e42518322) (w 0xffc2fb44bd8d86 0x13bc5894545880a 0x4d609a83548c6b 0x27823a9c22f0de5)) (q (w 0x2fac496476b8d26 0x1efe48488031256 0x1f8e34984c71669 0x2a8a403c30d11b5) (w 0xfc104487b8c7a 0x131c51987ee9163 0x1972464c1ad0d2e 0x4a246dc6550cea))) (q (q (w 0xe941bf41298d26 0x2e441b4437f8036 0x54c3ea87b30cde 0x65c19e830b0d0a) (w 0x18d444f430b822e 0x221440b889d111e 0x23f600887888d0b 0x212464c3111191)) (q (w 0x125c21984490012 0x147412385b70c7e 0xc44328851f0296 0x6b434b84c706ba) (w 0x3447e490d822e 0x161c30448fd8012 0x18f4287491b8b5a 0x224444c8683124b)))) (q (q (q (w 0x24c6447889d113e 0x24d61be838b1749 0x200249cc48b0909 0x18f43408925139a) (w 0x1fa403687ea924b 0x74106406d8f9e 0x18c026493d802e 0x161c1e049f18116)) (q (w 0x1982551c48b088e 0x93c2f94aff85d2 0x1fea127c26d0416 0x9b62b885cf0a4a) (w 0x45c19b883f0681 0x23d426387fc866f 0x16b42c385388ff7 0x2b0656088c09627))) (q (q (w 0x7a22a0c5410bdd 0xe2c1c683cd0dc2 0x2cd632585368dc3 0x6d2099c13306a5) (w 0x224c44c8817067a 0xdec1c78934966f 0x280c17689c8926b 0x6e411e860d0e2a)) (q (w 0x16b42c38b130a62 0x1c5608b863d1542 0x1f1a458c03b1161 0xe410449c98e76) (w 0xe6458846f007a 0x89201ec3e10bf1 0x151424c84bd07c6 0x273c01e83cc844b))))) (q (q (q (q (w 0x228439d881a807b 0x14942e78bca87c3 0x77c2a445458c4e 0x299e17d8a669163) (w 0x12fc261852911f9 0x227c34189311132 0x14c2294c117111e 0x177453848fd8c26)) (q (w 0x15c429849318c4e 0x2cfe07382b49627 0x1abc010801b0411 0x151444c401b9586) (w 0x86448889f1126 0x221a5bac5b903a5 0x14945894b37966e 0x2244449897f1132))) (q (q (w 0xcd608b83349627 0xcca114c1170451 0x45c50d4333822e 0xc1608b83049437) (w 0xafa506c1171419 0x45c2e142bf822e 0xd0608b83408b87 0x283a181c1170605)) (q (w 0x45c5694a0f822e 0x2608b800895a7 0x23623d9c1170f65 0x45c47748d9822e) (w 0x3608b800c91df 0x1ea2008c1170021 0x45c0cf47a9822e 0x2ca608b8b28833f)))) (q (q (q (w 0x2d6a59ec1171679 0x45c38b4b5b822e 0x274608b89d08e2f 0x15f209ec1170279) (w 0x45c478457d822e 0x238e08b88e291e3 0x2922121c1170485 0x45c5dc4a49822e)) (q (w 0x45e08b87009723 0x2118c2310389 0x214a000c44f015a 0x213c433885b0a8a) (w 0x8c410341bb8376 0x214e07787368e03 0x2ee60e08269040d 0x17e25ddc0090f11))) (q (q (w 0xc943794bc184ee 0x2400887569797 0x2f3e00887368eaf 0x2f4e21e84330e71) (w 0x24008800d0ec5 0x10041ff83aa8ec7 0x440068bba97b3 0x2f8618985f097bb)) (q (w 0x1c2600480110e11 0x2f925f1cb5f15a5 0x2fae5078be58696 0x210a5fec34b0451) (w 0x5b2600c611053a 0x24e078809305e6 0x2b72179c0770069 0x345e74c038aee)))))) (q (q (q (q (q (w 0x130c3bc4bcf8012 0x23742ee85db13a2 0x283a604c62714e2 0x1f2c6044c0d8bae) (w 0x14e2604c6830c7a 0x11ba607c5890b5a 0x11242904c11871e 0x19bc36d816c982b)) (q (w 0x2b4c11486270686 0x2f9e1a58be6982f 0x283c60b85b90c9d 0x1a0c31e819d17ce) (w 0x30661a5866e982f 0x1f3a38ac6810e29 0x25cc3e74c1d947e 0x42c1e3846e92e7))) (q (q (w 0xd2c35143c781ae 0x3ac60846a38c4e 0x64c0cd87a29823 0x1fb40d287a4983f) (w 0x2f9c50741a5983e 0x307e0e58c028f4b 0x25f63418a1b12f9 0xa1e13f82870451)) (q (w 0x8a20e3c48b038d 0x1f4a19fc345067e 0x105427b406d80da 0x1cd2610c8dd14d6) (w 0x9645074c238982 0x2e043278609184b 0x18125c0c5b3087e 0xc1c50782870bae)))) (q (q (q (w 0x16cc326864f07ce 0x8f432a4c278c7a 0x295e52b87d09853 0x90a342c0df0d09) (w 0xfa41e242438236 0x30b62bb85569857 0x30be22385950c0d 0x45c35186130d89)) (q (w 0x3438446c58452 0x1d5e00687568e13 0x2c9c11083fd0799 0x3e4060850509a2) (w 0x5b207cc36f09ae 0x3bc1214b27863e 0x25fc2c486008487 0x19a618c8991122))) (q (q (w 0xdf45de40678916 0x2ec06086ae977b 0x3e00782429867 0x2f72121c1cb15b9) (w 0x147a56ec4e909da 0x8a261ac6930872 0x11a261bc33f1486 0x16b447e4c399516)) (q (w 0x232261dc50f0b12 0x3cc47548c9921a 0x160428b40f381ea 0x202c05f87e68a2f) (w 0xdd41ea85e2921b 0x17da61ec61f0ce6 0x101c44e47818f02 0x203c05f87ea987f))))) (q (q (q (q (w 0x1ffc05f87da9883 0x11b407c84689887 0x1f1a07cca250ec2 0x5aa3f6c7ed017e) (w 0x1e745394c458db6 0x2042623c46d144a 0x171c0db48118d1e 0x19745eb88929893)) (q (w 0x72452f4c4b94e6 0xb34162889a8393 0x3bc07888ea989b 0x313e2e9855881df) (w 0x17f611486450bf9 0x160c35185dd1659 0x1d2a2c1c1ed0c4e 0x2dfc5d64b2d8626))) (q (q (w 0x139420083ff080a 0x101635b8bac87ff 0x3a426c817f13cd 0x1a4c226852296ff) (w 0x18fc2768b24889b 0x3146276878c964b 0x1dac3498b251465 0x1dae0cc8945062e)) (q (w 0x25a519c4ed1869 0x24c47540978246 0x1e32049c0c901a2 0x2734405412389e2) (w 0x29da592c4af096e 0x1f9c17d8317121a 0x314e13d87c0986b 0xece201838b0765)))) (q (q (q (w 0x14ca62ac6930a1d 0x8a22c4c5ad0b12 0xca453b4c578b72 0x2334405890d0306) (w 0x1f9c17d830d062e 0xe34362892898b3 0xf02362c4cd0712 0xde41c487651482)) (q (w 0x17745b74a418da6 0x29843574c5b8b02 0x1e1a4a6c94d079a 0x16fc59d4a618e26) (w 0x17142ac4c5d8ab6 0x318613985f898bf 0xf32631c2590531 0x27e44b14c659866))) (q (q (w 0x2f443a749f98dda 0x39419482b497a3 0x31a63a186bb18cf 0x1bba635c4d713ed) (w 0xc629a85330062 0xaea377c73f12c1 0x1bca636c39303ca 0x25544a64c6f84e6)) (w 0x108c1c8846a98e3 0x5ec4f34c7389aa 0x1f5c54586ec98eb 0x63bc88d1126)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16321605477540953281576964),(4,119860593524869),(6,119860593524871),(7,549711874266461908909560070291),(8,119860593524883),(9,981897982155816976),(13,67963069564372893894241612690201296902),(16,810739200848429158),(17,544758906216522944908151144581),(20,66800826099900788803485832),(21,544759510679549850211432243333),(24,8560320698774136848533),(28,103374078517965173001846791),(30,4549852937414294849610095199145540102765690928),(50,614081131044552415654418989201),(51,68009493665100585403318407),(52,9150490364358582894632),(54,83571339952152),(58,673463562728653939856134774792),(68,7674638256168252801039),(73,41210571104068828448885010119166992533),(75,557139212270719283052967755910),(76,1540287703718494281),(79,9187550532977523703905),(85,106390195001530327132381216),(87,1932058535269662739),(88,1396220891536605206),(90,1491011),(98,19948309149407446254534660),(106,2810177),(108,1396149973036507155),(110,11437274089914821238809),(112,84628054247701536751951879),(118,3468384238360812789780),(119,1116980129031184516),(121,1116993323573371012),(124,8701470671003929588632694506594325),(139,1040433780048076967),(144,9224371956933029240979),(145,9408956492908831801503),(147,77077581330140232613699719),(148,9335137994716411764893),(153,792301272474824569175759085589),(154,792320313167227023218662678549),(157,547232367410423296172934414472),(158,77380661434355418943291554),(159,84628386437721348412481553),(164,67405731857672160349945996),(168,86441664383096057816621070),(169,9408979020804116619421),(170,1153060606586691772),(171,812120101089506725772176728089),(177,3800358077694784806937),(187,38689205310397981164560413),(207,5132046386947922168615372374401169),(210,725163654659670032),(217,51509734935509093791491108286866014212),(218,1148557009375518910),(219,316951037510582242058978181158),(221,89618654298214),(225,252559716987521837668862312452),(226,160531650748420),(227,68010268698594047796912273),(228,9335097462319832473769),(233,810742502202318980),(234,75264709141079201391853694),(235,1026915284316102788),(240,89464348038143194538647559),(241,1396172513696210991),(243,1148557009912447198),(244,10847144912193109417990),(247,16711688246),(253,819750800968704134),(254,77380587521266241387331744),(255,1035923583082487942),(268,3910984495092619116572),(272,1842008533156159492),(274,500916914047728736808634654312452399169564),(275,14905541226988472623148),(276,102266259734690),(278,61147084234343095743252869734317260866),(280,160536012824580),(289,8560329707622390735017),(290,9445800424966601416864),(294,1612345848116011055),(295,7464659628803211030386869069488136),(296,96718788372538105765634065),(304,2596462900193605457090606491222064),(310,1148550411634647238),(316,911162558709727164256689332265),(322,9335174030108285902912),(323,1085469776657326242),(326,77380144848956864553394321),(328,96718788372538105765691417),(331,1080969475564830864),(332,1071984270166769830),(337,9408965508355497320607),(338,77380661380308926490812592),(349,3246942243035348779030),(351,68009604521225754697244822),(366,4295295000),(375,9408979023553700946079),(377,59243416400319521383055493),(378,77077212143019243320033422),(379,9445746396066468855963),(385,1139516821281816738),(386,851279847053607069),(389,42374274382317557818377342878297088157),(393,3481969),(394,1148557009375109293),(398,9298023808193998979227),(409,869299742987010207),(410,1148524020670759074),(411,1148522920622260288),(412,119307280056392),(413,557135889458790364289495687303),(415,860288145685758111),(416,1148522920622260386),(422,108203546837467972772610086),(423,5152281742740121736583994464714894),(430,1139540463197888669),(433,1860043827621445670),(437,106390194929469984315007001),(440,108312969494662),(441,896305396087570564),(442,14631461010),(443,5132058759699407531524040141357188),(447,22972210321121080456060934),(450,112163609419908),(451,125358017388676),(458,12027736546106405347334),(460,10921224649951651635208),(462,113263121064070),(463,4645206652204947395214702049034374),(470,8449455562006669271173),(471,70126147096801536703266948),(473,314470925970209831183125651464),(477,227052842434582),(483,846821111985211663804112371800),(486,15053020595190753755202),(489,1153060609606910045),(491,986377388634980484),(492,119860593524899),(496,633902378470167539329960165406),(503,77380587570810235267809436),(506,9335178524913900683425),(511,784732011640022284875760833249723731629506901928453586969),(513,15237582624165078884425),(514,31435871735614796516868121),(515,1148557009912316094),(517,9445746396616225054880),(521,1720445434923065375),(533,4685909892268955197462),(536,2271892346101135253292025345753104),(550,76473450434699700238286993),(551,548888),(552,4868352776762445137906007257776264),(553,6715340009791994380304),(554,1144046262788145326),(565,316941969976567251741429727254),(573,106390195064589518612693065),(576,53174109757298990929493247835167391776),(577,71335183677961896854094021),(578,65289410566464070132859025),(589,1878052727834763290),(592,2854842514969604901899975268823228352117866655),(593,9335137994716412084412),(597,68010194790009567702106260),(598,1148557009375502556),(606,262472305979671133941301526556),(616,106390195064580722116984864),(617,106390194929469434559201311),(621,4685968444011913281567),(626,2555846082366163931527589801771038),(634,2548009),(645,9224480046622554079378),(647,9445872513900143747292),(651,616568497025439362126112407686),(659,1153058409375654104),(660,9335160485769869394016),(672,7464243680950011142627149562306599),(674,1148550411634647206),(677,9408663734191356371094),(678,71637415128356456089854150),(679,1481732660614586393),(680,89766579425510451889864712),(681,76473745654672370307825840),(682,131404995559591),(685,1148557009912176828),(687,76473745654667421699965096),(702,5192923329041194566386265514852509),(705,77077544396104293640642719),(708,9335137994716478775460),(718,4021795574921199894572),(719,13577380161132121882672),(720,1396207697866973206),(721,66498188942734347585355909),(722,1860043276859023382),(723,1540284404780687391),(725,200118431744044),(734,576530576191184927),(735,1080994217999302828),(736,1135039063399170220),(737,633901471333153050184327495884),(742,13503584176538181550126),(753,1080995317645164718),(754,1144046262788087982),(766,631406246227570903356657623197),(780,8301958157414907936913),(791,123314603042287727235702850),(794,1148557008301383839),(802,1148555905367113890),(820,1860047126223708233),(823,1153061708313116862),(824,310374907631947240924395466014091417723028),(834,6641395372868669480983),(835,314467903397406372079757353001),(837,9408965514402811355326),(846,75263934305763913476087968),(849,9408965504507206557855),(850,67103463518287554891923598),(851,1769972931565568044),(852,1787965337157812228),(853,163281637924902),(854,1823994134176776196),(855,1842008532686258180),(856,1540287702308691987),(857,1878051628054511636),(858,1544805049455853630),(859,1544791853705510950),(860,572010483352526873),(861,3547447),(862,103670111835338168452448336),(863,3350793),(864,3481873),(865,14352044320389790793794),(866,42374172863791583723208047752754307143),(867,316932297389270077608584019990),(870,3449113),(872,3514649),(873,3547417),(875,3514655),(876,3547423),(877,131957436235919),(880,17614096549203415453634293300499636230),(882,3449129),(883,3481897),(885,3547433),(886,1540287703315718166),(887,316932297389270077608181309460),(888,14794766178158820032578),(889,1819512527466643500),(890,1842030525603495980),(891,316951037621289730848450134064),(893,3137847),(896,732948758863635599490994716676),(897,887303695062114436),(898,3350845),(899,3350847),(900,981897982156013608),(905,3547457),(906,77078356138427326098120900),(907,5132068668962635908014202881851551),(908,262470492037476336092465086468),(909,3187015),(910,14462706763836066160646),(911,252563344724350999821138575364),(914,913631184310907908314039132185),(915,3481929),(916,2941257),(918,14942340130748496445506),(919,125358956986572),(920,14610298741271156064322),(921,900800198816596040),(922,981897982156210240),(923,138548264091780),(924,1144034165945630846),(925,9445881522747390484639),(927,10367646665915360477216),(930,2810153),(932,3449175),(934,2596366326361586435410575623372820),(936,1080983771162443888),(937,14905446626656816316453),(938,4503234731298638596562915014361230),(939,981897982156128310),(942,21269757543345609902387198359876403208),(944,3514721),(945,1035947774888738918),(947,316946806196354540473571155985),(949,614091105568206122361535307928),(950,3481959),(955,38387564200836032140484633),(956,981897982155882520),(957,1652879341253935148),(959,75564874335441879278280861),(960,106692426456441132325404720),(961,1008926177124515936),(964,98965845491844),(965,316946806270231605805735870502),(966,136354073264332),(967,170428664832031),(968,238048428613654),(969,1396185707164516383),(970,42540427911503349861769561325069213852),(978,42540468506031001343955463962147152022),(979,18777495598732707710884520403124232238),(980,1148541615004549255),(985,5192923314532387405344066262769809),(986,77380587633869427754893516),(991,77379738772830982207438876),(996,1148554810352263394),(1002,1148557008569901229),(1003,126457260441671),(1009,76473450434678256271859860),(1014,711654513232298005),(1015,5192923328738667914020240177209492),(1021,9335047906772287815708),(1027,1139514621720789020),(1032,9335178538108174434461),(1033,711649014467035166),(1038,9224412492627606724791),(1039,38690311993429820635922464),(1047,89464679944441726964645896),(1048,62870599741582824055120008),(1050,8781695141208258961583),(1052,75564874335441879613825181),(1054,112163609419941),(1056,9408924972660920205478),(1057,5192928284428498061084938158391454),(1058,31133086810826686249246740),(1060,77380587593332632860598448),(1062,77380144799411771630887057),(1064,1139543210634780829),(1065,9297875169613139984516),(1066,53174312725013603862557140511021826080),(1067,1080990366486749295),(1068,423386747175747606),(1070,9408961006405741690977),(1072,9224493560170953719986),(1074,4685981958111477964862),(1079,633901773896568260373860524053),(1080,71636529450430094686429320),(1085,9408979012005607678109),(1093,106389641527147772022104089),(1099,2596388618048186536244432121233440),(1105,871548175221081539510446325777),(1106,11806767457876792705056),(1112,108202919607636518030991401),(1117,887308094182588581),(1118,27808540784355812424466452),(1124,626472621581253264507772534932),(1129,71335183677961894706446504),(1130,27808540784355812424450056),(1131,1117003217700716560),(1132,77380587498732848208527522),(1133,945862663279975253389777682526),(1134,9445881522749001416894),(1135,71939277553794800009076881),(1136,111229994015636605253779504),(1137,76473265944715673285705885),(1138,9335097462319832539309),(1139,10921224649951651635236),(1141,136349240836228),(1143,869296994543485073),(1144,1013429776953188487),(1145,38690312137562053356797984),(1150,1130533264413204676),(1158,136349912072213),(1165,77380587593330982452273328),(1170,9408979020803512639516),(1176,9408979015306290380975),(1178,32039854962522750940889106),(1180,68009493660596985775947921),(1182,10920940892388331790341),(1189,1540287703919870025),(1190,465523892308116344901033766446093507379204),(1191,2892057),(1192,108313439240333),(1193,11474271148208413655060),(1194,3383639),(1195,257518127232930543143458381832),(1196,31133308239319461718728726),(1197,3383607),(1198,217896187293743957622208512008),(1199,1071984270166614182),(1200,1261038134381191188),(1201,14093884491596093202494),(1202,77379554481080115246923921),(1203,3468384220218468253716),(1204,3468316666224057696273),(1205,3246942243035348779039),(1206,129757137502334),(1207,3383679),(1208,56826191963905616159858828),(1209,792336032412912729146463281183),(1210,1540271209433194527),(1211,4722938491705273860118),(1212,4722938488404994088991),(1213,12080840793),(1214,77078356066364781036322973),(1215,15906275440),(1216,1157564209166024768),(1217,119303454654488),(1218,1148557007965921468),(1219,12080848936),(1220,3468402265406323589140),(1221,1116981224716894238),(1222,1148557007965921461),(1223,141303955308608),(1224,2892087),(1225,316951037510550711913650257952),(1226,12147957800),(1227,1860038329056550937),(1228,9408979025203304399064),(1229,17248010304),(1230,1616848897585168457),(1231,3416405),(1232,128103305773080),(1233,2892119),(1234,38689205319407381657468960),(1235,2892097),(1236,97021019827457707723063328),(1237,1253416),(1238,1531277205794488340),(1239,1153061709319864508),(1240,14093889002891697987639),(1241,9445854497302006997193),(1242,1148557008301686972),(1243,119309092462664),(1244,67101249760377172994998414),(1245,9445602263833211363488),(1246,1139548157295566941),(1247,1720445434923434075),(1248,3023207),(1249,9445872508951536042172),(1250,11474451310337933574176),(1251,262470492037476332793191841836),(1252,633902378470167534388063223832),(1253,9445872513898734166197),(1254,9445872513898734067869),(1255,123314603042287727034376258),(1256,77380587633858430155210914),(1257,8560262140434176327816),(1258,9445872508949925167261),(1259,316951037510537185169835950112),(1260,3383655),(1261,2596388618048186536244432255549472),(1262,1117024657641300033),(1263,77380661308242536426627225),(1264,9445872513899069612189),(1265,423386747175747609),(1266,77380587593332631719485609),(1267,38689205319407381657157654),(1268,316939248823444847516824272913),(1269,67102393467516392284758158),(1270,16710549528),(1271,1396185707835744294),(1272,59847953106113079178043527),(1273,628941247145531512119742349454),(1274,15532901661179784798246),(1275,38690312209626244867358793),(1276,314470925933316339186476236822),(1277,210562785673286),(1278,96718788507663686974177311),(1279,3449161),(1280,9076622340864583655447),(1281,9445881522749001547998),(1282,210560637919270),(1283,4722938491703528972326),(1284,900803498021822473),(1285,465523892308108917260798054164442099269636),(1286,76171182117838041390874820),(1287,1139514621721690274),(1288,15053020599040051101762),(1289,1540300898059354182),(1290,344405636788797412577180640848649682845841),(1291,9335097462319832735940),(1292,9335097462319832735908),(1293,1139514621251829917),(1294,2292130184724220264900957787332628),(1295,1932092623351635993),(1296,111528129662833258088038480),(1297,1062977070778040389),(1298,3514711),(1299,2810167),(1300,1860056469454905366),(1301,8523404687681248616600),(1302,38690312137562603112677408),(1303,315282212633387028),(1304,100067437764742),(1305,76473450434699699634307231),(1306,3514697),(1307,2695465),(1308,2292152472179321693123684059103240),(1309,1612420065218322470),(1310,38387564173812785780080672),(1311,98966515687445),(1312,382515932412510760466906113999153564000288),(1313,67102393593621030745907350),(1314,84628054184646193696653329),(1315,2292152472179321693110489315483668),(1316,981897982156251301),(1317,1044961022798503973),(1318,96718788372538105295929375),(1319,21269940112270350741253668589885849632),(1320,141303955308656),(1321,89464679944432381115809817),(1322,9408830389920510238877),(1323,819740904289386517),(1324,129661131472797063147208772),(1325,900805692213108757),(1326,71335072848857773487980692),(1327,9335097462319832473764),(1328,3023169),(1329,11437553313091718209561),(1330,864776896871931929),(1331,33618462934173004803643900236796527154080021610528),(1332,396355253806874646),(1333,9445881522749001547966),(1334,812122821762932697843678650385),(1335,2109588490735310590562870363340808),(1336,9408979023553500029150),(1337,14093889002892973367390),(1338,31434764849904481139367944),(1339,2596366326361660276430065990025236),(1340,1121523316177813670),(1341,9408979025203304448222),(1342,2629913),(1343,77380587593332631719485585),(1344,1612349146718330953),(1345,136904835915956),(1346,77380661420849020926410911),(1347,38387564200844279685627926),(1348,188025011970118),(1349,103669226351078687398985736),(1350,10330573028282805157896),(1351,124524082295756912652320816),(1352,37389060829265809130654960225495433358),(1353,77380587521266241387438240),(1354,136904835670196),(1355,136904835498056),(1356,1121524412534292534),(1357,77380144799411771631329440),(1358,4722938488405195218966),(1359,9076843046387410583663),(1360,9445872513900143747260),(1361,72846230253987597116801177),(1362,9076843046387410083975),(1363,7010483411371250794591),(1364,9445872508951535780027),(1365,812122821762932697843544236040),(1366,76473782476094126723580058),(1367,77380144857962415681773744),(1368,31133086810830535479574550),(1369,67102393539577835217404049),(1370,84628054328766330044620822),(1371,111527244178577625526616072),(1372,2596462900193347130604433499693073),(1373,1121528814004256822),(1374,77380661434359820882575585),(1375,9408965512753543889007),(1376,9335047902374241239068),(1377,170427993604115),(1378,188022797180950),(1379,8855337958878606925848),(1380,9445746396616224669791),(1381,9076843046387409870919),(1382,9076870068535266418886),(1383,103669226351082535891025928),(1384,1080969466973855761),(1385,633902378211913112409670434975),(1386,1396151622304055327),(1387,84628054184646193696636945),(1388,1153060607526084765),(1389,71946574860353840919886549875855400968),(1390,1013432525396541599),(1391,96718788444595699669344288),(1392,2435217931103872655364),(1393,9150490364359119806596),(1394,633901773896658352168154661036),(1395,846776247694557221),(1396,1400679964231917606),(1397,633898146676459638311846748357),(1398,9335178530961348853917),(1399,1396149973036556313),(1400,77380661420849020926435487),(1401,614076294861681134167680811156),(1402,1139542110049312935),(1403,10330573020586693566469),(1404,2150158270771006118223683948429316),(1405,1720506457886023774),(1406,77380587498732848476881044),(1407,14093889002891697954875),(1408,84628054328766330044620820),(1409,15680200863405396246536),(1410,2109588490735310581555671108583432),(1411,314468810017930061361778638892),(1412,1148557009375428796),(1413,14905446628855839596585),(1414,74357830281905344559374511),(1415,9408947493957323702462),(1416,13023977846616543993911),(1417,107764220035174),(1418,77380587633869427217891501),(1419,1139547059999326365),(1420,10330573033780765990920),(1421,227053312335894),(1422,15975276702193544249352),(1423,84930876147055783683063816),(1424,1860057023371788350),(1425,1117025213370474697),(1426,77380587633873822646280285),(1427,8191075032088662097983),(1428,633901773896662832675353378978),(1429,21270224078386015904499766872292966448),(1430,3023191),(1431,911162558709727164257830248496),(1432,2941239),(1433,1945625416291958846),(1434,76473007717346079250292900),(1435,77078355863643419344109598),(1436,9335174030109158318237),(1437,1148557009912430780),(1438,1085473625552068770),(1439,170428463505427),(1440,2596388618048038926244901134958600),(1441,846779546430898324),(1442,130568711321762567809531936),(1443,609136625549358428175966994566),(1444,136905774579814),(1445,3468384232863321759764),(1446,70126110225837986101665990),(1447,38690312137547757490929689),(1448,1860020734655774742),(1449,1135039056150536257),(1450,1135039060378656865),(1451,633902378359608698477062373582),(1452,633901773896397117542921642038),(1453,42540468488705584999613937695572877457),(1454,72845455265533977341075596),(1455,77380661420849022000029855),(1456,1148554810352271576),(1457,68915708509049479213768845),(1458,9224480046622755741874),(1459,11474343210751126437896),(1460,1396151622303997974),(1461,1396151622303997977),(1462,3468384232863321792537),(1463,9408961004756541432034),(1464,122608969900183),(1465,981886983952621719),(1466,76473302878739515617616004),(1467,515044718053547161499015979150),(1468,77379554490087314904653984),(1469,77379554463060768935116959),(1470,1144046261780881473),(1471,38689205310397981835845663),(1472,5192923331761462132455273691259042),(1473,77380144830940816776732848),(1474,9408979019154983493822),(1475,1860043277463175241),(1476,21269940112270350741253668588879085585),(1477,115457138711699237825658942),(1478,2596462900193347171148377971425312),(1479,21269940117222110898395189689482346528),(1480,631424986976139917556459077794),(1481,9076843046387611410567),(1482,8892375604550803300525),(1483,9335119980314076512296),(1484,106390194929467784755159071),(1485,1148554810352140489),(1486,1062977070912282788),(1487,1121526065091354820),(1488,1724939137402593318),(1489,1121527164602982497),(1490,262470492037476332790507159556),(1491,227055057289238),(1492,77380144848956865694474416),(1493,77380144799411771631280288),(1494,1540279455770402841),(1495,8744747577974843482260),(1496,188022796787734),(1497,436886549196644374),(1498,864795044384989340),(1499,19948309149408545967489028),(1500,10921269719486788083750),(1501,8043708269822869651590),(1502,262470492037462823644113813510),(1503,84628386437726844896854036),(1504,911162558709718157057434591273),(1505,8707908163813707849909),(1506,315282212633419801),(1507,8707908163813707972808),(1508,113263121064073),(1509,122105418783589787358388268),(1510,1531332181376040980),(1511,138553096519884),(1512,12654862765077332918280),(1513,9371959419221405409406),(1514,633901773859769369819923284149),(1515,1121523316177100897),(1516,99135754559057272326660164),(1517,9335178538108174377117),(1518,119860593524916),(1519,1585336894332870685),(1520,128453091209504457738747952),(1521,5192928283521803781958850932129951),(1522,9445881516150320652447),(1523,77380661294709194334920854),(1524,76473450434700800018350225),(1525,5192928284428313593642551459725471),(1526,1153058409979633880),(1527,74357719601440902302261449),(1528,9408884439714182586569),(1529,9445881521099398504670),(1530,4564091872092536202133049573490823),(1531,68010268698602297288630432),(1532,1540340479873703961),(1533,1062977070778040357),(1534,9408699767386824523935),(1535,71335183677961894102401192),(1536,5192928284427612482255913385091230),(1537,1040457421158686884),(1538,1153058409308528856),(1539,9445881516149314142367),(1540,631425893117043759524246388760),(1541,188570405363734),(1542,77078356138432821441503394),(1543,9335137994714465509540),(1544,1540279455971729415),(1545,77379554490089514531545245),(1546,77379554490087314501664913),(1547,347130055963069280121784811324150834733206),(1548,9445881514501053210783),(1549,9408979025201894645919),(1550,98966516727829),(1551,1040457421158785193),(1552,633902378470275643323538981022),(1553,76472712479359561232523328),(1554,9335128965523971645602),(1555,633902378470253114877558464674),(1556,9445872506202152607909),(1557,71637415024765417651994760),(1558,74357719596936203163189417),(1559,77380144857960215047700649),(1560,9445804921418463649904),(1561,1842008533156143110),(1562,344406965225682652745286046716645878267926),(1563,4503148070659668846165739286274198),(1564,31435539694223120019259400),(1565,77380587593330983257538729),(1566,347129557624292554592411806440089823068306),(1567,1148554809076859060),(1568,1144000077460652053),(1569,1008892088639291413),(1570,594283460661206683532781674650),(1571,38690312209626244867358742),(1572,316951037621262706501235490854),(1573,7748497031952146798659384321515614),(1574,1499305),(1575,74357830281905344559308966),(1576,9150598493086273863839),(1577,1116971880008917041),(1578,9335178533710396661980),(1579,9335119980315284979874),(1580,42041865872275714446446072066610749462),(1581,9408961000907847622825),(1582,77078356174462170833584300),(1583,9076843046387410321519),(1584,911162558709718157057434591277),(1585,8560329690578685386918),(1586,262470492037476332790977044486),(1587,1396185707835744281),(1588,1535797296284229657),(1589,38690312209626245068685385),(1590,3800425630039927865351),(1591,122105677222655503525879854),(1592,562164084513662868524632154956715679432708),(1593,316946806011927640380197306390),(1594,316941969976585270535368417302),(1595,569512871003551947192092770312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3c5de86bb01b1 0x36607286ed18da 0xe740f684550aad 0xd6263cc6230a2e) (w 0x62c13d85f914c2 0x298620e84490f5a 0x205c345c33d0d15 0x31d626c8c7498f7)) (q (w 0x2a0263ec58d1121 0x221a540c89310ae 0x31fe44280e50856 0x30ba640cc33139d) (w 0xa1c114878d0bb2 0x1954320863f0b66 0x111c4f2885f0ca2 0x1daa2cac6930b2a))) (q (q (w 0x10ec04249e5898e 0x320e16c891e985f 0x153e1c5854f17b1 0x9ec39fc73f0205) (w 0x17146164bd980b6 0x1bb42f783891252 0x289420e83ab185b 0x66428d87270626)) (q (w 0x133437e86ff0b52 0x25dc15a8aed1056 0x184430b861b12f2 0x24fc4da82ad128e) (w 0x243422d87e3062e 0x1f9c07284790172 0x12bc1d084970396 0xc42d18384990b)))) (q (q (q (w 0x14941218445062e 0x1f0428d880b0aee 0x16c0b881831252 0x289408089610dda) (w 0x133415a86ff0da2 0x72c3f380e508f2 0xe8424b8911128a 0xc5c40545a3895e)) (q (w 0x2d2c4a38183136a 0x12bc64285a312ee 0x25143f380e508f2 0x30b45d64c859222) (w 0x146c1898a25083a 0x1bf437f85a90332 0xad4576882b099a 0x185c30d897912ee))) (q (q (w 0x26d415689470c22 0x1f8c18b84c7127e 0x39423c80b9121a 0xe8424b81cb0fce) (w 0x4041d28bac8fc7 0x1b445128461185b 0xad437c86ff133e 0x39423c8c850fc6)) (q (w 0x1f8e48889450fce 0x189c40581631251 0x1a0c277866d13c2 0xc9c4a3882b0c7a) (w 0x1f9c3f1831f0652 0x25420b1c911128a 0x7ac10a814b04fa 0x20ac47580690332))))) (q (q (q (q (w 0x14d44bc82290706 0xa7414f894714be 0x131c15689b50c36 0x80405c890d062e) (w 0x72c3f3847910be 0x48403241eb8b1e 0x155c224878d0c16 0x24a43e088df0a4a)) (q (w 0x9a413d85c50712 0x8942f78bad12c6 0x1aec1898a250f3e 0xf7415a86fd0dfe) (w 0x20ac25e83db07c6 0x24fc4a3897909be 0x4bc18b84a3136a 0x24444a280e508f2))) (q (q (w 0x126426684af0b1e 0x9f61378358842b 0x128c38886f5127e 0xf3436882fd05fe) (w 0x3fc53b8c350802 0x202c0c18bc50976 0x39423c8499042a 0x58c48081eb0fce)) (q (w 0x85625789451222 0x1f8e0728c0b1761 0x258c1bc82431251 0x1aec4cf879f08c2) (w 0x24fc4a382b50df2 0xc5c26384a3136a 0xad2121c0e508f2 0x25460c184a392a6)))) (q (q (q (w 0x1f8c10a82431016 0x1f9c072847903d6 0x24042c78911128a 0x12ec1ff421582c6) (w 0x16a45b688bd0932 0x14cc0c1893f06f2 0x202c48685890a6a 0x13bc33689e10c1a)) (q (w 0x251c415863d0d06 0x85418f8329064e 0x24440b189010b1e 0x72c3f380e508f2) (w 0x189c54f4163928a 0x24a411685770a4a 0xe241c6838b0626 0x11745df8a2f0d9e))) (q (q (w 0x12c4584893f0852 0x63c4a284af096a 0x39423c842b128e 0xad44c8888a842b) (w 0x251c4868153127e 0x1f9c07284790856 0x117658d86c887ff 0x8541ff8953977e)) (q (w 0x58c0c780e5186a 0x8563f38479128a 0x256c18985410571 0x2efc51786c90d9e) (w 0x160c4948c6d1866 0x16a42dc893f0bfa 0x28443298b091016 0x217c25784b709fa)))))) (q (q (q (q (q (w 0x18f40c780e508f2 0x136441584d5099a 0x107403483c887ff 0x2eb428383830712) (w 0xa7c3a787650a6a 0x80415687910c36 0x163c0c781cb01ca 0x1a405c895280d3)) (q (w 0x85448087e307fe 0x12540c78945186a 0x58c215894709f6 0x1a63f380e508f2) (w 0x1e3427985e10ce5 0x856308861d14aa 0x2e451786c51695 0x17f41118215055a))) (q (q (w 0xc5c32985b90b6e 0x217c25784b71016 0xffe31e81cb08f2 0xc4c3568c6f165d) (w 0x19cc3af80530b8a 0x184444584290eba 0x54c156893f08be 0x243405d80c1062e)) (q (w 0x10ac4a3863d0172 0x39423c89e7099a 0x2d1222fc7e7031e 0x28bc45e86d30746) (w 0x72c1ff845f177e 0x11e42158947031e 0x271a1ffc7e701ca 0x100427e831318c2)))) (q (q (q (w 0x2efc5178b4b0d9e 0x17f410a82ad0172 0x194c2d485b90b6e 0x202c4928317127e) (w 0x12bc25b84b50962 0x63c072847910be 0x192410a445f8c7a 0x286452f85330bfa)) (q (w 0xab4308861b11ba 0x217c05c890d062e 0x290445e44fd8c7a 0x133427e8bbf145e) (w 0x24042c7845f13ce 0xc9c192882b07fe 0x251c034831f0642 0x13ec215818f092a))) (q (q (w 0x320c0e5894502c6 0x22d43f3847901ca 0x2d416882d9119a 0x1a610089ab189a) (w 0x58e608838f1515 0x30cc1e6838b12ad 0x2c7c081416382c6 0x117e034889087ff)) (q (w 0x227c40b84ef187d 0x150618f8329064e 0x18ea2c1c95517f1 0x317a30ec6210d12) (w 0x31e43c285ef03e2 0x10ec2928a351132 0x1eb463b83b517d2 0xe842c6818b01fa))))) (q (q (q (q (w 0x2b320f8c68f0a3e 0xe243eb86c58b8a 0x1c9c18983ab0bde 0x2fa444c82b50dfa) (w 0x7c41ff805b0f5a 0x205c0cc851d0c62 0x3944bd865712f2 0x1a3c2c682df110e)) (q (w 0x1f3c60e83a11136 0x286a0f8c2011356 0x26d42038a7b04c6 0xf740f8889f0c42) (w 0x12642a784bd07c6 0x12bc4478837099a 0x25ec44d845f113a 0x307462680b5110a))) (q (q (w 0x26ac03487cf017e 0x205a2a7c45b0402 0xbec50d89731836 0x265c44f870b136a) (w 0x20dc60e854f12ee 0x2274257888f01ca 0x25ec44d82df110e 0x313444289ab0f9e)) (q (w 0xad22a7c0690402 0xe24362475d81ca 0xc4c1d585ef1502 0x1d7437e87270eda) (w 0x10741f18be91132 0x147c25e87ad0c62 0x5c40c1818b0a3a 0x25ec44e868f095e)))) (q (q (q (w 0x226c44789ab0f9e 0x128c26f8499099a 0x26ac3e780e512f6 0x98c4e8449988b2) (w 0x188431e840714f6 0x20dc2668499113e 0x223c44e868f095e 0x306c56944999136)) (q (w 0x205c31085b909de 0x25dc076889f12da 0x39441b854f0932 0x163444e868f095e) (w 0x25ec16f888708be 0x2d444289ab0f9e 0x226c4478201189a 0x298428c449980d2))) (q (q (w 0x193426688990b52 0x227c305897718aa 0x2234244861d0c76 0x1a3c25780e50932) (w 0x221c22f858d113a 0x26ac3e7897b05be 0x223c1008c4d110a 0x2a1224cc0691136)) (q (w 0x227c40b86210c7a 0x126418f8329064e 0x3134442889d0d1e 0x226c44782df110e) (w 0x7341c2449980d2 0x184c298853307ca 0x2b3a251c58d0c9a 0x24d45de8bad00a6))))))) (q (q (q (q (q (q (w 0x107425185a903e2 0x2ec26381990a3e 0xe8422f80b5183a 0x25e440b84dd09be) (w 0x1f3c0728977099a 0x26ac4bd8c4d110a 0x223c44e868f0402 0x1d72029c0691136)) (q (w 0x7c623087430d76 0x29e437f8389143d 0x149429a820f056a 0x2d41bc80d91126) (w 0x137c44d845f0b1a 0x1f3c072897709ba 0x26ac4bd8c4d110a 0x14c0f880690402))) (q (q (w 0x8044d587cf12f6 0x12640348c4d110a 0xe2453c87d680a7 0x255415c8bad03b2) (w 0x3943a1873d0d76 0x2554376802081b3 0x864ae86c903b2 0x2c620f8c18b17b1)) (q (w 0x205c02d8bd90042 0x5c40d581990f5a 0x2243d6402181ca 0x25a40a88269009e) (w 0x5e436c83591632 0x205c3a7870b0d92 0x13bc2868bb1132e 0x25f202dc0e5099a)))) (q (q (q (w 0x237453884c704c6 0x3074010805b113a 0x26ac3e7897b106e 0x188416f88870402) (w 0x163444f861d0d12 0x289461640219136 0x118415a86ff0da2 0xe8402980d90042)) (q (w 0x1f3c072897b1136 0x313444282011356 0x126422f8069111e 0x14e2638c128043) (w 0x14c3fa8a3f12a1 0x205c266889d0d1e 0x187444f897912ee 0x25ec010888d0912))) (q (q (w 0x8044d587cf01ca 0xb7c4438c4d110a 0x226c22f858d111e 0x2214447854100d2) (w 0x226c16f8887189a 0x31f431d402180d2 0x227c310889d0cfe 0x221c010805b8856)) (q (w 0x1f3c072897b05be 0x313444282011356 0x16a044c0691136 0x13ec1d0849301ca) (w 0x25ec16f88870042 0x221410089ab0f9e 0x16e034889b189a 0x2eb44a6803f0385))))) (q (q (q (q (w 0x1c2c4ad89550572 0xd5c12580bb0182 0x194417d8a1b14ee 0x22743fa86370c7a) (w 0x12dc25a84b10112 0x63c41b80b5095e 0x221c010842b113e 0x3944bd889b05be)) (q (w 0x221410089ab0f9e 0x50201fc069189a 0x1cc0ca80a102ba 0x91c44c8b890f5a) (w 0x2cec2d485b50476 0x20dc05c8c1d1436 0x254c1a587cf031e 0x19fc203834b15a6))) (q (q (w 0x279c40b84cd113a 0x63c41b803f18ea 0x84215889f0c42 0x3944bd82df110e) (w 0x221410089ab0f9e 0x16c446889b189a 0x1e9c1ad403f80d2 0x2264449871318e6)) (q (w 0x2ec417785dd0e9e 0x194426682fb1436 0x19fc31e840714d6 0x12d4258889d0fea) (w 0x63c41b84af096e 0x133461f405b8c42 0xc9440b805b13ce 0xfc18f8321064e)))) (q (q (q (w 0x84215818f113e 0x25ec16f80e5110e 0x1a444d88850f9e 0x80462680b51356) (w 0xb6416288b48043 0x1a62d286c8807f 0x251418b84c70b29 0x176c3138a7080e7)) (q (w 0x14942bb80308113 0x286480838d1252 0x3662eb827f155d 0x5462d783810a71) (w 0x6ac27189690f81 0x1dac205882b02e2 0x2b6426389d50f1a 0x24044a287e7062e))) (q (q (w 0x14942c4415d892e 0x247c1c681cb1252 0x202c4868183145e 0x19d433c893f02ba) (w 0x25143f380e51222 0xa74114415d9202 0x15dc5078a5f055a 0x24a405089310a4a)) (q (w 0x247c266838d0396 0x24340c18b4b145e 0x251c31e89e11016 0x217c33a890102ba) (w 0x25143f384791222 0x57622e89608143 0x202c48681c38306 0xca433c893f00e6)))))) (q (q (q (q (q (w 0x2843f380e51222 0x83e5078aa080e7 0x237206cc63d01b2 0xde418f85350c1a) (w 0x60c48688bd056a 0x1392125c7e71016 0x92c25984bb16d6 0x1b240e5858f12b6)) (q (w 0x258448f84cd0802 0x24340c18b4b145e 0x251c31e89e11016 0x3944a280a100e6) (w 0xb443f388cd08f2 0x19d410089111356 0xfc15780b50042 0x48e27981228143))) (q (q (w 0x303c40583791765 0x39448f81cb02a6 0x24fc4a382d70fce 0x2844a2867d0cf6) (w 0x233201fc021007e 0x162201fc03f05a2 0x302c37640a18396 0xfe16c803e8497)) (q (w 0x100626684d918f5 0xe1222fc03f1139 0x162410981cd1092 0x92c4498b130a4a) (w 0x179c33a888d1122 0x1f3c072897b0b26 0x221419482011356 0x224224cc89b059a)))) (q (q (q (w 0x84c5d444e5807e 0x183427285ad0b12 0x19d424c84890c76 0xfc22f889b0b26) (w 0x188429444998042 0x179c27d8499113e 0x126601f845f1136 0x286c14385d71861)) (q (w 0xa1e2f388370612 0x2db41bc84cd0e29 0x2a8414387f51766 0x18f45b084931122) (w 0x223c33d818f113e 0x1f3c4bd80e50932 0x8433a82011356 0x117c16688850b26))) (q (q (w 0x221a143c03f1136 0x226c143830985be 0xc7c1254287807e 0xc9c1254499880e) (w 0x227c24c84ef102e 0x122444684730cf2 0x1266072867d111e 0x139625f84c317b9)) (q (w 0x1fd4266818316d9 0x26d44e88a1b11ba 0x2dbc62d85db09ca 0x1f3c24c88930a4a) (w 0x18f430e89ab08e6 0x19f444f888f0c42 0x221441b82010cf2 0x226c33a858d059a))))) (q (q (q (q (w 0xa1c44c88910612 0x8401f889b08be 0xfe07888528043 0x2ef2078c11b11d5) (w 0x2a9c234428789be 0x117e0ec82b68613 0x252a24cc4d901d9 0x290a2a0c4290d7a)) (q (w 0xd14160454f8686 0x164e273878c8aef 0x3fa2cac4891755 0x289c3c745ef82f2) (w 0x13bc25046bd92ea 0x1b1624481990943 0x2e9228bc6230a2d 0x2d5a3aec3930722))) (q (q (w 0x289c236476b881a 0x13643f1c78f0f4f 0x64413d83589093 0x2126074884890a7) (w 0x2e2a093c58f024d 0x11b245ec38d13f6 0x26a442949259816 0x1412429c42f0322)) (q (w 0x135c488494d939e 0x2546466899b0d2e 0x24024a9c6ad044d 0xe2420e83a70792) (w 0x4145448505009e 0x267c36989550eb6 0x13ec24a87430e7a 0x130c3c6495781ee)))) (q (q (q (w 0x12fc3c64969897e 0x260c549851d16f6 0xe4c53449739202 0xe742b0497583ca) (w 0x24044c18a9293f7 0x13a43c64a1f9222 0xc845e54a2796f6 0x17741a58a6a9483)) (q (w 0x131c4be4a438c4e 0x1f9c0ce897292fb 0x184c2c449739222 0x287c513458998aa) (w 0x674480898312e6 0x26ba4b9c9110fce 0x286c1148a278b72 0x3b252acbe70a9e))) (q (q (w 0x110c5244a6189c6 0x1e5461d863f0872 0x19322c4cc550b12 0x1e562db838111fa) (w 0x9ec3c081911145 0x1234290427b885e 0x2e9c36480fe8f03 0x17ba47ec0e30726)) (q (w 0x134c3ae45ef81be 0x1d5a269c4690156 0x274253bc4f109e6 0x23746048931097e) (w 0x31aa545c7cb0c7a 0x13246114a9f8cee 0x27e57d809e954f 0x2a82557c0eb12e9)))))))) (q (q (q (q (q (q (q (w 0x116c27f4acd8c16 0x2c4e1888810959f 0x2c7e0ee838f14d1 0x155c0ec838914d1) (w 0x123c31d4b458ab2 0xd3a5b5c6230afe 0x2e262ef84150832 0x2e2e13289f314f1)) (q (w 0x2e9e22a825f04c6 0x245a02ec05d1555 0x19aa555c5790b0a 0x1fc418183350bba) (w 0x18f418783111006 0x19ac20a88dc9753 0xbc430f4bab8c7a 0x8a424e849f0cda))) (q (q (w 0x156c32885b90e6a 0x188431e883f135e 0xb8416a87ce9797 0x223c54f889897b3) (w 0x26744584a9f9126 0x19ac46e85c5099a 0x221a4cec38d0c7a 0x2f645f3c7d305b6)) (q (w 0x25e6197897897b3 0x29e25d3cb89174d 0x2fa622a839d04be 0x2bba522c18d1489) (w 0x67c1b48817063e 0x112c2a985d30606 0x1b4c52287ad051e 0x394236874f0d76)))) (q (q (q (w 0x135c3488837110a 0x5ec4b345538afe 0xa2c3044aef81be 0x14c429983bd1176) (w 0x15fc34885ad0a4a 0x21a42a98bd88517 0x23622a9c8990042 0xa04144864115ca)) (q (w 0x2242144c36911de 0x11b4512879d1896 0x154c33b888501ca 0x2f6416a82cb09ae) (w 0x1b4c52287ac8aa7 0x11b43fa874f0352 0x5c444280e516da 0xb2c43485530353))) (q (q (w 0x135c5ec802105aa 0x2b9633b88988aa7 0x124c31d82d51505 0x1a445ec80f70aa6) (w 0x63456b455389f6 0x124c22586089507 0x253c5414bf98c76 0x228e0c688a3129f)) (q (w 0x302607281df10b1 0x135c16a8893110a 0x303e16a88689817 0x842a982cb1816) (w 0x130c41e455397b2 0x16b42af8b9f0a66 0x11b2611c5251827 0x76453c4c2d97a2))))) (q (q (q (q (w 0x15fc4d94c318712 0x1bb65e886ec986b 0x30b25e8c4bf0e11 0x2ef261dc0df09c6) (w 0xb544474c3f86da 0x18ec16a8a94989b 0x31563488c4d0912 0x2ebc11489bb189d)) (q (w 0xd7430986410fde 0xc4440884c7035a 0xb5431c8837147e 0x1fba627c0b90d22) (w 0x28fc18884c7035a 0x313c31d82d50af2 0xda2627c0b90d22 0x26ec2ac825904c6))) (q (q (w 0xd7432085b90452 0x28fc1888811035a 0x15cc29282d5106e 0xae2627c691189e) (w 0x7640238045164e 0x11bc1c48a79168e 0x1b240d1895b12aa 0x30b40808817099a)) (q (w 0x17c2b985251876 0x2214446889101ca 0xd72593cc4f05aa 0x223451f877712fe) (w 0x313e16a8893110a 0x224c44288451119 0x313e62782d5108b 0x303c62a8c4d164e)))) (q (q (q (w 0x2f6401085530596 0x14cc18788ba8aa7 0x302a187caa10a62 0x154c5ec86250c46) (w 0x259a45dc021181e 0x302e06f84e302e6 0x2b745bd84e50d39 0x68c24486911526)) (q (w 0x1a7616a88908347 0x3156271832f1249 0x39416a81a3102e 0x317e16a88928347) (w 0x188c62681a3189d 0xb5444241a38c4a 0x154c3128bd90346 0x68e0108c0f1176))) (q (q (w 0x227a2a9c4d915dd 0x2bbe31e88bb85aa 0x205c2f3833d0511 0x21c2144c837166e) (w 0xd7c19a804f083a 0x5ec61081030a02 0x29143d68289029a 0x1d3c4aa86d30eb2)) (q (w 0x28fc0d4846d0982 0xb5444f8401106e 0x193c07282af09f6 0x2bbc3488651095e) (w 0xc3451f417b8a76 0x2eac5ee41a98622 0x20dc51f83350982 0xfcc2dc82d5113e)))))) (q (q (q (q (q (w 0x2bbc34886510c9e 0x12745ee41a98352 0xcd446e8bab0513 0x20dc2ad89850faa) (w 0xd7e34882d5113e 0x2bbc0c284011695 0xc4418687f5113e 0x2f6434e81a906be)) (q (w 0x22ea280c1ef0346 0x68c28088718c42 0x5cc2668b6c8a03 0xcd440b87f511ba) (w 0x223c41b8af11626 0xb54577c63d0d22 0x2f6434e88bb0faa 0x21c40f785010346))) (q (q (w 0x286c5e541a38346 0x14945d185db0bba 0x162c4d94501907e 0x19dc57d8ba290e3) (w 0x22ee26b82851196 0x1fbc0eb81990055 0x2eb2015c6550482 0x7641c482090e8a)) (q (w 0x23142ef85590aae 0x22fc39a805f0eee 0xac438852d0b6e 0x90411482c91142) (w 0x195430986410382 0x230456089e115fa 0x232c41f802110da 0x2b6440380b9050a)))) (q (q (q (w 0x221c5ec80bf0ff2 0x22ec462402b8346 0x3e43ce88c314e6 0x2f64015867709ae) (w 0x68c44382851196 0x19745eb88c48057 0x11b4512879d14e6 0x29e23f7c67709ae)) (q (w 0xe24450845f88be 0x256c4aa846f0592 0x40437686c9118a 0x230443888bf00be) (w 0x2f6401588c30fde 0xa14465802110da 0x2282015c1a3110e 0x26ce07288bb8592))) (q (q (w 0x68c4438bd90056 0x1db451d8a7a8057 0x77c49286fd099a 0x231419b88a1056a) (w 0xc7c46185010b72 0x201c55389af1756 0x2f6405f886f0ff2 0x18f4443802110da)) (q (w 0xcde0d1802b11a2 0x14062ed8a0f1795 0x20fc2928ba31486 0xf842798aa68edb) (w 0x206c4b38c0914ca 0x289c56943e18aa6 0x201e46e834b141e 0x259c1f089cd14c9))))) (q (q (q (q (w 0x1db44628807099a 0xcdc2a988c31036 0x20fc010886d17b2 0xac468863d110e) (w 0x24c428043378346 0x2314266852514e2 0x22fc02f86ed185a 0x1fe405f88c310e2)) (q (w 0x2f6419b88c113c2 0x221c41f802110da 0x68c01588d10c7a 0x68c4438bd91366) (w 0x1442118af88057 0x40c28280ab09a2 0x1d643a786d30182 0xcde26b846d12aa))) (q (q (w 0xa1446587ef1185 0x26040d1888707c3 0x2f644d9802b131e 0x2162015c1a3110e) (w 0x77c31088d109ae 0x844368623118a 0xac31288a101ca 0x2c0a268cbd90346)) (q (w 0x1ec4367805915a2 0x14060b881a101fe 0x1cd427482f71559 0x12242808b7b1526) (w 0x2fc60588bf1036 0x278446587f90eee 0x26044608887050a 0x22840ef80e509a2)))) (q (q (q (w 0x188c31288d1118a 0xac305860f0c42 0x845ec81a310da 0x231c16a88948057) (w 0x174414c402b8056 0x1041c383c48347 0x2b9462542f78006 0x18ec249828b1132)) (q (w 0x28943ce82df09f6 0x135c0f780e508da 0x1a4416a82e10f9e 0x22640cf88168517) (w 0x224c0ef856714c6 0x20dc51f83110516 0x1b4c52287ad0d76 0x39426b846d0e9e))) (q (q (w 0xb7c434889103de 0x13ec31d84930f9e 0x158c34882d505c2 0x30b41018858833f) (w 0x21a40f780e5033e 0xb7c16a84d70f9e 0x5ea0cfc02b05c2 0x21a405f81a91752)) (q (w 0x224c0f7889f05be 0x1a720bdc69105aa 0x2d2c0c28ba906be 0x18f420081ef02f6) (w 0x5ee34882d5113e 0x22644bf828f17f1 0x29143d6817b0ace 0x1004236874f0da6))))))) (q (q (q (q (q (q (w 0x227c0f7863d01ca 0xb840cf806d10d2 0x158c34882d505be 0x2f9c036c4fb0056) (w 0x67e3bf822882f7 0x2e2a0d4c415186d 0x6a422a428b83ea 0xf820d4c33f0516)) (q (w 0x1b40bd888701ca 0x5ee03688871176 0x17745e58a0f110d 0x230c2928ba30bb6) (w 0xb64443428b907e 0x232c1428886851f 0x2314147886d0ace 0x5ec4c788d10516))) (q (q (w 0x1f92036c02b00da 0xe842b587dd1846 0x260c3ed82dd0fbe 0x1224453417b8ac6) (w 0x1224593428b9152 0x5ec44788691126 0xb8416f82d50c76 0x158c03689810596)) (q (w 0x122444642cb8056 0x21a42b4888f0623 0xb7c16a863b0596 0xac2b1806d1302) (w 0x22443ea8aee8597 0x18ec0bd889f03de 0x260417082df05aa 0xb2c015856300da)))) (q (q (q (w 0x21a42b3852882f7 0xb5416f82cb02f6 0x304a0bdc02b00da 0x8042b588cb050a) (w 0x7be29288bf0ac6 0x7bc147c28f10d9 0x18ec46084891186 0xac03689810ac6)) (q (w 0x15a414741ef82f6 0x122445f81ef118a 0x260431d817b1182 0x1b6015856300da) (w 0xc3a0bdc62318bd 0x159c448889912fe 0x1a44306860b0ac6 0x21a416f82d502f6))) (q (q (w 0x311a0bdc2d505be 0xaa0f7c4d70cee 0x74a0bdc06d02f6 0x14c42998383047a) (w 0x232c45f85ad1542 0xb8c16d85670ad2 0x182c2b1862d05ba 0x231446187d30c1a)) (q (w 0x1b40bd802b0c46 0xb9414288ca8597 0xac14782010ace 0xb2c07b8623118a) (w 0xae036862502f6 0x1e32036c5d10bfd 0x26141f9817b893a 0x2eac2ee8303135e))))) (q (q (q (q (w 0x1f5419a88dd170a 0x21445e3428590be 0xa3e29285ad0ae2 0x3152165c26513e5) (w 0xe8c11642dd81d2 0x11bc32d865909be 0x8b61bd82b508da 0xb7e07581dd10b1)) (q (w 0x1f9c181c2d31135 0x12dc405430f8056 0xa163138284866b 0x14d216ec2dd1055) (w 0x247a1afc53116ea 0x14d21c3c947050a 0x19721d1c38303a2 0x1d643ce84ff0bd2))) (q (q (w 0x15721f0c955144a 0x5541c24401808e 0x16b4299853103a2 0x15ac48f893f0a4a) (w 0x21fa20ac3a10ac6 0x14062b584d185a2 0xe0452484350c11 0x14cc298863f167a)) (q (w 0x16b45508aa90c26 0x183e2ee85588bd3 0x7361c181cd1805 0x159c49f85e9123d) (w 0x20aa316c56310be 0xac44d465992e6 0x1a76186889a8d23 0xcda39ac2591069)))) (q (q (q (w 0x5c40d689110cee 0x3dc48688e91266 0x135c33b8976835b 0x135c271898a8edb) (w 0x1f023bfc1711696 0xcdc415818d0f66 0x23a4499867712f2 0xb0c45a80e510be)) (q (w 0x2120c6c0f7121a 0x19042db814b11de 0x24444f0835d098e 0x2e442f8369031a) (w 0x3940d680f7121a 0x2d1a3d8c2c3116a 0x13e409683970016 0x2324255860b0c82))) (q (q (w 0x1db448889e1098e 0x2b643d8831f0666 0x80407b80b9121a 0xb0c45a80e50cae) (w 0x239442f85e9127e 0x202a096c5750a4a 0x20ac0c287c10f66 0x135c2a98b4b1146)) (q (w 0x12ae16188b510be 0x26ec12c83970531 0x131c2db88d90f1a 0x15d442f8ad906ba) (w 0x21c04780a286bb 0x236425f84c30f1a 0x13c3e082810892 0x217c5a58c2d0302)))))) (q (q (q (q (q (w 0x318a0c0c80b01ca 0x2cc57142819376 0x23c0b6816b0146 0xe5c2198281052a) (w 0x12fc261878d010e 0x10cc3c6408786d2 0x272c3ca851f0c7e 0x20ac0c084cd010e)) (q (w 0x24441ae880b1816 0x22d410083690956 0x217c2f4893f0586 0x14941d1812d11ca) (w 0xccc16e40878aea 0x2394096877f010e 0x247c2ba85250746 0x22d4480885f061e))) (q (q (w 0x226c494802b0586 0xac49483870056 0x1a74015889b09a2 0x7d40cf40878056) (w 0x1572096c62b0582 0xaf44af82290596 0x2d8c05341818542 0x1e3420e808f00ca)) (q (w 0x12bc26084c909fe 0x17ac106419f942a 0x12bc27f865d07c2 0x1d643a786eb0cea) (w 0xa06512879d12aa 0x1ec3c6843700c9 0x5140a5811f0236 0x19245fd8280852b)))) (q (q (q (w 0x67c2ba8525052a 0x2e4486833701fa 0x19d4474893301ee 0x25543ac8201127e) (w 0x1d3c3698a450f82 0x288c4d6419f88da 0x8a2140c4af0c92 0xbe40ec85c504ce)) (q (w 0x1e3408f82b70cba 0x23ac32384370116 0x32c50c853300ca 0xa0414a82ab054e) (w 0x15d429283a311ca 0x2d2c0c2880b123e 0x1e7452287c1033e 0x289435d86d3133e))) (q (q (w 0x11b4415874f0e8e 0xb0c45a80e512f2 0xd941b083670d22 0x24a4480885f061e) (w 0x244434a89510cea 0x21c4cd802b0d2e 0x21fc168889a810f 0x21a0cfc02b030b)) (q (w 0x21e015819f0d3a 0x67e05c88c91219 0xada133c5870bd1 0x24fc2e3828195d2) (w 0x3940ef891f04ce 0xac316885f061e 0xaae16188b4854f 0xa9e348802b054e))))) (q (q (q (q (w 0xaf61618c091169 0x9142df82830bf9 0xcf40cb830b06d2 0x67c48884d91056) (w 0x26bc1f9885f121a 0xa020cbc4cd131a 0x20ac19e866f0b8a 0x91626680e509b2)) (q (w 0x1bfc0b986d112c1 0xc7c19e82b91056 0x202c14085c50cde 0x65c122891110f6) (w 0x18b407b82bd099a 0xb0c45a81df01ca 0x1a4415389470402 0xac0c2830f0056))) (q (q (w 0xaac0728c4682e7 0x266c33a830f0d22 0x5cc34a893f12a2 0x21e0158901010e) (w 0x21a0b9c4471235 0x1cca043c02b0d3a 0x6160088009001a 0x3940c6831f0ed9)) (q (w 0x131c205878c831b 0x6b40c6891103fa 0x24a456c828f127e 0x125c6168959121a) (w 0x17c18680f70742 0x8b449f418d81ca 0x2554189843908c2 0x1b3c3c6899f12b6)))) (q (q (q (w 0x12bc25f86cb0d92 0x7f428e85210202 0x1374488898b033e 0x63426684e309ae) (w 0x3dc1d08497123e 0xac4748691061a 0xc3c072808700be 0x15a420a8928831b)) (q (w 0x67c0c682aa833f 0xac348830d010e 0x636015869109a2 0x1c9c3ac8acf02ad) (w 0x2b14616874b12aa 0x15ac155805f01ca 0x140401041ad8852 0x24fc48881ad10fe))) (q (q (w 0x19d434a869712a2 0xc3c0158933031a 0x25620c6c691010e 0xa1449486ed032e) (w 0x80407b80e5123e 0x134444d830d00be 0x251c44d82c3116a 0x21c187802b1336)) (q (w 0xe5c0d14087831a 0x8a408b860e831b 0xe0450b41178c4e 0xac04388cc832f) (w 0x21e26086508057 0x1744114878d0c82 0x68e4ea885f0ba6 0x26d2096c33f0259))))))))) (q (q (q (q (q (q (q (q (w 0xd0c11441ad8a12 0x2cec0da8a430b6a 0x9161dc8606845b 0xa0e2da82370c01) (w 0xa162fd85d311c5 0x52c08f80810f19 0x2fba147cb17028a 0x94c30042a78ba2)) (q (w 0xaf641c82288557 0xb0e48284891229 0x4a165c4891211 0x10d42258505129e) (w 0x175c09e4013883a 0x23e2168ca1b0632 0x17642ff42cb8596 0xaae12f82aa8617))) (q (q (w 0x138c3c980e90f4d 0x17540bd866c861b 0x16d42d9813d0682 0x18f442f89af0ca2) (w 0x18220bdc6290d02 0x2ffc29983bd046a 0x16142928b9f061f 0x14945cf85270906)) (q (w 0x234c55043198b0a 0x1a342d6860b0c1a 0x17142ff43338b0a 0x16141878530867b) (w 0x26bc5af8a1a861f 0x74a1aec5ad0c7a 0x152c11e81ff0006 0x259c26580d702a2)))) (q (q (q (w 0x2d7c39d84cd093a 0x21520e9caa105a2 0x140c3b289930e26 0x74c44f84d70cf6) (w 0x12bc2d68553102e 0xac447818f106e 0x276a0e9caa105f6 0x135c33d89e71402)) (q (w 0x286c16882ab113e 0x2a8417d81d3147e 0x223c309861b031e 0xb943e78871061e) (w 0x18ec4db8837111a 0x157c25783190666 0xac1a8868d0b0a 0x194a0e9c8910b5a))) (q (q (w 0x180a155c63f0982 0x74c44d42d184a6 0x18ec167849283a7 0xd0c5fe430f8c4a) (w 0xd961c6868686c3 0x8a21b3c4c71369 0xda63098641161a 0x11bc23480e3050d)) (q (w 0x188455e4287926a 0x1b427243878d1a 0x20f2036c64b0a22 0x184c298853302aa) (w 0x16142d6868d1542 0x205c19f816c8773 0x30ec20c823701ae 0x30742ff86090dda))))) (q (q (q (q (w 0x144c284805f0a52 0x13ec26384e50a22 0xabc18782cf13da 0x1a3431d83a10bce) (w 0x29643b7430f906e 0x14e4458841d06f2 0x8dc11e85c50c12 0x205c1ae831b0506)) (q (w 0xc7c17682bb01d2 0x223c1b2889f133a 0x221417281df091a 0x224c3eb8569061e) (w 0xc6431d83b9106e 0x16b42c2855f0666 0xe8401583511122 0x226c434868d03a6))) (q (q (w 0x8de2b88b9c83a7 0x343bc8b6b0e65 0x28a141c0090022 0x184c04f430f886e) (w 0x19542d486f6813f 0xf862f18a6a8633 0x1c2220ac6231869 0x14c549840b09d2)) (q (w 0x1282241c4c70332 0x7643c544a1833a 0x10cc27685188957 0xcfc30d818089a3) (w 0x191c0fa88e28303 0x4b60c0812d0582 0xaf20c0c64118ad 0xaf632985b9067e)))) (q (q (q (w 0x162c31d848f05c9 0x16dc264864c89f3 0x13e416789c88a03 0x1cb411344f98c42) (w 0x171c5d187de8aa7 0x2bdc4a9455f8b8a 0x1c4c33c827706b2 0x14461645b38da6)) (q (w 0x189417245bf81c6 0x1d1410245d190e2 0x17ae5d38ba28bd3 0x1672255c4ab0581) (w 0x2e8c45645fb87be 0x2d1a303c5c50b8e 0x1cec40b462d8712 0x2d2a348c4cd09b2))) (q (q (w 0x8843174695831e 0x3fc57b85030a0a 0x1c3438886cd0ec2 0x156c14486508c5f) (w 0xc7c17d84071756 0x188431e829106b6 0x1a443174289831e 0x1f3c172818f0512)) (q (w 0x22442c5863b136e 0x225444683510cfa 0x74c44c82771112 0xac434889f0c42) (w 0xc9c54288168d23 0x277c421469d863e 0x87c272843309d6 0x21c42448c5d136a)))))) (q (q (q (q (q (w 0x1224250421f8c42 0x3a43d38ad48943 0x223c43888908d97 0x227c310888d0d22) (w 0x1bde02881028d23 0x108c4e78af90442 0x2ac28185050962 0x1c3438886cd0ec2)) (q (w 0x1f3c0c782890182 0x22442c5863b136e 0x9dc4448895111a 0x2264015867d0c42) (w 0x13e407b82e48847 0x136440b873b1122 0xac1a88423099a 0x227c434888d03a6))) (q (q (w 0x16458e44238d22 0x6ac23687ad0e9e 0x205c54980df02f2 0x307426386c50f6a) (w 0x122431e802b0f9e 0x13e620a862110e2 0x27b440b81df0d95 0xac27c80f70942)) (q (w 0x128620a88930c7a 0xb3c10f82ed1085 0x25f42908c1d033a 0x101c5ab82630866) (w 0x105425084cd14f6 0x1a44211888f0912 0xd4444f863d0c42 0x223441b81d30056)))) (q (q (q (w 0x6540d4421f90d2 0x12dc32a87f50b72 0x2e8c2e28993095e 0x226433c8657106e) (w 0x6a626b84fb0056 0x264c2b384af0631 0x22440d488571126 0x1eb406b835b05f6)) (q (w 0x228c4b3862f102e 0xd4463f818f14c2 0x19e413b8889112a 0x6a626b802b1132) (w 0xbb619481df036d 0x215c44988850ace 0x1f3c5b58423859e 0x226433c888d0352))) (q (q (w 0x7a20d4c4d70056 0x8bc102820d0ace 0x1ab419586df044e 0x38c07d835906b6) (w 0x30419b87110dd2 0x63c07c8b4f0176 0x135c015867904ee 0x35c24287ac83d3)) (q (w 0x10ac40b827b044f 0x224c44284db0ace 0x26dc5b582cf10ae 0x6a405c81e90f9e) (w 0x9dc4448895111a 0x135c01588990cf2 0x14745498adc8353 0xd442e8889084f7))))) (q (q (q (q (w 0xbb444243378056 0xac33c8337059e 0x21a420a88930ace 0x16cc3b8854285db) (w 0x12862b380db08ce 0x9ea19bc337111d 0x67413dcb7b09ca 0xbb42718817066e)) (q (w 0x105442b888f0912 0x223410f81a9111e 0x6a643481d31132 0x8640ca822b0259) (w 0x20dc25784b70fea 0x4b617d888f112a 0x264c2e28ba31121 0x135c33a857f025a))) (q (q (w 0x19fc44f868f111e 0x2554505412d8c4a 0x17c4582877d00aa 0x87e10c8233045e) (w 0x159c25b84b50962 0x4b442b88931326 0xd6c18f83230656 0x205c3d680d706b2)) (q (w 0x228c2df89670c5e 0xd4463f818f14c2 0xac13b8889112a 0x223c26b86751132) (w 0x4b633f889f0d1e 0x1eb40cd85eb1121 0x10ac429881701ae 0xb3c4f6832912f2)))) (q (q (q (w 0x135c44c802b06a2 0x108c3e7889f111e 0xac446812d0f9e 0x223c26b86751132) (w 0x4b633f889f0d1e 0x10ac4298227102d 0x27b426b832912f2 0x2e40f487cf136e)) (q (w 0x222444a888d025a 0x223c33a88990056 0x6a433f889f0d1e 0x2d02096c1d310d2) (w 0x17e20d4c18f00be 0x19442d484af1442 0x291a113c63d1676 0x2adc2f942ed831e))) (q (q (w 0x29e42e285a90712 0x86c0fa883517fe 0x2a219bc5250ae6 0xe141d741ab8356) (w 0x15cc0de800710c2 0x286c0438782800f 0x18f4280800712fa 0x14945b785dd0bb6)) (q (w 0x60432a40878ae6 0xf820c0ca1b0ca2 0x1dac53d43af9756 0x6a21f0c4ef13be) (w 0x16a45e044238852 0x2fa402482be89b7 0x15da27cc5df14f2 0x13e441a457783ea))))))) (q (q (q (q (q (q (w 0x2c5450d833f03ea 0x131c2808651000e 0x3d45f440078ae6 0xd1441a82c10bbe) (w 0x3d62b9862303ea 0xe721afc38506bd 0x11542ac855703f2 0xdd4002835e89f3)) (q (w 0xc6c40e84f907aa 0x19442dc85b7176a 0x297a18dc5250c9a 0x8a21afc5b91852) (w 0xd7c30b864101ea 0x14942b986230636 0x100c2e48a8e8637 0xe6453c435f8842))) (q (q (w 0x11a413c8389074e 0x1e6c37587490626 0x15ac4df879f0f32 0x6243fa439984ee) (w 0x20dc11385051436 0xd62113c67d0cfe 0x295418f87f50312 0x205c11384cd080e)) (q (w 0x1c4c4aa87610b4e 0x4443c3877d0f0a 0x3dc13c89ed0216 0x2e8c24985c50bba) (w 0x19fc13b8837180a 0x25b2088c67d09f6 0x1d2c257831309b6 0x10a42b584690a82)))) (q (q (q (w 0x224c1d087d70cfa 0x1df44ec88b0844f 0x17141a48279110a 0x136453d8407102e) (w 0x224c3eb8227099a 0x227c310856b0742 0x2242113c67d0852 0x4462b583a10222)) (q (w 0xac113802b0852 0xabc34243a7913e 0xe8402f88450dda 0xf8440b44039126) (w 0x1a740ef82bb01d2 0x1f3c1f0c48d13da 0xe8444987d70806 0x227c310867f0c7a))) (q (q (w 0x1ea41ce4403911e 0x7642db840714f2 0x139450e896d13a2 0x1f3c2ed85dd0306) (w 0x14943fa848d16de 0x22440438c050ae6 0xe841d3888f0806 0xac44c8277106e)) (q (w 0x227c33f863d10d2 0x227a043c1d3025a 0x226411384290222 0x265c36441118056) (w 0x133409e8b19110a 0x306c49885dd102e 0x307402f897d0436 0x19fc41b802b0f9e))))) (q (q (q (q (w 0x89c2468c04844f 0x1a458c42278cfe 0x25f460d881701be 0xac3e78c1d00be) (w 0x3dc1f04069906e 0x89c44987d700d2 0x21c088888f1122 0x227c31e867f0c42)) (q (w 0x74c43483a10056 0xca44f64069825a 0x22445d185c51656 0xac33c82770352) (w 0x13ec54f842909ae 0x2e62043c8990ad6 0x2088c9fd134e 0x24f45098ac5071e))) (q (q (w 0x1df419486eb12aa 0x17145978b2b0f0e 0x7a408888911746 0x9dc4448895010e) (w 0x10a426b802b0cf2 0x22642b584fb153e 0x21e26381808003 0x12bc5828a4b11a9)) (q (w 0xd443fa831b0306 0x21a444c8277106e 0x3d2088c5250ae6 0x44400380870c2e) (w 0x1f3c02f8a61102e 0x2244602848d05ca 0x20dc1d0802b06a2 0x1a3c32b88990ad6)))) (q (q (q (w 0x1e4348001111e 0x2b7207ac6eb1279 0x1a3c29187810986 0x6aa088c19d091a) (w 0x177c13287ad1792 0x1cd420e842d14f2 0x21c19b81f5106a 0xb943e78c1d00be)) (q (w 0x22442b98c05091a 0x20dc1d08351000e 0xac44c82770ad6 0x21a4000888f0d1e) (w 0xec43948a80800f 0x1bb407180db177a 0x15ac444889500be 0xe843eb88931132))) (q (q (w 0x22c44e082788357 0xb3c0888885083a 0x107439282788223 0x30740d084c70a3e) (w 0x1f3c55c81ab0f5a 0x138c26e88170222 0x224c3eb89f7099a 0x223c347800710ae)) (q (w 0x1a433c835f0002 0x2264434856b04ee 0x74c015812d0742 0x1e2ee88348003) (w 0x1324220807b07f1 0x1472034c5b70702 0x131c4b241ab8b26 0x5f44c1880b0f82)))))) (q (q (q (q (q (w 0x24040b8817902ea 0x26a41ad42279222 0x1f0417d842f0322 0x2c5c2db80690ca6) (w 0x18f426684f30246 0x1d84269431b8cfa 0x136437186e912aa 0x28f456589d6866f)) (q (w 0x14d21d3c4d70cf2 0x1bc1c18115005e 0xd142d484aa805f 0x184c30d82bd15da) (w 0x1d321a2c4c70c1a 0x63c17681a908ce 0xf8633e842904ee 0x14da201c62b0aed))) (q (q (w 0x20411f807d070a 0x2dc254837480fb 0x206150881d05f2 0x21c114864700f9) (w 0x2de29286170806 0x27ea11fc0011135 0xa8604a809104ca 0x542254c02d0e05)) (q (w 0x15ec0c641518b0e 0x71e0d781c6831b 0x5ca255c6990b29 0x15ec15341738d26) (w 0xdae23e836a854f 0x2e42062c44f0189 0x19dc23d44d38c52 0x136e2278bb688f7)))) (q (q (q (w 0xdfa27cc36f0e3d 0xc142fe437f86de 0x15de3408c268a83 0x17204bc00b012d) (w 0x11e45b6405d8ad6 0x164e23c8b4a8af7 0x22722cac36d0e31 0xa6c60045298a52)) (q (w 0x17262ed8b888b4f 0x1d722f9c67d10a5 0x3ac63645fd86de 0x8b633f822c8c4b) (w 0xa821aec68106b9 0x11e44b3425d84ba 0x3b623c80ec8543 0x10aa342c6771655))) (q (q (w 0x11d4424442b88ea 0x1a7623f86ec8d23 0x2a2a1d9c4210765 0x11f463a44218c4e) (w 0xe3e1c786e08d8b 0x305a049c3d50125 0x185c10a46cb89de 0xa560ca8294842b)) (q (w 0x89201ec36d0079 0x4241e342258b3e 0xf1e33b8c4a86db 0x44227ec40709f9) (w 0xec1bf41118ace 0x3e063800e86ff 0x1b12063c6830841 0xdbc1c7442181be))))) (q (q (q (q (w 0x24e067809286df 0xaf210ac34b0429 0x167c01e42bd9436 0x60c02f8b04807b) (w 0x167e1648000871f 0x28c233bc68f0829 0xe5c152818d05ee 0x6fc11684f7086a)) (q (w 0x2d843e48bf30926 0x156c33f863d0af2 0x204456c891d045b 0xb6c33f863d062e) (w 0x194424e822c85ef 0x8b633f863d17e6 0x96c12a82451081 0x124c0df822d141e))) (q (q (w 0x2d842e787c9036a 0x247416d867f0af2 0x60c266857a837f 0x1ff445387d917e6) (w 0xbdc0df841511fe 0x19fc31e802b05b6 0x8b62ed872e837f 0x22ac34a84cd03ce)) (q (w 0x13cc50142458056 0xa0c5bf85db0f8e 0xac33e82450fa2 0x12bc483867f0c46) (w 0xc5c56c89cd0ab6 0x91616d867f0c7a 0xa444558a7d12c1 0x1f7433e8277031e)))) (q (q (q (w 0x127446e831f120e 0xac2ad86510996 0x283a141c67f0c7a 0x206441d82f79486) (w 0x63c3a680df01ca 0x290c3e346c585f6 0x1f2c25b8177141e 0x19f436287d10f8a)) (q (w 0x17740f346c58056 0x60c2bd8a0f099a 0x22a43ff87db1096 0xb6c12282830d8a) (w 0xac13b867f0c46 0x91420a88f6848b 0x6fe491867f037e 0x1b241c4895b08bd))) (q (q (w 0x63c0728961145e 0x19dc16d89150fd6 0x6fc01588b9120a 0xa745b28750848b) (w 0x283c114855b0ca2 0x18f4311853b0376 0x2d1a0ddc7c90cfe 0x241ec828386e6)) (q (w 0x2b64280800d0022 0x2d943ab43738a4a 0x8a42ad8651053a 0x19fc31e883b141e) (w 0x6f4178822888bf 0x127424f88dd10c2 0x188c2ad86510996 0x2dbc2ee867f0c7a)))))))) (q (q (q (q (q (w 0x283a0dec5730a4a 0x23940de86c51096 0x2dbc2ee82db0cfe 0x6120dec5730a4a) (w 0x283c4da855b097e 0xdcc0de8415108e 0x176c2ee81bb04ee 0x91431e867f16de)) (q (w 0x6fc2b9852511ca 0xad20dec6230056 0x23744ad81bf863e 0x2584122c4cd0d92) (w 0x1f340c7869501ca 0x19dc16d867f10ea 0x6f4439886b1106 0x2a320dec6230056))) (q (q (w 0x9dc52942f180be 0x76457a83b91286 0x2eb41c48a790aae 0x1b2436789550dce) (w 0x15cc1d0862305e2 0xb6c3f543738a4a 0x22e44918373082b 0x30b21b9c1bd0056)) (q (w 0x17c07282f1048a 0x188c45587dd093f 0x294a362c2db0cfe 0x25543738bad1862) (w 0x1b7e17886c90d9e 0x1f2c0638a0f0359 0x6ec22f82770dbe 0xb6c2ed85dd0926)))) (q (q (q (w 0x149460288e516de 0xdcc33f86c50ae6 0x6f41d086230056 0x26d42ad8bd0818f) (w 0x176c2ee8493141e 0x14946028b6f05b6 0x20cc33f88770ae6 0x6f41d080c71106)) (q (w 0xf02063c0010b3e 0x164a0d6c3790712 0x14640b881bb899a 0x131c56c8bd30a46) (w 0xdce1dd86c8837b 0x309432743bb977e 0x5cc223860b0bfe 0x16b41dd891510e2))) (q (q (w 0x162c433894314a2 0x2ac02a8c708777 0x1b9c3b28ac30416 0x1b2436786d312b6) (w 0x1a540c78bbf099e 0x77c49d891516fa 0x9dc2b385e701ca 0x60c1b989608783)) (q (w 0x1a3c24481bd101e 0x77c07283bb0782 0x105449189050056 0x17c072869c837b) (w 0x22e40de84150777 0x6f605a892d1106 0xc545c08a7717c5 0x19fc31e86210b22))))) (q (w 0x22942ad43c19076 0x201c2668a770c5e 0x22cc13b867d1156 0x63c24c88190782) (w 0x19fc31080b50056 0x1e0c8af1076 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139547607003365464),(3,9408884439714383716527),(4,119860593524869),(6,119860593524871),(7,67103500276667713489936531),(8,119860593524883),(9,22016299478033323180243773300183272991662920638484),(13,67963069564372893894241612690201296902),(16,11342266472),(17,544758906216522944908151144581),(20,66800826099900788803485832),(21,16979263552),(23,4706086072897458949499553295024261),(24,8560320698774136848533),(28,103374078517965173001846791),(30,67798092028711659381631302289832058928),(31,1134994527540666500),(41,77380587521269540660175005),(45,12806814047938854129581629346953561588322248563325376879861782),(46,99136086568917154631327761),(50,614081131044552415654418989201),(51,68009493665100585403318407),(52,9335083938325132976273),(54,42540427911504256962039219057627472052),(57,5030485767082559842749099499069495),(58,673463562728653939856134774792),(62,71335072983972358841933965),(64,75566387139594359240351927),(67,77380587539285585618550941),(68,9408979015306290381007),(73,614085362506304514289072021653),(75,68010157747890537482051728),(76,1540287703718494281),(79,7748501989758851963508607899410526),(80,9335137994716478873769),(85,106390195001530327132381216),(87,1932058535269662739),(88,1396220891536605206),(90,1491011),(91,23112793698276278737663905666132298941619640647821),(98,1033125766064871882756),(99,76473745609597884012625940),(106,2810177),(108,42540468506036745217536339172981547170),(110,11437274089914821238809),(112,84628054247701536751951879),(118,423374101181308948),(119,1116980129031184516),(120,9150301219222755262596),(121,1116993323573371012),(122,15975348768584748933125),(124,8701470671003929588632694506594325),(136,23112771389356160540708640660861263369877219450921),(139,631419546256495266526410383522),(144,9224371956933029240979),(145,1148554259388268703),(147,9408879935013365555335),(148,9335137994716411764893),(150,9335173996571569881160),(153,792301272474824569175759085589),(154,792320313167227023218662678549),(157,547232367410423296172934414472),(158,77380661434355418943291554),(159,84628386437721348412481553),(164,67405731857672160349945996),(168,1085493418036633764),(169,9408979020804116619421),(170,1153060606586691772),(171,812120101089506725772176728089),(174,2287643980713353723924),(177,1182081067942362129716570126092422166918373384),(185,9335137994716411928752),(187,38689205310397981164560413),(189,9408979024653212680375),(192,77380587539282836839481501),(194,981897982156275784),(198,1085494517682479270),(203,9335097462319832735945),(207,633901773822637162846384365609),(209,5192923331156999254187449274171549),(210,725163654659670032),(212,21269615559049534883982899673945022484),(213,5192928282916566014321552115990688),(214,8560262142083442729029),(217,51509734935509093791491108286866014212),(218,1148557009375518910),(219,316951037510582242058978181158),(221,1004332955621072916),(222,42208120932364462351490437626049789972),(223,170437120548886),(225,19647332212716788175257620),(226,160531650748420),(227,8302034753246343667857),(228,9335097462319832473769),(230,1040457421494231173),(233,1139543208956854360),(234,75264709141079201391853694),(235,1026915284316102788),(240,89464348038143194538647559),(241,1396172513696210991),(243,1148557009912447198),(244,42039411512524117234507172736108011541),(245,2821381865775824817570668438562002186334035989),(247,4685981958111478087702),(248,2596428230315353859132041122201617),(253,819750800968704134),(254,77380587521266241387331744),(255,1035923583082487942),(263,633901773896662856314853376162),(266,631424381553846272381607469213),(268,3910984495092619116572),(271,237167757471094177447895681028408619316245734883995070182243183057101851180826630),(272,1842008533156159492),(274,61147084234341282059398067755359272988),(275,633901773822222771754597883935),(276,102266259734690),(278,9408915964911708487884),(280,160536012824580),(283,1085497268072390820),(287,139100301885528),(289,189339731955872648473525455716526199526965739983675412),(290,695799682739818074304391077910),(293,3800425636087711850518),(294,1612345848116011055),(295,7464659628803211030386869069488136),(296,96718788372538105765634065),(302,74357461319985226751139983),(304,2596462900193605457090606491222064),(307,633901773564567404400195633314),(310,1148550411634647238),(316,911162558709727164256689332265),(317,633901772974213047245461520543),(318,96718788444595699803611168),(320,4058752127205888016406),(321,40878466961410819453355873055601115268),(322,5213205738644956917274655224774813),(323,56827072948295309735179298246202957842),(324,435603970127307272394380455255524860362777),(325,9187455929888497270838),(326,77380144848956864553394321),(327,5132063710249974631010828966666388),(328,96718788372538105765691417),(330,5030582336078359036587660882903185),(331,1080969475564830864),(332,1071984270166769830),(336,423355958836772884),(337,9408965508355497320607),(338,77380661380308926490812592),(339,9076883578784056991945),(341,1139540462795194525),(349,3246942243035348779030),(350,5132068668962635871980456785469597),(351,68009604521225754697244822),(353,9372067505057135591496),(357,9187514495925509423176),(360,72846562344937562890952871),(366,1116979577530023991),(367,423386747175772167),(374,2292152472179321693123684058996756),(375,9408979023553700946079),(376,84628054328774027229995028),(377,59243416400319521383055493),(378,77077212143019243320033422),(379,633902378470208070085191680159),(385,16644579481),(386,851279847053607069),(388,846808416751306061317510201414),(389,77380144848956864553672879),(390,572005534878973983),(391,62569327476830355533693064),(392,1121520016837476424),(393,3481969),(394,1148557009375109293),(396,348491185025003301499427186790263197253680),(397,23295503726827041043123971833016076384402613477424),(398,9298023808193998979227),(409,76473745681695617137934504),(410,136349911621725),(411,3311834905331156687936238983956703413318860804),(412,119307280056392),(413,557135889458790364289495687303),(414,9445818463007429754991),(415,860288145685758111),(416,1148522920622260386),(418,12706257848220195780638882900598400614632239052577781018583088),(422,108203546837467972772610086),(423,5152281742740121736583994464714894),(430,631425893670518143174103523485),(431,316951037621262698253891739696),(432,1148522919883980959),(433,1860043827621445670),(434,314467903397406373729024794665),(435,1148557008301424797),(436,5132071149981424160061995609325730),(437,12987084341976315977753),(438,103371717771632283179212888),(439,262470491963675848447982157863),(440,108312969494662),(441,154485075001366),(442,14631461010),(443,5132058759699407531524040141357188),(447,342312608973602825),(450,112163609419908),(451,9408979025202968821985),(455,17281748978007920246053155455113568276),(458,12027736546106405347334),(460,22747195278752525275175711132594323647150875484201),(462,113263121064070),(463,4645206652204947395214702049034374),(465,8560320698774204096645),(467,334876401347877416337131857743714300854304),(470,8449455562006669271173),(471,633902378470275652120437309614),(473,38387564205347879715938312),(476,9335174030110769086652),(477,3800358072196287111188),(480,2843689419944277024071551317032273980040618004),(483,945861454095721044207530156126),(486,15053020595190753755202),(489,1153060609606910045),(491,986377388634980484),(492,119860593524899),(496,2292152472179321670602937143074836),(503,77380587570810235267809436),(506,9335178524913900683425),(511,2109588500407897874208609993408520),(512,74357498236005667501695111),(513,8523220018653901873302),(514,31435871735614796516868121),(515,1148557009912316094),(517,9445746396616225054880),(521,1720445434923065375),(528,576514084791640089),(529,21269940085032647230299291602475229204),(533,572010483352526870),(536,2271892346101135253292025345753104),(550,76473450434699700238286993),(551,548888),(552,4868352776762445137906007257776264),(553,6715340009791994380304),(554,1144046262788145326),(558,154485544902678),(565,316941969976567251741429727254),(573,12987079847173117673545),(576,53174109757298990929493247835167391776),(577,5192923324204753283028223639396392),(578,65289410566464070132859025),(588,3579064702803070099476),(589,1878052727834763290),(591,42540468506038251172144401256250810388),(592,778592301447606793122877106750938992643406166760074960902),(593,5192923331459046196608327294189737),(596,108313439338637),(597,9187564039927510933664),(598,1148557009375502556),(606,262472305979671133941301526556),(616,77379554481080115649912991),(617,77078245444448234050519202),(621,1033125767164584837124),(626,1139534415615606964),(634,2548009),(636,30830486416546749686530052),(638,347130055800810002384696491601983043731477),(640,9445872513899338244253),(645,9224480046622554079378),(647,9445872513900143747292),(651,75264155684696198229573766),(659,1153058409375654104),(660,1107984472836276320),(672,77075699505508196780597405),(674,1148550411634647206),(677,9408663734191356371094),(678,71637415128356456089854150),(679,77077212197062438848536726),(680,89766579425510451889864712),(681,2576128490155799620174094575067180),(682,131404995559591),(685,1148557009912176828),(687,616563356175674532110252384280),(699,77078356138414129206861986),(701,423368603690311705),(702,5192923329041194566386265514852509),(705,1860096053417009177),(708,42540427911503350046291045257693175964),(713,423368603690278932),(714,32039854985043498058162180),(718,4021795574921199894572),(719,1139547607204692056),(720,1396207697866973206),(721,22655829060346743663841197600159250243234786893844),(722,1860043276859023382),(723,633902378470167539337812926622),(725,200118431744044),(729,39553304311412910822680516777456754778136163532806),(734,576530576191184927),(735,3468384225166270562311),(736,1135039063399170220),(737,633901471333153050184327495884),(740,591805161882311353947127013526),(742,13503584176538181550126),(744,5192913421893696861007175941947544),(753,1080995317645164718),(754,1144046262788087982),(756,12654682629889404993544),(757,2832533601332368070894810387689540121688981601),(759,10330573033780765990932),(761,34155733495850321685495825),(765,4021795576570601553964),(766,32040334654432609967423492),(771,616563357282479176532825481270),(775,77078097843478997297914022),(780,8301958157414907936913),(782,1148554809748234456),(786,463919144291983367),(790,609136625549358419378934169671),(791,3579443847713524150778480437439214428589596692),(794,1148557008301383839),(802,1148555905367113890),(812,77380587624783053192413208),(820,1860047126223708233),(823,1153061708313116862),(824,310374907631947240924395466014091417723028),(827,1139547610426384585),(834,2576145827361938038853907807453232),(835,314467903397406372079757353001),(837,9408965514402811355295),(840,53330676473887),(842,29319919509893119910027284),(846,3800358055702337585160),(849,9408965504507206557855),(850,67103463518287554891923598),(851,1769972931565568044),(852,1787965337157812228),(853,163281637924902),(854,1823994134176776196),(855,1842008532686258180),(856,1540287702308691987),(857,1878051628054511636),(858,1544805049455853630),(859,1544791853705510950),(860,572010483352526873),(861,3547447),(862,328801260067545119),(863,3350793),(864,3481873),(865,14352044320389790793794),(867,316932297389270077608584019990),(869,42374274409554355483431651945808601238),(870,3449113),(872,3514649),(873,3547417),(875,3514655),(876,3547423),(877,131957436235919),(882,3449129),(883,3481897),(885,3547433),(887,316932297389270077608181309460),(888,14794766178158820032578),(889,1819512527466643500),(890,1842030525603495980),(891,84628054184646193696653319),(893,3137847),(896,732948758863635599490994716676),(898,3350845),(899,3350847),(900,981897982156013608),(905,3547457),(906,77078356138427326098120900),(907,5132068668962635908014202881851551),(909,3187015),(910,14462706763836066160646),(915,3481929),(918,14942340130748496445506),(920,14610298741271156064322),(923,138548264091780),(924,1144034165945630846),(927,2596366326361660222386870461579272),(932,3449175),(934,2596366326361586435410575623372820),(936,1080983771162443888),(937,14905446626656816316453),(938,4503234731298638596562915014361230),(939,981897982156128310),(944,3514721),(945,1035947774888738918),(947,316946806196354540473571155985),(955,38387564200836032140484633),(956,981897982155882520),(957,1652879341253935148),(961,1008926177124515936),(964,98965845491844),(965,316946806270231605805735870502),(966,136354073264332),(967,170428664832031),(968,238048428613654),(978,42540468506031001343955463962147152022),(979,170980367073302),(980,1148541615004549255),(991,77379738772830982207438876),(996,1148554810352263394),(1009,3468384238362423451670),(1014,711654513232298005),(1021,9335047906772287815708),(1027,5192928284428498092626627888693407),(1033,711649014467035166),(1039,38690311993429820635922464),(1047,89464679944441726964645896),(1048,62870599741582824055120008),(1057,5192928284428498061084938158391454),(1062,77380144799411771630887057),(1067,1080990366486749295),(1068,423386747175747606),(1070,9408961006405741690977),(1074,4685981958111477964862),(1080,9445854497301805670601),(1093,106389641527147772022104089),(1099,2596388618048186536244432121233440),(1105,2576145823432560149663351872585745),(1112,108202919607636518030991401),(1118,316951037621258197953403232318),(1130,27808540784355812424450056),(1131,1117003217700716560),(1133,945862663279975253389777682526),(1134,9445881522749001416894),(1135,71939277553794800009076881),(1136,111229994015636605253779504),(1138,9335097462319832539309),(1139,10921224649951651635236),(1141,136349240836228),(1144,1013429776953188487),(1145,38690312137562053356797984),(1150,3800425613545240166407),(1158,136349912072213),(1170,423386747645648918),(1176,9408979015306290380975),(1180,68009493660596985775947921),(1182,10920940892388331790341),(1189,1540287703919870025),(1190,555399311443214344427040748572495107866656),(1194,3383639),(1195,464186359253865375640321442763458587336724),(1196,31133308239319461718728726),(1197,3383607),(1198,217896187293743957622208512008),(1200,1261038134381191188),(1201,14093884491596093202494),(1204,1139547060267884750),(1205,3246942243035348779039),(1206,129757137502334),(1207,3383679),(1208,56826191963905616159858828),(1209,77380587624817689419644952),(1210,463919143821950983),(1211,4722938491705273860118),(1212,576530577197817887),(1213,12080840793),(1214,9408979012004332454045),(1215,15906275440),(1217,119303454654488),(1219,12080848936),(1220,3468402265406323589140),(1224,2892087),(1225,316951037510550711913650257952),(1226,12147957800),(1227,1860038329056550937),(1228,9408979025203304399064),(1230,348491518001465384430959249600392246779945),(1231,3416405),(1232,128103305773080),(1233,2892119),(1234,38689205319407381657468960),(1237,1253416),(1238,1531277205794488340),(1239,1153061709319864508),(1240,14093889002891697987639),(1242,1148557008301686972),(1244,67101249760377172994998414),(1246,1139548157295566941),(1249,9445872508951536042172),(1250,11474451310337933574176),(1251,262470492037476332793191841836),(1254,9445872513898734067869),(1255,123314603042287727034376258),(1256,77380587633858430155210914),(1257,8560262140434176327816),(1259,316951037510537185169835950112),(1260,3383655),(1261,2596388618048186536244432255549472),(1262,1117024657641300033),(1264,9445872513899069612189),(1265,423386747175747609),(1266,626472622171562579068424790168),(1267,38689205319407381657157654),(1268,316939248823444847516824272913),(1269,67102393467516392284758158),(1270,16710549528),(1271,1396185707835744294),(1272,59847953106113079178043527),(1273,628941247145531512119742349454),(1274,15532901661179784798246),(1275,38690312209626244867358793),(1276,314470925933316339186476236822),(1279,3449161),(1281,9445881522749001547998),(1282,210560637919270),(1283,4722938491703528972326),(1284,900803498021822473),(1286,76171182117838041390874820),(1287,1139514621721690274),(1288,15053020599040051101762),(1289,1540300898059354182),(1292,9335097462319832735908),(1294,2292130184724220264900957787332628),(1295,633901773822713712494573584408),(1298,3514711),(1300,1860056469454905366),(1301,8523404687681248616600),(1302,38690312137562603112677408),(1303,315282212633387028),(1304,100067437764742),(1305,76473450434699699634307231),(1306,3514697),(1307,2695465),(1308,2292152472179321693123684059103240),(1312,14905446628856175190060),(1313,9445881522747994398879),(1314,84628386437713650757320721),(1316,981897982156251301),(1318,96718788372538105295929375),(1319,21269940112270350741253668589885849632),(1320,141303955308656),(1323,819740904289386517),(1325,900805692213108757),(1326,71335072848857773487980692),(1327,9335097462319832473764),(1328,4685869347225643196436),(1331,33618462934173004803643900236796527154080021610528),(1332,396355253806874646),(1334,812122821762932697843678650385),(1335,2109588490735310590562870363340808),(1338,31434764849904481139367944),(1340,1121523316177813670),(1343,77380587593332631719485585),(1345,84628386437713650757304337),(1347,38387564200844279685627926),(1348,188025011970118),(1352,37389060829265809130654960225495433358),(1354,136904835670196),(1355,136904835498056),(1356,1121524412534292534),(1357,77380144799411771631329440),(1358,4722938488405195218966),(1360,9445872513900143747260),(1361,72846230253987597116801177),(1362,9076843046387410083975),(1364,9445872508951535780027),(1365,136905372803174),(1367,56630754861063),(1368,31133086810830535479574550),(1369,67102393539577835217404049),(1370,84628054328766330044620822),(1373,1121528814004256822),(1375,9408965512753543889007),(1378,188022797180950),(1379,8855337958878606925848),(1380,9445746396616224669791),(1382,9445872512250876305596),(1384,1080969466973855761),(1385,633902378211913112409670434975),(1386,1396151622304055327),(1387,84628054184646193696636945),(1388,1153060607526084765),(1389,71946574860353840919886549875855400968),(1391,96718788444595699669344288),(1392,2435217931103872655364),(1395,846776247694557221),(1397,633898146676459638311846748357),(1398,9335178530961348853917),(1401,614076294861681134167680811156),(1402,1139542110049312935),(1403,10330573020586693566469),(1404,2150158270771006118223683948429316),(1406,77380587498732848476881044),(1407,14093889002891697954875),(1408,84628054328766330044620820),(1410,2109588490735310581555671108583432),(1411,314468810017930061361778638892),(1412,1148557009375428796),(1413,14905446628855839596585),(1415,9408947493957323702462),(1416,13023977846616543993911),(1419,1139547059999326365),(1420,10330573033780765990920),(1421,227053312335894),(1422,15975276702193544249352),(1423,3246955749985000538119),(1424,1860057023371788350),(1425,1117025213370474697),(1426,77380587633873822646280285),(1428,633901773896662832675353378978),(1430,3023191),(1431,911162558709727164257830248496),(1432,2941239),(1433,1945625416291958846),(1434,76473007717346079250292900),(1436,9335174030109158318237),(1439,170428463505427),(1441,846779546430898324),(1442,609138438975003871652138639382),(1443,609136625549358428175966994566),(1444,136905774579814),(1446,70126110225837986101665990),(1448,1860020734655774742),(1449,1135039056150536257),(1450,1135039060378656865),(1451,633902378359608698477062373582),(1452,633901773896397117542921642038),(1453,42540468488705584999613937695572877457),(1454,72845455265533977341075596),(1456,1148554810352271576),(1459,11474343210751126437896),(1460,1396151622303997974),(1461,1153058409308299417),(1463,9408961004756541432034),(1464,122608969900183),(1465,981886983952621719),(1467,515044718053547161499015979150),(1468,77379554490087314904653984),(1469,77379554463060768935116959),(1470,1144046261780881473),(1471,38689205310397981835845663),(1472,5192923331761462132455273691259042),(1473,77380144830940816776732848),(1475,1860043277463175241),(1478,2596462900193347171148377971425312),(1479,21269940117222110898395189689482346528),(1481,9076843046387611410567),(1482,8892375604550803300525),(1483,9335119980314076512296),(1485,1148554810352140489),(1487,1121526065091354820),(1488,1724939137402593318),(1489,1121527164602982497),(1490,262470492037476332790507159556),(1491,2832533601332530335124912096105639894144245910),(1493,9445881522749001294014),(1494,1540279455770402841),(1495,8744747577974843482260),(1496,188022796787734),(1497,436886549196644374),(1500,10921269719486788083750),(1501,8043708269822869651590),(1503,84628386437726844896854036),(1504,911162558709718157057434591273),(1505,8707908163813707849909),(1506,315282212633419801),(1510,1531332181376040980),(1511,138553096519884),(1514,633901773859769369819923284149),(1515,1121523316177100897),(1517,9335178538108174377117),(1519,1585336894332870685),(1520,128453091209504457738747952),(1521,5192928283521803781958850932129951),(1522,9445881516150320652447),(1525,5192928284428313593642551459725471),(1526,1153058409979633880),(1528,9408884439714182586569),(1529,9445881521099398504670),(1530,4564091872092536202133049573490823),(1531,68010268698602297288630432),(1538,1153058409308528856),(1539,9445881516149314142367),(1540,3800452665931343405081),(1542,77078356138432821441503394),(1544,1540279455971729415),(1546,77379554490087314501664913),(1548,9445881514501053210783),(1549,9408979025201894645919),(1550,98966516727829),(1551,1040457421158785193),(1552,633902378470275643323538981022),(1557,71637415024765417651994760),(1558,3468384216369976213512),(1559,68009789024702986265403524),(1561,1842008533156143110),(1563,4503148070659668846165739286274198),(1564,31435539694223120019259400),(1566,347129557624292554592411806440089823068306),(1567,32039854985041848588976134),(1568,1144000077460652053),(1569,1008892088639291413),(1570,594283460661206683532781674650),(1572,316951037621262706501235490854),(1576,9150598493086273863839),(1577,1116971880008917041),(1580,42041865872275714446446072066610749462),(1581,9408961000907847622825),(1582,77078356174462170833584300),(1586,262470492037476332790977044486),(1587,1396185707835744281),(1588,1535797296284229657),(1593,316946806011927640380197306390),(1599,58035154767062789088018457),(1600,2292174757820739162940198594191366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19fc31088711155 0x27b445383c11152 0x1a541228bbe8783 0x19fc310802b1212) (w 0x256c058424581ca 0x2c626686c911ba 0x3940158695177e 0x13342e281e6882b)) (q (w 0x77c0728c090502 0x243c2eb820e88bf 0x117c266856703ce 0x1054425863d1812) (w 0x79e310867f03be 0x241a107c8071085 0x9140ef841503ce 0x245a0f3c67f0c42))) (q (q (w 0x19fc31088f910e2 0x159c1c3891c848b 0x2c42c9438788be 0x21c43fe818312c2) (w 0x2f6c12281df070e 0x188401580e503ce 0x2c61e0867f0c7a 0xd2c3bc8a0f0ab5)) (q (w 0x1f120f3c4f309e2 0x91625784b7139a 0xe042ad82a90a71 0x13c43bc43878b6e) (w 0x1a443e3845f89e6 0x1a443e346c58056 0x26841c386c5100e 0x19fc310802b0fba)))) (q (q (q (w 0x1f72362c7cb0fb2 0x1f6436287db10e2 0x19fc31083c10162 0x205440388768163) (w 0xac34a8499099a 0x21c443b43c19066 0x21ac3e683c110ea 0x19fc31080b110e6)) (q (w 0x4063859f037a 0x1b161a18b288163 0x2c600082db0161 0x124c4598abb0c75) (w 0xe341d084fb05da 0x22aa36fc02b01ee 0x1b7c45484ef100e 0x17c34e80df1032))) (q (q (w 0x27b441d867f0c42 0x188424f46df915a 0x1f7a24fc6df0cfe 0x79c40346e185b6) (w 0x18843e587c70fba 0xd2c36241e78cfe 0x1bb631e884f104a 0xaec07482db03cd)) (q (w 0x19fc310899d063e 0x1b840ef8569071a 0x1c0e16d87dc83cf 0x25aa38cc4ef100d) (w 0x1c643e3471f864e 0x1c7c16d87cb0fb6 0x77c1c681e70e06 0xac36f849f0dc2))))) (q (q (q (q (w 0x79e0de867f0c42 0x21d40c18bdb0fe5 0x188401583c1145e 0x20521e0c67f0c7a) (w 0x127e5bf84cd100e 0xf0436fc2db0f99 0x79c43c886b071a 0x31c2cf81bd0162)) (q (w 0xff427c40b18002 0x1d8457b8a890a0a 0x1e643ce86d30e92 0x1952063c4d70f3e) (w 0x228c22941bd8a5a 0x1fdc34688b30bd6 0x17144c984b716b2 0x31c04f88ab1746))) (q (q (w 0xa8440c80d701b6 0x19ec0c784990b7e 0xb6c45487d109ae 0xd4429d857f0cee) (w 0x27e45386570056 0x12bc009833d1325 0x16b44e18b3915b2 0x87a009c3170d1a)) (q (w 0x12d425883230656 0x18bc4c989d706b6 0x22cc2b382770b8e 0x22ac2df812f0026) (w 0x19ec26b80b5031e 0x1eba009c8af0056 0x1a342d685ff0896 0x181c36988b31506)))) (q (q (q (w 0x2f7c4c987650b8a 0x22ac00987f7096e 0x22b4453818f1532 0xac33d84d7013e) (w 0x7f43ab401393da 0x131c0cc8ad909a2 0x2f0c55040c7862e 0x2b5c3d741e78b5a)) (q (w 0x2dec3c381a10da6 0x130c2d487570be2 0x7f6328864f097e 0x14cc38785a917c1) (w 0xbec154835b043f 0x9dc33c85c703fa 0x18340f388b30ace 0x22ac2c588710c16))) (q (q (w 0x206406387f70306 0x27b4347802b14c2 0x22b400988a90516 0x241a009c8a7013e) (w 0xac072842b0cee 0x18fc1c08a48813f 0x79c1538b9f046e 0x15fc311868d0b5a)) (q (w 0x11c5d340c78a4a 0xe5c46f8a79168e 0x7f6292857f0c46 0x22c53c804702cd) (w 0x47c09083d70736 0x7f43c1863f0982 0x19dc4258069032a 0x1ffc0c186ee808f)))))) (q (q (q (q (q (w 0x9dc3dc84cd008e 0x2df448789e912ee 0x27c29283a3018e 0xd442bf86771046) (w 0x10ac53083290cae 0x27e015801301ca 0x486072842b120d 0x11b40b884cd0955)) (q (w 0x1bfc3688a2512c2 0xca448b81df0572 0x25da0fec0e50056 0x249c0298679099a) (w 0xa9e0158329104e 0x258423681711591 0xae437f86d1144a 0xca426382a703be))) (q (q (w 0xa9e0158a6101ca 0x60c2668c150f45 0x258423681710316 0xae437f86d1144a) (w 0x1a3c153891703be 0xca4090848903fa 0x8a2090c0e50056 0x7f630485ff04b2)) (q (w 0x112c53f83171552 0x1ee43ff868d0b5a 0x258c0c58183121e 0x1aec368879f12c2) (w 0x212c0ef82b90dfe 0x39421583291212 0x1bba153c58b0056 0x249c0c182770cf2)))) (q (q (q (w 0xf2219ec3291006 0x13c1c487a30892 0x4045d6818b0306 0x1bfc3688a2512c2) (w 0x79c19e81df0572 0x21c4305860d17b6 0x162c153868f0912 0xac194809f0242)) (q (w 0x61204fc01301ca 0x1a3c56c8b391466 0x10ec0c241218332 0x1edc266851f07d2) (w 0x23fc33c89e912ee 0x2b640cc86550242 0xca43fe87fb062e 0x23d43478a611042))) (q (q (w 0x70c01580e50856 0x4c19480e5013e 0x9dc1d3409f8056 0x31c5d387e502e2) (w 0x1f1c3ee85251746 0x1f6c21580d701d2 0x188c2bf867705b6 0xac194865706a2)) (q (w 0x167c04f87028243 0x7f2153c0010162 0x7f6309843511ca 0x2b643278aa90ef2) (w 0xb6c3e583171672 0xcf62d6868d0b22 0xca426b867b140d 0xe9c4c18bd4874f))))) (q (q (q (q (w 0xb6c3ef81df054e 0x484015868d0b22 0x2c42cf8013013e 0x135c0db42a78002) (w 0x6de2e386790ace 0xbec154821f06a9 0x193c2d4878a843f 0x18ec305860d043e)) (q (w 0x19e42e381b71306 0x1f940ef856704ee 0xac19482db0fbe 0x48415387030b16) (w 0x2c42cf8013013e 0x6dc3ed43a78002 0x1b840ef82db0fca 0x48415383a70d1e))) (q (q (w 0x27c01580130652 0x4e00080b10b3e 0x27c00982db0fb1 0x4e00080b10b3e) (w 0x2e040f383891699 0x182c3068183178a 0x111c241863b0fe6 0x39421588750912)) (q (w 0x1a342c882c910d6 0x70c3f9409f9066 0x1334347848900a6 0x394215897710ea) (w 0x19e4164886b0652 0x298440a809f10fa 0x4c43986df0056 0x22b2009c0b10002)))) (q (q (q (w 0x252c55582c90a4e 0x63c08286c912aa 0xb24454405389ae 0xe84015849300a6) (w 0x8da029c68d01ee 0x27e2d683b90552 0x184c1bc83d311a9 0x1fdc29985390306)) (q (w 0xee42c281290552 0x14c16488ab0b5a 0x17c01583a10d1a 0x22cc26b842280a7) (w 0xb2432b8b7d1152 0x10242ab41218056 0x1d5c27685df0a3e 0x21c0cc86550b6e))) (q (q (w 0x20ec18b8ad9098e 0x23842ac41b78a4a 0x1b3c0ec85330626 0xe3c0828a1d0382) (w 0x14940db87f70306 0x1a3c02f86230ae6 0x1c820e1c2770ad6 0x38c61f83b10cd2)) (q (w 0x1a742e384dd01b6 0x70c456838d13ee 0x15ac33c83b31156 0xb2445788191166) (w 0x298402f80530242 0x117417840538056 0xac029832901ca 0x1f7a090c9ed00a7))))))) (q (q (q (q (q (q (w 0x124c3ed836517da 0x1a3416d81c38742 0x157c3ee42a78056 0x10a42b5827704c2) (w 0xca43ed87e509ae 0x2e92130c65716fa 0xe3e212805780ae 0xe9e26b8bd70d09)) (q (w 0x1e7c2ac86eb11cd 0xe640e089b10b8a 0x188c1bc8c3f0a6a 0x15ac1af85250ae6) (w 0x25dc07380eb04ee 0x4dc23043998652 0x1e5c389899f06aa 0xf0633189d70f3e))) (q (q (w 0x30e425d84b300ad 0x17142ab83891312 0x3ac07383990782 0x15cc311832912ee) (w 0x9dc2b5835f0a4a 0x2cfc01c8c3e80af 0x1df435d86eb12aa 0x304461f40398f0e)) (q (w 0x1b8c4ad8955167e 0xe45e083a9041a 0x14c429a85a90382 0xe613b856b06f2) (w 0xc4c2f885fb0bed 0xbfc09b84610e82 0x197a1ccc35506b2 0xe661cc870b12de)))) (q (q (q (w 0x1df41cc822508c1 0x1da44ec8c3f133e 0x2a1c2a484dd01ce 0xe3431288bd0b8e) (w 0xb6c13043a983be 0xac0908053054e 0xb6c04f87dc84c3 0x14c38142a78742)) (q (w 0x12bc35987688783 0x184c1bc850f0a8e 0x14e40ef838d0ad2 0xb6c15487df0a66) (w 0xf042c285ad0772 0x48402983a1054e 0xafa153c2610d1e 0x17142ac855704b6))) (q (q (w 0x21c32a83190b6e 0x1f1406b8317098e 0xca4227805712ee 0x1f843e585250d1e) (w 0x16f43e382770ad6 0x15cc16d802b0cf2 0x10ec3d040578c46 0x16a42db87670ef2)) (q (w 0x2b640cc86550a3e 0x282215fc317098e 0xd64105817116ee 0x2dda18cc7130dd6) (w 0x1cac02e87a10342 0xf3c20480950632 0x12c1ce8a3103f6 0x17142ac855703b2))))) (q (q (q (q (w 0xe415f87c50732 0x1f1c02b84cd09ba 0x9dc33c835f0b7a 0x23943f087e50ad6) (w 0x188c2b9852505b6 0xabc029844f0742 0x1a3c01581210652 0x15e1e082a704c2)) (q (w 0x9dc33c835f0751 0x1f843f287df0ad6 0x15c16d8329089e 0x48413084fb054e) (w 0x249a029c0530056 0x21aa02bc56b0ad2 0x1b7a090c0530592 0x21d4130c4d70d2a))) (q (q (w 0xa9e015812100a6 0x14c1d0809f10ed 0x16dc21d8708813f 0x131c56c86550a3e) (w 0x256c2d042bf862e 0x25841c486c914f2 0xafc3f98183178a 0x21dc26687ab0342)) (q (w 0xca4072897703e2 0x16f440a82a70d1e 0xac04f887d0cf2 0x14c36f80530242) (w 0x484130802a813f 0x27e45cb426180a6 0xc5c263865510ee 0x39451781830fe6)))) (q (q (q (w 0xe3401581210652 0x21d4347809f10f2 0x14c36f805304c2 0x4e00080b10026) (w 0x227a029c2cd1109 0x23ec010409f8cfe 0x48602980128163 0x15740ec8415113d)) (q (w 0x224451785250712 0x484015888f031e 0x27c00985810c46 0x98600982e30f9e) (w 0x188420a853f0041 0x28bc44f88951126 0x27c447802b031e 0xb8c13087cf054f))) (q (q (w 0x2c2130c1210026 0x1872058c5630b2e 0x2c6058889f0622 0x8a2130c01304c2) (w 0x14fc5a843118392 0x5c44b08a2f0d92 0x1224010889304f6 0x223440b868f0cee)) (q (w 0x10ac530888f112a 0xc66015832901ca 0xc641ccc2e30f9d 0xb6400982610242) (w 0x246401041218026 0x160404f852684c3 0x3dc27d8493054e 0x101a153c88f013f)))))) (q (q (q (q (q (w 0x1fd44e881830376 0x316c2ed897d09ca 0x1594449852516de 0x163401088370a52) (w 0x1a3c44f863d0c42 0xac04f8891054e 0xe6444a80530742 0x98204fc0130242)) (q (w 0x18220ddc5630b1a 0x5b2130c4a304fe 0x12413188310a1a 0x145c53c8559154a) (w 0x149431181ed011a 0x15f42c441ed8342 0x1a3c41b852700da 0x92e072824a80db))) (q (q (w 0x25fc44c806d0771 0x1714599406d9122 0x19e415a8b450d76 0x224c311852500da) (w 0x31fc448888f0496 0x14c15780e50652 0xac0dd83a106a2 0x4c090809f0732)) (q (w 0x1872009c01305b2 0x227a029c7eb1342 0x162c491406d8c3a 0x2a5c036409f920a) (w 0x11d423b8473111e 0x11d4447406d8026 0x1f642e887dc8243 0x118c08888168377)))) (q (q (q (w 0x19e42b38c4909c6 0x77c19988571132 0x221444988910652 0xb3c239863b10d2) (w 0x11e41a8868f0376 0x1b4090867708ee 0x11dc4468a950026 0x25ec009406d8026)) (q (w 0x44417088868223 0x2cc4458406d80da 0x312423284630572 0x1f9433c85670b8e) (w 0x21c4305860d03ce 0x14c3ee89a10652 0x1a3c16487d103be 0x1f6433b87df08e6))) (q (q (w 0x11e423a87db08ee 0xb543e940538026 0x4c23c87cd00a6 0x4e03682db00da) (w 0x4c10089870221 0x1e32009c01305b2 0x194c15e85b70bc2 0x5b40b78139023e)) (q (w 0x18f4151834910be 0x182c30b82c080a7 0x4462748c5080db 0x48c18d806918a5) (w 0x4e6009889a8243 0xda419f80810451 0x18ac20188e5141e 0x28b20ddc29b0a4a))))) (q (q (q (q (w 0xb420d6c9ad035a 0xcfc114806d04be 0x194c309864111ca 0xaac59181ad095e) (w 0x4e4009885f062e 0x161c2d6802b0cf6 0x1b4c54187c08497 0x2f7c0d687650896)) (q (w 0x255c125880b096e 0x135c45a891f0b0e 0x2984415818f0cf6 0x6ea0d6c0130056) (w 0x247c125c9290ae2 0x41436489551296 0x217c0d6890100be 0x63c26b88b50272))) (q (q (w 0x4c0158a611056 0xbfc2d98764820b 0x2e320d6c18f17be 0x100c0368929164a) (w 0x474032822904a6 0x10dc04781650236 0xa6c42f80690f1a 0x240213fcad9032a)) (q (w 0x864115827f0846 0xba419581ad1016 0xd6c3e0891f063e 0x9dc451862f06b2) (w 0x36c082893f0d42 0x16fc150882b01ae 0x1f9c24a818f14c2 0x4e41a888e91266)))) (q (q (q (w 0x244433d84d7116a 0x4160158013128e 0x4e20d6c2c70271 0x6b4082887f058a) (w 0x202a082c013116a 0x5e40c1882b13ca 0x184c47241ad8fce 0x283c5548aa10452)) (q (w 0x16b42c385ff04b2 0x111c13fc91f02e6 0x1a4c09c801310be 0x2c0443f42a7820a) (w 0xb463f381ad059f 0x11b404c80d70495 0xa1c1d8424b90be 0x17c1c685690d62))) (q (q (w 0x15c407981ba850f 0xa1c494823703a2 0x2554393824b09ba 0x298436486cf1056) (w 0x23a4499887f05a2 0x251c09c802b10be 0xa9c4808105116a 0x4c3f3891f0b5a)) (q (w 0x22d409c82c5058e 0x190404041bb8026 0x2394507833f0452 0x15d414d85250806) (w 0xd6c11985f0850f 0x1c4c2d98313054f 0x159c32e879f0f36 0x36c14389290b8e)))))))) (q (q (q (q (q (q (q (w 0x23a449982a101ae 0x9dc48f867910be 0x298441581bb127e 0x21fc2df89470056) (w 0x1f9c09c88b5058a 0x2acc61b42d18026 0xefc29b42e1867e 0xb840e785b911ca)) (q (w 0x24a42e38567068a 0x146c18b885f050e 0x131c22480690222 0xb841d680f285c3) (w 0x62c40587c1062e 0x19e414d81710306 0x1df4153431984ee 0x150c3b889d90e26))) (q (q (w 0x9dc33c84670942 0xa9e2b385c711fa 0xd641ef82330aa5 0xc4c38882790be2) (w 0x3fc3a686cf0da2 0x19e42e38567054e 0xa9e26e84df04ee 0x15d414383a301e5)) (q (w 0xb4415389290a4a 0x21fc530882b0632 0x217c4748933058a 0x22d44a381390056) (w 0x1f9c0dd893f020a 0x1202153c013123e 0x287406b871103b2 0xb3c13b82a10da2)))) (q (q (q (w 0x24a431582c510fe 0x251c33c829b13ee 0x109458342a19202 0xcac32d822f04f2) (w 0x1c441ac835b0646 0x1b3c3688b050626 0xb3c13b805f0ad6 0x19e4474893310fe)) (q (w 0x251c01582a1058a 0x6ec49f8139116a 0x4c15389010fce 0xb040b0851a8543) (w 0x23ac1c281f907ca 0x51c0e780d30a6e 0x2dc11489710296 0xaf404386410c8e))) (q (q (w 0x35c292862b0806 0x217c4fb8c2d1252 0x6ec49f86790536 0x20ac0b88497128e) (w 0x17c08284c702f2 0x202c18b82c510fe 0x22d401582a10306 0xa9c4808139123e)) (q (w 0x5aa05bc0130fce 0x47c38b82bd011a 0x10ec222878d0c7e 0x131c05b84cd0a36) (w 0x62c415880b0f82 0xa840b881790306 0x1f9c48f82a7092e 0x22d409c802b10be))))) (q (q (q (q (w 0x22d416381050026 0x277205bc0130272 0x4e42c98977035a 0x39421589110652) (w 0x2dc01587e7128e 0x6b40ae41058026 0x10ac48883290272 0xac3f3894701ca)) (q (w 0xb9a0a3c013016e 0x4c01582af06a2 0xca40ae4161816e 0x2cb42fa415d81ca) (w 0xa641ca85c5175a 0x23ac1348211006e 0xa7415680cb00ca 0x23941db871b0452))) (q (q (w 0x14940e68c1f0ee6 0xe8442f89290ade 0x247c0e5858f0402 0x3943c88786835b) (w 0xa5406580648377 0x171c0dd85f504d2 0x12f41ee83e3035a 0x90c22488310a36)) (q (w 0x202c3e088d7098e 0x5740b881830316 0x58410080210b1e 0x51c49f867918b2) (w 0x133426f84dd123e 0x10ac4158911020a 0x24cc3f380e514c2 0x2dc194813911d2)))) (q (q (q (w 0x19600989470056 0x8c03380f10289 0x122c06784c7062e 0x9545484023833a) (w 0x8e414981c70446 0x22c05480290146 0x112406480d111d6 0x6742458071090a)) (q (w 0x1f04034878c8053 0x1c4c4948251031a 0x281c3cf81d903be 0xca418b82ab1362) (w 0x19409c82d710fe 0x135c48f85ad016e 0xac00989470cf6 0x202c5888bde8193))) (q (q (w 0xac26b867b0192 0x32605b8013128e 0x2444349897305b9 0x3dc1d089470192) (w 0x32605b801300ca 0x2b6403485c90f19 0x15d41c4880b0532 0x1d84494846917be)) (q (w 0x1e740ec81df0e92 0x66c4d88a070f32 0x10ac2f980d70f82 0xca448886a109ae) (w 0x24fc33c89791056 0x247c16b887f0192 0xd4415780650272 0x4c05b89470056)))))) (q (q (q (q (q (w 0x1fc5fb800882bb 0x514077815b023e 0x131c18b80230296 0x8e0ce848b019e) (w 0xe04261843d07f1 0x23ac04b80110b6e 0xbc1cb839b0106 0x14942ba829911ca)) (q (w 0x197c0ec89290b8a 0x256c4b782b312c6 0x1f040c383590e16 0x19e41a883290052) (w 0xb5c43f893f04ee 0x8c405819d0916 0x258c2ba8928805f 0x1aec512879f06da))) (q (q (w 0x3bc15a83830dfe 0x20ac0ae802f01ae 0x32449f867912f2 0xca409c8065123e) (w 0x4c4a3802b016e 0x68c58b8284805f 0xc5c14c88e50b92 0x24a440585710a4a)) (q (w 0x2645ef81a50712 0x1d8443f825108d2 0x76416b87130e92 0x247c3cf87990f3a) (w 0x20ac06b89b1140e 0xd4442f85bd0856 0x2dc19482af0272 0xac33d802f1202)))) (q (q (q (w 0x251c48884d7020a 0x6f415640658026 0x185c06783170aba 0x12bc592880b0c16) (w 0x11a423d8bdf0712 0x1e7429287490ec2 0x26c448f81d90f32 0x41433d8139140e)) (q (w 0x24a41a886a109ae 0x2444032893f10ca 0x240401580b70652 0x1960098947005e) (w 0x5542ff85d3141d 0x14c40e883850886 0x1a4c2b88525046e 0x2cc42a3407f8b5a))) (q (q (w 0x15a40ef82b30107 0x1fc43f8929071a 0x24fc0a3891f05ae 0x2dc194813910be) (w 0xbc48089470056 0x1d4a064c0650026 0x126c356820d05d6 0x11641be8c3f074a)) (q (w 0x1dc4f888ea828f 0x33c0a2814b0236 0x12bc09b87c11016 0xe240a3846100ba) (w 0xd641aa846905f6 0x1bac4cf874913fe 0x1e640ec81db0e26 0x35c073879f0f2e))))) (q (q (q (q (w 0xb7c4d88a07033a 0x23a4499810512ee 0x20ac03283290272 0x9dc1af80b70b7a) (w 0x3242b5802b0cf2 0x4c4a3802f1202 0xd5409b822480bb 0x1c2c09bc46106b2)) (q (w 0x1bf44ad899f0626 0xe3c1d841478df2 0x4da0aac56b0756 0x28d4389899f0f0a) (w 0x30fc0aa872b0e46 0x15ac07380eb08ce 0xbac08c413784ee 0x1bc405786d50262))) (q (q (w 0xdec61f835906aa 0x1bfc4ad81470e16 0x137409b82b5163e 0x15ac13b835f00ba) (w 0x13ec19488e91266 0x32433c85bd00ca 0xbc48080b70056 0x118202ec013128e)) (q (w 0x1f9c08285a318d2 0x24a460f8379132a 0x17443f80210aca 0x4e449980c9123e) (w 0x251c01580b70652 0x13ec009802f1202 0x303409e402f80ca 0xc54340885f02f6)))) (q (q (q (w 0x18340f3891e80bb 0x2e0418a812317c6 0x18f442f86810ac6 0x22d4348802a80cb) (w 0x4c09c802f00ba 0x3a43f1802a815f 0x22d448080651056 0x4c09c802f00ba)) (q (w 0x267c2578bcc816f 0x247c37c84ad0e2a 0x2fcc49481df15aa 0x19441580b7099a) (w 0x22d4340863d0056 0x240409c802f00ba 0x48c5f240658026 0x161c5508b81141e))) (q (q (w 0x247c340863d10be 0x2bc064c82b016f 0x240409c802f127e 0x39432c41058026) (w 0x1e3c064411981d2 0x464236874f0d76 0x22d4340802b020a 0x4e4017893f00ba)) (q (w 0x322082c0131202 0x4e402e88b501d2 0x326009802f1202 0x20ac2e283610cdd) (w 0xc5442f84d90502 0x24a409c805d116a 0x18f434084cd17e6 0x2402098c013005e))))))) (q (q (q (q (q (q (w 0x2a8c48f40b7816e 0x1464257846106f2 0x1b444b087e71306 0x1be437f8389133e) (w 0x20ac1138ad50e3e 0x4c44888447016e 0x2fcc49481df0192 0x24040328105099a)) (q (w 0x22d4340863d0056 0x4e4017893f00ba 0xbdc49440658026 0x32642f8569033e) (w 0x18f452186c50369 0x1adc04c41318d02 0x4c4494838d03be 0x22d4340885f0192))) (q (q (w 0x4c09c802f00ba 0x24a403f891e8133 0x3a405789591222 0x22d442f80991056) (w 0x4c09c802f00ba 0x2fac55040998742 0x77c38f891f1056 0x13345f98929071a)) (q (w 0xac42f80650132 0x17445a86810c7a 0x4c09c802f127e 0xbc05b893e80cb) (w 0x20aa04cc0130272 0x36448f40af96d2 0x26441584d91222 0x1a0442f8901020a)))) (q (q (q (w 0x21fc09c802f127e 0x247a04cc01300ca 0x48c5f1860d0142 0x15dc18a86810c7a) (w 0x26543f340a190be 0xac050882b01da 0xbc49f806510fe 0x1af205bc0130272)) (q (w 0x13345f98929071a 0x264050882b016e 0x17445a806510fe 0xac009893f0d02) (w 0x196017863d0272 0xaf4090825f0545 0x217c25784b71016 0x26631a89110c7a))) (q (q (w 0x81c12686ad0ea5 0x1b4c37589d915ee 0x26428187650eb2 0x247c14389290ace) (w 0x18bc148835b05d2 0x9dc42f88e91266 0x63c14d854b03b2 0x19f409c82c70fce)) (q (w 0xbc45a86351222 0x26601580650026 0xf0c61e852b0ca5 0x14c00580410996) (w 0x7fc1e783d5081a 0x247c14385e30db6 0xa8c12f8af50aaa 0x36c0718099099a))))) (q (q (q (q (w 0x18d42a587e7092a 0x18f442f82c70692 0x35c032887f0bce 0x22d431481390536) (w 0x1f9a020c02f0026 0x20ac06f8099858e 0x4c45a80410143 0x1a0c08c40418272)) (q (w 0xd2c3aa40b79222 0x16e43c68541012a 0x153c00783f7023e 0x4840a581450ca6) (w 0x202c06783170326 0x18f442f84af096e 0xa7409282f8801f 0x283c11480c98686))) (q (q (w 0x65c091878d0d46 0x24a42928bf111ca 0x18f442f85630ace 0xac41bf820a81b3) (w 0x1bac4cf835908c2 0x140c3b2875b0e26 0xf6c4058189134a 0x39c13b81230242)) (q (w 0xac06b800f0cfa 0x3943f3891f01b2 0xbc03280e91056 0x1e3206dc0130272) (w 0x65c50782290192 0x14943518bf111ca 0x32631e885f0aea 0xc8417f80190365)))) (q (q (q (w 0xd6c0f1820b040e 0x1c4c35d86eb06b2 0x77c0c485030eca 0xc841178218820b) (w 0xd641ad81e3040e 0x1d9438986bb0dd6 0x26e2092c1df0a06 0x2c5c04784370276)) (q (w 0xbd2098c0710326 0xa542dc829304ae 0x6443e081310ca6 0x33c18b8193024a) (w 0x32449481051016 0x247c00780d901b6 0x4e41a888e91266 0x21fc13b85e70c7a))) (q (q (w 0x3a441580e701ae 0x2dc33e80e50fce 0x4c01789010082 0xf206dc02b00ca) (w 0x267c3be84610036 0x1da44ec86bb0dd6 0x24a40ef85470ee2 0x247c00780d90192)) (q (w 0x133423384d5099e 0x1f9c05b867d01b6 0x3a407280eb1056 0x4e447480d70082) (w 0x21fc13b8901005e 0x6e032802b0026 0x1c1419882170601 0x12dc25889cf0e0e)))))) (q (q (q (q (q (w 0x10617485030a0a 0x247c2d580d90be1 0x1c1c3ba8331042e 0xa8c1e686c30b8a) (w 0x10426684d5099e 0x1d9414880ab05d2 0x1b4c3a683130e22 0x3fc33e86cf0da2)) (q (w 0x18d43f38911031e 0x23a4499814d058e 0xbc31e86570272 0x22d4032802b04ee) (w 0x12643f340418026 0x4e4163802b0026 0x6c020882b116a 0x2de009890110fe))) (q (q (w 0xac00980ed0fcd 0x247a06dc139058e 0xd0450789af0b72 0x36c266866d068e) (w 0x2dc488868301b7 0x22d431480411056 0xbc31e813910be 0x6c009887f1202)) (q (w 0x16dc10a85408083 0x7443298baf055a 0x3bc18b8193019e 0x12bc25b800f1016) (w 0x24a2007c63d10be 0x3b60ef80b78192 0x62440588590242 0x4e448f800f13ce)))) (q (q (q (w 0x1f9c032867d005e 0x416009802b0d2a 0x1c4c0828a4d1055 0x9dc009846d0e9e) (w 0x41601580650cfa 0x24a40ef8567040d 0x8bc40585410d46 0x2ac4e3822b05fe)) (q (w 0xc8419286e70eca 0x1bbc3a686cf0da6 0x23a4499818f177e 0x49633e827710be) (w 0x165403081910155 0x81c01e80190d7e 0xc4c3b084610416 0x1bf437f899f0dce))) (q (q (w 0x77c15b89750df2 0x36400780c91252 0x20ac09287e7123e 0x133426c84d5099e) (w 0x4e4499867d020a 0x9dc480802f0c7a 0x194015801310fe 0x3fa00cc0410036)) (q (w 0x25cc05740618306 0x1d3c35d86d300c2 0x10400d802b08da 0x1a0c31e89e11016) (w 0x4e401780191222 0x3b448f40d98026 0x184364895b056e 0x21fc480802b12e6))))) (q (q (q (q (w 0x278440580410036 0x6448886830c7a 0x13340098139005e 0x11742f740ed81b2) (w 0x4c619381058fce 0x77c0ed86a70e39 0x11bc17e82ff03ba 0x1aec4aa835315aa)) (q (w 0xc9c3a1873d0e26 0xf0c0878520826f 0x11843c683790866 0x26d425784bf0986) (w 0x11bc1a9838905f6 0x1bfc4ad8a250e16 0x4c419c8137056a 0x20ac19384e1044e))) (q (q (w 0x202c06c84cd01da 0x64488868313c2 0x21fc13b801b0082 0x18f409c802b1266) (w 0x4c4808065005e 0x6e16b87e68033 0x4e416288b501ca 0x1a5400d40418026)) (q (w 0x4e401582c5116a 0xdca06cc0190026 0x63c5df8a2f0a7e 0xb5c06487e71252) (w 0x133426c882b123e 0xb1445a890101b2 0xbc499802b0042 0x6402080130272)))) (q (q (q (w 0x1b4c030801a81b3 0x104015846d0e9e 0x18f44f0880b0032 0xbc06c89110d06) (w 0x2da00dc0130272 0x256c15b891f0a7e 0x60c0308a2f0d92 0xb1445a890112e6)) (q (w 0x104499802b0042 0x18f44f0880b0032 0xbc06c89110d06 0x6c26680130272) (w 0xc9c16b81048037 0x22d4020801b1056 0xac0098019058a 0x119c17640198272))) (q (q (w 0x10a416387e70352 0x4e401580130cfa 0x28200dc01900ca 0x4c00d89110c6a) (w 0x173200dc02f0272 0xc84192838b0ef6 0x11a45978bc10466 0xc4c1ad83591296)) (q (w 0x1d643af871312aa 0x9dc2b585050eca 0x26e2020c4290cfa 0x46c03d809b0246) (w 0x18c03588eb12e2 0x1f0418b80cf022a 0x5c40c481911016 0x1d7c533835a80c3))))))))) (q (q (q (q (q (q (q (w 0x28d439387130f0a 0x133c61f81550e56 0x184020846709aa 0x13ec33e84290922) (w 0x18f432b88e91266 0xac13b856b0742 0x20ac07580e701ae 0x18e07287e701d2)) (q (w 0x18c48886cb123d 0x3a4072882b0fce 0x217c06b801b116a 0x179c01781390026) (w 0x93a00dc01900ca 0x1b9c189836f0b3a 0x2c14367837b045e 0x287426a84cf07fe))) (q (q (w 0xf8402f80ff05da 0x9dc2b5818f0352 0x24cc04c84290cfa 0x19409c802b11d2) (w 0x4c45a801b0032 0x1a0c06d882a8133 0x18a404c89110c6a 0x18f409c885f116a)) (q (w 0x266009887f005e 0x135426781251055 0x19f40d48499099a 0xc5c4de409b8852) (w 0x1d644058bc109fe 0x1d2c4aa81890626 0x15ac499846d0082 0x286214802b0cfa)))) (q (q (q (w 0x8cc19083250de9 0xd6c1ac89ad007a 0x1d7c389899f0626 0x141c52787650eb6) (w 0x1694494403d8cfa 0x15042fc86a30efa 0x64c3298baf0b52 0x18f442f8317019e)) (q (w 0x19f42578335016f 0x247a06cc4290056 0x19cc30882ad03a2 0x23c0ac80a3081a) (w 0x1ac03b8b170282 0x3bc18b80cf016e 0x644030880b0f82 0x36401e81710312))) (q (q (w 0x136426a84cf1056 0x26c3f380a1099a 0x13ec33e84290922 0x18f432b81391266) (w 0x642b583a1005e 0x6c032802b04ee 0xf604c801310fe 0x189c48f8719015d)) (q (w 0x25643a789290d76 0xac00c885f08da 0x1a0c04c887f0036 0x4e4017803d1222) (w 0x6fc33640618026 0x1b24494895b0c4e 0x6c00c82f10776 0x1a0c31e809910fe))))) (q (q (q (q (w 0x4c017803d1222 0x147204dc061099a 0x42c15685330c96 0x3bc2cd80d103a2) (w 0x1b2c30686110c4e 0x217c0ce891f0e32 0x1c2a057c6830742 0x77c38f40cf9636)) (q (w 0x1e340448929071a 0xbec4da84bf0986 0xc9c0ba80cf06a6 0x26c3f380af1056) (w 0x27844058061099a 0x26401e89110d06 0x4c43f82770036 0xbc31e81390056))) (q (q (w 0x6e00c80650bce 0xc408b83071685 0x24a40e5852514be 0x842b18565123e) (w 0x19400c83a10036 0x4e4009885f1266 0xa7408b4019805e 0xbe16388b48037)) (q (w 0x11e43f386930232 0x4c23b84751222 0x26c2018c1390032 0x61c1ac870b12de) (w 0x22d440587c10652 0x1f9c16380230052 0x244423b890108f2 0x119406b835108ea)))) (q (q (q (w 0x251c33c81390032 0x21fc018893f04ee 0x3a401740318026 0x1f9c09c80311056) (w 0xc6009801908f2 0x1134054841712d1 0x1f0403881af109a 0x111c349826904ea)) (q (w 0x111c13f8138807b 0x11d4488885f0d26 0x4c00c84771202 0xad437d89b080c3) (w 0x1f9c16388b50652 0x4c4a3801908f2 0x19600989470cf2 0x1f040c380cf06b1))) (q (q (w 0x9dc33c83510052 0x22d4194887f127e 0x202c271882b058e 0xe0c0e88a5c8053) (w 0x25a4049802901de 0x25cc0ce84cd0c92 0x2444271882b0046 0x240423c87e708ea)) (q (w 0xbec009801908ee 0x80c03a8b068053 0x16a415c8bc103b6 0x194c4ad86c10626) (w 0xd6431f870b0e1e 0x10f421981870f1a 0x71c28d87c1083a 0xbec17f82fd0052)))))) (q (q (q (q (q (w 0x19e423988e91266 0x133443f893f04ee 0xca4011880b033a 0x138c41582c7116a) (w 0x11e43f384771202 0x4c00c84751222 0xa406783548053 0x19416388b50652)) (q (w 0x19e413b891f0272 0x1f9c0188061127e 0x251c00c887f08f2 0xc0c46640298026) (w 0x6423c87e70052 0x102c0d540298026 0x25a42758b788063 0x1a0c4808a1f0062))) (q (q (w 0x43415640319222 0x1bf437382070382 0x24a40ef856715aa 0x24fc2d389690112) (w 0x18f455083f5136a 0x6bc3e082751056 0xb1c45a81b1119a 0x15d430740618d06)) (q (w 0x77c49486270a4a 0x1c2c4ad8ad503b2 0xbec507806586a6 0xb1c45a832700c2) (w 0x233413a8139123e 0x5c40d781b10f82 0x1a0c4b9882b0062 0x11cc42f887f0052)))) (q (q (q (w 0x11d448884790fce 0x4c00c84771202 0x1f9c16b81388053 0xa4009801908f2) (w 0xe84164812c8027 0xa6570842a8033 0x30405a87390eae 0x2b844554075817e)) (q (w 0x24e05f80c1016a 0x24c455842b1245 0x266239802b0127 0x2d43fb8029101d) (w 0x8a2014c0bf0182 0x184c2ff88e50bb2 0x16b455481fc8137 0x2b6404c80751542))) (q (q (w 0xac01483171672 0x2662c8868d08e6 0xbec1e683db07dd 0x207c1c886af11e6) (w 0x77c34380c30312 0x16b419e87df0f8a 0x2b407587dd018e 0x1fac33d842b0652)) (q (w 0x2643f089ed0f9a 0x1a3405a84730056 0x2a84554809a8133 0x1e0c21a89070b5a) (w 0x310c18b8b3915b2 0x2662c8868d0132 0x219c3e586b91075 0x11cc01580991096))))) (q (q (q (q (w 0x21ac0f488b28133 0x26e05a88b9115e 0x2c320829d0a15 0x28ac2ef8b470452) (w 0x2e8c472819700ea 0x18e443386310a4a 0xa431b892315b2 0x26404d80e50856)) (q (w 0x1c02005c4730056 0x1b743b28a4f0dd6 0x2ac21384b5018f 0x10141c985fd0d5a) (w 0x159c4f184cf019f 0x2d4005892d03be 0x2ec0c780c116fa 0x250c44182771276))) (q (q (w 0x26404d80e50856 0x81a005c4730056 0x24f2068c2b709ea 0x31437586e10ace) (w 0x5c40c4879f0bd6 0xd442af89d70cc6 0xca426b87e504ee 0x10ac07580ad01ae)) (q (w 0x1f443f589790f8e 0x1f34062c7dd16fa 0x11cc01580990016 0x29e40ec895c8017) (w 0x1ee451580590316 0xe8c0cb80470f06 0x1f6c43a84730a4a 0xa2c48a832906a2)))) (q (q (q (w 0x8bc0e240d98742 0x1b9c385820706aa 0x1ab437e895b0dba 0x77c2b386250572) (w 0x241c06c80db9212 0x2d431c863715b2 0x208c487887504ee 0xca44bb84cd12f2)) (q (w 0xe8414580e516fa 0x11cc48a802b0fb6 0x1f6c62180c10176 0x4b400c80990016) (w 0x2e1d0801308e6 0x26623c84750fb5 0x75c01280330795 0x2a8432782ad0b6a))) (q (q (w 0x1d43058611086a 0x164459c8ad90c76 0xa418b80b90d1a 0x12c43ac894c804b) (w 0xce23689e712aa 0x1d3c61986d301c1 0xce072846d0066 0xf345d689a30155)) (q (w 0x2ec0608c3309f2 0x2d1c2c186c880eb 0x149403a803701c2 0x133c26a892d1692) (w 0x2d4441893b0066 0x77c2b380ce80eb 0x27c01984cf00ea 0x24ec4a182771246))))))) (q (q (q (q (q (q (w 0x26c072842b1106 0x63c05d802516fa 0x2d41d0802b0182 0x18340f387dc804b) (w 0x1a342c8863b0c16 0xac01287cd018a 0x2b3431d40258132 0xc5c3468591120e)) (q (w 0x1640c5873e80eb 0x14941d18046813f 0x27c3dc80db0b16 0x9dc41184cd120e) (w 0x2df4487897912ee 0x2ec19480e500ea 0x21d448a88a90182 0x2d401287db1886))) (q (q (w 0xe84005812d0032 0x26401583510026 0xc5c1dc80928017 0x222a00cc02b0052) (w 0xffc369845b0eca 0x15ac02f84290206 0x10ac44189051286 0x63c00c809b01ca)) (q (w 0x1a340e140198056 0x15ac1d387dc804b 0x1f7c01287e504ee 0x1fac3e883650652) (w 0xac00c87d90f9a 0x241a00cc2c90132 0x1e4439540258772 0xe40b1842502ae)))) (q (q (q (w 0x241c2b985250053 0x1ddc1d984dd1212 0x2df448789770ad6 0xc5c19480e5004a) (w 0x21d448a88a900be 0x1f6c47a890b1886 0x416480b50032 0x4c04c802b0016)) (q (w 0x660e080d08017 0x9600582db0001 0x11d401cc2db111d 0xd62005c00b004a) (w 0x77c1a64025826a 0x2bfc10c4047871a 0xa441ab826b04e2 0x81203ac18f0cf6))) (q (q (w 0xb0435681d91616 0x24e06b80fb01c6 0x814257853f1459 0x1ab43058b0b0ca6) (w 0x19ec07d80e30126 0x172c2184093831e 0x1d6446d8a450a0a 0x12bc25884b50da6)) (q (w 0x11b44f3874f12aa 0xac0c7867b09ae 0x2c2c106409b88ea 0x3ec07180930d5a) (w 0xe8414389290136 0x1ba405d80c110be 0xcb44158323063e 0x1d419488b50536))))) (q (q (q (q (w 0x19ec07c87110f3a 0x16b444d84d7017e 0x4c01581e9127e 0x24e23a893311d2) (w 0x140c110841f1421 0x1b4c3ac81030a0a 0x17c125874f12aa 0x74407980931202)) (q (w 0xcb445a882b123e 0x2bcc0e080750652 0x1c443ce8317127e 0x2fc07c889b03d2) (w 0x1f9c48680c1031e 0x23a449980130172 0x19ec1a884d710fe 0x247a03ac4750056))) (q (q (w 0x9a42f440938016 0xe5430181d91426 0x1c6c1fd85c9031a 0x15b40cb87730f1a) (w 0x16b42f3853b0a4a 0x26e59185870742 0x1a1c29e8a050cc5 0x35c04d892903be)) (q (w 0x135c194897701d6 0x22d44bc882b0326 0x11d401583510cf6 0x281a04dc5ad0556) (w 0x65c3c6818d03b2 0xca433d84d70a4a 0xaac2c384750056 0x1aac10440c58b5a)))) (q (q (q (w 0x26c062892903be 0xc5c26d801d002e 0x3ac07b8013025e 0x22d426b832912ee) (w 0x11d401582c70cf6 0xbf45858024803b 0x1ab43b289db0e26 0x30c5ef8189096e)) (q (w 0x26e33d84d708ea 0xe1426483f10295 0x24a42b885250a62 0x16b400e890106ca) (w 0x202c0c983170172 0x136c00a89791056 0x24cc47480ad0136 0x25dc00980eb01ee))) (q (q (w 0x19ec26b88b50652 0x7623a802b058e 0x27cc0b2804d01e1 0x1e4149825504a6) (w 0x23c21b80a30152 0x64c03880690f1a 0xed451b893c818b 0x31448084290ad6)) (q (w 0x9dc2f98ad90f82 0x5c00e893f0d42 0x202c26d8015003e 0x3ac41580930136) (w 0x25dc4bc80d7015a 0x226c16388b50652 0xd4433d807501ee 0x251c23a84d70056)))))) (q (q (q (q (q (w 0x24cc474887f1222 0x22aa005c0130016 0x2b4c409401d8592 0xf640048011001a) (w 0x188450185d50bae 0x13cc1ec401f8cfe 0x534177801f0a82 0x19fc56c83150c42)) (q (w 0x11d449240759672 0x133426c801e8127 0x1d4610831f124a 0x188423a8ad91672) (w 0x200200fc3150cfe 0x2fc3f8409b817e 0x3a437640c58f96 0x2b6403a801f1842))) (q (q (w 0x1f7200fc67f0c42 0x7400f80758136 0x26e1648a56803f 0xa0a067c0e50fb9) (w 0x15fc5f88009001a 0x2943dd40098c42 0x63c0818a45009e 0x1b6c20687dd08ea)) (q (w 0x1bfc5018b570da2 0xc7c49282b5099a 0x188431e8009075e 0x11d401582af0cfe) (w 0x1ab449786f28013 0xb7c19083250cfa 0x2d423a892513ce 0x8b450140d1855e)))) (q (q (q (w 0x63c05d80d1099a 0x188423a802b0182 0x18ec2cc87dd0cfe 0xa7c06780090926) (w 0x8ec12382ad0c36 0x86c10e822b0482 0x26bc2ad8c5d095e 0x2e418b8ad9139a)) (q (w 0x7433f86210c7a 0x2baa004c075003e 0x2ca429c84930bae 0xc1c154863b018a) (w 0x16b4550858502a6 0x7633f86210c7a 0x140c40c84cd100d 0xd64388876106d6))) (q (q (w 0x19f413b8bab063e 0x188441d88b30eae 0x2734257850115b2 0x1f440c7867f0c7a) (w 0xac0098a570592 0x20a200fc475047e 0x24c26684d9100e 0x1d4442d8bab063e)) (q (w 0x18f42808ad90c42 0x17c2049c0e50cfe 0xc4c15c81030406 0x1c34387895b0d9a) (w 0xc7c2e283590e16 0x279c26684071406 0x19fc310867d04ee 0x7404980e5031e))))) (w 0x273425784750056 0xc5c4d785a90c7a 0x938cfe 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139547607003365464),(3,9408884439714383716527),(4,347130056145608490370827127909127945527317),(5,139654957105320),(6,119860593524871),(7,23295503726827040596861442950960337893977779535937),(8,119860593524883),(9,2072596),(12,49872027229595155579584534),(13,5172588922933209200870204217041058),(14,5172640921855578993627314282233877),(15,347130056145638202442964145042159412101161),(16,11342266472),(17,626472621581158682318662246553),(18,96718788228421267482714133),(20,52474613196983716375724570340271349251845268278806087366000182819021324984328),(21,16979263552),(23,136351589802038),(24,631425893744192491540676411416),(25,1427401517950046715884787131679572501884772373),(28,136904231297120),(30,42041866001034779077653400076769697833),(31,1134994527540666500),(32,171521090423769054289947713831345808810016),(35,886403455692537632953423290409),(41,347130056125328556043049440413294567538830),(43,1080990361453142057),(45,12806814047938854129581629346953561588322248563325376879861782),(46,9408979024653212639413),(48,347130056125328556949743796118166772588585),(49,347130056125209680852691724097593656287255),(50,23295447949097931558697137578952902248956143337503),(51,68009493665100585403318407),(52,9335083938325132976273),(54,1130507972356915350),(57,5030485767082559842749099499069495),(58,125354795794453),(62,71335072983972358841933965),(63,626470506182461410583694975138),(64,75566387139594359240351927),(65,1400676665629655078),(67,77380587539285585618550941),(68,9408979015306290381007),(73,23295503728188170531040617084302380698342353215509),(75,68010157747890537482051728),(76,15033630809),(77,9187293786012018720789),(79,2596366326361660222391818263904273),(80,23112782571034903046827461688310844757549410230294),(85,106390195001530327132381216),(87,347130056125355791631862453085075160637513),(88,9187491957590903996488),(90,1491011),(91,104913621903541024587978563452655332930141510163404885426941853718),(98,89620667891733),(99,302340936485897737487968381061118035833319997757980676),(100,5172640921552978603841084628312223),(106,2810177),(110,11437274089914821238809),(119,1116980129031184516),(121,1116993323573371012),(122,15975348768584748933125),(124,8701470671003929588632694506594325),(136,1117016417612955807),(144,2843689419778691533584469217897470261767897153),(145,1148554259388268703),(147,9408879935013365555335),(148,9335137994716411764893),(153,792301272474824569175759085589),(159,84628386437721348412481553),(164,67405731857672160349945996),(168,1085493418036633764),(169,9408979020804116619421),(170,29962043701681905977858710483761782964475029241862),(185,9335137994716411928752),(187,38689205310397981164560413),(192,77380587539282836839481501),(194,981897982156275784),(203,9335097462319832735945),(218,1148557009375518910),(219,2854839792045710713253324608205346429715324982),(227,8302034753246343667857),(228,9335097462319832473769),(230,1040457421494231173),(233,1139543208956854360),(234,75264709141079201391853694),(240,89464348038143194538647559),(243,633901773896662857967342469301),(245,2821381865775824817570668438562002186334035989),(246,338959789750936135161448032571533221421201),(247,4685981958111478087702),(248,2596428230315353859132041122201617),(253,819750800968704134),(263,348491518001465396222339823313724573655202),(271,2587198179232176568562623363005234361198428208),(275,633901773822222771754597883935),(276,102266259734690),(280,160536012824580),(287,139100301885528),(290,633901773896392598000375668760),(302,74357461319985226751139983),(304,348491185613324434294361347722375872241833),(307,633901773564567404400195633314),(310,1148550411634647238),(316,911162558709727164256689332265),(317,633901772974213047245461520543),(318,96718788444595699803611168),(324,435603970127307272394380455255524860362777),(326,77380144848956864553394321),(327,5132063710249974631010828966666388),(328,96718788372538105765691417),(330,5030582336078359036587660882903185),(331,1080969475564830864),(332,1071984270166769830),(338,77380661380308926490812592),(349,3246942243035348779030),(351,348491185207636623906948595775348084449320),(353,9372067505057135591496),(357,9187514495925509423176),(368,104090618424343588124867048821545902731012305754274498141621714985),(375,9408979023553700946079),(376,84628054328774027229995028),(377,59243416400319521383055493),(386,851279847053607069),(388,846808416751306061317510201414),(389,77380144848956864553672879),(390,572005534878973983),(391,62569327476830355533693064),(392,626467786025566769132109897890),(393,3481969),(394,1148557009375109293),(398,9298023808193998979227),(411,3311834905331156687936238983956703413318860804),(412,119307280056392),(413,557135889458790364289495687303),(415,860288145685758111),(416,1148522920622260386),(423,5152281742740121736583994464714894),(430,631425893670518143174103523485),(431,316951037621262698253891739696),(433,1860043827621445670),(435,1148557008301424797),(440,108312969494662),(442,14631461010),(443,5132058759699407531524040141357188),(450,112163609419908),(451,631425893781158075222600523957),(462,113263121064070),(463,4645206652204947395214702049034374),(465,8560320698774204096645),(467,41376907172438875636908445297187209264),(473,38387564205347879715938312),(476,9335174030110769086652),(483,945861454095721044207530156126),(486,15053020595190753755202),(512,74357498236005667501695111),(513,8523220018653901873302),(514,31435871735614796516868121),(515,1148557009912316094),(521,1720445434923065375),(528,576514084791640089),(552,4868352776762445137906007257776264),(554,1144046262788145326),(558,154485544902678),(559,9408843892469632532504),(565,316941969976567251741429727254),(591,12857067688863154645622742879977982214966505651149456091308072),(596,108313439338637),(597,9187564039927510933664),(598,1148557009375502556),(617,77078245444448234050519202),(636,30830486416546749686530052),(638,347130055800810002384696491601983043731477),(640,9445872513899338244253),(647,9445872513900143747292),(672,77075699505508196780597405),(674,1148550411634647206),(677,9408663734191356371094),(678,71637415128356456089854150),(680,89766579425510451889864712),(685,1148557009912176828),(699,77078356138414129206861986),(701,423368603690311705),(713,423368603690278932),(723,633902378470167539337812926622),(734,576530576191184927),(736,1135039063399170220),(737,633901471333153050184327495884),(740,591805161882311353947127013526),(754,1144046262788087982),(766,32040334654432609967423492),(780,8301958157414907936913),(782,1148554809748234456),(786,463919144291983367),(790,609136625549358419378934169671),(802,1148555905367113890),(823,1153061708313116862),(824,310374907631947240924395466014091417723028),(827,1139547610426384585),(837,9408965514402811355295),(840,53330676473887),(849,9408965504507206557855),(850,67103463518287554891923598),(852,1787965337157812228),(854,1823994134176776196),(855,1842008532686258180),(858,1544805049455853630),(860,572010483352526873),(867,316932297389270077608584019990),(870,3449113),(872,3514649),(873,3547417),(875,3514655),(876,3547423),(877,131957436235919),(882,3449129),(883,3481897),(885,3547433),(889,1819512527466643500),(891,84628054184646193696653319),(893,3137847),(905,3547457),(908,5192928284428498092628277156135071),(911,3246942244684616220703),(915,3481929),(918,14942340130748496445506),(920,14610298741271156064322),(923,138548264091780),(924,1144034165945630846),(944,3514721),(945,1035947774888738918),(956,981897982155882520),(961,1008926177124515936),(964,98965845491844),(966,136354073264332),(967,170428664832031),(978,42540468506031001343955463962147152022),(979,170980367073302),(980,1148541615004549255),(991,77379738772830982207438876),(996,1148554810352263394),(1014,711654513232298005),(1027,5192928284428498092626627888693407),(1047,89464679944441726964645896),(1057,5192928284428498061084938158391454),(1068,423386747175747606),(1070,9408961006405741690977),(1080,9445854497301805670601),(1099,2596388618048186536244432121233440),(1135,71939277553794800009076881),(1138,9335097462319832539309),(1141,136349240836228),(1144,1013429776953188487),(1158,136349912072213),(1176,9408979015306290380975),(1180,68009493660596985775947921),(1182,10920940892388331790341),(1190,555399311443214344427040748572495107866656),(1194,3383639),(1197,3383607),(1198,217896187293743957622208512008),(1200,1261038134381191188),(1201,14093884491596093202494),(1204,1139547060267884750),(1206,129757137502334),(1207,3383679),(1209,77380587624817689419644952),(1211,4722938491705273860118),(1212,576530577197817887),(1213,12080840793),(1215,15906275440),(1224,2892087),(1226,12147957800),(1227,1860038329056550937),(1228,9408979025203304399064),(1232,128103305773080),(1237,1253416),(1239,1153061709319864508),(1242,1148557008301686972),(1250,11474451310337933574176),(1251,262470492037476332793191841836),(1254,9445872513898734067869),(1256,77380587633858430155210914),(1257,8560262140434176327816),(1260,3383655),(1264,9445872513899069612189),(1266,626472622171562579068424790168),(1267,38689205319407381657157654),(1269,67102393467516392284758158),(1270,16710549528),(1271,1396185707835744294),(1274,15532901661179784798246),(1275,38690312209626244867358793),(1279,3449161),(1284,900803498021822473),(1286,76171182117838041390874820),(1287,1139514621721690274),(1292,9335097462319832735908),(1298,3514711),(1300,1860056469454905366),(1304,100067437764742),(1308,2292152472179321693123684059103240),(1312,14905446628856175190060),(1313,9445881522747994398879),(1320,141303955308656),(1323,819740904289386517),(1325,900805692213108757),(1332,396355253806874646),(1334,812122821762932697843678650385),(1335,2109588490735310590562870363340808),(1338,31434764849904481139367944),(1340,1121523316177813670),(1357,77380144799411771631329440),(1358,4722938488405195218966),(1360,9445872513900143747260),(1362,9076843046387410083975),(1367,56630754861063),(1368,31133086810830535479574550),(1370,84628054328766330044620822),(1375,9408965512753543889007),(1378,188022797180950),(1379,8855337958878606925848),(1384,1080969466973855761),(1385,633902378211913112409670434975),(1386,1396151622304055327),(1388,1153060607526084765),(1389,71946574860353840919886549875855400968),(1391,96718788444595699669344288),(1392,2435217931103872655364),(1395,846776247694557221),(1398,9335178530961348853917),(1401,614076294861681134167680811156),(1404,2150158270771006118223683948429316),(1406,77380587498732848476881044),(1412,1148557009375428796),(1415,9408947493957323702462),(1419,1139547059999326365),(1420,10330573033780765990920),(1422,15975276702193544249352),(1424,1860057023371788350),(1425,1117025213370474697),(1434,76473007717346079250292900),(1439,170428463505427),(1441,846779546430898324),(1443,609136625549358428175966994566),(1449,1135039056150536257),(1450,1135039060378656865),(1453,42540468488705584999613937695572877457),(1454,72845455265533977341075596),(1456,1148554810352271576),(1459,11474343210751126437896),(1461,1153058409308299417),(1463,9408961004756541432034),(1464,122608969900183),(1465,981886983952621719),(1471,38689205310397981835845663),(1472,5192923331761462132455273691259042),(1473,77380144830940816776732848),(1475,1860043277463175241),(1479,21269940117222110898395189689482346528),(1481,9076843046387611410567),(1482,8892375604550803300525),(1485,1148554810352140489),(1487,1121526065091354820),(1488,1724939137402593318),(1489,1121527164602982497),(1493,9445881522749001294014),(1494,1540279455770402841),(1496,188022796787734),(1497,436886549196644374),(1500,10921269719486788083750),(1501,8043708269822869651590),(1503,84628386437726844896854036),(1504,911162558709718157057434591273),(1511,138553096519884),(1517,9335178538108174377117),(1526,1153058409979633880),(1530,4564091872092536202133049573490823),(1538,1153058409308528856),(1539,9445881516149314142367),(1544,1540279455971729415),(1548,9445881514501053210783),(1549,9408979025201894645919),(1550,98966516727829),(1557,71637415024765417651994760),(1559,68009789024702986265403524),(1567,32039854985041848588976134),(1568,1144000077460652053),(1569,1008892088639291413),(1570,594283460661206683532781674650),(1586,262470492037476332790977044486),(1587,1396185707835744281),(1593,316946806011927640380197306390),(1599,58035154767062789088018457),(1600,2292174757820739162940198594191366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2dfc3e384f3100d 0x1f2c3f287790cfa 0x273428084af0126 0x11d4015863d15b2) (w 0x24e00e867f0c42 0x133426c88070fd9 0x33e062867f0c42 0x2014404867d0065)) (q (w 0xce23a818f017e 0x1fb4403838708bd 0x1040bb87d91342 0x1f143f281890cfa) (w 0x33c01987e1048a 0x2d400f8093018a 0x4c004801d0592 0x11d411f802b0c7a))) (q (q (w 0x2c33f86210cae 0x19fc310820e8013 0x8fc16d8008803f 0x127c4f3400988ea) (w 0x21dc00e887d0cfa 0x3943f989cd095e 0x1f34435818f017e 0xac31e80130592)) (q (w 0x19fc3108475047e 0xb6c00488330016 0x247c004c475047e 0x15845b884d28067) (w 0x7d42ee85750582 0x14940408229000e 0x14a003c3410c52 0x1504079867304ca)))) (q (q (q (w 0x24fc18b863d0242 0x217c1a0862902a6 0x12d40f08af880a7 0x108419b8c730962) (w 0x2ec060847501be 0xe3451c40818ace 0x152c48081d900be 0x20441580f300a6)) (q (w 0x4c14d80071252 0x217c47489330c7a 0x24fc33e8317031e 0xb9c23a802b02a6) (w 0x70401981cf03a2 0x1f9c486831715e6 0xac1a880130172 0x21fc0058475047e))) (q (q (w 0x48c60c40078012 0xd62029c85f0a82 0xc9c074846d01aa 0x92040c4d902fe) (w 0x1d9417f87131482 0x1ab43988503112e 0x1512049c1890d52 0x19ba067c1b504b6)) (q (w 0x95459180d1893a 0x15a430085ff1202 0x34206cc5d70ac6 0x2e0430084cb04aa) (w 0x54c28785ad0b0e 0x18f45508a0f0bae 0x2ee430240d18d02 0xfb41f386e3166a))))) (q (q (q (q (w 0x19bc2668123170e 0x20ac177834b0c1a 0x344480838d0e3e 0x33c49481df01b2) (w 0x143c45a8a0f0bae 0x1a0402e85ad1542 0x217c23a802b0c7a 0x33e09080c880bb)) (q (w 0xa5c0ac806b0229 0x9240a08673070a 0x73c03e85db0a6e 0x150458b84c90c92) (w 0x133440386a3016e 0x15ac21480630142 0x64c06789010922 0x9dc33e885f0c7a))) (q (q (w 0xb1c45a805d127e 0x21fc00980b9000e 0xc5c01583510012 0x189c32b8475047e) (w 0x1ae01985250016 0x1d92040c4750101 0x279c2818ae101ea 0x24f41b186e28143)) (q (w 0x2de0ef8ae108ce 0x2a403c82590525 0x10bc3e080710146 0x171436d8b8f083a) (w 0x24fc43f89290ace 0xadc18f89c4819f 0xab2068c6110ce6 0x2dc06780d10032)))) (q (q (q (w 0xd4423a80b90142 0x20ac0c9812f11d2 0x77c33e82770102 0x24fc43f89290ace) (w 0x1e4047830e8033 0x744179408f851e 0x2340b680ef0706 0x1c404785410696)) (q (w 0x48400c81910f82 0x64c18b885f0c7a 0xb1c45a80811056 0x9dc00980b9047e) (w 0xac49f867d10fe 0x18c534401988ea 0x18e0ef8475071a 0x18c480800f0031))) (q (q (w 0x204415806b1252 0x9dc00382c7116a 0xcc02e893f0cfa 0xac005823f10fe) (w 0x48a007c00908ea 0x14940648575032e 0x19cc18f80248033 0x13343b285c50e26)) (q (w 0x10a40208507171e 0x189c00c89010ad6 0x24cc31e86570026 0x19f413b80811056) (w 0x12dc23a802b0312 0x2ac21380c68033 0x19f423a80930d5a 0x62405e80c304ee)))))) (q (q (q (q (q (w 0x77c2b38aaf096e 0x3c40580191252 0x17449f82c7116a 0x23a443f80070066) (w 0xac11f80091266 0x1e005801308ea 0xb6c00e4009920e 0x15cc2ed8b6e801f)) (q (w 0xa7457340198a4a 0x1334373801f040e 0x159c15c88590dfa 0xc7c00c890903be) (w 0x2b6428087831756 0x1f6c62180e5062e 0x1884425863d0172 0x9dc45483510cfe))) (q (q (w 0xb6c015800f121e 0x4c11f80090592 0x2c003891110ea 0x2401c80988013) (w 0x19c2003c0071222 0x195457e86410482 0x131c5ed831715b2 0x296c3ec40098d1e)) (q (w 0x3e16d80748017 0x1fca004c0b90012 0x4a00ec7cd017e 0x2600080070012) (w 0x20642e381b71159 0x25bc3c384130be2 0x15ac10686e30dd6 0x22cc02f867904ee)))) (q (q (q (w 0x14b445388b910d6 0x21c416489ed0b52 0x2bf430586550382 0x131c5ed8129062e) (w 0x30fc0aa401f8d1e 0x2e400f809a8067 0x177c0ea401f8056 0x66428f40398e72)) (q (w 0x155c41084cd0812 0x19e42ef897912ee 0x10619488ff030a 0x76428f817112b9) (w 0x155c2ac840f0812 0xddc5a3405d8bbe 0x17c02e800d0022 0x1a3c01c83290082))) (q (q (w 0x39426382af0056 0x77c1c68404801b 0xb0c3df80570073 0x258c37d82b88083) (w 0xca416588ff03be 0x18e5b382b880bb 0x13340d0843b0a3d 0x16f44bb87bd104e)) (q (w 0x249c3b1867903e2 0x17c02b806303be 0x34020832900ba 0x4bc01584fb01ca) (w 0x18543098ad9098e 0x1a3c5ed860b0c76 0x52c617851e801b 0x16f43e3819909da))))) (q (q (q (q (w 0x1f943ec87790cf2 0x68415f40418fd6 0x25dc3d58815099a 0xca433c81f10b7a) (w 0x34441887310fa 0x14b4043804101ca 0x73c0e888710b6e 0x182c32a81b90382)) (q (w 0x4a418b8ad915fa 0xac34784c717b6 0x82c07e8358801b 0x9dc2b386e70e16) (w 0x202437e895b0cf2 0x18340ef81e70572 0x21c42c588030c16 0x106194868f0cee))) (q (q (w 0xa202bc1df1561 0x15ac4bb83b309ba 0x14942b988090cf2 0x17c02b880300fe) (w 0x39440280410016 0x31415780b5017e 0xab2014c02b0652 0x9410f870d13ea)) (q (w 0x19e413b85670b8e 0x18440ef81e70fca 0x21c43ef860b0c1a 0x2e43ec89a10cee) (w 0x1de2020c3290d1e 0x12fc26185110616 0x1834309863b0a1e 0x161450782a90a66)))) (q (q (q (w 0x17634785ad0772 0x8a4095825d02cd 0xa7c25f85090a26 0x1a3c1568afd053a) (w 0x99418440638c46 0x6841c485e504c6 0x7645048a790ab2 0x14943118207041a)) (q (w 0x28c4052406b8ae6 0xc013825d0ab2 0x283c2e2841d158e 0x17c45e084a9070a) (w 0x8c429a8a1900c6 0x9dc157806b0382 0x3014015805d0fca 0x188c2b9852511ca))) (q (q (w 0x11c3ef40278d1e 0x1b7415a80d7004e 0x1b941898c110d5a 0x1c3c4ad895513b2) (w 0x943f6870b0e1a 0x19e413b856b0b7a 0x1041d0805d0fca 0xa43e280c3017a)) (q (w 0x314620801d0652 0x7c15780b5001a 0xac00380130172 0x416d80090002) (w 0x18f45ed800e8013 0x187c0088374801b 0x26d42ad829d097e 0x23942ee8a0f0452))))))) (q (q (q (q (q (q (w 0x14942b9801916de 0x1f7a007c6210c7a 0x15c00787bf017e 0x1c643f6832701d2) (w 0x31400e8a570016 0x2f6c32b802b09f6 0x1a3c00688710c7a 0x2416482db0c42)) (q (w 0x115c00380130002 0x138427c40018026 0x11b423781dd03be 0x1c2c4ad895515aa) (w 0x2a6a004c2fb06a6 0x2e26189690222 0x148c28e84430221 0x53a005c19d0016))) (q (q (w 0x1b5c385800d8266 0x1e3c0ba86ff12b6 0x138c480887f007a 0x247a007c32f01d2) (w 0x44428f401d8002 0x37c54e401f8332 0x254079816c804f 0x20ac0cc833f0222)) (q (w 0x19e43c682e7004e 0x19544a381d10b6e 0x2b6449f836715fa 0x86c1a88129062e) (w 0x131c043802b1136 0x2e43f3890d08f2 0x442f80070026 0x42c3d24027803a)))) (q (q (q (w 0xa60ce84ef135e 0x22d40ef808313dd 0xe340148947058e 0x1fc00589290ad2) (w 0x21fc42f81d30b5a 0x11dc01583a1003a 0x400384fb12e6 0x226a005c02701ee)) (q (w 0x13bc05740298002 0x1e3201ec001000e 0x21400f80418876 0x19540a581d10b6e) (w 0xc5c56c821b15fa 0x7e42f84c7010e 0xca023c4cd13ed 0xad433084dd08ce))) (q (q (w 0x25544b789ff1822 0x94385870d12b6 0xce16388b50652 0xd7c00f880b017a) (w 0xa401e89470cf2 0x2c49f82770ad6 0x6744b984770056 0x1c27d80130172)) (q (w 0x443f88e91266 0x2e01380f7003a 0x175430282550cdd 0x25a450784eb0872) (w 0x16b442f84ad135e 0xce4007802e803f 0x251c094880b09f6 0x77c186400f803e))))) (q (q (q (q (w 0x1fc49482c7116a 0x7c4a3800f0742 0x21fc42f80070026 0x2c4158027003a) (w 0x7e01580290002 0xce4018800900c1 0xc9c07480f709f6 0x1b6400640099056)) (q (w 0x5d4562874f0e26 0x19b44b489d0801b 0x3426689310112 0x2402b89290c4e) (w 0xc9c06180bd02ea 0x278445a880b01d2 0x1c009863d058e 0x20ac013801d10be))) (q (q (w 0x24fc13b80290016 0xac000887f003e 0x364bc802e8013 0x24fc00489470cf2) (w 0x20ac013802b003e 0x2601480010016 0x3c50782671199 0x5cc22385ff04b2)) (q (w 0x1c00985ad0b0e 0x20ac013801d10be 0x11dc48080290016 0x192007c0010012) (w 0xbec5078ad1064e 0x6c403087c1119a 0xc445a8171035e 0x3dc42f84fb058e)))) (q (q (q (w 0x104a00fc9011056 0x19e41ac870b12de 0x13ec113832d04ee 0xc416988cc8063) (w 0x3c49f801f128e 0xa4004847308ee 0x1c013800b1056 0x2600e800110fe)) (q (w 0x1b404285b715d9 0x3cc19f81f305c2 0x2e0cc831710be 0x1a414a833b0f19) (w 0xca4072809f0f82 0x8a4478800b116a 0x47c08d811d11d6 0x217c0cc81450296))) (q (q (w 0x2e18b84c704ee 0xcb41ac80d51761 0x3e06f817909c6 0x100c0b680471251) (w 0x217c14d80f3067e 0x7c63388b4803f 0x83404886e312b6 0x17c2b588eb0452)) (q (w 0x514480811b023a 0x3c41581990016 0x2bcc0e081cf03a2 0x1f9c48684c7062e) (w 0x7442f80130172 0x9dc34189470cea 0x24fc43f8697119a 0x400380090d26)))))) (q (q (q (q (q (w 0x2c84371400b8052 0x15ac4bb8ae1127a 0x7e2dc807c801f 0xad45e083130df9) (w 0x1f0429b842d0b52 0x74403b802d15c2 0x15ac09788e9002a 0x5c2a8893c802b)) (q (w 0x2b45708467187e 0x9e089804c802f 0x1d2c3e0872714d9 0xe24021846f0152) (w 0x15ac0d38515004e 0x212013c693127e 0x45428d809d07d6 0x2fd412a8017004e))) (q (q (w 0x23ac01b809103ee 0x7c114801501de 0x52c00e885f0a4a 0x51408e811b023e) (w 0x131c05c8317034e 0x1374266856b06be 0x20ac0118901001e 0xb1c45a832912f2)) (q (w 0x9dc014812f0016 0x1a4c49f8697119a 0x24cc474887f0cea 0x2434189470026) (w 0x15a00ac001000e 0x544948625002e 0x15ac1af800f09ba 0xca441580231202)))) (q (q (q (w 0x4bc16388b512f2 0x19d447489330026 0x233413b8683128e 0x1a4c49f887f0d2e) (w 0xa400080070012 0x2540fd400f8016 0x17241cb841b0532 0x23ac04b80110866)) (q (w 0x3bc088893900ce 0x14942ba83a3032e 0x24a200ac2c7033a 0x1c2c4b7801512c6) (w 0xb1c45a8329004a 0x21fc46682770172 0x15ac1af8032802b 0x23a449980151202))) (q (q (w 0x1a0c4a38675003a 0x21fc34b88cd04ee 0x1c0048693127e 0x202c05e800b0052) (w 0x3e0098001001e 0x2c007800d1055 0x2434189470cea 0x2e0148001000e)) (q (w 0x3601180151015 0xf0c5b9852f1685 0x1c425381150792 0x5f43e08449038e) (w 0x1c2c23883590712 0x5140748a290d6a 0xb1c0d38317116a 0x20ac19684e3098e))))) (q (q (q (q (w 0x256c3c7802e801f 0x3c40580250e16 0x2404006882b065a 0x11cc23c84770fce) (w 0x233413b80290016 0x1a4c34b8947127e 0x7400486750d06 0x2e4003800110fe)) (q (w 0x265c38540018026 0x16c4f340078522 0x260c780e5112a 0x1e240c084c10021) (w 0x73409380191486 0x2e31e8501106e 0x2eb405584cf0bf9 0x1c444aa876108da))) (q (q (w 0x141a006c0e50e16 0x194425782b51322 0x22007c35705f6 0xc7c1908407099a) (w 0xa2413785ed001e 0x19f40058893001a 0x18f4310835d1132 0x221463f80e5113e)) (q (w 0x3041a88c1d059a 0x222405d802b031e 0x22540008021106e 0x1e741e340098026) (w 0x227c44c84d701f2 0x2433a867f0d1a 0x263e78013112a 0x227a005c6211331)))) (q (q (q (w 0xb3400587cf18fe 0x22442c680090926 0x223c01583510002 0xb3434888848013) (w 0x2440b888f0056 0x66413d40098002 0x25fc33c8979102e 0x2c431d860b0c9a)) (q (w 0x307426383a10912 0x842b182cd110a 0x1a3c0008013112a 0x2eea005c02b0012) (w 0x13ac27387a90022 0x188460d88430b6e 0x88c347889f12da 0x22644bf8260801b))) (q (q (w 0x307441b8087098e 0x7b43d6400f8d1e 0x25e40f88c05102e 0x3c2b286791126) (w 0x2244043800d0652 0x2214072800b111a 0x20dc0108563059a 0xac1a88001112a)) (q (w 0x307400484c70d1e 0xb8c4bd87cf0026 0x2600082d90002 0x169c156400b9136) (w 0x15340298213081e 0x26bc59185d5054a 0x1a042bb84c1162e 0x251c5848153062a)))))))) (q (q (q (q (q (q (q (w 0x125445a86b9062e 0x265416287e7121a 0x217c10080130172 0x842b1802b06a2) (w 0x240448889330002 0x247a006c00b0012 0xd2c188400f8012 0xab427e861b053a)) (q (w 0x20ac00781cb0242 0xc5c35c89470d22 0xb143f3890d116a 0x80400980b9132a) (w 0x842b1802b10be 0x2448089330002 0x2444005800d127e 0x54c48f400d8012))) (q (q (w 0x243445a86b9128e 0x4c4ca82c50fce 0x244401580010402 0xab2007c0091136) (w 0x1ae418b89470036 0x265445a87e7121a 0x72400581cb058a 0x159448f89290a4a)) (q (w 0x2444006800f127e 0x217c10080130172 0x401085630056 0x247a006c0091266) (w 0xac039832903d6 0x251c16288b509f6 0x2434006831706ce 0x4100800b132a)))) (q (q (q (w 0x102007c0090026 0x7c428d87c107d6 0x47c0078901092e 0x66449f81450296) (w 0x25dc41584cd13ca 0x251c039832912f2 0xc5c26380e506ce 0xb143f3890d116a)) (q (w 0x80400980b9132a 0x13ec01580090002 0x26aa005c00b001a 0x2c23c87e70402) (w 0x1bca000c0010012 0x13e2004c2fd05fe 0x38c37b400b8076 0x11bc26a800a801b))) (q (q (w 0xf4427b400b88da 0x22c051400f879e 0x265c3648b188023 0x5623f80388027) (w 0x5200bc4e30025 0x12e428340158ad2 0xd5c1398a408037 0x109c00d401d86b6)) (q (w 0x24192827c8037 0x2600d872d003a 0x250200dc57f0aad 0x7ea00ec9130d32) (w 0x7e2ac85570096 0x860f283930809 0x8e136804b0a89 0x2fb2012c85d1291))))) (q (q (q (q (w 0x5c425540278d32 0x156430e85e48053 0xae311857314f2 0x15742ab825f08a9) (w 0xbe2bf8b46805b 0x2832018c0010e6d 0x188c01740338b16 0xde0008944805f)) (q (w 0x14c201cc4410789 0x2d1a01dc5850b5e 0xc740a5403d8802 0x121c55a40418286) (w 0xc037839e8087 0x12e000889c808f 0x10442e0821b003d 0xe0c1b8839d0a66))) (q (q (w 0x149401e8049141a 0x33408a4005800a 0x1262148278803f 0x2e0a026cba10cbd) (w 0x8c1ce4053887e 0x3114339402384da 0xde164803680af 0xc606580d30061)) (q (w 0x220448180491225 0xfc45cf40499282 0x30ac5cf405b87ee 0x188c552839b0702) (w 0xaea02ec5250ae6 0x5aa030c0e508f2 0x188c00d4063823a 0x14e2c380528037)))) (q (q (q (w 0xaa032c47d027d 0x9d404f402b8a4a 0x260c4800880cf 0x1a60c780e513cd) (w 0x1040a5823d0069 0x40201ac3e707ca 0x12a020c0550182 0x6843e1406b85b6)) (q (w 0x220416c889c80db 0x17c23f801280e3 0x1ce03587e88027 0x1c4277882d0026) (w 0x19e41aa4075899a 0x29c5ae82691282 0x5240af82fb060a 0x111403d8619098a))) (q (q (w 0x60c5e787c3101a 0x13b405c81710316 0x20b4178810309d2 0x265c009870b0d92) (w 0x2274072805f08fe 0x2524194806b0fd2 0x1c443184cd00ea 0x304402086ae8027)) (q (w 0x255436683cd167e 0x1c2c38684dd12b6 0x9dc1d9835512ee 0x147c33a801d0ad6) (w 0x4c27d88ed126e 0x11fc19480e507b6 0x19a03ac07100be 0x11144a087c30cf2)))))) (q (q (q (q (q (w 0xca403a80778886 0x1d603880e508fe 0xfcc03ecb9f1241 0x1c400a892b07da) (w 0xfa41f2807c80ff 0x1d44a486890a3e 0x1c400a892b0026 0x764417407580fe)) (q (w 0x24841368a791282 0x11fc02f8bad0712 0x1b244aa80151256 0x252403ec6cf0dce) (w 0x11fc03a81710206 0x1c43f4805f01ca 0x20b413a806c8107 0x20c194801706a6))) (q (q (w 0x5c408186d10e22 0x1c402f80e500ea 0x40a036c7e908fe 0x11fc02f80e508ba) (w 0x445c9892080eb 0x18cc03d814b0062 0x147c28d87c3101a 0x1d40b8818b0306)) (q (w 0xca400b8077105a 0x11fc02f80e50026 0x1c400a892b0c46 0x1b417d87e900fe) (w 0x147c22287c28023 0x40a018c1710316 0x2524344803100fa 0x17c23f807f0022)))) (q (q (q (w 0x4c03887e901ca 0xc316401185b6 0x28341bc838514ea 0x248429285730007) (w 0x4401389410ad6 0xe8415782010096 0x54495862300be 0xb6c44e402780e2)) (q (w 0x9e01380728063 0x29e404581f7069d 0xe243e18b47007a 0x40c5d681710316) (w 0xd4415786d1144a 0x15cc292862301ca 0x1b437f82b480db 0x20b407283290cae))) (q (q (w 0x17c4958921002e 0x11cc24687e9002a 0x4c0388201004e 0x8ac2ee86448027) (w 0xa00bc66d0cde 0xb944a080110ad6 0x6429285730046 0x3dc00a805f1256)) (q (w 0xd4415780710402 0x4c4a486210742 0x7a001c0731242 0x159c026401180de) (w 0x19e419481df0b8e 0x5b4059816a8027 0xe6c04682630e6e 0x12242ae802b0ab2))))) (q (q (q (q (w 0x14940d0857f0c46 0x6c01e85c8803f 0x7640308389005a 0x80429283a3003e) (w 0xabc03587e900e2 0x6842bf862306a2 0x20b43e184cd1242 0x11e44bc806712ee)) (q (w 0x4c49582e501ca 0x80432b83290cf2 0xd44157806b0fd2 0x2482009c0710bce) (w 0x2524310868910e2 0xa408140138026 0xf24236804f099a 0x1bfc1c486d1144a))) (q (q (w 0x39423c82b900c2 0x2524495832903be 0x2e6c5f68591088e 0x12240098941003a) (w 0x1ac3f4807109f6 0x4c00189028027 0x233c16a889c8007 0x12a001c0030027)) (q (w 0xc00dc8b70592 0x7608d87368007 0x5a2001c0031289 0x460c98011003a) (w 0x244c23a8bad00e5 0x4200ec9450006 0x1fa42478b6b0cce 0xd200fc0d701ca)))) (q (q (q (w 0x141c1804700b6 0x440838109007e 0xbc247819305b6 0x2ac63240058a4a) (w 0x11d40c78bbf001a 0x12008c4cf09aa 0x443f48b6b0cce 0x1d64004880d003e)) (q (w 0x1d3c4aa87130da6 0x24dc0178389003a 0x64310847511da 0x133c26a89410a4a) (w 0x25145d185cf16aa 0x220446780031226 0x199c4f54005916e 0x173c2478b6b08a2))) (q (q (w 0x203418f86a48013 0x3940c78bb30d8e 0x76402280090fd2 0x2f3c01e855d06f2) (w 0x2a9402e839b0066 0x233c5aa8277000a 0x149400c86211102 0x25145d185cf1282)) (q (w 0x1645b80031226 0x47c00fc57b1019 0x5b40b787e902e2 0xf42ae80450012) (w 0x2a9402e839b179e 0xc4898ba30c42 0x22dc29289450032 0x11ac2588c808013))))))) (q (q (q (q (q (q (w 0x1a40c78593001a 0x1b4c039847501ca 0xbc1c4801d0e9e 0x149447689370012) (w 0x2e8c2e78b551282 0x140018913128a 0x2645b8881119e 0x1c006cb6b0fd1)) (q (w 0x14004831f0cce 0x9dc5aa8475116e 0x173c4a08881119e 0xc48989451746) (w 0x2601b889c800b 0x240c4a2868b000a 0x16ec1c08b9e800b 0x218c3228643179e))) (q (q (w 0x7c45b401d8032 0x63c44e82c90a82 0x2dac3f484cd10c6 0xe045cf85bb0cca) (w 0x7400284f1179e 0x244c5d185dd1206 0x4c4a280190006 0x4c4a24005928a)) (q (w 0x2600488b68027 0x4c5a982770102 0x25145d185cf1282 0x1441680031226) (w 0x173c4a0856b000b 0x220400189131746 0x4e49089450ac6 0x112c26c8b5b1059)))) (q (q (q (w 0x16451287c308da 0x218c15c895d0dfe 0x233c0c7862108ea 0x394001891305aa) (w 0x251416488b703be 0x2f3c1c0803a8033 0x20b430984a5180e 0xc7c193866f0cd6)) (q (w 0x123c3f486210032 0x22dc16a88cf16c2 0x150200cc9450592 0x20340a88053046a) (w 0x1334278857b179e 0x184c5ca401d90c6 0x218c00e8ad30cda 0x63c16488b70c42))) (q (q (w 0x123c3f482d5119e 0xc489894516c2 0x13643d380dc803f 0x1f0a011c0e508ea) (w 0x14e402c83bd051a 0xc7c2d881cf12ba 0x20b400e801f15a6 0x642ea85d70046)) (q (w 0x22dc0c780e503be 0x218c16a82c9119e 0x1884001891308ea 0x25145b0848f0fd2) (w 0x2484481889d0033 0x159c2b4894114a2 0x251432b80131256 0x1fa2009c5631102))))) (q (q (q (q (w 0x251435c801d85b6 0x233a00fc0031226 0x227400f802785aa 0x240098949128a) (w 0x4e16a89448013 0x233c34f86b90019 0x25244a280031226 0x133426b8024801b)) (q (w 0x7e4a280031226 0x233a012c0311289 0x244c528869b0d72 0xa62f389450006) (w 0x14945ad800f0b85 0x25243e4885d0b9e 0x233c24986b90896 0x1f0c01482d517da))) (q (q (w 0x2ec43a786d300ca 0x7c01287e901ca 0xc48988630af2 0x24ac311889d1102) (w 0x1abc4a6400f928a 0x30405d875900a2 0x1d3c4aa84b115b6 0x2ec403480070b26)) (q (w 0x63c072827708ea 0x1b4c3ac8010800f 0x46072874f12aa 0x40c02180bb0015) (w 0x39423a8041177e 0x5c4e3400b831e 0x2ac174831f064a 0x1c443b28adf0522)))) (q (q (q (w 0x4400586d10da6 0x1c26684d5099e 0x7413b8475031e 0x2443188ed126e) (w 0x25144958623113a 0x3c5a988811282 0x2482005c0031226 0x341948903074e)) (q (w 0xd4413b800b1292 0x2444080031226 0x3c4a0892b128a 0x2e4a2889d004e) (w 0xe8400280130019 0x15cc007889d1102 0x164a2892b1242 0x1240c78b1d0f0d))) (q (q (w 0x240c02f82d5119e 0x943f480e5000a 0x19d44908ba30b8a 0x11d4495800f0016) (w 0x22044a280031226 0x2582002c89d0012 0x1e1c25a8af90da6 0xe440108279171e)) (q (w 0x23b400384cf080a 0x63c5378055126e 0x140ef80e504ee 0xc48984750012) (w 0x190c55f400b9102 0x107421b8bcf0016 0x1644e983c90f86 0x188418f8a6f009e)))))) (q (q (q (q (w 0x1c4a486c7099a 0x2d5413b86b9031e 0x25144768937119e 0xe2400a890301ca) (w 0xc4898475080a 0x2204004800503be 0x22744a282d51282 0x3e07281ee801b)) (q (w 0x15a008c3810071 0x8a2009c643023e 0x1784051806300f2 0x4c5e788df0832) (w 0xde45d9880d032a 0x2c3a009c863078a 0xef40058a0d0b8a 0x1f0c0088013083a))) (q (q (w 0x20b418f804f00b2 0x8c3638a6f099a 0x2d5413b818f000e 0x252431082d5119e) (w 0x24dc4a0800d001e 0x39429d889d11da 0x244c23a84050712 0x162c00481df0006)) (q (w 0x220400a8903128a 0x1ae40134007800a 0x1c01480191292 0x251400189130b16) (w 0x220400a8903113a 0x227400e8921000a 0xe4a2801b128a 0x251400182d90095)))) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h43 h58 h59 h62 h92
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u58 (R u57 (R u42 Z2949 42) 57) 58)
  have u50 := (R u58 (R u57 (R u42 Z2954 42) 57) 58)
  have u26 := (R u58 (R u57 (R u42 Z2956 42) 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3953 u50 50),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,(R u37 Z1969 37),Z2907⟩,⟨⟨Z293,(R Z4032 u62 62),Z293,Z293⟩,Z1216,(R u42 Z2234 42),Z3292⟩,⟨⟨(R Z589 u28 28),(R Z4111 u60 60),(R Z589 u28 28),(R Z589 u28 28)⟩,(R (R Z1525 u26 26) u62 62),Z2457,Z3579⟩,⟨Z788,Z1750,Z2682,Z3829⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3969,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1064 85),Z2017,(R u121 Z3026 121)⟩,⟨⟨Z400,Z4050,Z400,Z400⟩,(R u121 Z1274 121),(R u101 Z2311 101),Z3315⟩,⟨⟨Z651,(R (R Z4146 u50 50) u62 62),Z651,Z651⟩,Z1554,Z2486,Z3652⟩,⟨Z812,Z1818,(R u101 (R u85 Z2736 85) 101),Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3991,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),Z2050,(R u121 Z3138 121)⟩,⟨⟨(R u42 Z474 42),Z4070,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1393,Z2365,Z3395⟩,⟨⟨Z718,(R Z4163 u62 62),Z718,Z718⟩,Z1592,Z2613,Z3712⟩,⟨Z883,Z1865,Z2803,(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z163,(R Z4013 u62 62),Z163,Z163⟩,(R u85 Z1169 85),(R u42 (R Z2139 u41 41) 42),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z520,Z4090,Z520,Z520⟩,(R u92 Z1439 92),(R u43 Z2400 43),Z3506⟩,⟨Z766,(R u92 Z1639 92),Z2646,Z3762⟩,⟨Z946,(R u37 Z1911 37),Z2852,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3957,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1013 u28 28),(R u101 Z1985 101),Z2911⟩,⟨⟨Z300,(R Z4036 u26 26),Z300,Z300⟩,Z1222,Z2266,Z3296⟩,⟨⟨(R u92 Z599 92),Z4134,(R u92 Z599 92),(R u92 Z599 92)⟩,Z1536,Z2462,Z3613⟩,⟨Z793,Z1765,Z2686,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3977,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2028,(R u121 Z3038 121)⟩,⟨⟨Z404,Z4056,Z404,Z404⟩,(R u92 Z1325 92),(R u101 Z2320 101),Z3321⟩,⟨⟨(R Z666 u69 69),(R Z4151 u60 60),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1560,Z2568,Z3658⟩,⟨Z817,Z1831,Z2753,Z3899⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3999,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1128,Z2055,Z3198⟩,⟨⟨Z488,Z4074,Z488,Z488⟩,(R u92 Z1424 92),Z2375,Z3432⟩,⟨⟨Z722,(R Z4167 u62 62),Z722,Z722⟩,Z1598,(R Z2619 u59 59),Z3719⟩,⟨Z922,Z1869,Z2814,Z3920⟩⟩,⟨⟨⟨Z177,(R Z4017 u26 26),Z177,Z177⟩,Z1182,(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3258⟩,⟨⟨(R u43 Z531 43),(R Z4097 u60 60),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u21 Z1449 21),Z2412,Z3514⟩,⟨Z773,Z1656,Z2657,Z3786⟩,⟨Z962,(R u101 Z1934 101),Z2865,(R Z3938 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3961,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1020 92),(R u101 Z1996 101),(R u121 Z2938 121)⟩,⟨⟨Z343,(R (R Z4042 u26 26) u50 50),Z343,Z343⟩,Z1229,(R (R Z2270 u106 106) u107 107),Z3303⟩,⟨⟨(R u92 Z610 92),(R Z4138 u60 60),(R u92 Z610 92),(R u92 Z610 92)⟩,Z1542,Z2472,Z3618⟩,⟨Z797,(R u43 Z1782 43),Z2690,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3981,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),Z2034,(R u92 Z3088 92)⟩,⟨⟨(R u65 Z437 65),Z4060,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1358,(R u42 Z2330 42),Z3328⟩,⟨⟨Z674,Z4155,Z674,Z674⟩,Z1579,(R Z2588 u122 122),Z3665⟩,⟨Z822,Z1842,Z2792,Z3903⟩⟩,⟨⟨⟨Z149,Z4003,Z149,Z149⟩,(R u21 Z1144 21),Z2061,(R Z3207 u122 122)⟩,⟨⟨Z499,Z4078,Z499,Z499⟩,(R u92 Z1431 92),Z2385,Z3437⟩,⟨Z749,Z1606,Z2630,Z3735⟩,⟨Z929,(R u101 Z1891 101),Z2838,Z3924⟩⟩,⟨⟨⟨Z185,Z4021,Z185,Z185⟩,Z1193,(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3262⟩,⟨⟨Z543,Z4101,Z543,Z543⟩,(R u85 Z1484 85),Z2424,Z3522⟩,⟨Z777,(R u101 (R u65 Z1692 65) 101),Z2674,Z3792⟩,⟨Z972,(R u101 Z1938 101),Z2881,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3965,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),(R u121 Z2942 121)⟩,⟨⟨Z379,(R Z4046 u26 26),Z379,Z379⟩,Z1234,(R u37 Z2278 37),Z3307⟩,⟨⟨(R Z642 u5 5),(R Z4142 u50 50),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1546,Z2482,Z3635⟩,⟨Z807,Z1798,Z2696,Z3883⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3985,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1105 85),Z2045,(R u92 Z3098 92)⟩,⟨⟨Z459,Z4064,Z459,Z459⟩,(R (R Z1366 u28 28) u59 59),Z2344,Z3337⟩,⟨⟨Z701,(R Z4159 u62 62),Z701,Z701⟩,Z1587,(R Z2593 u122 122),Z3680⟩,⟨(R u85 (R u65 Z862 65) 85),Z1849,Z2797,Z3909⟩⟩,⟨⟨⟨Z158,Z4009,Z158,Z158⟩,(R u85 Z1159 85),(R u58 (R u42 Z2134 42) 58),Z3221⟩,⟨⟨Z515,Z4086,Z515,Z515⟩,(R u92 Z1435 92),(R u43 Z2389 43),Z3467⟩,⟨Z762,(R Z1631 u28 28),Z2642,Z3758⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),Z2842,Z3928⟩⟩,⟨⟨⟨Z287,Z4027,Z287,Z287⟩,Z1201,(R u43 (R u42 Z2227 42) 43),Z3273⟩,⟨⟨Z566,Z4107,Z566,Z566⟩,Z1496,(R Z2434 u107 107),Z3574⟩,⟨Z783,Z1712,Z2678,Z3823⟩,⟨Z982,Z1957,Z2885,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3954,(R u65 Z19 65),(R u65 Z19 65)⟩,Z999,(R u37 Z1971 37),Z2908⟩,⟨⟨(R Z294 u69 69),Z4033,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1217,(R u42 Z2236 42),Z3293⟩,⟨⟨(R Z590 u28 28),(R Z4112 u62 62),(R Z590 u28 28),(R Z590 u28 28)⟩,Z1530,Z2458,Z3602⟩,⟨Z789,Z1754,Z2683,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3972,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),Z2019,(R u121 Z3027 121)⟩,⟨⟨Z401,Z4051,Z401,Z401⟩,(R u121 Z1277 121),(R u101 Z2313 101),Z3317⟩,⟨⟨Z657,(R Z4147 u50 50),Z657,Z657⟩,Z1557,Z2487,Z3653⟩,⟨Z813,Z1819,(R u101 (R u85 Z2742 85) 101),Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3992,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1110 85),Z2051,(R u121 Z3143 121)⟩,⟨⟨(R u42 Z477 42),(R Z4071 u50 50),(R u42 Z477 42),(R u42 Z477 42)⟩,(R u92 Z1421 92),Z2369,Z3408⟩,⟨⟨Z719,Z4164,Z719,Z719⟩,Z1595,(R (R Z2615 u49 49) u59 59),Z3715⟩,⟨(R Z906 u50 50),Z1866,Z2804,(R Z3916 u62 62)⟩⟩,⟨⟨⟨Z172,(R Z4014 u62 62),Z172,Z172⟩,(R u85 Z1170 85),(R u43 Z2175 43),(R Z3236 u59 59)⟩,⟨⟨(R u43 Z521 43),Z4092,(R u43 Z521 43),(R u43 Z521 43)⟩,(R u92 Z1440 92),(R u43 Z2401 43),Z3508⟩,⟨Z770,(R u92 Z1644 92),Z2647,Z3763⟩,⟨Z954,(R u37 Z1913 37),Z2855,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3958 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1014 u28 28),(R u101 Z1986 101),(R u121 Z2935 121)⟩,⟨⟨Z331,(R Z4037 u26 26),Z331,Z331⟩,Z1223,Z2267,Z3297⟩,⟨⟨(R u92 Z601 92),Z4135,(R u92 Z601 92),(R u92 Z601 92)⟩,Z1538,Z2465,Z3614⟩,⟨Z794,(R u43 Z1770 43),Z2687,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3978 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,Z2029,(R u121 Z3040 121)⟩,⟨⟨Z405,(R Z4057 u50 50),Z405,Z405⟩,(R u92 Z1328 92),(R u101 Z2322 101),Z3322⟩,⟨⟨(R Z669 u69 69),(R Z4152 u62 62),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1562,Z2573,Z3660⟩,⟨Z818,Z1839,(R (R Z2778 u50 50) u62 62),Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2056,Z3204⟩,⟨⟨Z491,Z4075,Z491,Z491⟩,(R u92 Z1427 92),(R Z2377 u106 106),Z3433⟩,⟨Z723,Z1599,(R (R Z2620 u49 49) u59 59),Z3721⟩,⟨Z924,Z1870,Z2823,Z3921⟩⟩,⟨⟨⟨Z178,Z4018,Z178,Z178⟩,Z1187,(R u43 (R Z2192 u41 41) 43),Z3259⟩,⟨⟨(R u43 Z532 43),(R Z4098 u60 60),(R u43 Z532 43),(R u43 Z532 43)⟩,(R u21 Z1455 21),Z2416,Z3515⟩,⟨Z774,Z1659,Z2666,Z3787⟩,⟨Z968,(R u101 Z1935 101),Z2869,Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3962,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z1026 92),(R u101 Z1997 101),(R u121 Z2939 121)⟩,⟨⟨Z344,(R Z4043 u26 26),Z344,Z344⟩,Z1230,(R (R Z2271 u106 106) u107 107),Z3304⟩,⟨⟨(R u92 Z611 92),(R Z4139 u62 62),(R u92 Z611 92),(R u92 Z611 92)⟩,Z1543,Z2474,Z3619⟩,⟨Z804,(R u43 Z1785 43),Z2691,Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3982,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),Z2042,Z3095⟩,⟨⟨(R u65 Z443 65),Z4061,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u42 Z2336 42),Z3331⟩,⟨⟨Z677,(R Z4156 u60 60),Z677,Z677⟩,Z1582,(R Z2589 u122 122),Z3666⟩,⟨Z830,Z1843,Z2793,Z3904⟩⟩,⟨⟨⟨Z150,Z4004,Z150,Z150⟩,(R u85 Z1156 85),(R u121 Z2109 121),(R Z3209 u122 122)⟩,⟨⟨Z502,Z4079,Z502,Z502⟩,(R u92 Z1432 92),Z2386,Z3439⟩,⟨Z753,(R Z1627 u28 28),Z2636,Z3742⟩,⟨Z930,(R u101 Z1892 101),Z2839,Z3925⟩⟩,⟨⟨⟨Z186,Z4022,Z186,Z186⟩,Z1197,Z2223,Z3263⟩,⟨⟨Z550,Z4102,Z550,Z550⟩,(R u85 Z1487 85),Z2428,Z3524⟩,⟨Z778,(R u101 (R u65 Z1698 65) 101),Z2675,Z3793⟩,⟨Z979,(R u101 Z1939 101),Z2882,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3966,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),Z2009,(R u121 Z2943 121)⟩,⟨⟨Z380,(R (R Z4047 u26 26) u60 60),Z380,Z380⟩,(R u121 Z1265 121),(R (R Z2299 u41 41) u61 61),Z3308⟩,⟨⟨Z645,(R Z4143 u50 50),Z645,Z645⟩,Z1547,Z2483,Z3642⟩,⟨Z808,Z1801,Z2698,Z3884⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3986,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1106 85),Z2046,(R Z3099 u122 122)⟩,⟨⟨(R u42 Z463 42),Z4065,(R u42 Z463 42),(R u42 Z463 42)⟩,(R (R Z1367 u25 25) u59 59),(R u42 Z2347 42),Z3339⟩,⟨⟨Z706,Z4160,Z706,Z706⟩,Z1588,Z2594,Z3689⟩,⟨(R u85 (R u65 Z868 65) 85),Z1853,Z2798,(R Z3910 u50 50)⟩⟩,⟨⟨⟨Z159,Z4010,Z159,Z159⟩,(R u85 Z1166 85),(R u42 Z2135 42),Z3231⟩,⟨⟨(R u43 Z516 43),(R Z4087 u50 50),(R u43 Z516 43),(R u43 Z516 43)⟩,(R u92 Z1436 92),Z2392,Z3491⟩,⟨Z763,(R Z1632 u28 28),Z2643,Z3759⟩,⟨Z941,Z1905,Z2849,Z3931⟩⟩,⟨⟨⟨Z288,Z4029,Z288,Z288⟩,Z1202,(R u43 Z2228 43),Z3274⟩,⟨⟨Z567,Z4108,Z567,Z567⟩,Z1500,Z2435,Z3575⟩,⟨Z784,(R u42 Z1723 42),Z2679,Z3825⟩,⟨Z983,Z1958,Z2887,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1010 u28 28),(R u37 Z1972 37),Z2909⟩,⟨⟨(R Z296 u69 69),(R Z4034 u26 26),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1218,(R u42 Z2238 42),Z3294⟩,⟨⟨(R Z591 u28 28),Z4113,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1532,Z2460,Z3604⟩,⟨Z790,(R Z1760 u106 106),Z2684,Z3831⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3973 u50 50),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),Z2023,(R u121 Z3029 121)⟩,⟨⟨Z402,Z4052,Z402,Z402⟩,Z1282,(R u101 Z2316 101),Z3318⟩,⟨⟨Z660,Z4149,Z660,Z660⟩,Z1558,(R u121 Z2516 121),Z3654⟩,⟨Z814,Z1822,(R u101 (R u85 Z2745 85) 101),Z3897⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3993,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),Z2052,(R u121 Z3144 121)⟩,⟨⟨(R Z480 u26 26),Z4072,(R Z480 u26 26),(R Z480 u26 26)⟩,(R u92 Z1422 92),Z2370,Z3412⟩,⟨⟨Z720,(R (R Z4165 u60 60) u62 62),Z720,Z720⟩,Z1596,(R (R Z2616 u49 49) u59 59),Z3716⟩,⟨(R (R Z908 u26 26) u50 50),Z1867,Z2806,Z3918⟩⟩,⟨⟨⟨Z174,Z4015,Z174,Z174⟩,(R u85 Z1171 85),(R u43 Z2177 43),Z3245⟩,⟨⟨(R u43 Z522 43),Z4095,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u92 Z1441 92),Z2406,Z3510⟩,⟨Z771,(R u92 Z1650 92),Z2653,Z3764⟩,⟨Z956,(R u101 Z1932 101),Z2856,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3959 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1015 u28 28),(R u101 Z1987 101),(R u121 Z2936 121)⟩,⟨⟨Z334,(R Z4038 u26 26),Z334,Z334⟩,Z1224,Z2268,Z3301⟩,⟨⟨(R u92 Z603 92),Z4136,(R u92 Z603 92),(R u92 Z603 92)⟩,Z1539,Z2466,Z3616⟩,⟨Z795,(R u43 Z1773 43),Z2688,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3979 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1080 21),Z2030,(R u92 Z3085 92)⟩,⟨⟨(R u1 Z408 1),Z4058,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1339 u122 122),Z2325,Z3325⟩,⟨⟨(R Z670 u69 69),Z4153,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1563,Z2580,Z3661⟩,⟨Z819,Z1840,Z2790,(R Z3901 u26 26)⟩⟩,⟨⟨⟨Z139,(R Z4001 u50 50),Z139,Z139⟩,(R u21 Z1140 21),Z2057,(R Z3205 u122 122)⟩,⟨⟨Z496,(R Z4076 u60 60),Z496,Z496⟩,(R u92 Z1429 92),Z2382,Z3434⟩,⟨Z724,Z1600,Z2626,Z3722⟩,⟨Z925,(R u37 (R Z1888 u5 5) 37),Z2832,Z3922⟩⟩,⟨⟨⟨Z180,Z4019,Z180,Z180⟩,Z1189,(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3260⟩,⟨⟨Z533,(R Z4099 u62 62),Z533,Z533⟩,(R u85 Z1475 85),Z2417,Z3519⟩,⟨Z775,(R u37 (R u1 Z1666 1) 37),(R (R Z2668 u50 50) u60 60),Z3789⟩,⟨Z969,(R u101 Z1936 101),Z2878,Z3940⟩⟩⟩,⟨⟨⟨⟨Z35,Z3963,Z35,Z35⟩,Z1038,(R u101 Z1998 101),(R u121 Z2940 121)⟩,⟨⟨Z346,(R Z4044 u26 26),Z346,Z346⟩,Z1231,(R (R Z2272 u106 106) u107 107),Z3305⟩,⟨⟨Z613,Z4140,Z613,Z613⟩,Z1544,Z2478,Z3620⟩,⟨Z805,Z1788,Z2692,Z3881⟩⟩,⟨⟨⟨Z87,(R Z3983 u26 26),Z87,Z87⟩,(R u85 Z1103 85),Z2043,(R u92 Z3096 92)⟩,⟨⟨(R u65 Z449 65),(R Z4062 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u42 Z2340 42),Z3333⟩,⟨⟨Z683,(R Z4157 u60 60),Z683,Z683⟩,Z1583,(R Z2591 u122 122),Z3668⟩,⟨(R u21 (R u1 Z836 1) 21),Z1844,Z2794,Z3905⟩⟩,⟨⟨⟨Z155,Z4006,Z155,Z155⟩,(R u85 Z1157 85),(R (R Z2112 u106 106) u107 107),(R Z3210 u122 122)⟩,⟨⟨(R Z508 u106 106),Z4080,(R Z508 u106 106),(R Z508 u106 106)⟩,(R u92 Z1433 92),(R u43 Z2387 43),Z3446⟩,⟨Z754,(R Z1628 u28 28),Z2639,Z3752⟩,⟨Z931,(R u101 Z1895 101),Z2840,Z3926⟩⟩,⟨⟨⟨Z262,Z4025,Z262,Z262⟩,Z1199,(R u43 (R u42 Z2224 42) 43),Z3264⟩,⟨⟨Z555,Z4105,Z555,Z555⟩,(R u85 Z1490 85),(R Z2429 u107 107),Z3525⟩,⟨Z780,(R u101 (R u65 Z1703 65) 101),Z2676,Z3810⟩,⟨Z980,(R u101 Z1940 101),Z2883,(R Z3944 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3967,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1061 85),Z2011,(R u121 Z2944 121)⟩,⟨⟨Z392,(R (R Z4048 u26 26) u62 62),Z392,Z392⟩,(R u121 Z1268 121),(R u101 Z2304 101),Z3309⟩,⟨⟨Z647,(R Z4144 u50 50),Z647,Z647⟩,Z1548,Z2484,Z3644⟩,⟨Z810,(R Z1813 u107 107),(R u37 (R u21 Z2710 21) 37),Z3885⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3987,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),Z2048,(R u121 Z3132 121)⟩,⟨⟨(R u42 Z466 42),Z4066,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u92 Z1369 92),(R Z2353 u62 62),Z3341⟩,⟨⟨Z715,Z4161,Z715,Z715⟩,Z1589,Z2600,Z3707⟩,⟨(R u85 (R u65 Z873 65) 85),Z1855,Z2799,Z3911⟩⟩,⟨⟨⟨Z160,(R Z4011 u60 60),Z160,Z160⟩,(R u85 Z1167 85),(R u58 (R u42 Z2136 42) 58),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z518,(R Z4088 u50 50),Z518,Z518⟩,(R u92 Z1437 92),(R u43 Z2394 43),Z3495⟩,⟨Z764,(R u92 Z1633 92),Z2644,Z3760⟩,⟨Z944,(R u37 Z1907 37),Z2850,(R Z3932 u50 50)⟩⟩,⟨⟨⟨Z290,Z4030,Z290,Z290⟩,Z1214,(R u43 Z2230 43),Z3284⟩,⟨⟨Z576,Z4109,Z576,Z576⟩,Z1503,Z2437,Z3577⟩,⟨Z785,(R u42 Z1727 42),Z2680,Z3826⟩,⟨Z984,(R u37 Z1959 37),Z2897,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3956,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1011 u28 28),Z1983,Z2910⟩,⟨⟨(R Z298 u69 69),(R Z4035 u26 26),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1221,Z2241,Z3295⟩,⟨⟨(R u92 Z594 92),(R Z4133 u50 50),(R u92 Z594 92),(R u92 Z594 92)⟩,Z1533,Z2461,Z3612⟩,⟨Z791,(R Z1763 u106 106),Z2685,Z3832⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3974,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1073 85),Z2025,(R u121 Z3036 121)⟩,⟨⟨Z403,Z4053,Z403,Z403⟩,(R u92 Z1317 92),(R u101 Z2317 101),Z3319⟩,⟨⟨(R Z665 u69 69),Z4150,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1559,Z2537,Z3656⟩,⟨Z816,Z1825,(R u101 (R u85 Z2746 85) 101),Z3898⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3994,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),Z2054,Z3186⟩,⟨⟨Z486,Z4073,Z486,Z486⟩,(R u92 Z1423 92),Z2371,Z3424⟩,⟨⟨Z721,(R Z4166 u60 60),Z721,Z721⟩,Z1597,(R (R Z2618 u49 49) u59 59),Z3718⟩,⟨Z920,Z1868,Z2811,Z3919⟩⟩,⟨⟨⟨Z176,Z4016,Z176,Z176⟩,Z1180,(R u43 Z2188 43),Z3246⟩,⟨⟨(R u43 Z528 43),Z4096,(R u43 Z528 43),(R u43 Z528 43)⟩,(R u92 Z1445 92),Z2411,Z3512⟩,⟨Z772,(R u92 Z1651 92),Z2654,Z3784⟩,⟨Z959,(R u101 Z1933 101),Z2859,(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3960,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1017 92),(R u101 Z1995 101),(R u121 Z2937 121)⟩,⟨⟨Z335,(R Z4041 u26 26),Z335,Z335⟩,Z1228,Z2269,Z3302⟩,⟨⟨(R u92 Z608 92),Z4137,(R u92 Z608 92),(R u92 Z608 92)⟩,Z1541,Z2471,Z3617⟩,⟨Z796,(R u43 Z1774 43),Z2689,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3980,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1081 21),Z2031,(R u92 Z3087 92)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4059,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1341,Z2329,Z3327⟩,⟨⟨Z671,Z4154,Z671,Z671⟩,Z1572,Z2583,Z3663⟩,⟨Z821,Z1841,Z2791,Z3902⟩⟩,⟨⟨⟨Z141,(R Z4002 u50 50),Z141,Z141⟩,(R u21 Z1142 21),Z2060,(R Z3206 u122 122)⟩,⟨⟨Z497,(R Z4077 u62 62),Z497,Z497⟩,(R u92 Z1430 92),(R u43 Z2383 43),Z3436⟩,⟨Z747,Z1601,Z2627,Z3724⟩,⟨Z927,(R u101 Z1889 101),Z2837,(R Z3923 u26 26)⟩⟩,⟨⟨⟨Z182,Z4020,Z182,Z182⟩,Z1191,(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3261⟩,⟨⟨Z539,(R Z4100 u62 62),Z539,Z539⟩,(R u85 Z1481 85),Z2418,Z3521⟩,⟨Z776,(R u37 (R u1 Z1672 1) 37),(R (R Z2671 u50 50) u60 60),Z3791⟩,⟨Z971,(R u101 Z1937 101),Z2880,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3964 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1044 21),(R u101 Z1999 101),(R u121 Z2941 121)⟩,⟨⟨(R Z349 u69 69),(R Z4045 u26 26),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1233,(R (R Z2273 u106 106) u107 107),Z3306⟩,⟨⟨Z618,(R Z4141 u50 50),Z618,Z618⟩,Z1545,Z2481,Z3632⟩,⟨Z806,Z1797,Z2693,Z3882⟩⟩,⟨⟨⟨Z88,(R Z3984 u26 26),Z88,Z88⟩,(R u85 Z1104 85),Z2044,(R u92 Z3097 92)⟩,⟨⟨(R u65 Z450 65),(R Z4063 u62 62),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u42 Z2342 42),Z3335⟩,⟨⟨Z687,(R Z4158 u62 62),Z687,Z687⟩,Z1586,(R Z2592 u122 122),Z3670⟩,⟨(R u21 (R u1 Z842 1) 21),Z1846,Z2796,Z3906⟩⟩,⟨⟨⟨Z157,Z4008,Z157,Z157⟩,(R u85 Z1158 85),(R u58 (R u42 Z2133 42) 58),Z3211⟩,⟨⟨Z512,Z4085,Z512,Z512⟩,(R u92 Z1434 92),(R u43 Z2388 43),Z3465⟩,⟨Z760,(R Z1629 u28 28),Z2641,Z3756⟩,⟨Z932,(R u101 Z1898 101),Z2841,Z3927⟩⟩,⟨⟨⟨Z284,(R Z4026 u50 50),Z284,Z284⟩,Z1200,(R u43 (R u42 Z2225 42) 43),Z3272⟩,⟨⟨Z565,(R Z4106 u50 50),Z565,Z565⟩,(R u85 Z1493 85),(R Z2430 u107 107),Z3572⟩,⟨Z781,(R u101 (R u65 Z1704 65) 101),Z2677,Z3816⟩,⟨Z981,(R u101 Z1941 101),Z2884,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3968,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1062 85),Z2016,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z393,(R Z4049 u26 26),Z393,Z393⟩,(R u121 Z1271 121),(R u101 Z2307 101),Z3314⟩,⟨⟨Z648,(R (R Z4145 u50 50) u60 60),Z648,Z648⟩,Z1553,Z2485,Z3651⟩,⟨Z811,(R Z1817 u107 107),(R u37 (R u21 Z2716 21) 37),Z3886⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3988,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),Z2049,(R u121 Z3137 121)⟩,⟨⟨(R u42 Z472 42),Z4067,(R u42 Z472 42),(R u42 Z472 42)⟩,(R u92 Z1372 92),Z2358,Z3359⟩,⟨⟨Z717,(R Z4162 u60 60),Z717,Z717⟩,Z1591,Z2604,Z3708⟩,⟨(R u85 (R u65 Z875 65) 85),Z1858,Z2802,Z3913⟩⟩,⟨⟨⟨Z161,(R Z4012 u60 60),Z161,Z161⟩,(R u85 Z1168 85),(R u58 (R u42 Z2137 42) 58),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R u43 Z519 43),Z4089,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u92 Z1438 92),(R u43 Z2399 43),Z3505⟩,⟨Z765,(R u92 Z1637 92),Z2645,Z3761⟩,⟨Z945,(R u37 Z1908 37),Z2851,Z3933⟩⟩,⟨⟨⟨Z291,(R Z4031 u60 60),Z291,Z291⟩,Z1215,(R u43 Z2232 43),Z3291⟩,⟨⟨(R Z588 u28 28),Z4110,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1514,Z2456,Z3578⟩,⟨Z787,(R Z1735 u50 50),Z2681,Z3828⟩,⟨Z985,(R u37 Z1960 37),Z2906,Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
