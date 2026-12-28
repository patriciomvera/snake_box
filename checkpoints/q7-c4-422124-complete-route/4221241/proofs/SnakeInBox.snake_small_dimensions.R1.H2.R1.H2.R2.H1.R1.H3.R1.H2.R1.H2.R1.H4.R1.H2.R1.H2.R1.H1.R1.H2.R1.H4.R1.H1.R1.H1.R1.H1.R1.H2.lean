import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2751146 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3959840787) (lf 1843297) (lf 3187075)) (node (lf 113810124955783) (lf 140200551866527) (lf 139104396091565) (lf 98966650126366)) (node (lf 87421711769747) (lf 1053962173398220994) (lf 16980598971) (lf 688192)) (node (lf 6778298373) (lf 122060287819926) (lf 3522845) (lf 6778298373))) (node (node (lf 13221568645) (lf 105015642841255) (lf 107598678058756990325784612) (lf 85771570872336)) (node (lf 10403111059) (lf 1630403) (lf 9372026984762366017742) (lf 524323)) (node (lf 8117414157133615939732) (lf 14966972615) (lf 1153060608667254972) (lf 1925187)) (node (lf 401445) (lf 14564270233) (lf 3227975) (lf 401445))) (node (node (lf 13356032135) (lf 16845889723) (lf 57731273498697) (lf 10939990040)) (node (lf 17044108140563) (lf 12027628456416746422278) (lf 811091) (lf 16912769148)) (node (lf 53328528793617) (lf 114912724066449) (lf 1148555359906676926) (lf 15033172052)) (node (lf 3288703013) (lf 68725987057741) (lf 3490133) (lf 3288703013))) (node (node (lf 110511187370117) (lf 139100905971869) (lf 876643) (lf 86871887822876)) (node (lf 12282159239) (lf 128106595147913) (lf 8523800631) (lf 12214337590)) (node (lf 88521223381137) (lf 102762974726248130400632900) (lf 3350935) (lf 16107044964)) (node (lf 11745419407) (lf 53332689936415) (lf 3408231) (lf 11745419407)))) (node (node (node (lf 1597573) (lf 12550856883) (lf 12986944728738600517664) (lf 3416479)) (node (lf 82209907429036952849055752) (lf 860289795624386718) (lf 69826572574823) (lf 109961766567966)) (node (lf 120409073885339) (lf 7315496973) (lf 2072701) (lf 876608)) (node (lf 94569074278532) (lf 53332287332377) (lf 3162411) (lf 94569074278532))) (node (node (lf 13221666949) (lf 104465886920854) (lf 108203214782563847118798886) (lf 100065222246416)) (node (lf 46732801187861) (lf 46734412161093) (lf 13577312605488510992432) (lf 13422362659)) (node (lf 105014166282383) (lf 53331750412361) (lf 14093884496544902529086) (lf 16912449603)) (node (lf 860169) (lf 14832853147) (lf 3457353) (lf 860169))) (node (node (lf 4899020807) (lf 68723839311931) (lf 7047274569) (lf 10201096216)) (node (lf 87421443301511) (lf 13490512007) (lf 2056371) (lf 12080144436)) (node (lf 35736342732817) (lf 132506252353681) (lf 17249067233) (lf 16912449620)) (node (lf 7315234829) (lf 123709890977949) (lf 3375457) (lf 7315234829))) (node (node (lf 9887797121270329483268) (lf 1564735) (lf 1925347) (lf 10469507100)) (node (lf 119307817394325) (lf 8560262142083443769480) (lf 2097384) (lf 12214501430)) (node (lf 1008894837821505680) (lf 102762974726246480931749908) (lf 3514795) (lf 15772467302)) (node (lf 8781505959783715618958) (lf 15101321423) (lf 3309933) (lf 8781505959783715618958)))) (node (node (node (lf 1335443) (lf 103915996995749) (lf 141302345490593) (lf 3539325)) (node (lf 7674638247921714299016) (lf 1144019320927797406) (lf 69826572574767) (lf 126454441230366)) (node (lf 85837127537679366701088780) (lf 14027432077) (lf 14020088513050138345532) (lf 17046683712)) (node (lf 100617059360903) (lf 1843417) (lf 3359031) (lf 100617059360903))) (node (node (lf 4765048839) (lf 532535) (lf 128108608413863) (lf 9664495632)) (node (lf 99516339626131) (lf 55531042086981) (lf 141303419314353) (lf 15033720928)) (node (lf 8191210140077751713934) (lf 62128917192777) (lf 141304358985951) (lf 123158724870216)) (node (lf 1417379) (lf 1810525) (lf 3195211) (lf 1417379))) (node (node (lf 4899086345) (lf 68723839311917) (lf 7584161865) (lf 123155503644696)) (node (lf 10268893319) (lf 1646665) (lf 137454121795762) (lf 123157382692916)) (node (lf 53330676293657) (lf 1728595) (lf 17248952545) (lf 15033262176)) (node (lf 15906218149) (lf 139103322218653) (lf 3490145) (lf 15906218149))) (node (node (lf 112710479126669) (lf 35738356146207) (lf 62129722662989) (lf 10469670940)) (node (lf 972865490711134356) (lf 1679555) (lf 2056315) (lf 12214689846)) (node (lf 811043) (lf 14967054535) (lf 3178765) (lf 16107044971)) (node (lf 7583834161) (lf 123710025097375) (lf 3408241) (lf 7583834161)))) (node (node (node (lf 2483134469) (lf 846776247694688404) (lf 6913040483) (lf 3441023)) (node (lf 1812111379) (lf 581699) (lf 110620845065368920025317422) (lf 12080021539)) (node (lf 103914654638229) (lf 5436465223) (lf 1153060609606910172) (lf 15033172035)) (node (lf 1035923583015338118) (lf 1777817) (lf 3440961) (lf 1035923583015338118))) (node (node (lf 11208351879) (lf 532505) (lf 1044962122311188646) (lf 139647641436176)) (node (lf 99516339626117) (lf 112163408068740) (lf 1007735) (lf 1335403)) (node (lf 53328528793629) (lf 114912858284177) (lf 1153061709118554334) (lf 15772221512)) (node (lf 1925295) (lf 51133398294557) (lf 3375445) (lf 1925295))) (node (node (lf 110510650499207) (lf 139100906021045) (lf 131957033582792) (lf 15771828248)) (node (lf 12282159251) (lf 99135754527527676485877768) (lf 7852564565) (lf 15772057652)) (node (lf 123705863954589) (lf 1728659) (lf 3219847) (lf 139653010145376)) (node (lf 11879702695) (lf 1826911) (lf 3424613) (lf 11879702695))) (node (node (lf 87420906365063) (lf 69823216672799) (lf 68726792429645) (lf 138548935098396)) (node (lf 32437673631771) (lf 1794255) (lf 8523833435) (lf 139650191573046)) (node (lf 1859747) (lf 14966907031) (lf 3178773) (lf 17046683755)) (node (lf 132503030833297) (lf 17114587343) (lf 3506545) (lf 132503030833297))))) (node (node (node (node (lf 1106053) (lf 12282405043) (lf 53332690051153) (lf 3219847)) (node (lf 927828394321764486) (lf 105015642808479) (lf 139104127393965) (lf 100066161770526)) (node (lf 102815008792731) (lf 1679437) (lf 17114816731) (lf 15033172032)) (node (lf 99517413499013) (lf 122059885166742) (lf 3375401) (lf 99517413499013))) (node (node (lf 10000375941) (lf 104465887019174) (lf 107598678076773038304034852) (lf 86871082516496)) (node (lf 7748434236364146507923) (lf 1728707) (lf 8855513644349823500462) (lf 1335360)) (node (lf 8117414157133615939724) (lf 16040714383) (lf 2089087) (lf 1597547)) (node (lf 303113) (lf 1794139) (lf 3375433) (lf 303113))) (node (node (lf 1122313) (lf 9224227824150620029082) (lf 7047274597) (lf 98966247473176)) (node (lf 17044108140551) (lf 12027736546106338197510) (lf 679987) (lf 17046683683)) (node (lf 53330676293663) (lf 123709085556881) (lf 17249067261) (lf 819284)) (node (lf 7315267629) (lf 68725987057693) (lf 3539285) (lf 7315267629))) (node (node (lf 110511187435657) (lf 139100905906333) (lf 1007723) (lf 10940022812)) (node (lf 1253401) (lf 128107132035269) (lf 7986798647) (lf 12214362166)) (node (lf 123705863938201) (lf 102762089264516544363790356) (lf 3416479) (lf 16912449636)) (node (lf 16040452263) (lf 69825498701855) (lf 3424615) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 12282388627) (lf 12986944728738600452128) (lf 3441021)) (node (lf 114910844559503) (lf 1144019321196298414) (lf 62129856897103) (lf 10603888670)) (node (lf 981886983818403986) (lf 14027432133) (lf 14020088513050675347548) (lf 1925184)) (node (lf 1368103) (lf 48933972287513) (lf 3309867) (lf 1368103))) (node (node (lf 13221798021) (lf 855784546461073558) (lf 108202919607636519910162470) (lf 9664200720)) (node (lf 83417800140907063963435012) (lf 55531042054213) (lf 13577312605488242360368) (lf 688163)) (node (lf 122608365609119) (lf 62128917192783) (lf 14093884496544902398014) (lf 16913031292)) (node (lf 10920940892388130586632) (lf 14967070875) (lf 3490121) (lf 10920940892388130586632))) (node (node (lf 40133315338245) (lf 68723570860085) (lf 62129454227529) (lf 13087473688)) (node (lf 100615985504407) (lf 15503843527) (lf 1859795) (lf 13087703092)) (node (lf 53328528777233) (lf 8855446076609906966728) (lf 141304358904033) (lf 17046683732)) (node (lf 11879686309) (lf 139103053766813) (lf 3408225) (lf 11879686309))) (node (node (lf 9887797121271134789636) (lf 35738356244511) (lf 2056427) (lf 10469531676)) (node (lf 119307280490633) (lf 8560262142083443753096) (lf 2097368) (lf 123157516910646)) (node (lf 1335331) (lf 102762974726248130400518164) (lf 3547567) (lf 131956831289446)) (node (lf 1450033) (lf 17114603743) (lf 3342701) (lf 1450033)))) (node (node (node (lf 1597587) (lf 103366241173668) (lf 141302345441489) (lf 3359103)) (node (lf 7674638256168252850316) (lf 11806208975238779502624) (lf 69826438291535) (lf 15771877406)) (node (lf 85837127663781805736280084) (lf 15906611405) (lf 14020088509751603462204) (lf 13422362691)) (node (lf 127005875364007) (lf 15101272217) (lf 3350935) (lf 127005875364007))) (node (node (lf 10134560903) (lf 450585) (lf 127008828350631) (lf 15771762704)) (node (lf 86321931657349) (lf 55531042021381) (lf 9445818464107209818288) (lf 819235)) (node (lf 1318945) (lf 53331750363153) (lf 141304358756543) (lf 13422592072)) (node (lf 1532077) (lf 53332555817045) (lf 3244363) (lf 1532077))) (node (node (lf 4899151881) (lf 68723839311901) (lf 16175145191) (lf 10201366552)) (node (lf 12282175639) (lf 99135754527527676485877828) (lf 8389566565) (lf 12080414772)) (node (lf 53330676293649) (lf 6107603027) (lf 1157564759124345056) (lf 15772418144)) (node (lf 12684992653) (lf 139103053652125) (lf 3514795) (lf 12684992653))) (node (node (lf 112710479093893) (lf 69823350956079) (lf 62129722662957) (lf 123155772080156)) (node (lf 972861642219094152) (lf 1794253) (lf 8523849851) (lf 15772074038)) (node (lf 1351843) (lf 14967054487) (lf 3326221) (lf 16108052592)) (node (lf 7583703057) (lf 140202833862815) (lf 3441009) (lf 7583703057)))) (node (node (node (lf 9463472261) (lf 103366241058964) (lf 1053968771877191842) (lf 3473791)) (node (lf 10134659219) (lf 680003) (lf 140203907735759) (lf 12080930868)) (node (lf 103914654638221) (lf 7449747535) (lf 1153060609606910140) (lf 15033983072)) (node (lf 1035927981061849222) (lf 15101272265) (lf 3522881) (lf 1035927981061849222))) (node (node (lf 13355835527) (lf 12819341499) (lf 1071983720075411622) (lf 85772107743256)) (node (lf 702645114753925252) (lf 1630279) (lf 974931) (lf 1925283)) (node (lf 35736342749209) (lf 123709085573265) (lf 1153061709118554302) (lf 131954818023496)) (node (lf 1532067) (lf 53332555767885) (lf 3391829) (lf 1532067))) (node (node (lf 110511187370119) (lf 139100906021021) (lf 1925227) (lf 131951596797976)) (node (lf 100615985488007) (lf 99135754527527676485861384) (lf 7852564533) (lf 131953475846196)) (node (lf 88521357598865) (lf 14698569875) (lf 3227907) (lf 15435874404)) (node (lf 12819243183) (lf 69825498701915) (lf 3457381) (lf 12819243183))) (node (node (lf 113809185431687) (lf 69823216607263) (lf 110016824881924623630434348) (lf 139648446742556)) (node (lf 50029859676187) (lf 1925327) (lf 8523833403) (lf 548928)) (node (lf 1351717) (lf 122060287918278) (lf 3408153) (lf 17047576702)) (node (lf 131953275027628) (lf 14966972575) (lf 3506547) (lf 131953275027628))))) (node (node (node (node (lf 1204357) (lf 12550840499) (lf 53332690051105) (lf 3375485)) (node (lf 927837190414786694) (lf 140200551833775) (lf 1080994218401956012) (lf 10603724830)) (node (lf 120407194837147) (lf 7315529805) (lf 17114816699) (lf 819264)) (node (lf 810742502000967812) (lf 1777753) (lf 3408169) (lf 810742502000967812))) (node (node (lf 11074117765) (lf 104465887019158) (lf 1892455) (lf 9663963152)) (node (lf 1220629) (lf 1859779) (lf 1974385) (lf 1597475)) (node (lf 8117414157133615890572) (lf 8781650092566125265038) (lf 69826438225983) (lf 1925315)) (node (lf 401417) (lf 104576584825608357357961242) (lf 3408201) (lf 401417))) (node (node (lf 40133315338247) (lf 1548349) (lf 62129454243913) (lf 100065759117336)) (node (lf 100615582834835) (lf 13893181639) (lf 111830139851395718072385586) (lf 100067638165556)) (node (lf 35736342732825) (lf 132505178579089) (lf 141304359002353) (lf 876628)) (node (lf 3020201997) (lf 68725718556749) (lf 3391835) (lf 3020201997))) (node (node (lf 900803497552822404) (lf 851282596235411612) (lf 1941739) (lf 98966515908636)) (node (lf 84628054144109948558278664) (lf 7969930299079227113608) (lf 17248887001) (lf 13087719478)) (node (lf 123705863938193) (lf 102762974726248130400632852) (lf 3449251) (lf 17046683748)) (node (lf 16040583343) (lf 69825364451359) (lf 3457383) (lf 16040583343)))) (node (node (node (lf 1335431) (lf 1482805) (lf 12986944728738332016672) (lf 3473789)) (node (lf 6493974569610265067656) (lf 1144019321196298398) (lf 62129856897071) (lf 123155906297886)) (node (lf 981886983952621714) (lf 14832771277) (lf 14020088513050675347516) (lf 16107044928)) (node (lf 6912598055) (lf 53332287234073) (lf 3326251) (lf 6912598055))) (node (node (lf 7231862348606289805445) (lf 4362526773) (lf 108203214755541699262988326) (lf 109960827043856)) (node (lf 86321931657363) (lf 46734143692805) (lf 13577312604388730732592) (lf 1335380)) (node (lf 8191075032088930599054) (lf 53331750395977) (lf 14093884496544365527102) (lf 17046683715)) (node (lf 10994736881380318609442) (lf 16846119067) (lf 3539273) (lf 10994736881380318609442))) (node (node (lf 4899020805) (lf 68723839311925) (lf 7584161893) (lf 109961363914776)) (node (lf 10671562903) (lf 15503777927) (lf 1859763) (lf 109963242962996)) (node (lf 53330676293661) (lf 8855446076609906966672) (lf 17249050865) (lf 15033204832)) (node (lf 12684992677) (lf 139103322218701) (lf 3440993) (lf 12684992677))) (node (node (lf 86321394720901) (lf 69823350956091) (lf 1941613) (lf 13087506460)) (node (lf 720660063086346376) (lf 12175328519692063703106) (lf 1900760) (lf 12214632502)) (node (lf 303139) (lf 14967054547) (lf 3383707) (lf 138553901154406)) (node (lf 7583703087) (lf 15101321375) (lf 3211631) (lf 7583703087)))) (node (node (node (lf 873787397950718084) (lf 103366241173652) (lf 8302034753247350751392) (lf 3383707)) (node (lf 7674638256168252850312) (lf 1597507) (lf 69826438291503) (lf 131951999451166)) (node (lf 85837127663781805736230924) (lf 14832738445) (lf 141304224768221) (lf 688195)) (node (lf 127005875298439) (lf 1777865) (lf 3375425) (lf 127005875298439))) (node (node (lf 11208302727) (lf 532533) (lf 131407143297191) (lf 131951059927056)) (node (lf 99516339658901) (lf 112713432342661) (lf 1007733) (lf 15435874339)) (node (lf 18144022470681) (lf 62127843385361) (lf 140204578693311) (lf 126457259802696)) (node (lf 1925293) (lf 68725987057755) (lf 3293515) (lf 1925293))) (node (node (lf 79791760533807327459983364) (lf 68723570810909) (lf 15638257865) (lf 126454038577176)) (node (lf 100615985488019) (lf 99135164195684672269221896) (lf 8389566549) (lf 126455917625396)) (node (lf 88521357631641) (lf 5704933395) (lf 3162371) (lf 131956428636256)) (node (lf 8707709976289488437388) (lf 1135030266232520908) (lf 3375461) (lf 8707709976289488437388))) (node (node (lf 112711552835717) (lf 69823350956063) (lf 68727060930637) (lf 126454307012636)) (node (lf 972865490711134344) (lf 1925325) (lf 8389615707) (lf 131953610063926)) (node (lf 1368227) (lf 14564253847) (lf 3440913) (lf 16912449643)) (node (lf 62126769446929) (lf 17114587355) (lf 3457393) (lf 62126769446929)))) (node (node (node (lf 10000343173) (lf 1499191) (lf 107598678076773038304280644) (lf 3506559)) (node (lf 10403094675) (lf 811075) (lf 140203907735727) (lf 12214255651)) (node (lf 6936696433977169445004) (lf 6375989319) (lf 1153060609606779068) (lf 819267)) (node (lf 319525) (lf 123709622395033) (lf 3547567) (lf 319525))) (node (node (lf 11208417415) (lf 12685107355) (lf 1908841) (lf 86871619387416)) (node (lf 810733704834072708) (lf 56630151028807) (lf 1007715) (lf 16107044899)) (node (lf 53328528793625) (lf 132505178595473) (lf 1153061709118423230) (lf 138551887888456)) (node (lf 1925307) (lf 68725987057749) (lf 3424597) (lf 1925307))) (node (node (lf 84122371432581) (lf 103915996946589) (lf 893035) (lf 138548666662936)) (node (lf 10671546503) (lf 128106595147973) (lf 7852433461) (lf 138550545711156)) (node (lf 123705863954585) (lf 51132995625029) (lf 3252619) (lf 876644)) (node (lf 16040468655) (lf 53332690034719) (lf 3506533) (lf 16040468655))) (node (node (lf 96217938927759) (lf 105015911309471) (lf 110016824868412175078228012) (lf 10603487262)) (node (lf 50029725442067) (lf 1794243) (lf 17114833147) (lf 1597504)) (node (lf 6778363941) (lf 122060287918230) (lf 3293467) (lf 139654889193596)) (node (lf 131953275027600) (lf 17114587295) (lf 3252619) (lf 131953275027600))))) (node (node (node (node (lf 1335429) (lf 12148170899) (lf 12986944728738600517712) (lf 3391869)) (node (lf 927837191354310790) (lf 140200551833759) (lf 1957999) (lf 13087522846)) (node (lf 120407060603027) (lf 7315497029) (lf 9372081034554964132026) (lf 15435874368)) (node (lf 98967590576290) (lf 53332287332425) (lf 3506473) (lf 98967590576290))) (node (node (lf 11074183301) (lf 100617260679318) (lf 108203214782563847118798918) (lf 98965710602256)) (node (lf 46731190542357) (lf 1613893) (lf 13577312605488510992464) (lf 1335363)) (node (lf 1302559) (lf 1712209) (lf 14093884496544902529118) (lf 16107044931)) (node (lf 860209) (lf 14967087323) (lf 3424585) (lf 860209))) (node (node (lf 1677795335) (lf 35738222026781) (lf 7584161895) (lf 10201071640)) (node (lf 10268893331) (lf 15503794375) (lf 2056403) (lf 12080119860)) (node (lf 53328528777241) (lf 123709085524113) (lf 17249067249) (lf 1925204)) (node (lf 7315234853) (lf 68725718556701) (lf 3318163) (lf 7315234853))) (node (node (lf 1155085) (lf 1135011022429847708) (lf 1958123) (lf 100066027552796)) (node (lf 88520954929301) (lf 8560262138234951729288) (lf 17181769944) (lf 109963377180726)) (node (lf 123705863905425) (lf 102762974708232082422267924) (lf 3482023) (lf 15435915366)) (node (lf 16040452239) (lf 140202833862875) (lf 3178861) (lf 16040452239)))) (node (node (node (lf 1597575) (lf 93091568025196665124454420) (lf 12986944727638820388896) (lf 3506557)) (node (lf 7674566190327676371080) (lf 1144019321196232862) (lf 69826572574799) (lf 10604019742)) (node (lf 1286173) (lf 15906513101) (lf 14020088513050675216444) (lf 16912449600)) (node (lf 6912663591) (lf 15101272265) (lf 3473717) (lf 6912663591))) (node (node (lf 1105927) (lf 450613) (lf 108203214782563847118569510) (lf 123154966773776)) (node (lf 99516071190675) (lf 55530236715013) (lf 141303419314385) (lf 15033172003)) (node (lf 8191210140627843072142) (lf 62128917192781) (lf 14093884494345342271550) (lf 13422461000)) (node (lf 1433773) (lf 9224371956933029675162) (lf 3162443) (lf 1433773))) (node (node (lf 40133852274697) (lf 35738221912093) (lf 7047258185) (lf 10201235480)) (node (lf 100615582834823) (lf 8486430125394151096454) (lf 1728691) (lf 12080283700)) (node (lf 35736342700049) (lf 8855446076609906933904) (lf 17249050849) (lf 126458870415456)) (node (lf 11611185293) (lf 123709890863261) (lf 3473761) (lf 11611185293))) (node (node (lf 95118293082253) (lf 69823350956087) (lf 68727060930661) (lf 109961632350236)) (node (lf 7969714099905612644488) (lf 1695949) (lf 17181769944) (lf 126456051843126)) (node (lf 319523) (lf 14564352199) (lf 3227913) (lf 139653412798566)) (node (lf 4362477585) (lf 140202833862863) (lf 3375473) (lf 4362477585)))) (node (node (node (lf 1089541) (lf 99517749035156) (lf 9445746397716005126304) (lf 3408255)) (node (lf 7674638256168252833928) (lf 565315) (lf 69826438094895) (lf 138549069316126)) (node (lf 88521223348365) (lf 8707854109071898083468) (lf 141304224768189) (lf 1597524)) (node (lf 819750800901554310) (lf 14564270233) (lf 3408193) (lf 819750800901554310))) (node (node (lf 13355786375) (lf 434201) (lf 1071984270166999238) (lf 138548129792016)) (node (lf 99516071190661) (lf 109964384813188) (lf 958547) (lf 1925155)) (node (lf 35736342749213) (lf 62128917192721) (lf 140203773386943) (lf 13422649416)) (node (lf 1532079) (lf 68725718605909) (lf 3342667) (lf 1532079))) (node (node (lf 84122371432583) (lf 103916399665309) (lf 16175145161) (lf 10201423896)) (node (lf 10671546515) (lf 99135754527523827993837576) (lf 8389566517) (lf 12080472116)) (node (lf 88521357631633) (lf 1794259) (lf 3187075) (lf 138553498501216)) (node (lf 1433647) (lf 1008927827197264028) (lf 3391845) (lf 1433647))) (node (node (lf 918828892453707908) (lf 69823216705591) (lf 68727060930605) (lf 15771861020)) (node (lf 972865490711117960) (lf 1695939) (lf 8389615675) (lf 138550679928886)) (node (lf 1466531) (lf 14161600663) (lf 3457297) (lf 16913358972)) (node (lf 132503030849681) (lf 14967070879) (lf 3482023) (lf 132503030849681)))) (node (node (node (lf 11074084997) (lf 93696104730988573316399126) (lf 107598678076773038304280612) (lf 83572547584016)) (node (lf 14161191059) (lf 1614019) (lf 140203773255855) (lf 12215148598)) (node (lf 8117288054694580748428) (lf 14966989007) (lf 1139548160517701820) (lf 15435874371)) (node (lf 401447) (lf 15101272217) (lf 3211591) (lf 401447))) (node (node (lf 13355901063) (lf 12819325083) (lf 62129454243941) (lf 10200834072)) (node (lf 1237015) (lf 56629748359175) (lf 1007699) (lf 16912449571)) (node (lf 35736342749201) (lf 132505178579145) (lf 1153061708313116862) (lf 139651399532616)) (node (lf 1053944579064430754) (lf 53332555767837) (lf 3473749) (lf 1053944579064430754))) (node (node (lf 110510650499205) (lf 139100905971885) (lf 909419) (lf 139648178307096)) (node (lf 12282224791) (lf 110514274869385) (lf 8523800679) (lf 139650057355316)) (node (lf 123705863954577) (lf 48933972254741) (lf 3326211) (lf 1925220)) (node (lf 12819226791) (lf 69825498701903) (lf 3359079) (lf 12819226791))) (node (node (lf 113811198713999) (lf 140200551866551) (lf 139104396091597) (lf 10940039198)) (node (lf 10404224882845128286226) (lf 1925339) (lf 16980599003) (lf 13422362688)) (node (lf 6778429477) (lf 118761350283414) (lf 3440925) (lf 6778429477)) (node (lf 131953275011216) (lf 9371954918371161129118) (lf 3449251) (lf 131953275011216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfe02b805d0029 0x14aa3c0c2030449 0x138413c878389e6 0x2cc05a81848f0b) (w 0x142c25f8360830b 0x159c30585bf0f0f 0x108c2ec85db0aca 0x1e2623782ab0896)) (q (w 0x1e2e25d84bf0a55 0x17c43c6c6090bad 0x1e461fc837a8f1f 0x181a2c8c6150b21) (w 0x1e562e587938c12 0x14a23cbc4090a16 0x1ec04847998912 0x43203bc30100ee))) (q (q (w 0x8f608f8125047a 0x523cdc0cd06f9 0x184a3cec0af016e 0x1e86302879f8c2a) (w 0x142c3d1c7930be1 0x153c38147a5894e 0x1ea620c84268f4f 0x1eae1d0839f0e61)) (q (w 0x1eac326839b0ca1 0x1eb630485968f57 0x1c443d7c5430e1d 0x184c30a85c88f63) (w 0x1ed626084208f67 0x16ea3dbc2870449 0x1eee2e587b98c12 0x102c2e8c5d30ba1)))) (q (q (q (w 0xb1c1bf461d8c3a 0x1efe2ff85bc8f7b 0xe023e0c4fd0a35 0x18542ca47c38592) (w 0x3d40aa86688b2b 0x185430247c58d0a 0x1f2622b84ee8f8f 0x1f2e0aa80b50d01)) (q (w 0x177c3e6c6150bdd 0x17c23e8c4ab0f9f 0x171c2da47d38c12 0x1f560d682ed0b16) (w 0x523ebc2070429 0x12dc1b547d98592 0x15942de836386c6 0x4461df81110afe))) (q (q (w 0x15fe0d685610b19 0x1e122c6c3fd0f35 0xba23c2c40b0f66 0x6fa173c2e70616) (w 0x17dc2df430b8396 0x1eec207479b8bb6 0x1f7613082148fb7 0x184a3efc27f037d)) (q (w 0x130c1b445958b2a 0x1f6c1b5420f841e 0x17062e985c08fc3 0x1f623f1c3bd0cb9) (w 0x58c38147d98542 0x1f9e208837c8fcb 0x177a3f4c3ed0701 0x1fb62ea87eb8c2a))))) (q (q (q (q (w 0xc023f7c4cf044d 0x162c0d643cb8796 0x1f363e686128b17 0x41c1d747f18a52) (w 0x31c00a410786b6 0x1a1c00a435b81a2 0x89c34f43af8cfe 0x1f72343c17502ee)) (q (w 0x31400a47dd8406 0x17fc30547f3819e 0x1fde0a5840a8feb 0x1fe639e83870e91) (w 0x1b343fdc3870d9d 0x19341c3864e8ffb 0x197c2a3865a8fff 0x1b9c1c386e89003))) (q (q (w 0x20161c284ec9007 0x201e28783bd0e01 0x3c405980ad0029 0x201621888049013) (w 0x3da3d6c7ad0c0d 0x15ac308480b8166 0x50c31e456b8a1e 0x203e2ff85a6901b)) (q (w 0x103416c88118b9a 0x20560a980511027 0x156a40bc4fd0a71 0x141c26848198bfa) (w 0x96412f81be8a0f 0x440c85b284b3 0x9cc24c481985da 0x126627987830a4e)))) (q (q (q (w 0x85a3cac7950a1d 0x11bc400481b8406 0x2006287851309e6 0x169240ec2ab0ca5) (w 0x190a40fc5bb0c12 0x208e1018821846a 0x208c412c2310c89 0xd5c27f84d10c8e)) (q (w 0xa8432c82cb0602 0x207416948238866 0x15942d3882788a2 0x91414948298b9a) (w 0x12ac23685250a3e 0x15942cc85f3095a 0x11440f882d30b4e 0x10c41b784ec8b33))) (q (q (w 0x20b6038808e9057 0x73c01382b7062d 0x14540df82150426 0x89426882410a2e) (w 0x13b432183750406 0x191c32c82a1046a 0x11b411886450326 0x169c2b285f3095a)) (q (w 0x20ac22881f105a6 0x5d415d8823103a 0x193c40284330862 0x196c198864705a2) (w 0x55c09745158a9a 0x9d4322863d01be 0x18f2411c26904de 0x4cc0ab840d07c6)))))) (q (q (q (q (q (w 0x64c11686449057 0x96c1318643037e 0x18ec415812504c2 0xd9c1b080a5077e) (w 0x158c2b285bb0b9a 0x112c16985a50b4e 0xc4440e865309b2 0x14541a7834b061a)) (q (w 0x20140ba84010576 0xb2c168864f0cb2 0xcc42a1865f0c8e 0x6fa1a7c54d0cb6) (w 0xf2a12dc25b04c6 0xa418b426387a6 0xc040df80150906 0x48c0828103013a))) (q (q (w 0xc5e131825b024a 0xc0400a84ff020d 0x98c18b807100da 0x534414840e820f) (w 0x9c0ea43cb877e 0x140404e81bf002a 0x22c28f81250246 0x41c1a5830f0622)) (q (w 0x784042808704b6 0x1082045c26302ea 0x158c2eb81d582fe 0xb4c05c85a50c86) (w 0x194c04e844b002a 0xc4440e81250246 0x196c16882bb0696 0x196412d82a104c6)))) (q (q (q (w 0xc3e3d9852a813b 0x50c188c3e3081a 0x196441181070c7a 0xc4613a8310820f) (w 0x159c2bb80510111 0x8fc145434b8b9e 0x87c05f812f025a 0x1d400a421f8c8a)) (q (w 0x41408081bf0602 0x37c097812d04fa 0x12c022800080eb 0x87c2c885a2808b) (w 0x1914022826f05aa 0x16cc2ae855b00ea 0xeec1ae83df05da 0x19c1a5840f081a))) (q (q (w 0x54c188863d062e 0x274083861f03ea 0x18fc0c581750576 0x197c32386490cae) (w 0x12ec25b865b0662 0xd4c26184c1097e 0xb44165808b06aa 0xa8420080410cb2)) (q (w 0x19e0c988248097 0x157a025c6470096 0x16dc02280758ac2 0xd741ef82ed05aa) (w 0x1724207840d0776 0x1161aa83530b46 0xbb42b886010b5d 0x714184806b0117))))) (q (q (q (q (w 0x22425681ab0032 0x15a42ba85f30b0e 0xb642d385ab0aca 0x14a4247845100a2) (w 0x192432b818b0576 0x1662035c1f5021e 0x205411284c9103a 0x9bc32280df08a2)) (q (w 0x15b4309806b04d2 0x18f40ab861f008a 0x98c02581330622 0x196440282bb0542) (w 0xb2c32486570c7e 0xcc42a1865f0c8e 0x12fc25d854d0cb6 0x116327834f06a6))) (q (q (w 0xcc402283cb0c75 0xaec2a686470cb6 0x1072022c64f100a 0x16ec2eb83610982) (w 0x7340df404b8ac6 0x1e0410b821504fa 0x37c410806b8406 0x17b424c83e30c7a)) (q (w 0x29417685b10ab2 0xd841b184bb06a6 0x192432b8659084a 0x191c25283bd09aa) (w 0x22630b85470cbe 0x2e404ec0b10029 0x190c31d8203042a 0x416122824d04a6)))) (q (q (q (w 0x158c19683290111 0x182c2b285bd0c0e 0x135432381050a1e 0xef42a3865f09e6) (w 0xb540d482d28113 0x158c2d2881d0112 0x65c082850f0c0e 0x1040ba82bb0542)) (q (w 0x193c1de84d5100a 0x151c32f84f30c8e 0x191c03380450cba 0x226118864680cf) (w 0x209a083c1930c8a 0x200432941578b4a 0x4140ab85630c0e 0xcc408381970c8e))) (q (q (w 0xaec15080670cb6 0x1354402804102ea 0x114327865d077a 0x19e05887d6808b) (w 0x6fa083c0b10fb9 0x2e43ee41578412 0x114163864c8353 0x26604c80fe808b)) (q (w 0x13b207fc7810c85 0x10c402281c586e2 0x87e27f84d0808b 0x98e0bf844f0841) (w 0x11418bc43109d1 0x1c1415586fe808b 0x1bb423786f48697 0xd763ca8408869f))))))) (q (q (q (q (q (q (w 0x16aa1b8c505037d 0xaac1b043cb8ba6 0x120e3df860a87a7 0x12662ae855b0001) (w 0xb561b1881f05a9 0x1bfa25bc2370089 0x113c16b44c380a6 0x1406122850e89ff)) (q (w 0x14161ec835106f9 0x1b4a27fc05309fd 0x1b9a28ac6cd0556 0x8922acc6ed0556) (w 0x55e0ba819302ae 0x1e042358241037d 0x156e0c3820309a2 0x13422aec2030425))) (q (q (w 0x55c10482418482 0x55e0c98175037e 0x1122afc2070029 0x8dc36345618472) (w 0xcc422882d88acb 0xb5619882d485b3 0x159e02285610ac9 0xb4a2b4c811081d)) (q (w 0x169427f456d8662 0x1bfc1b585bb0ac6 0x201415d87050696 0xdae1de84d5058e) (w 0xbb22b8c44f0ec1 0x15841b545758b66 0x5ec10d436b808a 0x9142c3c4210aef)))) (q (q (q (w 0x181c1b088070982 0x16942b185bb0bae 0xaec227805305ae 0x1c1405283bd09aa) (w 0x6fa2c8c6ff0696 0x159a2ccc25d04ae 0x201427985610b22 0x1586022836b058e)) (q (w 0x159e38585990cd1 0x156a2d3c7ad0a25 0x13b40e6837506de 0x1040ba81971036) (w 0x13c411c85908ab7 0x143a108c21109a2 0x16ec3038361097e 0xb5c2d285918ac6))) (q (q (w 0x1d94155844f00a6 0x15022d5c4d50e7e 0x84410b41c5838a 0x16ac0e284c70992) (w 0xaec122855b03be 0x17d20e2c0a5077a 0x156e2e782118bee 0x1bfa2d5c40f095a)) (q (w 0x8e438645b38472 0xb622e9c5470b7b 0x14c2e983310ad2 0x13240ef85408ad3) (w 0x5ec40d8219032e 0x1c34342878907fa 0x5d40a8813d0e0a 0xb4a10cc3bd09aa))))) (q (q (q (q (w 0x112c2e9c40f1022 0x1d8619882ab0bdb 0x151c2d982190ad1 0x13042c34219877a) (w 0x16ec2eb83610ad3 0x14c16b85a50ac6 0x1cfc3b282ab089e 0x10415d81c50432)) (q (w 0x201421984350862 0x2941de84d5058e 0x54419885ec838b 0x14542a386c70db6) (w 0x71436686df0da6 0xef425b836b0ac2 0x11440282bb062e 0x112c16941c5858e))) (q (q (w 0xefc3f042198556 0x12de3c685a486d7 0x6222b0c44d0e65 0x8522b1c215004e) (w 0x7c0324587804e 0xefc05382d480cb 0x16ee0e6821485ab 0x41c334834b05a9)) (q (w 0x14c11b86e10d8e 0xa8400a82390466 0x41e02081750576 0x1b84363818302ad) (w 0x8e411982370e16 0x201421985b3020e 0xdbc1ba8045058e 0x1142de843109da)))) (q (q (q (w 0x1342083c3170a9a 0x16a216ac2130a2e 0xcdc31643178bee 0x8e437043758662) (w 0xdbc16a45178466 0x1b1c10184e909da 0x10c411c8517046e 0x41e08380450866)) (q (w 0x19a216ac54d09d1 0xd820a3c151028e 0x1554000436f8776 0xaac3b145558aae) (w 0x8e438745578e7a 0x41e02281c5020e 0x157410a80270139 0xdc204ec2030b32))) (q (q (w 0x64c04e41c588d6 0x8dc363809d82ea 0xdc611c870b0cd2 0x1c022d4c3bf0ccd) (w 0x11408385ed8472 0x41e2b5859a808b 0xdf22b5c2870a81 0xe64276462d87b2)) (q (w 0x1e5611886828ec7 0x11602284310ec5 0x3d23d6c2350e01 0x29407847d782b6) (w 0x2016237850a9003 0x19a2403c3a109d9 0x734133481584aa 0x65e0ba8196839b)))))) (q (q (q (q (q (w 0x194240ec39f09d9 0x892410c2390ec6 0x1f9440448238196 0x9a43f847e581a6) (w 0x13cc23782230952 0x1c1c24484df0406 0x1c44363870f0e0a 0x115c3d385490e1a)) (q (w 0x100427684eb087a 0x8dc28b87f18736 0x20961c884ea9013 0x17bc254846f0e09) (w 0x14a4309c6130c2a 0x1c3427984df0912 0x15242a8870f0e22 0x1bfc22488250f4e))) (q (q (w 0x80c11182690e0e 0x145c40484010aca 0x185624485268acb 0x1f52404c3c706c9) (w 0x12aa07cc0f901f6 0x17fc30c47cd8f9a 0x114c2a884e8904f 0x6bc0d9828e9053)) (q (w 0x1b1c40d85169057 0x20c640f82da905f 0x14343fac7f50bb1 0x5ec12288338846) (w 0x134c363882f042a 0x157411d8266906b 0x1c0241bc0270172 0x20dc41a88398696)))) (q (q (q (w 0x5441584f308de 0x36422a870f0e22 0x1e9c2a480e101be 0x2094113822309da) (w 0x1c34101844d0722 0x1bf435186c70e0a 0x8dc28b84011052 0x15722b2c565106f)) (q (w 0x20ac147823b0ac6 0xe043c083ed03be 0x15241c8820302ea 0x161c2ae4563904a) (w 0x122425545878406 0x11541728707064e 0xe2c072483b887a 0x17c441d86ff00a6))) (q (q (w 0x143c30386090af6 0x19a426a8135078e 0x2e400e80290e02 0x130a41ec4f3014a) (w 0x16142f881ab1076 0x11bc28686070c12 0xac00f870509a6 0x91441e882f02f6)) (q (w 0x36400a86850b0e 0x158c05f803d01be 0x1c3c388870d09e6 0x1e9c2a48551087a) (w 0x1bf41c8882509da 0x62c11b84010d8e 0xdfa261c56502ea 0xd9a2b1c0d906b2))))) (q (q (q (q (w 0x159626c82ab0f6a 0x177a2c2c4d906cd 0x11bc214850d0f8e 0x84a2efc4d30832) (w 0x1f1e0d982050312 0x89a261c4c30a2d 0x1f52417c03f0082 0x13b224ac493092a)) (q (w 0x20f61cd883b88aa 0x20dc218839109d9 0x17fc2f948378986 0x11bc41fc5e30952) (w 0x1fc40c58705085e 0x122422c843d0e0e 0x1c3c388870d09be 0x13b43d385490aa2))) (q (q (w 0x20dc383839109d6 0x8dc26182bb0a2e 0x77c0cc44c38802 0x133c3f782250fe3) (w 0xb3c17080f4906f 0x20dc1be83210822 0x1fbc3f3484181a6 0x210401b804101ea)) (q (w 0xdc3ce47e781a6 0x57406680f501e2 0x186429482790d0a 0x10bc36385e30bfe) (w 0x1f9c370818f045e 0x137c21e86a30dfa 0x191c1cf82bb0e0e 0x1e9c38784f30986)))) (q (q (q (w 0x154438684890802 0x1f9e2a487110e0e 0xe0241fc83f0851 0x9e41ec8685019a) (w 0xe7c30985290a4e 0x122426f84f3087a 0x210601a80f48c27 0xdfc20887ef106e)) (q (w 0x184c37080d30702 0x1c3c388870d0fce 0x10043d385490aa2 0x191c1cf87070d46) (w 0x20bc3f846138986 0x34c1bf8227044a 0x3cc0b180bc8fcf 0x2c001803501ea))) (q (q (w 0x89c11281df0332 0x13cc24485de817b 0xe7c30984ea8bbf 0x20fa309c4c30c8e) (w 0x1fc620c848908de 0x2dc07b801f042d 0x1e3e3c784a89087 0x184c40e4845883e)) (q (w 0x83a309c4c30c8e 0x83e0548255078e 0x1dca423c5ff0bb1 0x107239cc73908ae) (w 0x674422479b8f36 0x10643f884d308de 0x209c2f147f18912 0x17962fb85e4904f)))))))) (q (q (q (q (q (q (q (w 0x1f9c422c0d30d0d 0x76406781988fcf 0x2126111822502ea 0x1fc2425c0611015) (w 0x11bc28647f189be 0xaac2378832909b 0x1f4e3e984ac9067 0x83e2df858f041d)) (q (w 0x34c1bf8431044d 0x213e1cf84ea8b1f 0x83c2edc5f70bb5 0x1f941a586690846) (w 0x1bf411381950e02 0x34c38284d70d46 0x3d400e80f0841f 0xb3420880150fcb))) (q (q (w 0x133c105837f06fa 0x1bf420080d3041e 0xaac380420f8d46 0x11bc41e820e90a3) (w 0x1c3c1cf870502fe 0x184c200884f0f4e 0x214e22984ee841f 0x8ec0e648558aa2)) (q (w 0x2743ce8217042a 0x80c3c08227032a 0x181c19a87d2813b 0x9140b3850d0c56) (w 0x2743f985871086 0x11bc27984550dfe 0x1c4440e820309a6 0x1e9c2a486c70e1e)))) (q (q (q (w 0x1bf4200884f041e 0x1c34226870b0d46 0x184c1cf870510aa 0xd6c0b38842813b) (w 0x17c425683350c56 0x108a0e6c6fd0d46 0x914109817b10a2 0x175c303820f8a1a)) (q (w 0x11bc26981cd0c12 0x2d410d41cd89e6 0x108c334817b06b7 0x914380834b078e) (w 0x175c303850b0a1a 0x10ea211c70509a6 0x3dc3ce803d007e 0x121c31581670efe))) (q (q (w 0x17c425684a9066a 0x133410384230c12 0x1bfc35186fd039a 0x736279870508de) (w 0x18ac0b3877f01e9 0x18242f884ad066a 0x1a8c37e82070846 0x108e382846f0dfe)) (q (w 0x3d407880af0efd 0x175c107448782ce 0x17c42fb86090c1a 0x18ac19a84ad0bea) (w 0x13cc0e68423090e 0x1c3c38884d308de 0x13ac37f87a70a92 0x8bc363881d08aa))))) (q (q (q (q (w 0x1c34226809d0dc2 0x1bf4351870510aa 0x2763098401073e 0x191a0e6c1930445) (w 0x90a107c4c3013a 0x20bc00a41038206 0x108e1be8381013e 0x130e00e801f0435)) (q (w 0xa8c15282fd0a0d 0xc2e0ed830a899b 0x141e28587a30959 0x130e10a84c30abd) (w 0x22afc33505b5 0x14416d400180ea 0x175e0ca822680eb 0x31c3ce877f01ed))) (q (q (w 0x8ec14745f581a2 0x184e14287de8bef 0x88a3d1c1b704cd 0x13f4142853b03c6) (w 0x1e040ef82268f4f 0x165429747d38406 0x10a22cac4890526 0x1f4c2fb47df8832)) (q (w 0x16ec10b45f78f02 0x20760f885948b77 0x210e0c582690451 0x3c40ae85f70429) (w 0x104407a484f8406 0x2dc3ce8423006a 0x21460f9862a8847 0x89a2bbc2450aed)))) (q (q (q (w 0x108e06982030846 0x7be0f881ef0c69 0x274386848710a1 0x18d641285510dfa) (w 0xa8c15282410999 0x1e0442784230e4a 0x80c2a4854f01a6 0x59c2fa4241904a)) (q (w 0x18d438681f30c56 0x20942a886fd013a 0xf1c083829282cf 0x4cc0b1866704a6) (w 0xd3c286410789aa 0xa4c2cb86090c0e 0x130c3148245027e 0x135408380f70bea))) (q (q (w 0x1ba437280d10f3a 0x13cc066879504ea 0x152437c854f0dee 0x154411886f503e2) (w 0xd3e0b388250482 0x1ba2211c59d0b35 0x5743ca8275020e 0x9d4149410789e6)) (q (w 0xfb430487950b2e 0x52428783810c0e 0x13541e3803704a6 0x2d4374879d0cce) (w 0x18a408380f101ea 0x13cc0f8834f090e 0x1b9437c86f70dea 0x153c2a881670462)))))) (q (q (q (q (q (w 0x41e41282410a92 0x1e020b3c3350959 0x1ac2fb42418c26 0x1ae10182150fa6) (w 0x41a19ac4f30a1d 0x36400a4107873e 0x20f441c434f81c2 0x176420f84190e0e)) (q (w 0x143441a860b0bfe 0x83438284d308de 0x154438686470406 0x1c442a7870f09e6) (w 0x83612284eb0a92 0x1c1c38284df0bbd 0x3941c586ff107a 0x143c30386090af6))) (q (q (w 0x135433483c7026a 0x5434287010172 0x29404d80e101be 0x6840d28245041a) (w 0x191c05f819f034e 0x153c38784f30dfa 0x154438685490e22 0x2fe083820f09d6)) (q (w 0x85404d80e10029 0x1bf410180bf0b0e 0x80c3d38258817f 0x2fe1c880be826b) (w 0x67e01a80390119 0x13541e3838b0f11 0x20f438087050dfe 0x18ac0af819f0332)))) (q (q (q (w 0x13ac2a8870d03e6 0x74c1c881a583d6 0x159c2cc82670e1e 0x1e042fb823b04b2) (w 0x148c3e98203044e 0x73c04841d38e16 0x6640c480350072 0x1162106c83d068e)) (q (w 0x73c0d2819f06e2 0x1bf413e815f037e 0x153c387870b0f02 0x1c340f9862b041a) (w 0x84c27684eb0aa2 0x68432381d30b0e 0x2fc10182270fa6 0x57e083820f03d6))) (q (q (w 0x1e040af882b0311 0x74c10985870a46 0x83c0d080bf0c8e 0x2fe1c88203020e) (w 0x1c440afc5491049 0x145c32340bf817e 0x2fe08380bf034b 0x7c432d85511049)) (q (w 0x74e05f8239020e 0x83600580030175 0x20ca107c03d0445 0x1fc4329437189aa) (w 0x20f42768655087a 0x197c200864d0f56 0x196c2a7865d0a92 0x17fc2f144878aa2))))) (q (q (q (q (w 0x18ec09b82928987 0x206c30480b90b2e 0xdc4286817b0c0e 0x194c327846f09aa) (w 0x17dc07080d9002a 0x13b421e864b048a 0x197c31e827509e6 0x1e043e3828e899b)) (q (w 0x13342c3834f0fa6 0x19742a483910c96 0x20942a8865b0a9e 0x20bc2188836869f) (w 0xfb4113838106fa 0x13b4243834f01be 0x80c0e98391104a 0x2fc11c82310c8a))) (q (q (w 0x87442240bf820e 0x74e35180be820f 0x13ac05a854f04cd 0x19041cf8213042e) (w 0x5cc0dd81d30472 0x2fe05f81b102ee 0x520d8c0350029 0x133c105837f006e)) (q (w 0x3d43f281b083a7 0x894114820b0363 0x11bc2d38292869f 0x18ac0f9870c8723) (w 0x133606580f0890f 0x3dc04b80230fe5 0x8e031834701ea 0x1fbc27684310179)))) (q (q (q (w 0xe7c1c0837d099e 0x10cc0ab40bd81a6 0xd40cc809f0ac6 0x20ac11381df0362) (w 0x3d43f2834f03a6 0x2f41f6841101e2 0x1b6406988250a92 0x27e1cf80bf0d96)) (q (w 0x1eb412a83710e09 0x1dfc37f80ad0cd2 0x13cc0f9862b0046 0x1c3c38680f101ea) (w 0x153c2a884110e22 0x7ac0d081a70a92 0x1bf40698825017a 0x2fc04f8235013a))) (q (q (w 0x8c43634023873e 0x2fc01186c5013b 0x2f611786e0813f 0x8e011809f046a) (w 0x1b1a04fc39b0f91 0x69e32181578472 0x191a0d8c0bf0046 0x6c40e9c235046e)) (q (w 0x8d435140238046 0x8e05f80230d36 0x2fe37b82530ccd 0x14fc29e849d0389) (w 0x1db412986748363 0x1cf4129866e83d7 0x80c06587b684ab 0x6fc140853c869f))))))) (q (q (q (q (q (q (w 0x73c0c44371838a 0x66a012c173004a 0x119c250419b82ea 0xe6e23384a2839f) (w 0x106a167c2a1059d 0xa7c15c441b854a 0xade14f82b68573 0x12120bac1750331)) (q (w 0x5cc0c4419988ca 0x61e0b981868313 0x27a185c1730615 0x117423e409f8aa2) (w 0x11ee22e847a8867 0xb020c2c1730309 0xa6416142c18532 0x11f635185668587))) (q (q (w 0x13b2242c4df0f31 0x136c13144a1872a 0x128e26a880884c7 0x1e220ddc1bb0f8d) (w 0xe1c3b0456789a6 0xe4626983908b2f 0x16522cdc4df1039 0x117c24a459589be)) (q (w 0x4163258104892b 0x1da2d3c21d0fcd 0x16240d64077801e 0x16262d782ec835b) (w 0xbb22d7c5b105d9 0x16dc17645b18b6a 0xe962e283a485db 0xe92262c5fb0989)))) (q (q (q (w 0x16742c043a58c12 0x6b630081ac8b03 0x16ba2c4c6010b11 0x17f42b7459d8c06) (w 0x16862fe85a08adf 0x16c22bec5c70af9 0x164c2b945af8b8e 0x164e39280148ae7)) (q (w 0x5217bc2f70029 0xa7c00a42a38546 0x16c63528014853f 0x522dac7230029) (w 0xa8400a4295852a 0xa9615280148543 0x52178c2f10029 0x1c5c00a42fd85fa))) (q (q (w 0x171637e80148b6f 0x522e3c72b0029 0x192c00a45d98dca 0x178e38d80148bbf) (w 0x522fac6cb0029 0x4c18040158cda 0x2600483008027 0x164a007c00f0601)) (q (w 0x5e420d43018d76 0x164e0b585b08837 0xa522d8c6b90b69 0x5e415242958d4e) (w 0xa9635685b682f3 0x171a2dac6a30b89 0x1a7c2ec45b78d82 0x171e32085de8b8b))))) (q (q (q (q (w 0x17d22ecc6b10bc5 0x198c00a45df8d36 0xc460a18310802b 0x1da082c6410209) (w 0x7c0c440778006 0x21322f1c2170b76 0xfbc00745f589a6 0x184c11245fb87ce)) (q (w 0x7d423781668bfb 0x14f40f2828882cf 0x1b520fac4fd102e 0x1cfa144c6db0912) (w 0x19922ffc7650556 0x177a300c24d04a6 0x89a301c0cf018a 0x9c1094607833e))) (q (q (w 0x4920ddc1bb040a 0x142a304c21b004a 0x1e343c9841f097a 0xd4c40c463589a6) (w 0x29c1b1464b86aa 0x19b619882da8cc7 0xd8c1b080a50ad1 0x15a63dc878d09b2)) (q (w 0x14f2337c3d90705 0x7440c4467589fa 0x13241098215004e 0x10a2013c5210a3a) (w 0x1a7e20c8489031e 0x1a96195832f05d9 0xdfa365c471094d 0x63c3ef46e5898e)))) (q (q (q (w 0x1c5e1ee84088dfb 0x12a2081c2050205 0x28a38dc45d08be 0x404103835901ae) (w 0x17a421940a38162 0x1ecc20444338b5e 0x1c8e1d983608bd3 0x62238bc3b30e2d)) (q (w 0x63c21647258396 0x14ba3b0c4190e57 0x1a7a3b6c27907c6 0xc4c28e469f89c2) (w 0x147616287908627 0x2400780130b69 0x14c15582da8eff 0x106424484268f13))) (q (q (w 0x1e56197840e8f23 0x44a3ccc0df0d09 0x3743e1479d814a 0x1eae237841c8f4f) (w 0xa5c14e871d0e52 0x11bc1de86348f87 0x1f2627b850e8f8f 0x12e4246818d107d)) (q (w 0xa5c1b047e7897a 0x179c23d47f18536 0x205a2c4c45d0b12 0x118420f47f38a8a) (w 0x20662a286749013 0x192a40ec2490f91 0x1fc41b283630562 0x20ce20c841c904b)))))) (q (q (q (q (q (w 0x202241ac3fd0d05 0x20d437c480988ba 0xae015829e906b 0xaa14fc33305b5) (w 0xf641c0402b82e6 0x1dfe385877e9073 0x107241ec2bb1071 0x1f0241fc45d08c2)) (q (w 0xa82422c25f0902 0x204416d484d8026 0xb24070837e85b7 0x14bc25c852c9023) (w 0x1bf4297c8270a5b 0x1fd420e46fd89c2 0x214615d8380909f 0xdc22f4c5e90f05))) (q (q (w 0x211433a881703ca 0x15742c3818886e3 0x1e0429a84d08ceb 0x114c1b683730836) (w 0x80c2a384e909d6 0x17dc415867486e7 0xdb426845358f02 0xdcc275846b08d2)) (q (w 0x15d21b6c2030a8e 0x1c8a1b9c3df07b6 0xe3439745f786a6 0x37c3db47238712) (w 0x1f062a187c08f6f 0x10222b8c4510ae1 0xef437b48178786 0x2156166837e908b)))) (q (q (q (w 0x12a16dc2db080d 0x215e26c83bd08de 0x213616282c91099 0x103a395c4e30e55) (w 0x156c20546a58d4a 0xad41754859895a 0x216e27a850a85d7 0x65a42ec2c70701)) (q (w 0x65e21c843703c6 0x106a21bc7bb06c5 0x14c4268441b88d2 0x5e62b1837b02f2) (w 0x8741bb8687106d 0x10243dd836486ef 0x7960f2839a8a63 0xb92189c3130f81))) (q (q (w 0x17e02f82b50682 0xad616480e10701 0x149a343c3590545 0xb923d9c4090f66) (w 0xa8c01a87c18572 0x218609a867490bf 0x13aa0e6c2830399 0x7442ae48638aa6)) (q (w 0x13f409a88610a36 0x151c27341358a86 0x146e1de856683a3 0x1032027c04f053d) (w 0xa7e19482d3063a 0xb0218ec7f10e29 0xac43c340318062 0x1e4c3dc84d308f2))))) (q (q (q (q (w 0x25400d80928583 0x1e1e1fa837a8acf 0x13aa286c24d0a19 0x153c27548618732) (w 0xa340db82908a9f 0xa462a484ea851b 0x219603080b701ed 0xda2433c39f0a9d)) (q (w 0x21a62ee83698b82 0x3ca435c037059d 0xdf2436c227006a 0x10d40ba486f81a6) (w 0x3da21ac04103c6 0x1534275487180ba 0x34c3f7837e90e7 0x21de19b84ac90eb))) (q (q (w 0xb3a43cc05b0545 0xd641bf837d0642 0x56c06480f490f7 0x1224296487d80ae) (w 0x220613a83e310ff 0x156e255855b081d 0x3da441c7f50a25 0x3c2442c0f10066)) (q (w 0x16ec0c44887819a 0x114c2744889842e 0x19be1a8866e9117 0x10821e9c4d907a5) (w 0x232446c5bf0bb6 0x1e020ecc07d03b2 0x198a107c203041e 0xc3c20446638556)))) (q (q (q (w 0x223e2478526861f 0x1eaa30ac4df0c29 0x20ea3d5c41909a6 0x209c294483b872a) (w 0x198e1c586629123 0x224e1c382ab06c5 0x225620c843f083d 0x1bea44bc3870e29)) (q (w 0x1fc2371c6e30462 0xaa44cc3bd09aa 0xae10d8215040e 0x226e05383bf06c5) (w 0x1fc626a83c70fe1 0x8f220bc349082d 0xfbc29f407380e6 0xa5c0ea43ef8936))) (q (q (w 0x176c38e81d5853a 0xa5c14d83610b7e 0x3ba29fc43d09ba 0x6e05981250036) (w 0x22761be832106fd 0x226a0e8c45703a1 0xe7c148489b8712 0x12144138426913f)) (q (w 0x228614e82990912 0x1ca438e84d30f85 0xdec01f837c9147 0xa641c3856c914b) (w 0x111c450456d852e 0xc7c1ab800e9143 0xba4173837f0702 0xb9e01a803d072a))))))))) (q (q (q (q (q (q (q (q (w 0x98a174c03d06fd 0x1c9c38e856d096e 0xa7414b843d08a6 0x14e40f2853c84c7) (w 0x14f609e840883cb 0x22920edc1db0965 0x136c0ea44b386ae 0x22961ca84ea83ab)) (q (w 0x1ef2453c1f10955 0xb9c21c47bd86b2 0x65e22a82c7032e 0x13b2173c8970e25) (w 0x15141b8443988ae 0x225e1ab837c86e3 0x33c454c05b01e9 0x21b6067886c9157))) (q (q (w 0x19aa456c54309d5 0x1ca4236851f04b6 0x226420e83b1077e 0x1a9c3dc878d063a) (w 0x1c5414e82970e42 0x2cc1df866a84b7 0xa5417080f30a7e 0xc842188041059e)) (q (w 0x1b24276837d06fe 0x8943c084cf0416 0xe6437180d30452 0x14cc18f83fe853b) (w 0xad416482e50256 0x5d41ab805b1156 0x77c11084550b4e 0xc761cc84ed09d6)))) (q (q (q (w 0x14fc43983bd0e51 0x98e389826308b2 0x1b8c20084ed063a 0x3d229fc29d0732) (w 0xd429a83810256 0x11640ba8547105e 0x77c110839901a6 0x15b412d85a49133)) (q (w 0x114c2c78727098e 0x10f438986c91132 0x13ac276831d0a7e 0x1b8c200822103be) (w 0x1c5414e84d90732 0x1fb43c842218e3a 0x1c7c39384df03aa 0x1cb4131845508ae))) (q (q (w 0x13b43648533087a 0x1fbc101837d09d6 0x1c5414e8221044e 0x1c7437180d30532) (w 0xefc1b442218732 0x2cc0ea866b0bba 0x3cc3648295014a 0x169c17082030416)) (q (w 0xa5c14d837f1022 0x10f426c86e301a6 0x1fbc18e822483ab 0x13b441d81d5099e) (w 0x1c7437180d30802 0x8841c387130732 0x2d403541d58e2a 0x93412986c90cd6))))) (q (q (q (q (w 0x228c2ed860d0bea 0x1cb439386fb09e6 0x13b41488551087a 0x1c8435380d309d6) (w 0x219c394839f0e3a 0x75637181d50e32 0x88607881630cd5 0x86010802901e5)) (q (w 0xa601a803710e9 0x14cc12dc2f307fd 0x3d4277812b0572 0xdf416f82dd058a) (w 0x82c1ac8563044a 0xffa131c0d30042 0x89417785330256 0xd5c3f7885f09d6))) (q (q (w 0xad445582e3099e 0xa5425088110592 0x1a9c069802104c6 0x1b8c1c281d504c7) (w 0xada14cc71905ce 0x13b4010837f05ba 0x1c7c26f88a0853b 0x89414a819504d2)) (q (w 0xa7426783590fde 0x1544396872709e6 0x219c39484eb0522 0x1b8c06980210532) (w 0xb5214ac1d5070a 0x8415b429988a6 0x1b8c0ea80d30732 0xe8413186e2853b)))) (q (q (q (w 0x29411041d583aa 0x17742e083670fe2 0x1ca439384d50f86 0x34c0ea8867013e) (w 0xa5437182970536 0x27e14e83a10e2a 0xe6404f843d09d9 0x7562f180f2813f)) (q (w 0x40a110c2870455 0x2dc15241038502 0xb343434263815e 0x47a140c38106fa) (w 0x19a214ac3cf00e2 0x13cc3d9429d84c2 0x54440642a5877a 0xae61de8590856f))) (q (q (w 0x2400780130b8d 0x8fc08542dd8cb2 0xb7e1ab8786847f 0x16ea11fc23f0259) (w 0xe4c1c042e3816e 0x94c1ae42e781a6 0x34c31f431d8786 0x1f4c1b4c6a10472)) (q (w 0x26c070859289df 0x9642c38203042a 0x14fe0b586b709de 0x158e0b586b70269) (w 0x18fc2b6c2390d41 0x161c10a8593015e 0x5ac35b84ef04b2 0x161c05d458f8406)))))) (q (q (q (q (q (w 0x1f7a2c9c203042a 0x7bc24483370fa2 0x21cc43e86bd0c4a 0x164c43386af0732) (w 0x1ad422184df02de 0xa3c35086b3032a 0x89c0dd858f0016 0x96410a86c30a7e)) (q (w 0x80c0b586b709de 0x8e431f41bb8ac6 0x85435081bb016a 0x5ac35b84ef04b2) (w 0xda43c041bb8406 0x45c04841bb8376 0xf8c2044117812a 0x15b4430863e86d3))) (q (q (w 0x15b41cc863e89df 0x158e237841e8a7f 0xdf4140882f06ed 0x90429982e30702) (w 0x1adc0b580d30f02 0x13bc2b6863f0406 0x9a4411416b8a7e 0x185429483e30cfa)) (q (w 0x122421485e50c36 0xdde26f817102de 0x1e3421082ab0d55 0x1e020b6c17102da) (w 0x218406988751132 0x178421682bb0732 0x1acc35484d302da 0x10f41bb86bd08ae)))) (q (q (q (w 0x18fc101817102de 0x6ec35f84f30ada 0x1ad426f80230d5e 0x18fc3b1816b0d86) (w 0x1d8c31f416d8ada 0xe64431416f8ada 0x8c0b6816f08a6 0x6ec2b6863f02d6)) (q (w 0x5b6069837e82d7 0x10820b7c3eb05cd 0x14bc21441718556 0x5ac118869c8377) (w 0x8d434c416b8d42 0xeec3ca416b82d6 0xdde2a3888a85cf 0x1ef20b5c16b0d41))) (q (q (w 0x209c30a44ef818e 0x27e04f86488a53 0xa52277c39709dd 0x1154403429582ca) (w 0x14fe270876c8a5f 0x1e422b6c4470d3d 0x112c0b3458f887e 0xb061e282c082cf)) (q (w 0x21ea027c38d009d 0x13f418943c58016 0x146e1c3851a8627 0x16422c9c44f0f11) (w 0x1174219459189aa 0x12e26c804a8867 0x1bf22eec1ed0fcd 0x6bc0ff45f58886))))) (q (q (q (q (w 0x137c2c741fd83fa 0x163e1c5859283ff 0x6ea2c9c4470bb9 0x136c21041bb89be) (w 0x1b822eec41902fe 0x20c41b046258f32 0x105e2a584168c7f 0x9e130854d004d)) (q (w 0xd8a0d2c8610349 0x1574052817b111a 0x13641c381a50fba 0x1c1437f834b0832) (w 0x10f422984570e0e 0x153427482610a9a 0xec41e887030e02 0x8c1eb4027804e))) (q (q (w 0x69601382ef05f2 0x51c02780690221 0x15cc1e680fd0e06 0x179c2f5877f0aaa) (w 0x5f42c4847b0746 0xc1418c82bf0302 0x163c27f8421083a 0x29c2df83170bb6)) (q (w 0x2184323838b0cc6 0x142437d83b1034a 0x9c334854d094a 0x1c1c20c86ff087a) (w 0x136422b834b08a6 0x3f60b587050e02 0x137c0d682010989 0x9642aa871103ae)))) (q (q (q (w 0x14842f384f109fa 0x11b423d864b0a32 0xc6415f818102fa 0x13fc210841d060a) (w 0x170418b85db0b1e 0x191c1c586630b7e 0x1c2438586a310c2 0x136420c85090df6)) (q (w 0x8c381411182d6 0x3f408883bf034b 0x153425287010696 0x1c1c21e80270cd2) (w 0x115c37f870508a6 0x1482013c54d09d2 0x107207ec48104be 0xd5c1c1411188e2))) (q (q (w 0x4c40aa810a83af 0x15e40554131825e 0x21c2055c16b0aaa 0x2bc0784201816e) (w 0x220c44a425f818e 0x12fc25d888e860b 0x12ac0e18432879b 0x94428741c3894e)) (q (w 0xf402083808867 0xcc01b838088db 0x12063e6852c8067 0x107c18384730fa9) (w 0x1f02183c16b0842 0x2202cc00300b2 0x3e2262c3430676 0x5ac24a40f982d6))))))) (q (q (q (q (q (q (w 0x13c60b5864a892b 0x1262000c16b0001 0x5ac2c5449982d6 0x14860b5857e89ff) (w 0x20920d6c16b0359 0x5ac3ea455582d6 0x15ce1cc864e82d7 0x18da2bcc0d301e5)) (q (w 0x6ea2bfc73d0666 0x162e20c8489087e 0x17622f5c3310901 0x1d4c0098009001e) (w 0x600082ec8c6f 0xe02176c14d102d 0x992324c281059e 0x15020dbc1af036e))) (q (q (w 0xaa400042658c26 0x654417843a8003 0x3da21dc46908ce 0x10ba325c0f50136) (w 0x11dc0b5442f90a2 0x19ae0ba822288ef 0xc0233ec20f0406 0x4c2343c0af016e)) (q (w 0xee005803f0076 0xa8201ec03d1081 0x58407780b3015a 0x1a763f7837c8d33) (w 0x99a34fc0df0451 0x6d41098217016a 0x8e438546a1837a 0x13b41cc86590d47)))) (q (q (q (w 0x1a8c43086588d4f 0x1a4c34f86f28d53 0x1a7e134827504de 0x5aa174c04105d1) (w 0x8d436c46ab891a 0x1ace1de87468d5f 0x12de20e84b705a5 0x1f7c296818b0d3d)) (q (w 0x1b6234fc7eb0f3e 0x91412685cb0ad2 0xef4269835d0812 0x20bc145803a8d6b) (w 0xdf41c084cf059e 0xf641f18693019a 0xbfc17d81bd0372 0x1f94180403b8ef6))) (q (q (w 0x1a4c43e80cd078a 0x4cc0a981430c66 0x139422b84530e16 0x1aa42a887530d4e) (w 0x1ade35186590ee6 0x10f43a382ab0d69 0x13cc3af87390e16 0xec2a687770ef6)) (q (w 0x15443a986a30cb2 0x115c35484e50a8e 0x1adc353877308a6 0xec1c387468077) (w 0x1ce435485510ea6 0x18d201dc6a70ee6 0x164c2e5816b02fa 0xcbc19584f709ea))))) (q (q (q (q (w 0x116c42c87970812 0x116e23784d30e42 0x21f4425864b0601 0x18cc349867700c6) (w 0x4cc0a98143029a 0x5841ea86088603 0x94c36c8677016a 0x9a41c88245049a)) (q (w 0xf6419b85410c66 0xc04359845b0b56 0x1ddc23782390cb2 0xbd4233846b0a86) (w 0x10040f8843d05fe 0x1a9c3af84550ed2 0xec38588a5072a 0xf5626f869e85eb))) (q (q (w 0x8d4379867d0db1 0x9142cd826904de 0x172420483b10a3e 0x11940dc846b07aa) (w 0x129445285530ebe 0x8e432c83010802 0x1da417a877b0912 0x1a9c21e803b08aa)) (q (w 0x4c21eac70b072a 0x1f94145815b010a 0xdf41ac82a3106e 0xf8c34980cd0f4e) (w 0x8e432c83d507b2 0x1aec1ca82f50ef6 0xbfc17d81bd0372 0x21635384550e16)))) (q (q (q (w 0x99c350818503a9 0x1bcc06986750406 0x6d411a86d90462 0xe143518659037a) (w 0x11b2098c70b010a 0x166c41b818587b2 0x91413484d1044e 0x6d433a867d0406)) (q (w 0x11a40dc86bb08d6 0x1abc3b4803b0e16 0x1dec11886f301a6 0x19641808131115a) (w 0x115404283850d46 0x15e2042c70b0d4e 0x10ec34385e30732 0x8d437986d90406))) (q (q (w 0x1a8c32c870b0462 0xec25286a708b2 0x11c40b5403b810a 0x8c3a9408588e6) (w 0x120c1e9403b8076 0x158a0dac50b0263 0x6e626b841902fe 0x149a0dec5a10585)) (q (w 0x179a133c3df0926 0xacc21041ad835a 0xd1c20a428b8302 0xbd627986148567) (w 0x13fa17dc3bb081d 0x10a217fc27304da 0x122430a8301897a 0xf5615587b4868f)))))) (q (q (q (q (q (w 0x4bc01c81e102e9 0x56411082870803 0x19ec110866082b3 0xfcc0ac44158cce) (w 0x10ee1a7868c82b3 0x1baa22ac05b0b6d 0x80c113443b8876 0x119601c817488b7)) (q (w 0x6fa21dc43b0ca1 0xec03b41bf8076 0x119e01d859880ef 0x184a185c03b0615) (w 0xec12c44698076 0x1ae01d806a84b3 0x17f2120c03b0481 0xec004446b8076))) (q (q (w 0x3e01d800e8013 0x17ea009c03b0025 0xec1b844838076 0x4d601d813486e3) (w 0x65a249c03b1099 0xec26241978076 0xee01d8264898b 0x996368843b0eb1)) (q (w 0x19ea21dc0090bbd 0x13463338661069e 0xf4a272c1f10959 0x3c21d44f78f72) (w 0x8140fa443b8026 0x20411f812e83eb 0x53c31040818192 0x5dc0b982168193)))) (q (q (q (w 0x5de20c842082e7 0x8fe0aa815b0c41 0x8fc33081610c45 0x13fe0aa8684847f) (w 0xa0e141827d037d 0x18ec05880b90b8d 0x13d627a83a48a4f 0x19a22a8c48d0955)) (q (w 0x158e370870f0fba 0x21cec39d1155 0x36c2ec4001855a 0x57407842ad81aa) (w 0xe7c07845798196 0x33c05d416382c6 0x40a001c09b0006 0x1f6a05dc1bf038a))) (q (q (w 0xd6a081c3d30662 0x4c4287435b84c2 0x2d4233821a8263 0xefc0a681028437) (w 0x164e3dd83d28207 0x11da0e0c1c10951 0xf3c009447588ea 0x1e6c1b044778792)) (q (w 0x12b418d84a88b33 0x166615585988637 0xa822cdc5a50431 0xcdc25545e3905e) (w 0x17ee13a887e8bcf 0x157a2c9c593080d 0xccc03a455f80a2 0x614b800080eb))))) (q (q (q (q (w 0x101a013c0270d8d 0x1e3c44a42978b96 0x182606580f48bfb 0x3d2309c4b50f65) (w 0x180e0b0884b0c06 0xb62319c1650129 0x122c35542d98092 0xeae1d5810c8c97)) (q (w 0x13c22eec4430bb9 0xff41b8429b8536 0x2ae04f80aa86e3 0x6e2145c4d90515) (w 0x137c13341b9887e 0x2ee23380ba84cf 0x201226bc4d70a19 0x11442af44f189a6))) (q (q (w 0xae626a82b88a1b 0x2020fac20303e9 0x117423a40818016 0x21622e808488eb) (w 0x1aa2afc45f0c95 0x137c1a3464b82e6 0x17f621f85fc868f 0xc1a2aac4d90aa9)) (q (w 0x98403343079012 0x20617c80808cb3 0xb522c2c2ab0b09 0x58407b42d588ae) (w 0x1144224876a8cef 0x5340a8863a8cfb 0x1a4e02e80ee8d0f 0x1f7234fc54d10a5)))) (q (q (q (w 0x190a350c63b0a4e 0x1cea351c2350472 0x23a2b0c5710ac2 0x111c39a407980f2) (w 0x6fa2b8c67d0e76 0xa7436341f783ee 0x134157866c853b 0x9ee13d852c809b)) (q (w 0x1882157c1650565 0x1912159c14d02a6 0x1a9e118867d8472 0x9de27d82770a55) (w 0x1aa622582ab10ad 0x195e32b82390e11 0x1c22355c3990701 0xef43d246af846a))) (q (q (w 0x118c22e84d30e8a 0x4d43ba46b388be 0xcc435c844b0d66 0x1cdc3ae83770ee2) (w 0x1b5c0af883b0ea2 0x1d9c3bc86f10d5e 0x176c30684d686ef 0x118c22e817f1012)) (q (w 0x14cc15a46af89a6 0x116c3e9878102ea 0x218438486af0dae 0x34c212875d0886) (w 0x1e92357c8ad0eea 0x13541de84450662 0x150c2a387750ee2 0x1ace22f846308ba)))))))) (q (q (q (q (q (q (q (w 0x218235ac3991159 0x1abc39b87450d66 0x195c1cc815f0ea2 0xdde378877906ee) (w 0x118c22e84d70e11 0x1dc40f8871a88bb 0xf6429644d7887a 0x1abe114869d04d2)) (q (w 0xf643b384310701 0x117c231852d090a 0x1e0411a86d68d67 0x1e7c35786b304d2) (w 0x1c243b884d70bde 0x34c22f887309da 0x5fc3e344d78732 0x1d143b885e10ea2))) (q (q (w 0x115c21584110eba 0x16c416787670fca 0x10f415d83210862 0x13b41be837f05d2) (w 0x1b5c267820b10c2 0x118422f8781044a 0xba60c5839901a6 0x134c41f82ab0e89)) (q (w 0x1d9c41d875d0e6e 0x1e34230843d0376 0x13b422f852d0c2e 0xba4134818b0732) (w 0x10aa0ddc4d70eea 0x10c43b384df1122 0xe0415d84ed087a 0x117c23181bb07b2)))) (q (q (q (w 0x62c1cc80d308c2 0x135c3ba82e904d2 0x185c3c9845c8377 0x89c10186d70d5e) (w 0xe6426b87750376 0x195c37880d308be 0xf8420541bb86ee 0x1a6184806885d3)) (q (w 0xc26237844d0951 0xdde0a7813b0c45 0x20ca208c0410455 0xaac419442b8f1a) (w 0x144425a85128863 0xf7c247852c88bb 0x189c03186cc88bf 0x118e267837a88c3))) (q (q (w 0x12a615082a306f5 0x14d226bc32f0d95 0xf4288c5330256 0x1e04430826308da) (w 0x98e10180d3044e 0x98c2dd846900d5 0x1ab42b980d30f02 0x1b3a035c20301c6)) (q (w 0x1712035c06b0f5a 0x16d408382638462 0x190400680070022 0xa6e024829a820f) (w 0xa5a085c10b0259 0x4b619883bd0d52 0x70a21bc437080d 0xc421341c38422))))) (q (q (q (q (w 0xed442d40318852 0x4411c85b4876b 0x1e083800d000e 0x1fa2006c50303c9) (w 0x5e2008c393019a 0x171a0bcc4eb0406 0x5e40f2c3990472 0xa8411a85df0546)) (q (w 0xe1c0964179800e 0x5e60bc8262825b 0xffa131c7170d49 0xa841bf80cd0046) (w 0x8e416e81790546 0x1c17e82f705e2 0x7941bd417983ca 0x5e400382a30542))) (q (q (w 0xbf417b877f02f3 0x13c20f2c00705e2 0x13540da42f7897e 0xcc4354859a836b) (w 0xfc40ae808085fb 0x12f425a85988103 0x109e28583f1897e 0x1df2214c00903c9)) (q (w 0xf541b044b5877a 0xd8626c87b90f1a 0xb4e169883d080d 0x26e04d80a10239) (w 0x1cfa1d4c3a90219 0x1d2c1c283870872 0xfb61f6864887ab 0xa4645682910ead)))) (q (q (q (w 0xd32289c0c706fd 0xb14004431f863e 0x1134369434d8926 0xbcc1e780728927) (w 0x3be05980ee80e7 0x156a043c1e7010d 0x8c436241e783e2 0x8e435a864285e7)) (q (w 0x1a8a296c6c70dba 0xaec2fa86c510ea 0x18640c584c303fe 0x1b5414485fb0b16) (w 0x1b3416a86db072a 0x1b7c13a83e30dba 0x1b4c366883b0a5a 0x13e430a45998d8e))) (q (q (w 0x167c2d0859d06e6 0x894134858a8b37 0x21d41ec84cf0316 0x1686069838106fe) (w 0x189c2d8c337114d 0x18243f5815b0bde 0x168415d82e103fe 0x1b1436a82890da6)) (q (w 0x8c435184ed1076 0x1b6c24983950dbe 0x1b7436682d50a5a 0xb5636385990d02) (w 0xe5416a854f0da1 0xdca16ac6cd0dba 0x12a2249c40d05ce 0x12a614080dd01ae)))))) (q (q (q (q (q (w 0x190c1cc88730db9 0xcc40f3454f82ae 0x11242a786db0512 0x53429686df0daa) (w 0xb5416887fd0d8e 0x79e33286cf077e 0x11c4144c29b0cd9 0x1b4c28a8103009a)) (q (w 0x16ac2e6848f101e 0xcc40f8840f0ab6 0x79c34f86db08a2 0x53436787fd077e) (w 0x55c32183990d8e 0x1b7c36e86d70cca 0x79e16a82d10a5a 0x1b5c28a828907a5))) (q (q (w 0x1144369804d05a2 0x1b4c23886cf009b 0x173424787b9101e 0x103c2ad85ab0b96) (w 0xcc4228852d0dbe 0x132144c2d50db6 0x172c3dc804b08e2 0x1b4c198845105a6)) (q (w 0x101a025c2d10a2a 0x1ee42e783d30a0a 0x1b4c02585a5062e 0xcc429686df091e) (w 0x1454169404b85aa 0x17cc2fc880f0ba2 0x334367804b114e 0x50c32186810732)))) (q (q (q (w 0x1144168828902a2 0x1b6c0f882d50662 0x124c14f81bc8097 0x9bc362404d8662) (w 0x101434085eb0c12 0x1240b0804d0286 0x143433686270086 0x1b3c36985150432)) (q (w 0x203c2e886a30732 0x1b2445385f30bf2 0x10940f382d10dae 0xcc4228852d0dbe) (w 0xb0a026c1f105aa 0x114410c866d0092 0x20042c241bd8662 0x139423982ff0f16))) (q (q (w 0xf2c3dc879f0bf2 0x167c0de85a50b46 0xeec28a85af0b3a 0xe6406686cf0766) (w 0x50c20286430d02 0x1b5c364813302a2 0x114429686df05a2 0x9be36982d50662)) (q (w 0x3340aa801b0951 0xa4c35182450732 0xf641f185250d02 0xc5c21185cf081a) (w 0x6f200dc69b0b5a 0xeec28a859d0b3e 0xb4436b86c90766 0x9bc00d86cf0da6))))) (q (q (q (q (w 0x12c1d8804d091e 0x10940f3852d0dbe 0x1b6c0f882d50662 0x1b7416a87fb0532) (w 0x1164276401b8d8e 0xb54168801b0097 0x1361cc81a68037 0x134439401b8036)) (q (w 0x1b4200dc6dd0036 0x141a00dc01b0046 0xef428d83f10342 0x11bc269833108a2) (w 0x6861ca81d0809b 0x6f63cb84bf0a61 0xc20dac3f10369 0x1fac3cf80318b36))) (q (q (w 0x79e260884e83a3 0x9be16f84b3059d 0x21ba043c323010d 0xf8c3c24289872e) (w 0xe6406688968527 0x18c30142998d02 0x50c14c86428537 0xcdc3fb429982a2)) (q (w 0x11ec24b81ac853f 0x124404241ad8b12 0x10840e381ad08be 0xfdc34041ad883a) (w 0xfdc1fd843a838f 0xb3e03088788587 0x1fca12dc2ef04b5 0xdba16ac49b07f2)))) (q (q (q (w 0xca420342df8552 0x36411342ef87be 0x10ac2f843238416 0x134c220816708de) (w 0xdbe3e784a682cf 0x1e21e5c3e30a79 0x210c1a34079806e 0x209c0ff434790fe)) (q (w 0xb8443543f18bf6 0xc721fbc89d06fe 0x134c1da431d829a 0x3040618498876b) (w 0x30e1ab821e8183 0x198210fc3430c65 0x33c2eb43fb8276 0x107607085d6880b))) (q (q (w 0x80c2dd846b0c95 0x2c405c81e48847 0x7be0f78486884b 0xede1a983b709e9) (w 0x18220b2c165082d 0x1a220bc15d073e 0x138413b40698392 0x9de1ac85128393)) (q (w 0x5c2215c4d90861 0x14039417189b2 0x1ce1c382fc800b 0xd8216fc38705bd) (w 0xe1c02642fd8556 0x5ce0b98422809b 0x6c21b0c4d9084d 0x6bc3d141b188d2))))))) (q (q (q (q (q (q (w 0xa8c0b685c48847 0xcb417d416d8542 0xf4413081248543 0xf4627984f085f7) (w 0x109e06380d10bb1 0x1f9407a803707d9 0x334008839302ba 0x15ac21a82208023)) (q (w 0xe5c26384cf0702 0x32e1fe80cb0512 0x1592077c06101dd 0x21720aec7b90f1a) (w 0x14cc1124221872e 0x2dc05785b68727 0x10c6198859287db 0x182221ac06108a9))) (q (q (w 0x2bc2f144498742 0x2228c203016e 0xd8c1b2835306aa 0x3441cb88a88003) (w 0xf642ab843686cb 0xcc2bf87f9077e 0xfb402b84350cf2 0x3c407a80a5016a)) (q (w 0xe6412f80230eae 0x8c438740338e92 0xce01980d30dee 0x11443c085110701) (w 0x8c437b80d302e6 0x1b0443083990e1e 0x5ec18240338066 0x11bc10a8217048a)))) (q (q (q (w 0xfb602686ce860b 0xfb436844358d9a 0x1b321f6c01b0046 0x1b1c35183ed0a5e) (w 0x12e42af87de87db 0x20740be819d0562 0x1fac41983b509e2 0x17bc3c687930f8e)) (q (w 0x11bc269844d0be2 0x3e43ce43b5877a 0x32c069868101e6 0x1604423889502fa) (w 0x53422e86110c16 0x1b7c14d86650c02 0x122c197862708c2 0x12b443b8489091a))) (q (q (w 0x1b5c1de83b50612 0x11bc269844d0d92 0x7c401186d10036 0xfb436a82310d8a) (w 0x1b1c35183a105a2 0x1b4400d84350d9e 0xef436740cb8046 0x32c369429b8036)) (q (w 0x7e40fb43a18db6 0xa640a181c683ef 0x50c1f1830e838f 0x8c14d86d08533) (w 0xa6613a82988537 0xed61b087f50855 0x21b401e82990f95 0x114c36a817509be))))) (q (q (q (q (w 0x13ac112855303be 0x1d8c43a837f099e 0x8c368850901a6 0x1b7c279829b0d8e) (w 0xc7433286a30036 0xf6436380230da2 0x1354279809d0d8a 0xfb600d86df0d9e)) (q (w 0x190c3b184570741 0x1b3c1f687fd0712 0x13aa1f6c0230da2 0xdfc26783938726) (w 0x1b141f681a701a6 0x151c1d0409d813a 0x26429843ed89d6 0x12542be8353076e))) (q (q (w 0x172c124825105fe 0xd7418e830f054a 0x137c26a84f30812 0x48418a811c8133) (w 0x3bc2ef8101015a 0x6c122860102aa 0x210c36240ef8d8e 0x1e7c395842d0f06)) (q (w 0x3bc19a86050fd6 0x110c04c87fd0592 0x1b2436b84df0832 0xf6414d86c70da2) (w 0x135404e83790576 0x69c00d86df0d9e 0x8c12d81270606 0x124055409987da)))) (q (q (q (w 0x224c0c082d706aa 0x1ee417e880f07a6 0x102418e85cb0b9a 0x1b343fe8515089e) (w 0xa6c36380230da2 0x1252024c01b09aa 0x10cc28587a908f2 0x18643c984c3103a)) (q (w 0x1a0413a87830c2e 0x2641a682c30746 0xb1c36a84df0886 0x1b1c364869b0092) (w 0x27415d83d90536 0x1b7c36784d509e6 0x69c071801b07da 0xb2403186988093))) (q (q (w 0x1644122811c8133 0x177c2d28101015a 0x1a64021805d05ae 0x1e415d801b0d36) (w 0x1b343fe8515089e 0x19941a280710132 0x53421d83ff0c4e 0x12409981c702a6)) (q (w 0x1b1c34d80cb0db6 0xc8414d80230da2 0xfb4367809d06f2 0xbaa00dc6d3034e) (w 0xb241a685df067e 0xe0444b8359059e 0xbca024c69b06fa 0x115c024807181a6)))))) (w 0x1b1c36980cb0db6 0x12636386a30036 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,56494542842844045061542538519756570630),(1,824244503850426503),(2,68009641239055924328562821),(3,163),(4,119860593524869),(6,77380661375804228358594766),(7,119860593524871),(8,8301962684654572265625),(9,119860593524883),(10,702641815212294172),(13,122610043486260),(16,972885831676248197),(17,225),(18,1351821),(19,139104394674228),(20,972878135094747271),(21,887312492832915590),(24,2341921085449179524859513423507037690847414703379729416258),(25,138550613057660),(29,77078245444448234050519202),(30,972869339471618183),(34,127006949040225),(36,118760746156084),(37,131956832141512),(38,4612194980717128228937),(39,99135754568056224505602065),(44,65289669023569476798521479),(47,7969916788280344584325),(50,900810645385060486),(51,103366241001619),(52,1207024624592855044),(53,12282175572),(56,810732055700185140),(57,37783101282034714451451974),(58,99135754568064471178706961),(59,4422080338314117699579800034803847),(64,8301967165713808564359),(66,279807395833728110513388732462),(67,131402243891334),(68,10200997912),(69,9924825742699498405954),(77,6936696433976968110220),(79,548888),(81,99516473909395),(93,77075699505508196780597405),(94,12214337589),(95,9297978754048064987190),(96,14647012049144898576388),(97,139103389311154),(100,5756032705080064180249),(124,2150128559605231334346751075393563),(126,9445872508950931742893),(127,7010586990314388881432),(129,2292162378420272540184352588832797),(130,55313964661118766353457176),(131,1335320),(133,4503234730088753546258102210412686),(136,881448370989392170525762625604),(139,62870636581021727692275848),(150,37783101282034715055530057),(152,20771662175343573903664473109309235260),(154,1148557005482795170),(163,85768416796697),(171,12080021529),(172,631418941572030871144412455062),(174,1032473428561955796015093415956),(175,2089185),(177,1013396238090027156),(178,77077913344508114605678737),(179,309519165776233364882236907537),(181,262470492037476332793191841836),(182,65287971693400873659039798),(183,1148541613326655641),(184,107598235323386772274618404),(185,100617461874836),(186,126455515504774),(187,107598678058758090038738980),(188,80273342496833),(194,118758464086111),(195,12081004709),(196,11544076420),(203,127008761258166),(204,131957301805228),(205,126456052375686),(207,6494006103054195196039),(208,17114734793),(210,786496),(211,12080840756),(212,1139511323186667653),(214,157163563188518091465562071977585667745039111997280271394421588026),(216,77380661380303427321823394),(218,2535568626940742411795582428004425),(219,103915929854108),(220,13134644792563942072373),(221,876598),(222,20771540461077702513061222741056946196),(223,102266259734690),(224,111225344864161882049978405),(225,578500629091714717540809447373010123718722),(226,1148555905367113890),(228,1720444882952609847),(230,1040432131183337631),(231,1144046262788341966),(232,309054892208587514135781786254548807814835743595495490),(233,1245237),(234,7969808689241884115092),(235,122060489146518),(236,52896666541324006669254792),(237,77380144857966262831538351),(242,9798992004),(243,115154464449364470646071364),(245,9298194926832661831741),(247,16107307057),(250,77380661434346622716108958),(251,1085469776657268881),(254,16107577488),(255,13208440776058035019846),(256,7969808679346279424133),(262,85772108734599),(263,104465887043719),(264,3481969),(268,812122821652252239999162458182),(269,6678505071188846551193),(271,68009641311112967805321352),(272,1040453573203402902),(286,544759509646406076895413289100),(287,725163654659670032),(288,9408663735841026490518),(298,9298059818841827450941),(300,1139514621721690274),(301,1144037465621373086),(303,972877036053012627),(305,555399311138960866491448108291436992266271),(306,67704494910301063121977368),(307,14093884496543895789647),(311,77077507502626044577956040),(315,118760544608403),(317,14093884489946221633567),(320,8523395679929217761412),(321,860288145685758111),(324,999914579487547545),(325,13134550210374361849861),(326,139650796011678),(328,140202229071968),(329,314474552489432272435614580767),(330,8301958157414907936913),(331,15348127970173423124560),(332,314473646569853337156956200991),(333,12080357428),(334,1139514613868953628),(335,106389641527148872808505361),(336,106389051190801168647921696),(337,950348591616016516),(342,8264965591174996852832),(343,68010268698602296885616785),(345,702640713217089569),(346,999917878022430855),(347,711652310518341665),(348,126035128817741066922393660),(352,15385147562958430838861),(359,7785431311701242953865),(361,479172075353880425943417321718684945293380),(362,140204713058511),(364,99136086609457797950652423),(365,2109610787560546446077945300156424),(366,981897982155882520),(367,102762974748764479068676169),(369,815249400700018821),(371,106389641527145573804253216),(372,106389051208812818512216095),(374,106390084249006641569603613),(375,106390158035981836896297033),(376,923326993851793540),(378,14093884498193834369118),(379,14020088508101866258515),(381,76472859940697968619978892),(382,1032473428561973812063675949092),(384,108203399286036679835312166),(386,3671556889649805476351709518012508),(387,3969690555134157295794631275832246199942234148),(388,13577366650333441073200),(389,105015844151461),(391,2576168112700238546999185020272672),(392,314473646569853334957396074527),(393,1153061709319610556),(395,3481929),(397,13577312604388730724400),(398,309521886338924840862033125405),(399,8855446084306689687696),(401,12282282131),(419,7748766888976957276835357435682910),(421,109956867596352),(423,1148518522441425049),(429,1139510222534189209),(430,2535603292888472296343975930331168),(432,7707625167042290613445145379119177),(433,12544200349672429617172),(434,110511657263239),(436,106390158035981836895911967),(437,2352999700990719471290939779293204),(438,1148550411097399477),(439,13245271212161739063376),(440,9408979020800895238303),(441,119688342092277903713206338),(442,900799097895395409),(443,711647910324084761),(456,2535581005434108737882547498123296),(457,9408843899068313125014),(461,1080995317645164718),(462,8301940157310452310151),(464,16107601972),(466,126035018123768025208995866),(468,995397782834733202),(469,1004404982089474194),(471,711649014467035166),(474,2535568626940816239306473137152073),(482,1035946674974015635),(485,106390158035981836895903769),(486,14093884491595489370191),(488,14020097521898996146268),(489,102762421323925919114084425),(490,1144046804959764569),(503,9445881516150522241214),(504,314470925933374897526839713823),(507,8597218685024296157321),(509,5829873724570430832665),(512,69521425837985653746557078),(514,1040432131183157383),(520,7342659925882862485639),(522,440756830163169145189180882972),(523,1013410532143865992),(525,1884387),(526,127005875388551),(529,138551150108828),(530,99516339626118),(531,1008890439305035872),(532,981897982155833478),(533,107598382910852910686052425),(535,7261652348772269534512495620579366),(536,2292162378420493932641733835374665),(540,16175005897),(548,7416415364334650335368),(552,7342628399584885547157),(557,100617462005910),(558,1711436585126035516),(561,122060287819955),(562,126455515504783),(563,851279847053607069),(564,1148522920622260386),(566,122060287565959),(570,309519165997544756919495245870),(571,1013431426018943123),(574,851279847052804124),(576,314470926191642825358326612016),(577,1148541615004549255),(578,14093884496544566927422),(586,314470321470415540720478142508),(592,1900745),(593,102763306749625409193877524),(596,8523395679929217835140),(602,9372080965826292457557),(603,19275996696640531701773554442528407620),(610,1013429776952729733),(614,7969817686545936883860),(616,54709649410832983379918876),(619,111225344864159682825822285),(631,127007083143315),(632,14020088513050473963612),(635,126034243351507530727178313),(639,725165861937610782),(640,14020376745076497219676),(642,118757322907731),(651,1490969),(654,1148536666329833673),(656,1842030525603495980),(659,6678405983748827086872),(660,13245334269153927553118),(663,15503794329),(664,2352999702804366491168061698342932),(666,1144014922814046358),(671,14093884489946423025695),(680,111225344837137533896097839),(682,56494340006368608151984496294695583748),(684,900819986737045558),(686,103366375415972),(688,16107765865),(689,6678387955601724850204),(691,7674638256168252850309),(692,8458230324885248585012813404741700),(694,13208440776058035019831),(695,3252489),(696,131956832010345),(697,14563311640),(698,14610298737421724516418),(699,99515734925349),(700,8302007711304795758740),(704,3547421),(706,102762421305909871135760404),(707,103366375415941),(709,38387564200851427920691238),(710,1148536666329440409),(711,12101519022650443767833),(712,126035128795223068785541180),(713,2048763558749591434808852929445961),(714,2576145825245948775514051426254880),(715,279804977834523939713378205728),(723,8486475166886909067417),(724,6715317457704702353462),(728,111225344864159682557124625),(729,13422362649),(733,99517749108884),(734,16107044889),(736,3514709),(739,684627416702812184),(744,3514721),(745,2109610786955935926285395525402656),(747,1040432131183132807),(748,1008886589873487968),(749,3481957),(750,1603338098971279413),(753,7342628397935618048132),(754,3481959),(755,111225344864159682556985361),(756,2576175540340474259280834415018016),(758,688153),(763,102762974748767778006278212),(765,115457101755155197461012511),(766,287236245327382478658266857508),(767,1144024264971296837),(771,453139858071396603970599354503),(777,2576158208878172437911143644332064),(782,14130642861308592652320),(786,83017423306782),(790,118761349890143),(794,126035128867289459990429732),(795,1008926177124515936),(799,19275915537287626663686616996913905672),(805,1144014922813980820),(812,139100368904339),(817,102762421323924269040902169),(821,8486358058452854882438),(822,812122821762973238486863740936),(823,108861718257747),(826,103366375415980),(827,7969700589106596290696),(830,100065759207478),(835,702645111263600673),(841,65287897906426778783719557),(846,999917876814332054),(848,76471310414191377426645016),(849,12080840769),(851,12215058497),(853,122059079491734),(855,115460385590886930052014190),(858,17114833049),(881,1491011),(882,138003206422678),(913,109957673066521),(914,11879620740),(917,13208337187768711561271),(944,108203214755541699464314935),(945,1900697),(960,104465887043734),(961,14093884498194169839678),(965,1720444882952806462),(966,3416421),(969,3416445),(975,3383679),(976,3137917),(978,2535603292889062664220725840937040),(981,107599010140684363347304516),(983,141304357945408),(984,141295700901952),(985,2576168112700718175857000131002400),(987,140200014921887),(988,3416405),(991,3449173),(994,65287639638491245748404252),(995,1032479775865302696979031826468),(996,14020088509750529458235),(1001,100617462079638),(1003,7969709596305985249416),(1004,905332937381265540),(1006,1139511323186667668),(1007,108203214782563847118823462),(1008,2352999702199755993894608833871892),(1009,9297843613625530097688),(1010,972865490711134341),(1013,3383655),(1015,116010759012502),(1022,900818888030887988),(1023,900803494868099096),(1025,900819987542515766),(1029,7969714102104837128325),(1033,2109610787560398836092710112460808),(1034,702630265642000437),(1036,1148557009375445182),(1037,100617461989524),(1039,2793801),(1040,127558381994049),(1041,855784546461016217),(1044,16175128801),(1045,139650795937950),(1046,62871706505693199774892168),(1047,109413689344135),(1048,103064763441275221303656456),(1050,1004402780917907486),(1051,8486452634043955724422),(1052,118760544583775),(1053,1892553),(1058,9297978721614351212598),(1059,3449189),(1060,8486358058452854907033),(1066,1040450275272474759),(1072,2097305),(1074,7969898762884168753285),(1075,16980385945),(1076,107900909459608654924251156),(1081,16980517080),(1082,972886383445459097),(1083,111225344855152483302244369),(1086,972864940955279495),(1088,115457101755155197662339103),(1090,972865490711117959),(1091,972865491113812116),(1092,99517748904068),(1093,17181843687),(1097,102762421346446116274118676),(1098,107598678099293235598630948),(1099,122060489293974),(1101,12544222866020157857817),(1103,17114603673),(1106,2097353),(1110,17114833112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751146,get4 s2751146 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751146 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20da038c0710d8d 0x1fac39586c5105e 0xd4415d83d30b72 0x1c41be8381099e) (w 0x10640ab86430d9e 0xe8422986d30daa 0x6c14d869b087a 0x1b4402487fd0d9a)) (q (w 0x6e1cc84ed0046 0x69a024c5cb0541 0xb04024401b8036 0xca415e85d28093) (w 0x1e6059869280e3 0xa4a006c2f90019 0xefc3a440998666 0x2ae42a81e4813b))) (q (q (w 0x32e44480af03c9 0x792077c3f5112d 0x406432825f06ca 0x82c27783590b4d) (w 0xe5c1b287e503ca 0x3640f2412181a6 0xfa4192415781c2 0xcc32e4181858a)) (q (w 0xef41e18670834f 0x1ae035864e838f 0x6d2124c38d0ffd 0x19ba0dac46f0896) (w 0xd441bd42518576 0x6d2149c2bb07b2 0x1cc14981b5877a 0x9cc0424293825a)))) (q (q (q (w 0x1e7c3c583cd04da 0xaec10c84b70b46 0x3341be837f07b2 0x13041a983110d06) (w 0x136437184bb097e 0x33434140858662 0x4cc0a180f104db 0x173c1b3840d014a)) (q (w 0x9ce2d283170f72 0xa6e06880b302f1 0x58413b837f01ee 0x86402186290576) (w 0xcc4226866d00ea 0xf8c136837c8543 0x199c150827307b2 0x136422680850206))) (q (q (w 0x1f9425440858662 0xf8c34180cd02aa 0xa6c07a426d87b2 0x10c314816101ee) (w 0x9b4139866d00ea 0xd441ac81030cce 0x1ad437086f9010a 0x200c19882930dee)) (q (w 0x1b9c2ac80230dd6 0x145c322883b0732 0x1bd4226800709b2 0x37442a40858dda) (w 0x21604286e881bb 0x2bc06985d703c9 0x206a081c203016e 0x36c2eb426d82f6))))) (q (q (q (q (w 0x119c2c3806703ca 0x19e1018007039a 0xb8c06982410c95 0x196c20280cb016e) (w 0x32e2de8203000e 0x1c32055c1570155 0x32c00d81cd846a 0xaec13b40cb810a)) (q (w 0x133c022837e8483 0x34c1cc88230452 0x9dc022832284e7 0x7940ca87ee84ef) (w 0xe1c2c940ab8156 0x8d438286ff032b 0xec41eb816106ea 0x8ec0cc801b0a3e))) (q (q (w 0x20ac29a855304b6 0x21841128533051e 0x133c1a8835707b2 0x1141bf86e50702) (w 0x2ac3f2883b0326 0xe1c409419384ee 0xa6e11a86fe8477 0xb41ba80430476)) (q (w 0x6dc08d811902c2 0xe9c0c381990a3e 0x154c12d83ff1056 0xf644308533051e) (w 0x132410482bb0596 0x21d4114869d0036 0x4cc0c9845b044e 0x9dc05587e50042)))) (q (q (q (w 0x32c011808500d6 0x8641d8561024e 0x191c016c5350d45 0xe1c149865d115a) (w 0x19340358653024e 0x20ec06580850042 0x214093802c8043 0xb601083990c8e)) (q (w 0x191c01681350d45 0x2140108399000e 0x1cc12881b4805b 0x1934016865d025a) (w 0xe141cc85730ca6 0x86065883b0042 0xd840da82ab03cd 0xef441d87ff0c9a))) (q (q (w 0x1ac32984d308de 0x74a016c653089a 0x1ce042802101a6 0x191c25d84bf0531) (w 0x197c1df83e3032a 0x1cc00d81350d42 0x1934198806b0ffe 0x194c016865d1076)) (q (w 0x1c01080d301c2 0xdaa010c0cb010a 0x1ac3ff84d90556 0x191c31d8687014a) (w 0x37c033833102e6 0x20ec329863d0c9a 0x34c0818172805b 0x1a12016c02d00cf)))))) (q (q (q (q (q (w 0x1141c04073846a 0x11606983990d3a 0x1cc022812b04e5 0x34c13b80ab0fca) (w 0x84016801b0732 0x6a022c0850196 0x84065802d03a6 0x1c12010c045010a)) (q (w 0x226c334402d8472 0x5cc3dc85d7084a 0x6c2d282030472 0xcc411b82ab0b1e) (w 0x8406580850b66 0x17b4010802d1076 0x17b4010402d8042 0x1ee444d829c808b))) (q (q (w 0x163c02685a50e1e 0x8e42c387050696 0x16cc19882370036 0x55c01080cb008a) (w 0x8641d8085005a 0xb61c382fd052d 0x1c0a022c2390ca1 0x1942039c6510472)) (q (w 0x19e381823900ce 0x6c055c2350e05 0xea408e406780ce 0x8403380848197) (w 0x56c22440218046 0x37c346406780c6 0x114c4108702810b 0x20a401041038042)))) (q (q (q (w 0xf3c1e480088233 0x135426987428013 0x40e08c81028237 0x114c37087630cf9) (w 0x222c01041198042 0x2943128172823b 0x1efc2e888930796 0x4b61c6860b0c1e)) (q (w 0x24404b81290f01 0xc9c31586850c4a 0x163c03a83cb00ca 0x72c2d285cb083a) (w 0x157433a8569004a 0xaac096850f048a 0x13cc2698701077a 0xb44071854d0e1e))) (q (q (w 0x1c142278103071a 0x6c08c8203023a 0x1282012c021046e 0x9437f802108a6) (w 0x943b18646804b 0x1d8a012c02108a6 0x25e010806588a6 0x1304052826d0841)) (q (w 0x1efc42383d31126 0x1074082850f0c16 0x113c11c86a30406 0x135408183bd0232) (w 0x4a627980250556 0x4a2096c2390ca5 0x9404b812d0492 0x8e432641038206))))) (q (q (q (q (w 0x40e01280970206 0x46403582390049 0x8e432e41038206 0x8408e854d012e) (w 0x9641d80250206 0x25c32f82390e21 0x8408e8547004a 0x960f883088043)) (q (w 0x8204bc22f0041 0x135409841038466 0x47606881e48233 0x82094c2310e05) (w 0xa02096c7030462 0x8c096411d823a 0x18ac10081e4825b 0x165c099814b04be))) (q (q (w 0x4c61df82bb059a 0xf6401681a305b5 0xcc41c3813106f6 0x6c29786ff0696) (w 0x1c34382844d012e 0xb4a016c12d077e 0x1a1418b85cb019a 0xf4c1f185bf0f72)) (q (w 0xd2c19883870862 0xd4426581970dfe 0x8410e83bf005a 0x1c34382844d025a) (w 0x18ac0668078805b 0x14408e8685047e 0x10c431f83d907c6 0xcc433484d9089a)))) (q (q (q (w 0x221a028c3870e1a 0x47434284ff0166 0x161203cc3d907c6 0x10c052866d103e) (w 0x49c0aa87c501e2 0x6b204bc38706a2 0x72429f852b097a 0x16942d1878d0f3e)) (q (w 0x9e4270821d0dc6 0x10c0b080f4823b 0x47403a866d0c56 0x1c2401080970d0a) (w 0xe1c38684d9089a 0x1441dd80790766 0x19a41ac86ff06a2 0x10c33b40978f62))) (q (q (w 0x47403a866d0c56 0x3340f286850166 0xecc03c809701a2 0xd2c1c380510776) (w 0x132c1ac81970dfe 0x4b4010821d06a2 0x1c342268709020e 0xb4334870509b2)) (q (w 0x14627587b10e02 0xdfc068880b03c9 0x18ac02182bb02c2 0x113403a866d0432) (w 0xe1c198834b0e0a 0x472021c7010dfe 0x1e7c2fb878b05be 0x13642d285a30f72))))))) (q (q (q (q (q (q (w 0x1e613c83e3070e 0x1e410c82410085 0x1c1422687090d0a 0x1bfc1c383310696) (w 0x8bc00d40438e02 0x1f940f240798146 0x3340aa80dd00f2 0x14441d86690086)) (q (w 0x4b40108701005a 0xb627587b10e1a 0x1c04021c3870525 0x4b4386802d0e0a) (w 0xb441d86fe805b 0x1692016c0650732 0x191a028c07505fa 0x85400d402d805a))) (q (q (w 0x1e6279829880cb 0x1e4c3e3857708b9 0x5e204bc3bd08de 0x97c05a8201110a) (w 0x91415c40a38732 0x6a06ec3bd0ad2 0xb2051c1610146 0x10a2010c0210462)) (q (w 0x40c010402d801e 0x11dc1e4802c8043 0x4c0164103879e 0xb61ca86fe8027) (w 0x35e1ac80d706f9 0x742064c1450191 0x13c43d28605065e 0x137c244846f087e)))) (q (q (q (w 0xc208ec4f30832 0x4741e0840306de 0x106426f82f504ce 0x122423784f3087e) (w 0x47621f87aa8063 0x134c01887a107a1 0x49e0ee85668063 0x107a096c4bf0f65)) (q (w 0x14ea098c4730382 0x6a0bcc49d03b6 0x2d400d4187860a 0x64e3c0801a816b) (w 0x9ba03cc4df00f1 0x6a0cac2f907ea 0x161c00d4197840e 0x68e12e801a8333))) (q (q (w 0x6a0c1c1830035 0x85c00d41ad8426 0x2e605c801a836b 0x6a058c0b10035) (w 0x2dc00d40af815e 0x6de101801a816f 0x6a0e0c2050035 0x98400d41c984ae)) (q (w 0x76e3ee801a83a3 0x6a0f3c55d0035 0x6a400d420388fa 0x816233801a8353) (w 0x6a103c81b0035 0x16ec00d4209869e 0x85612c801a8427 0x6a10bc7d30035))))) (q (q (q (q (w 0xdc400d42198ad2 0x8de1b6801a8453 0x6a107c20f0035 0x75400d402b8056) (w 0x3f607e801a83ab 0x6a100c2010035 0x192c00d423b88b6 0x7d60fa801a847f)) (q (w 0x6a120c5270035 0x158c00d40bb8176 0x946268801a8493 0x6a10dc21b0035) (w 0x196400d425786b6 0x4d609a801a84b3 0x6a0b9c1730035 0xcc00d425d85f6))) (q (q (w 0x97e228801a8067 0x6a0d3c1a70035 0x25c00d41018202 0x6e06e801a812f) (w 0x37608683ab0019 0x986113803d02e9 0x171a133c4b90601 0x14e20b6c10702da)) (q (w 0x162a136c50307ea 0xda2137c3e304f2 0x32c09242738272 0x2cc05682f08197) (w 0x111423783b484ef 0xa061de838704f3 0xc20bbc5db02ed 0x1202140c3bd0502)))) (q (q (q (w 0x111c244833703e6 0xa4e2a384ea851f 0x10420f6c1ed0aa1 0x152c1f7403f807e) (w 0xa6630e85fa852f 0x49603680b90249 0x7fa041c08303d1 0x5dc2df41e98a52)) (q (w 0x136444982ab0882 0x1e7c133848482ef 0x162a133c4890fd6 0xe3c157429d8316) (w 0xa96220842a8543 0x19e2157c8450dd1 0x1ba204ec1c7013a 0x4b429841c78b52))) (q (q (w 0xae62678064825b 0x1f8215ec0d3042d 0x13641c382ab0666 0xe1c15580508587) (w 0x7041214051889e 0x96c18f82e48487 0xae41bf42c786f2 0xde06880f3006e)) (q (w 0xf12028c17f00a1 0x31e1cc8021018e 0xebc036805d0119 0x88c06780c503c2) (w 0x5cc10284691092 0x188c05a80650426 0x6dc10e820904a2 0x762067c1070a46)))))) (q (q (q (q (q (w 0x171c05d806d003e 0x90406a82070426 0x6dc10781930446 0xadc30f8687050e) (w 0x5340a18153019e 0x8aa05dc1070266 0xfcc14380df0802 0x2ec3288133036e)) (q (w 0xa140ba8226819f 0x181a07fc1b701fe 0x68c03781e70396 0x15020e5c1b708d2) (w 0x3c2418123075a 0xcec1a181030736 0x1bc0cf808f03f2 0x3a081c039006a))) (q (q (w 0x78614b8349105a 0x87c04a833b001d 0x90c08481e103f6 0x81408181c5037e) (w 0x8ac01a80390322 0x41c0db80ff0396 0x187c07080958c76 0x33c31e8137027e)) (q (w 0x3fe09980bb0ca2 0x68c037809b0195 0xf9c01d409b8366 0xcec1a182dd0a06) (w 0x32e046808f03ba 0x23c065834903f5 0x171a046c107011a 0x234036808f81b2)))) (q (q (q (w 0x23c00f8206811b 0x23604d8651011a 0x140c0e2807f05b9 0x1401dc3eb0076) (w 0x28414a803a800b 0x23404380050b8e 0x25407f82410136 0x2ec32881070266)) (q (w 0x4fc30f81370c76 0x5ba002c0cf0c7a 0x85c11d81750082 0x2ec09b868d01a6) (w 0x1201dc0050412 0x5bc339408d81a6 0xd402080ed016a 0x23410b823b02ea))) (q (q (w 0x4cc05d80050076 0x4bc03e8464800b 0x198420a83f3050e 0x4cc0db821d0192) (w 0x140a2813b0a46 0x5d414281928077 0x79a03ec1b7044e 0xcec03d80930616)) (q (w 0x68c1e483cf001e 0x1524006400f80de 0x48c1d5810d02ca 0x9fc0d1806f001e) (w 0x6dc0ac867f08d2 0xddc03e81930016 0x4ec09981b702b2 0x64a006c03b000a))))) (q (q (q (q (w 0x544006868d050e 0x37c006c0050276 0x104c0438126801f 0x37428181950a82) (w 0x47c11e82050392 0xfac09282a102ca 0x1a3a01dc06d0172 0x604344838b04f2)) (q (w 0xa5c34a807f093e 0x159a03dc67f08d2 0x7142a0808703f6 0x24262829700f6) (w 0x1a5c01d83b10792 0x1b404d825d08d2 0x38434583af0172 0x19fc34883eb01b2))) (q (q (w 0x34042800f06ee 0x4cc00281510276 0x2406f86608013 0x1409d8145001a) (w 0x51409b863c800b 0x241fd863a8013 0x1a3409d86508013 0x53400a400d856e)) (q (w 0x50c330400f8bb2 0x4dc1d7403b829a 0x1ee05b80af002a 0x188a002c0210009) (w 0x19841d7814900ba 0x5402e862080fb 0x31403e8137027e 0x4cc078888501ee)))) (q (q (q (w 0xc01e8226802b 0x6dc1cf801500f6 0xe7400840038266 0x38c08381330102) (w 0x3ac0b640118006 0x38c10e80b7015e 0x541cf8578802b 0xe0018011082e)) (q (w 0x34c00180b502c5 0x18bc0a486728007 0x7c10b821b0566 0x4cc05b80ed00ba) (w 0x34c00180e3020e 0x5605a81728023 0xf60698005047d 0x3e007839910f9))) (q (q (w 0x524317803d015e 0xc34680150ce6 0xaca00ac01101a6 0x2d4057803b001e) (w 0x5411f80110006 0x8fa007c0d3000a 0x4dc0a18673016a 0x1400180d3001e)) (q (w 0x187c0a8862e8007 0x53c0a98650801f 0x79c185819e8023 0x2c4102806f0bb2) (w 0x85c141827d0172 0x1ac40c9823f044e 0x1c940f34015836e 0x904102806f033e)))))))) (q (q (q (q (q (q (q (w 0x89c10b82830172 0x5440838193047e 0x1409981b7002a 0x44007800d021e) (w 0x76411140158006 0x1b41418205003e 0xf61098065036a 0x6dc08382410b8e)) (q (w 0x2e401e406d821e 0x1b40a886b1055a 0x3c00a80db01aa 0x4cc0db800d0022) (w 0x18f2006c0230006 0x83411f400f81be 0x3400480db000a 0x85c0ba40058006))) (q (q (w 0x8406f81b7044e 0xc0068009000a 0xfd41fc80128007 0x2639187fe800b) (w 0x9ca006c3970201 0x111c0f640118786 0xf61c38048802b 0x1aaa024c4d3030d)) (q (w 0x84383406d819a 0x1f619582e880f7 0x3c401480ad03c9 0x1fe3f280d301ea) (w 0xc8c112828502e9 0x16c0f284ef0416 0x16e06980f300c2 0x1c0c079822d0169)))) (q (q (q (w 0x2161c282928103 0x21e010845909cd 0x59c31782350145 0x1d5404385430eae) (w 0x1d3c3a682ab010a 0x1d0439887030042 0xe4c3754085870a 0x109c3ec83810102)) (q (w 0x1ac41ac82cf099e 0x21e11886ea8103 0x2cc079808d81a6 0x1ac41ac82cf0102) (w 0x23438140818e06 0x23603080b301e6 0x9dc118805b0dd5 0x3bc1bf86370592))) (q (q (w 0x20428e808d084e 0xe1404287030d62 0xad40ba405b80e6 0x4dc07c81128103) (w 0x2141188264810b 0xac41af817d091a 0x47420f80250636 0x18342c088470422)) (q (w 0x11bc22e86110c16 0x94c0f8874d0832 0x1d5421e84d5078e 0x2ac14984ed0522) (w 0x1d04010874f0e06 0x148c1c287510e32 0x1cc071805b0ce6 0xf640c5842e804b))))) (q (q (q (q (w 0x1fac3cf83470d5e 0xf642c5405b8912 0x9a40ba818b08da 0x34c0c982170476) (w 0x1d3c1c2874d0042 0x21c01287590042 0x5a2046c0ab0e06 0x4ac12d882b00ee)) (q (w 0x5d41bf838106ae 0x85c11d80b504be 0x34c07980f50326 0x13b427584b1095e) (w 0x2343aa81290dd6 0xe1435880210156 0x1baa012c073004a 0xe1403981290052))) (q (q (w 0x8d41034029804a 0x79400f801d010e 0xa40128703018e 0xe141fb8762803b) (w 0x17642778359084e 0x74014802500c2 0x8940ef8174803b 0x9610580d90646)) (q (w 0x5e200ec01d00e5 0xc4c28c8215061a 0x1a2014c4fd08fe 0x45407d80190116) (w 0x2bc0b940198226 0xc3224061818a 0xac4088406982a2 0x1de1fa801280e7)))) (q (q (q (w 0x10e37f80430e09 0x1514014826d0025 0xafc16c408b85aa 0x8ac0f18174811b) (w 0xe04267803f0a82 0x64a01fc0d30512 0xa403b408f81a6 0x1de2a2881905aa)) (q (w 0x2052049c24b0f91 0x4e43424095849a 0x5aa01dc03b0cd2 0x191204dc49504f6) (w 0x3a050c6f90d6a 0xe6403f400f81a6 0x1ae03586e880ff 0x9203fc0d300fd))) (q (q (w 0x1c3a005c0210016 0x1c04012c703077a 0x2b622c84e88147 0x1d2a059c7e30c9d) (w 0xefc38040bb896a 0x31611a87030cd2 0x1b842f780d300b5 0x137c244822f0956)) (q (w 0x1c3422383990e22 0x18ac0f7833700f6 0x2f2064c70d02c2 0x21cc35a80c900fe) (w 0xe6438180c50146 0x2f6011823503a6 0x852062c007037d 0x1c15140c9800e)))))) (q (q (q (q (q (w 0x33e00382288197 0x4d206ac0070505 0x1c0d840d9800e 0x37600385e281b7) (w 0x97a06fc00703ed 0x1c3ec40e1800e 0xa6003802881d7 0x1da045c0070115)) (q (w 0x16c2f74007800e 0x16c2f785b080ef 0xfa076c4df0912 0xff4143858d098e) (w 0x1dc255403f872e 0xa6203bc48909be 0x11d2077c14307c6 0x1f400a840b07ba))) (q (q (w 0x5040f9833710ee 0xf6c0e14015888e 0xaac15485cf07be 0x4f409640f1825a) (w 0x3c43f040f787c6 0xd8a078c331081e 0x10c38040f99062 0x29426640438e1e)) (q (w 0xf8c00081330d0a 0x23420382ef081e 0x16c2d185b90b92 0xe1c11786e101a6) (w 0x1c2426f870109ba 0x15c41cc87110e0e 0x1fa000c3310042 0x8d4000407f82c2)))) (q (q (q (w 0x2f40e980230156 0x22b40214001839a 0x227c11a83990e06 0xe64010804a8087) (w 0x402181cc8097 0x179a000c29b03a6 0x26a021c62b03de 0x179427c84fb0c36)) (q (w 0xb9415d81ff03d2 0xf8c03e840b064e 0x10c03180670d0a 0x177409884d7054e) (w 0x16c2e485d50bde 0x27c1ca88670e06 0x122426f84470e12 0x34c20c84db0e1a))) (q (q (w 0x8bc37081210266 0x38c03d87110e0a 0x8c018870280b7 0x1c44382805b0e1e) (w 0x1ec168870d013e 0x2182018c70901c6 0x584315405b8f5e 0x24c22e8095002a)) (q (w 0x27c31a85cb0be2 0x136c0bf844701c6 0x6e42ed860d08de 0x4840af86850e06) (w 0x16c11786e1007e 0x1c3403d80310e0a 0x40e982350042 0x1fc3704001817a))))) (q (q (q (q (w 0x5dc054822f0cd2 0x1c14028817f0c56 0x8437f87070e02 0x8d40d24015846a) (w 0x115c3b14015802a 0x2f400081d3002a 0x15c02e80ca8003 0xc619c8012802b)) (q (w 0x4a01fc5f110ed 0xd040184051868a 0x15e2a688608063 0x438880d90dc1) (w 0x3ac068837e80b7 0x184c096405d83ca 0x221410081e480cf 0x1f600080b502c2))) (q (q (w 0xfda03fc399110d 0x33431580f5002a 0x4cc334803b0296 0x18ac0a086848077) (w 0xec05a807d00fe 0x843b18399018e 0x154a01dc0010266 0x68a046c00103a2)) (q (w 0x40c140938002 0x26e00081ac812b 0x2ba032c00100c9 0x405b40a98002) (w 0x2be00081968157 0x70205bc001036d 0x40e840bd8002 0x34600081da8197)))) (q (q (q (w 0x64a07ac00103cd 0x410140ff8002 0x40e00081a88203 0x84a083c0010331) (w 0x406441098002 0x43600082168193 0x33a088c0010431 0x411b40cf8002)) (q (w 0x456000820e8227 0x752015c0010055 0x407e411f8002 0x9e000802681fb) (w 0x7d2090c001047d 0x412b41238002 0x49e0008258824b 0x5ca06cc00101b1))) (q (q (w 0x411d41298002 0x1260008048825b 0x382019c0010065 0x40d340e18002) (w 0x36000800c825f 0x25a098c0010491 0x405840978002 0x6e000801a8163)) (q (w 0x2e205ac0010169 0x401b40b98002 0xe0008002806f 0xa209ac0010579) (w 0x403040298002 0x1a6000806880c3 0x22a003c001000d 0x4047408b8002))))))) (q (q (q (q (q (q (w 0x23e05c81e48003 0x2e61a8862d0f15 0xee41a980fb0749 0x7207dc4f907ca) (w 0xcf402841378712 0x91408840518122 0x172c25f84f68123 0x4461c3830f0812)) (q (w 0xe5c11080810259 0xd5c0854081826a 0xe40d9882b01d2 0x7940c483810706) (w 0x32405580e101ea 0x4d409680610252 0x40c0f240618002 0x2c404740e9824e))) (q (q (w 0x91408a8065011f 0x13cc187835d04d2 0x140407a40b1816e 0x1642085c17b0c1e) (w 0x3343eb40918122 0xf8c13a81108253 0x115c118870c8223 0x62209cc39509da)) (q (w 0x2ac09580f51056 0x4fe04080c90277 0x34c0008135023e 0x3409c86f5016e) (w 0x154c38682390cb6 0xe5427684eb08ae 0x34c090411f8a46 0x2d411886e70273)))) (q (q (q (w 0x6140ba41418a46 0x1e7c09682690f06 0x18140698001026a 0x954118850f0dce) (w 0x1cf427983bd0282 0x1364326839900ae 0x1cec397823909be 0x47c37f87330e6a)) (q (w 0x55403f411f8042 0x1e4341407f816a 0x1ac1c383bd0dde 0x21842a6812f0462) (w 0xb44010876308b2 0x2d409c807f01c6 0x26431541418a46 0x1a14370803b0146))) (q (q (w 0x4bc03f81390282 0x2d422c854d00fa 0xe643b18861018e 0xb44010852301c6) (w 0x1bc0eb80508133 0x10401c861f01be 0x9f406a8175006a 0x3fc096810d00ea)) (q (w 0x18f400785a507b2 0x4bc03c80910162 0x136416880090166 0x193c32982ab0886) (w 0x106010865509be 0x6240bb83b101f9 0x40c07a80a502f6 0x104065854d01a2))))) (q (q (q (q (w 0x195411880690c8a 0x8e4327865b0ca6 0x10608f80990042 0xd401c81f9022d) (w 0x48408680d502ea 0x1a1431280ff025a 0x13c1e583270c56 0x6c2d285cb0b1e)) (q (w 0x8cc012870f0dc2 0x1c0422182ab004e 0x1c14383870d0c8e 0x148c04c80090082) (w 0x2608f82d10042 0x46418e80cd0a09 0x2fc33386ed0d06 0xd61c380e3025e))) (q (q (w 0x9a407088390bd1 0xc06980010272 0x148c26f8079006a 0xe1c071812f09e6) (w 0x185c13480b8806b 0x46401cc0d30002 0x7ac37782ab0122 0x1ac1c380350eb6)) (q (w 0x27421e83990462 0x1534097811b09e6 0x843b1845910c2 0xdf201ac0e305a2) (w 0xf640668129002a 0x44204862b0d0a 0x6c2d285cb00ea 0x1c0433482ab070e)))) (q (q (q (w 0x27401a87050076 0x10f422c854d025e 0xe643b18861018e 0x46168802101c6) (w 0x484086820d02e9 0x444007c00f025a 0x137c1df82310c8a 0x193c32986550c76)) (q (w 0x5629182390d0e 0x5dc2e084f30215 0x29c331870f0dc2 0x9c119802509b2) (w 0x1c3432387010cd2 0x4400a87050e0e 0x26010811f0012 0x148c05a8139010d))) (q (q (w 0xe5421c40118012 0x1c0c0088044802b 0xe437540118012 0xaac11880910232) (w 0x94c3988741078e 0x15c019845709e6 0x1d5400e83990ec6 0x843a7874d0886)) (q (w 0x2400886730e06 0x260048703008a 0xdec16281cf0105 0x7f406280f3058e) (w 0xac0b08095003e 0x133c05e819b03ca 0xa340068125024e 0x154c0468065006e)))))) (q (q (q (q (q (w 0x218405a807f08b2 0x87404483990ec6 0x2425280210a46 0x58414786288023) (w 0x1b8437783e304ea 0x116409c8683001a 0x148c3b180b500fe 0x15200dc4a50042)) (q (w 0xa2c0b885b10ade 0x17542f783730356 0x11c4133858b0b06 0x4b413485fd0316) (w 0x55c017811502f6 0x32c08180e90136 0x193c14084d9025e 0x10642218489016e))) (q (q (w 0x194c32a864503e2 0x440dd801b0c8e 0x460048021013e 0x17841c0815d0059) (w 0x62c2c587df07b2 0x4540bd812d04d2 0x29404d815701ba 0x4c4065810301d2)) (q (w 0x1c0414081370e1e 0x137c24480b70016 0x1bec38386e10886 0x8cc11c81bb0e0a) (w 0x24010810f0022 0x17bc0ad80428023 0x15b413787eb0d0a 0x12240c782310e0a)))) (q (q (q (w 0x2ac079401b894a 0x1b406b80eb05c2 0x8c403d401d819a 0x10f422c800d0036) (w 0x129401080890ec6 0xc9c12d80588037 0x5d4070812b0c62 0x20409680ed00ee)) (q (w 0x34c00081350272 0x111c38286ed03e2 0x1d8c22c800d0732 0x24252801b0042) (w 0x3ec0b5401f8a46 0xcbc1278247031a 0x16542c586170632 0x9d444083f101de))) (q (q (w 0x199c0e3868307c6 0xf6414e402783e2 0x4040812d04d2 0xf64036402b81a6) (w 0x17440ff829f0576 0x16c42f785f90fd6 0x6ec013815b0c52 0x199c0998489088e)) (q (w 0x7c01586e1038e 0x1d8c22c800d00d6 0x27c00884a50042 0xc1a00fc0090036) (w 0x91c0c6878d01f6 0x162c30b8319033a 0x22041f880ef0b2a 0x7c422383e304ea))))) (q (q (q (q (w 0x3c1df84d90832 0x191431d80690c9e 0x148c00f86470ca6 0x6c04f80110042) (w 0x4ec130400f8012 0x4e42a980610192 0x2dc0698001026a 0x1954377839910c2)) (q (w 0x84291801b001e 0x3e0088009094a 0x1a7415a810d02e9 0x1bfc1ec8625072a) (w 0x29c078806701ee 0xa0409b84d9077e 0x110c26f84890e02 0x1bec38386e10cd2))) (q (q (w 0x8e40a381bb0e0a 0x84008800f0466 0xac22c400f8012 0x11425280210ec6) (w 0x1d3400482310dd6 0x1c0c010800f0e9e 0x843ad4009801e 0x260118008801f)) (q (w 0x14dc00981230185 0x1c2a282d50052 0x172a003c0cf0116 0x128a008c2e70582) (w 0x4e3dc879305ee 0x3e2268447001d 0x1c0411c823100d5 0x4e407083808037)))) (q (q (q (w 0xf6411886f901a6 0x18e403e867b05da 0x2442d285cb00ea 0x5439f85ff018e) (w 0x15c1cc877d0176 0x110c11c83d50cbe 0x243b280210ede 0x8c3ac40158036)) (q (w 0x4e200ac009002a 0x34c0008135027e 0x154c00682310df2 0x197c3b1886108b2) (w 0x1c4400a80210472 0x1a9a00ac0230012 0x18ea00fc54710c2 0x91404982a50032))) (q (q (w 0x16fc07a85810bb6 0x1c4449817b0b86 0xf415581770586 0x1934097863d0166) (w 0x27c32886530caa 0x10f408480a50472 0x13a40dd838501b6 0xc27587b70226)) (q (w 0x218400f821d016e 0x106c2a381a1000e 0x1e00d80150042 0x58404b803f0c51) (w 0x1bb4237800f016a 0xd7c131401f8036 0x9ac1388521010a 0x20d400e40278036))))))))) (q (q (q (q (q (w 0xc6c0be80270d06 0x174408e8073112a 0x183c2c088470422 0x1174308860b0c1a) (w 0x7c33380bf0722 0x11bc22c800d0266 0x7c43b183990832 0xcc15784d9001e)) (q (w 0x1bac37a86450dde 0x8c405086f10dda 0x1c01086e30472 0x202007c01b0012) (w 0x12c06980010a66 0x14cc08a400190c2 0x2294056401d856a 0x9a4335401f8042))) (q (q (w 0x23c08383910846 0x2dc01081e5020a 0x7c4329812f0006 0x1243268395003a) (w 0x196c32a80b3009a 0x8e409786510ca6 0x3640058001003e 0x84003800f016e)) (q (w 0x18aa001c01b002a 0x58404b81ef007e 0x843838443016a 0x6c382870d08de) (w 0x118c15d8760800f 0x110c04b80490bc2 0xe02007c01b09c6 0x2ac05480e701d6)))) (q (q (q (w 0x17c02e400f801e 0x3cc26780af06f2 0x47200ec0630092 0xd4417282a710d2) (w 0x2ac054805d01d6 0xc4031801d014a 0xff41fa800502d2 0x11640068007001e)) (q (w 0xcc2a380250e1a 0x1d8c43083990d6a 0x1c1c00a82330c8e 0x1c1426c87030042) (w 0x2002c01b0006 0xa92000c8610a8e 0x176c12281010032 0xccc19680f50b02))) (q (q (w 0x5ec2e185bf0652 0x2940bb889301f2 0x36c02981af0212 0x68408986ff0696) (w 0x110c38486fb0a8e 0x9438280210e0e 0x191c09e813700b6 0x543db86850002)) (q (w 0x1c0c00286e1016e 0x1e004801b0006 0x3943df80470aa9 0x4c22e857b0c16) (w 0x41c33480c1048a 0x15d40f2808f002e 0xf641f083dd056a 0x1bfc0528395037a))))) (q (q (w 0x13423780110092 0x4dc09e80070e1a 0x9434280010c8e 0x2dc00587b70e1e) (w 0x136400286e100b6 0x1c1438487070e06 0x5401080030df6 0x1180090036)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h64 h96 h106 h107 h114 h122 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751146 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1254 57),Z2435,Z3866⟩,⟨Z344,Z1595,Z2794,Z3964⟩,⟨Z645,(R u101 (R Z1904 u69 69) 101),(R u121 Z3138 121),(R (R Z4068 u96 96) u106 106)⟩,⟨(R u20 Z899 20),(R (R u107 Z2221 107) u123 123),Z3458,(R u20 Z899 20)⟩⟩,⟨⟨(R u65 Z65 65),Z1378,Z2565,Z3896⟩,⟨(R u65 Z443 65),(R u101 (R u65 Z1698 65) 101),Z2853,(R Z3987 u96 96)⟩,⟨Z720,(R u101 Z1995 101),(R Z3210 u122 122),Z4092⟩,⟨(R u28 (R u20 Z1000 20) 28),(R u124 Z2269 124),Z3645,(R u28 (R u20 Z1000 20) 28)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1488 85),Z2650,Z3921⟩,⟨Z513,(R Z1787 u43 43),(R u57 Z2926 57),Z4014⟩,⟨Z786,Z2050,(R Z3263 u123 123),(R Z4115 u106 106)⟩,⟨(R u21 Z1077 21),Z2343,Z3713,(R u21 Z1077 21)⟩⟩,⟨⟨Z182,Z1545,(R u37 (R u21 Z2719 21) 37),Z3940⟩,⟨(R u107 Z558 107),Z1854,(R u57 Z3012 57),(R Z4050 u96 96)⟩,⟨Z814,Z2138,Z3328,(R Z4144 u114 114)⟩,⟨(R u85 Z1167 85),Z2391,Z3786,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1274 121),(R Z2458 u64 64),Z3875⟩,⟨Z379,(R Z1600 u96 96),Z2811,Z3969⟩,⟨Z654,(R u37 Z1915 37),Z3158,(R Z4073 u96 96)⟩,⟨(R (R Z932 u84 84) u114 114),Z2236,Z3517,(R (R Z932 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1392 u92 92) u123 123),Z2616,Z3902⟩,⟨Z478,Z1723,(R Z2881 u64 64),Z3993⟩,⟨Z758,Z2016,(R Z3233 u64 64),Z4099⟩,⟨(R u28 (R u20 Z1009 20) 28),(R u101 Z2311 101),Z3656,(R u28 (R u20 Z1009 20) 28)⟩⟩,⟨⟨(R u20 Z151 20),Z1504,(R u20 Z2657 20),Z3926⟩,⟨Z543,(R u107 Z1800 107),(R u121 Z2941 121),Z4036⟩,⟨Z791,Z2057,(R u124 Z3296 124),(R Z4122 u106 106)⟩,⟨(R u21 Z1086 21),Z2359,Z3758,(R u21 Z1086 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1553,(R u101 (R u85 Z2745 85) 101),(R Z3946 u96 96)⟩,⟨Z604,Z1869,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R Z4054 u106 106)⟩,⟨(R Z827 u96 96),Z2142,Z3337,Z4149⟩,⟨Z1180,(R u107 Z2413 107),Z3816,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1319,Z2471,Z3879⟩,⟨Z402,(R Z1604 u96 96),Z2815,Z3974⟩,⟨Z693,(R u101 Z1935 101),(R Z3182 u64 64),(R Z4078 u96 96)⟩,⟨Z979,(R u124 (R u107 Z2255 107) 124),Z3572,Z979⟩⟩,⟨⟨(R u1 Z104 1),(R u28 (R u20 Z1399 20) 28),Z2630,(R Z3910 u114 114)⟩,⟨Z491,Z1729,Z2903,Z4000⟩,⟨Z776,Z2028,Z3240,Z4105⟩,⟨(R u85 Z1061 85),Z2329,Z3663,(R u85 Z1061 85)⟩⟩,⟨⟨(R u20 Z160 20),Z1515,(R u20 Z2666 20),Z3931⟩,⟨(R u107 Z547 107),Z1818,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4041⟩,⟨Z796,Z2064,(R u124 Z3307 124),Z4135⟩,⟨(R u85 Z1109 85),Z2371,Z3762,(R u85 Z1109 85)⟩⟩,⟨⟨Z288,Z1561,Z2765,(R Z3950 u106 106)⟩,⟨(R Z614 u92 92),(R u101 Z1890 101),Z3105,Z4059⟩,⟨(R u21 (R u1 Z849 1) 21),(R u107 Z2201 107),Z3372,Z4154⟩,⟨(R u20 Z1200 20),Z2417,Z3827,(R u20 Z1200 20)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1339 u122 122),(R u57 Z2490 57),Z3883⟩,⟨(R u1 Z411 1),(R u37 (R u1 Z1672 1) 37),Z2829,Z3983⟩,⟨Z709,(R u37 Z1959 37),(R Z3205 u122 122),Z4085⟩,⟨(R Z985 u84 84),(R u124 (R u107 Z2259 107) 124),Z3616,(R Z985 u84 84)⟩⟩,⟨⟨(R u65 Z126 65),(R u28 (R u20 Z1411 20) 28),(R Z2644 u123 123),Z3917⟩,⟨Z502,(R (R Z1763 u106 106) u114 114),(R u57 Z2919 57),Z4007⟩,⟨Z781,Z2044,(R Z3258 u123 123),Z4109⟩,⟨(R u85 Z1068 85),Z2336,Z3707,(R u85 Z1068 85)⟩⟩,⟨⟨Z174,Z1533,(R (R Z2696 u84 84) u114 114),Z3935⟩,⟨(R u107 Z554 107),Z1843,(R u57 Z2954 57),Z4045⟩,⟨Z807,(R u121 (R u107 Z2106 107) 121),Z3320,Z4140⟩,⟨(R u85 Z1156 85),Z2382,Z3778,(R u85 Z1156 85)⟩⟩,⟨⟨Z331,Z1572,Z2770,Z3959⟩,⟨Z621,(R u101 Z1895 101),(R u57 Z3117 57),Z4064⟩,⟨(R u85 (R u65 Z875 65) 85),(R u107 Z2214 107),Z3412,Z4160⟩,⟨Z1224,(R u107 Z2425 107),Z3831,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1265 121),Z2437,Z3868⟩,⟨(R Z348 u69 69),Z1596,Z2799,Z3965⟩,⟨Z647,Z1905,(R u121 Z3143 121),(R Z4070 u96 96)⟩,⟨Z926,(R (R u107 Z2222 107) u123 123),Z3508,Z926⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1389 u92 92) u123 123),Z2567,Z3897⟩,⟨Z455,(R u101 (R u65 Z1703 65) 101),Z2855,(R Z3988 u96 96)⟩,⟨Z721,(R u101 Z2000 101),Z3211,Z4093⟩,⟨(R u28 (R u20 Z1003 20) 28),Z2276,Z3652,(R u28 (R u20 Z1003 20) 28)⟩⟩,⟨⟨Z141,Z1496,(R u20 Z2651 20),Z3923⟩,⟨Z517,(R Z1791 u43 43),(R u57 Z2928 57),Z4015⟩,⟨Z787,Z2052,(R u124 Z3291 124),(R (R Z4116 u106 106) u114 114)⟩,⟨(R u21 Z1080 21),Z2345,Z3715,(R u21 Z1080 21)⟩⟩,⟨⟨Z185,Z1546,(R u37 (R u21 Z2720 21) 37),Z3942⟩,⟨Z565,Z1856,(R u57 Z3014 57),Z4051⟩,⟨Z816,Z2139,Z3331,(R Z4146 u114 114)⟩,⟨(R u85 Z1168 85),Z2392,Z3787,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1277 121),(R Z2459 u64 64),Z3876⟩,⟨Z389,(R Z1601 u96 96),Z2812,(R Z3970 u106 106)⟩,⟨(R Z669 u69 69),(R u101 Z1932 101),(R Z3179 u64 64),(R Z4074 u96 96)⟩,⟨Z936,Z2238,Z3524,Z936⟩⟩,⟨⟨(R u65 Z71 65),(R Z1393 u123 123),Z2617,(R Z3903 u96 96)⟩,⟨Z480,Z1726,(R Z2884 u64 64),(R Z3995 u106 106)⟩,⟨Z760,Z2019,(R Z3234 u64 64),Z4100⟩,⟨(R u20 Z1012 20),(R u101 Z2317 101),Z3658,(R u20 Z1012 20)⟩⟩,⟨⟨Z154,Z1507,Z2659,Z3927⟩,⟨Z544,(R u107 Z1808 107),(R u121 Z2942 121),Z4037⟩,⟨Z792,Z2058,Z3298,(R Z4123 u106 106)⟩,⟨(R u85 Z1103 85),Z2365,Z3759,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z272 u5 5),Z1556,(R u101 (R u85 Z2746 85) 101),Z3947⟩,⟨Z606,Z1870,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4056⟩,⟨Z830,Z2143,Z3339,Z4150⟩,⟨Z1182,(R u107 Z2414 107),Z3817,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1336 u92 92) u122 122),Z2478,Z3880⟩,⟨Z403,(R Z1630 u64 64),Z2823,Z3976⟩,⟨Z694,(R u101 Z1939 101),(R Z3184 u64 64),Z4079⟩,⟨Z980,(R u107 Z2256 107),Z3613,Z980⟩⟩,⟨⟨(R u65 Z116 65),(R u28 (R u20 Z1402 20) 28),Z2636,Z3913⟩,⟨Z496,Z1732,Z2909,(R Z4001 u114 114)⟩,⟨Z777,Z2029,Z3247,(R Z4106 u114 114)⟩,⟨(R u85 Z1062 85),Z2330,Z3665,(R u85 Z1062 85)⟩⟩,⟨⟨(R u20 Z161 20),Z1516,(R u124 Z2678 124),(R Z3932 u114 114)⟩,⟨(R u107 Z548 107),Z1839,(R u57 Z2951 57),(R Z4042 u114 114)⟩,⟨Z797,(R u57 Z2070 57),(R Z3314 u96 96),Z4136⟩,⟨(R u85 Z1110 85),Z2375,Z3763,(R u85 Z1110 85)⟩⟩,⟨⟨Z291,Z1562,Z2766,Z3952⟩,⟨(R Z615 u92 92),(R u101 Z1891 101),(R u57 Z3106 57),Z4060⟩,⟨(R u85 (R u65 Z862 65) 85),(R u107 Z2203 107),Z3380,Z4155⟩,⟨(R u20 Z1201 20),Z2418,Z3828,(R u20 Z1201 20)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1340 u92 92) u122 122),(R Z2537 u114 114),Z3884⟩,⟨(R u65 Z434 65),(R u37 (R u1 Z1677 1) 37),Z2840,Z3984⟩,⟨Z711,(R u37 Z1961 37),(R Z3206 u122 122),Z4086⟩,⟨(R Z986 u84 84),(R u124 Z2266 124),Z3619,(R Z986 u84 84)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1475 85),(R Z2646 u123 123),Z3918⟩,⟨(R Z507 u106 106),Z1765,(R u57 Z2921 57),Z4008⟩,⟨Z783,Z2046,(R Z3259 u123 123),Z4110⟩,⟨(R u85 Z1069 85),Z2340,Z3708,(R u85 Z1069 85)⟩⟩,⟨⟨Z176,Z1536,Z2700,Z3936⟩,⟨Z555,Z1844,(R u57 Z2955 57),Z4046⟩,⟨Z808,(R u121 Z2109 121),Z3321,(R Z4141 u114 114)⟩,⟨(R u85 Z1157 85),Z2385,Z3780,(R u85 Z1157 85)⟩⟩,⟨⟨Z333,Z1573,Z2777,Z3960⟩,⟨Z622,(R u101 Z1896 101),(R u57 Z3118 57),(R Z4065 u96 96)⟩,⟨Z883,(R (R u107 Z2217 107) u123 123),Z3433,Z4161⟩,⟨(R (R Z1230 u84 84) u96 96),(R u107 Z2426 107),Z3840,(R (R Z1230 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1268 121),Z2439,Z3873⟩,⟨(R Z349 u69 69),Z1597,(R Z2802 u114 114),(R Z3966 u96 96)⟩,⟨Z648,(R u37 Z1908 37),(R u121 Z3144 121),(R (R Z4071 u96 96) u114 114)⟩,⟨(R Z930 u84 84),Z2223,Z3509,(R Z930 u84 84)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1390 u92 92) u123 123),Z2594,Z3898⟩,⟨Z459,(R u101 (R u65 Z1704 65) 101),Z2859,Z3990⟩,⟨Z723,Z2009,Z3231,Z4094⟩,⟨(R u28 (R u20 Z1006 20) 28),Z2299,Z3653,(R u28 (R u20 Z1006 20) 28)⟩⟩,⟨⟨Z148,Z1500,Z2653,Z3924⟩,⟨Z541,(R u107 Z1796 107),(R u57 Z2929 57),Z4034⟩,⟨Z789,Z2053,Z3292,(R Z4118 u106 106)⟩,⟨(R u21 Z1082 21),Z2346,Z3735,(R u21 Z1082 21)⟩⟩,⟨⟨(R Z191 u84 84),(R Z1547 u96 96),(R u101 (R u85 Z2736 85) 101),Z3944⟩,⟨Z587,Z1866,(R u124 Z3095 124),Z4052⟩,⟨Z818,Z2140,Z3333,(R Z4147 u114 114)⟩,⟨(R u85 Z1170 85),Z2398,Z3789,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1288,(R Z2460 u64 64),Z3877⟩,⟨Z400,(R Z1602 u96 96),Z2813,Z3972⟩,⟨(R Z670 u69 69),(R u101 Z1933 101),(R Z3180 u64 64),(R Z4075 u96 96)⟩,⟨(R u20 Z943 20),Z2241,Z3525,(R u20 Z943 20)⟩⟩,⟨⟨Z87,(R u28 Z1395 28),Z2618,Z3906⟩,⟨Z486,Z1727,(R Z2885 u64 64),(R Z3996 u106 106)⟩,⟨Z772,Z2022,(R Z3235 u64 64),Z4101⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2322 101),Z3660,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u20 Z157 20),Z1513,(R u20 Z2660 20),Z3928⟩,⟨(R u107 Z545 107),(R u107 Z1811 107),(R u121 Z2943 121),Z4038⟩,⟨Z793,Z2061,(R u124 Z3301 124),(R Z4133 u114 114)⟩,⟨(R u85 Z1107 85),Z2369,Z3760,(R u85 Z1107 85)⟩⟩,⟨⟨Z284,Z1557,Z2753,Z3948⟩,⟨(R Z612 u92 92),(R u37 (R Z1888 u5 5) 37),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R Z4057 u114 114)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u107 Z2197 107),Z3341,Z4152⟩,⟨(R u20 Z1189 20),(R u107 Z2415 107),Z3820,(R u20 Z1189 20)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1337 u92 92) u122 122),Z2483,Z3881⟩,⟨Z404,Z1659,Z2824,Z3977⟩,⟨Z697,(R u101 Z1940 101),Z3187,(R Z4081 u106 106)⟩,⟨Z982,(R u124 (R u107 Z2257 107) 124),Z3614,Z982⟩⟩,⟨⟨(R u65 Z117 65),(R u28 (R u20 Z1405 20) 28),Z2639,Z3914⟩,⟨Z497,Z1751,(R u57 Z2915 57),Z4003⟩,⟨Z778,Z2030,Z3253,Z4107⟩,⟨(R u85 Z1064 85),Z2332,Z3668,(R u85 Z1064 85)⟩⟩,⟨⟨Z163,Z1519,(R u124 Z2681 124),Z3933⟩,⟨Z550,Z1840,(R u57 Z2952 57),Z4043⟩,⟨Z804,(R u57 Z2074 57),Z3317,Z4137⟩,⟨Z1128,(R Z2376 u106 106),Z3775,Z1128⟩⟩,⟨⟨Z292,Z1563,Z2767,Z3954⟩,⟨(R Z616 u92 92),(R u101 Z1892 101),(R u57 Z3111 57),Z4061⟩,⟨(R u85 (R u65 Z868 65) 85),(R u107 Z2205 107),Z3394,Z4158⟩,⟨Z1202,(R u107 Z2420 107),Z3829,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1341,Z2562,Z3885⟩,⟨(R u65 Z437 65),(R u37 (R u1 Z1678 1) 37),Z2841,Z3985⟩,⟨Z718,(R u37 Z1969 37),(R Z3207 u122 122),(R Z4087 u114 114)⟩,⟨(R u28 (R u20 Z991 20) 28),Z2267,Z3620,(R u28 (R u20 Z991 20) 28)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1481 85),Z2647,Z3919⟩,⟨(R Z510 u106 106),Z1771,(R u57 Z2923 57),Z4009⟩,⟨Z784,Z2047,(R Z3260 u123 123),Z4112⟩,⟨(R u85 Z1073 85),Z2341,Z3710,(R u85 Z1073 85)⟩⟩,⟨⟨Z178,Z1543,(R u37 (R u21 Z2710 21) 37),Z3938⟩,⟨(R u107 Z556 107),Z1847,(R u57 Z2956 57),Z4048⟩,⟨Z810,Z2122,Z3322,(R Z4142 u114 114)⟩,⟨(R u85 Z1159 85),Z2386,Z3782,(R u85 Z1159 85)⟩⟩,⟨⟨Z334,Z1591,Z2778,Z3961⟩,⟨Z625,(R u101 Z1898 101),(R u121 Z3132 121),(R Z4066 u96 96)⟩,⟨(R u20 Z896 20),(R (R u107 Z2219 107) u123 123),Z3447,Z4167⟩,⟨(R (R Z1233 u84 84) u96 96),(R u107 Z2427 107),Z3854,(R (R Z1233 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1271 121),(R Z2456 u64 64),Z3874⟩,⟨(R Z352 u69 69),Z1598,Z2806,Z3968⟩,⟨Z651,(R u37 Z1911 37),Z3155,(R Z4072 u96 96)⟩,⟨(R (R Z931 u84 84) u114 114),Z2234,Z3514,(R (R Z931 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1391 u92 92) u123 123),Z2615,Z3901⟩,⟨Z472,Z1712,(R Z2880 u64 64),Z3991⟩,⟨Z724,Z2011,(R Z3232 u64 64),Z4095⟩,⟨(R u28 (R u20 Z1007 20) 28),(R u101 Z2304 101),Z3654,(R u28 (R u20 Z1007 20) 28)⟩⟩,⟨⟨(R u20 Z149 20),Z1503,(R u20 Z2654 20),(R Z3925 u96 96)⟩,⟨(R u107 Z542 107),(R u107 Z1799 107),(R u121 Z2940 121),(R Z4035 u96 96)⟩,⟨Z790,Z2055,(R u124 Z3295 124),(R Z4119 u106 106)⟩,⟨(R u21 Z1083 21),Z2348,Z3756,(R u21 Z1083 21)⟩⟩,⟨⟨Z247,(R Z1550 u96 96),(R u101 (R u85 Z2742 85) 101),Z3945⟩,⟨Z592,Z1868,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4053⟩,⟨Z821,Z2141,Z3335,Z4148⟩,⟨(R u85 Z1171 85),Z2411,Z3810,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1313,(R Z2461 u64 64),Z3878⟩,⟨Z401,(R Z1603 u96 96),Z2814,(R Z3973 u114 114)⟩,⟨Z671,(R u101 Z1934 101),(R Z3181 u64 64),(R Z4077 u96 96)⟩,⟨(R u20 Z945 20),(R u107 Z2254 107),Z3568,(R u20 Z945 20)⟩⟩,⟨⟨Z88,(R u28 (R u20 Z1396 20) 28),Z2619,Z3909⟩,⟨Z488,Z1728,Z2902,Z3999⟩,⟨Z775,Z2025,(R Z3236 u64 64),(R Z4103 u106 106)⟩,⟨(R u85 Z1060 85),Z2325,Z3661,(R u85 Z1060 85)⟩⟩,⟨⟨Z159,Z1514,(R u20 Z2663 20),(R Z3929 u106 106)⟩,⟨Z546,Z1814,(R u121 Z2944 121),(R Z4039 u106 106)⟩,⟨Z794,Z2062,(R u124 Z3302 124),Z4134⟩,⟨(R u85 Z1108 85),Z2370,Z3761,(R u85 Z1108 85)⟩⟩,⟨⟨Z287,Z1560,Z2764,Z3949⟩,⟨Z613,(R u101 Z1889 101),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z4058⟩,⟨(R u21 (R u1 Z842 1) 21),(R u107 Z2198 107),Z3353,Z4153⟩,⟨(R u20 Z1199 20),Z2416,Z3826,(R u20 Z1199 20)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1338 u92 92) u122 122),Z2485,Z3882⟩,⟨Z405,(R u37 (R u1 Z1666 1) 37),Z2826,Z3979⟩,⟨Z708,Z1957,Z3188,(R Z4082 u106 106)⟩,⟨(R Z983 u84 84),(R u107 Z2258 107),Z3615,(R Z983 u84 84)⟩⟩,⟨⟨(R u65 Z118 65),(R u28 (R u20 Z1408 20) 28),(R Z2641 u123 123),Z3916⟩,⟨Z499,(R (R Z1762 u106 106) u114 114),(R u57 Z2917 57),Z4006⟩,⟨Z780,Z2031,Z3257,Z4108⟩,⟨(R u85 Z1066 85),Z2335,Z3670,(R u85 Z1066 85)⟩⟩,⟨⟨Z172,Z1532,(R u124 Z2690 124),Z3934⟩,⟨(R u107 Z551 107),Z1842,(R u57 Z2953 57),Z4044⟩,⟨Z805,(R u121 (R u107 Z2102 107) 121),Z3318,Z4139⟩,⟨Z1129,(R Z2377 u106 106),Z3776,Z1129⟩⟩,⟨⟨(R Z298 u69 69),Z1566,Z2768,Z3956⟩,⟨(R Z617 u92 92),(R u101 Z1894 101),(R u57 Z3112 57),Z4063⟩,⟨(R u85 (R u65 Z873 65) 85),(R u107 Z2211 107),Z3395,Z4159⟩,⟨Z1218,(R u107 Z2421 107),Z3830,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1367,Z2563,Z3895⟩,⟨(R u65 Z441 65),(R u101 (R u65 Z1692 65) 101),Z2852,Z3986⟩,⟨Z719,(R u101 Z1986 101),(R Z3209 u122 122),Z4089⟩,⟨(R u28 (R u20 Z994 20) 28),(R u124 Z2268 124),Z3644,(R u28 (R u20 Z994 20) 28)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1487 85),Z2648,Z3920⟩,⟨Z512,Z1775,(R u57 Z2924 57),Z4013⟩,⟨Z785,Z2049,(R Z3262 u123 123),Z4113⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2342,Z3712,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z180,Z1544,(R u37 (R u21 Z2716 21) 37),Z3939⟩,⟨(R u107 Z557 107),Z1848,(R u57 Z3010 57),Z4049⟩,⟨Z812,Z2132,Z3327,(R Z4143 u114 114)⟩,⟨(R u85 Z1166 85),Z2390,Z3784,(R u85 Z1166 85)⟩⟩,⟨⟨Z336,Z1592,Z2793,Z3962⟩,⟨(R Z639 u5 5),(R u101 Z1901 101),(R u121 Z3137 121),(R Z4067 u96 96)⟩,⟨(R u20 Z898 20),(R (R u107 Z2220 107) u123 123),Z3454,(R u20 Z898 20)⟩,⟨(R (R Z1234 u84 84) u96 96),Z2432,Z3861,(R (R Z1234 u84 84) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
