import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s1548710 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12214255651) (lf 155655) (lf 155655)) (lf 97318121824421) (lf 62127843385361) (lf 8389615675)) (node (node (lf 25840603766799) (lf 12214829110) (lf 25840603766799) (lf 25840603766799)) (lf 3691405331) (lf 15101272265) (lf 3522845)) (node (node (lf 7896026205551489900678) (lf 17046683748) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115691405471) (lf 53332555735073) (lf 3440987)) (node (lf 53328528793629) (lf 57729796874311) (lf 62129722662989) (lf 109960827043856))) (node (node (node (lf 11074084997) (lf 1925155) (lf 11074084997) (lf 11074084997)) (lf 7315365933) (lf 132506252353681) (lf 14093884496544365527102)) (node (node (lf 1543675923) (lf 688195) (lf 1543675923) (lf 1543675923)) (lf 104465886920854) (lf 53332555767885) (lf 3522869)) (node (lf 7969714099905612644488) (lf 9371810785588751548574) (lf 9445746397716005191888) (lf 3457381)) (node (lf 106113677910173) (lf 8560262142083443769540) (lf 17114718383) (lf 13087473688))) (node (node (node (lf 13356032135) (lf 123156577386536) (lf 13356032135) (lf 13356032135)) (lf 16040452263) (lf 12544200349672429617172) (lf 17248952545)) (node (node (lf 85771907383428) (lf 13422461000) (lf 85771907383428) (lf 85771907383428)) (lf 12819325083) (lf 53332690001999) (lf 3522881)) (node (lf 981886983952621714) (lf 1153027620231151776) (lf 13134568226422339960868) (lf 3506545)) (node (lf 123708011454617) (lf 1679437) (lf 141303419363537) (lf 100066027552796))) (node (node (node (lf 110511187370117) (lf 876596) (lf 110511187370117) (lf 110511187370117)) (lf 132504104607919) (lf 1777753) (lf 3514795)) (node (node (lf 100615985504407) (lf 123159664394326) (lf 100615985504407) (lf 100615985504407)) (lf 106115557187741) (lf 140202833862863) (lf 3342667)) (node (lf 86441664369572614550798358) (lf 55531042021381) (lf 16175145161) (lf 3383707)) (node (lf 1368103) (lf 14966989007) (lf 1007699) (lf 100066161770526)))) (node (node (node (node (lf 1335429) (lf 1597475) (lf 1335429) (lf 1335429)) (lf 1044928033423917192) (lf 132505178595529) (lf 68727732019261)) (node (node (lf 927837191354310790) (lf 109964048269376) (lf 927837191354310790) (lf 927837191354310790)) (lf 4094074901) (lf 1008925627905540248) (lf 3408169)) (node (node (lf 1677910037) (lf 1925244) (lf 1677910037) (lf 1677910037)) (lf 140200686117047) (lf 12986944728738600452128) (lf 3375457)) (node (lf 53330676293663) (lf 57729796874249) (lf 68726792429645) (lf 131951059927056))) (node (node (node (lf 11074183301) (lf 1015843) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 8855446076609906966672) (lf 141304358887615)) (node (node (lf 84672462880915) (lf 15033172035) (lf 84672462880915) (lf 84672462880915)) (lf 4362526761) (lf 68725987057693) (lf 3522871)) (node (lf 972865490711117960) (lf 1581121) (lf 9445746396616225063072) (lf 3195245)) (node (lf 123705863954585) (lf 8560262142083443753096) (lf 62129856946257) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 131952670539816) (lf 22541666230281) (lf 22541666230281)) (lf 1450033) (lf 103367511432038939215151126) (lf 3162371)) (node (node (lf 47830433718279) (lf 15772221512) (lf 47830433718279) (lf 47830433718279)) (lf 68723839311931) (lf 69825498701855) (lf 3342661)) (node (lf 85837127663781805736280084) (lf 565315) (lf 16040648871) (lf 3252619)) (node (lf 319523) (lf 14027432133) (lf 141303419117745) (lf 109961632350236))) (node (node (node (lf 110512261177481) (lf 17046683700) (lf 110512261177481) (lf 110512261177481)) (lf 132503030833321) (lf 53332287348809) (lf 3326221)) (node (node (lf 118209782161559) (lf 131955757547606) (lf 118209782161559) (lf 118209782161559)) (lf 1564735) (lf 122610245099679) (lf 3391829)) (node (lf 105014032031895) (lf 47834058006599) (lf 15638012073) (lf 3506559)) (node (lf 12282306727) (lf 16040714439) (lf 679987) (lf 109961766567966)))) (node (node (node (node (lf 1597575) (lf 688163) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 132505178579145) (lf 1711436586065559612)) (node (node (lf 114909770817679) (lf 12885721152) (lf 114909770817679) (lf 114909770817679)) (lf 4228309015) (lf 14832853147) (lf 3195179)) (node (node (lf 84628054144109948558278664) (lf 17046683772) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 105015911309471) (lf 123710025179345) (lf 3490145)) (node (lf 53328528777233) (lf 99135754527523827993837576) (lf 1957999) (lf 86871619387416))) (node (node (node (lf 4764917767) (lf 11274715176) (lf 4764917767) (lf 4764917767)) (lf 7449600047) (lf 5839151123) (lf 140754603065534)) (node (node (lf 46730922074117) (lf 1597547) (lf 46730922074117) (lf 46730922074117)) (lf 4362510361) (lf 123709890863261) (lf 3326265)) (node (lf 50029859676187) (lf 11806208975238779502624) (lf 59930162520101) (lf 3285391)) (node (lf 88521223381137) (lf 1794253) (lf 13577312605488510992464) (lf 131951596797976))) (node (node (node (lf 84122371432583) (lf 12885426228) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446957) (lf 122610110881991) (lf 3227907)) (node (node (lf 47830836371463) (lf 14362001492) (lf 47830836371463) (lf 47830836371463)) (lf 35738221977629) (lf 69825364353055) (lf 3408201)) (node (lf 8117288054694580748428) (lf 1614019) (lf 130857454583974) (lf 3375485)) (node (lf 1368227) (lf 5436465223) (lf 9445818464107209818288) (lf 10469802012))) (node (node (node (lf 9887797121270329483268) (lf 109963377180726) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751733905) (lf 48933972287513) (lf 3375385)) (node (node (lf 100615985488007) (lf 15033262176) (lf 100615985488007) (lf 100615985488007)) (lf 69823350956079) (lf 140202699579551) (lf 3539285)) (node (lf 8191210140627843104918) (lf 14430052551) (lf 15638012073) (lf 86871082516496)) (node (lf 6715398561535624495238) (lf 1712209) (lf 7986667575) (lf 10604019742)))) (node (node (node (node (lf 1089541) (lf 15033172003) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 132505178579089) (lf 69826438225983)) (node (node (lf 7674566190327676371080) (lf 12885917760) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12752183462) (lf 53332555817045) (lf 3326251)) (node (lf 119307817394327) (lf 140200551833775) (lf 123709890961617) (lf 3342691)) (node (lf 53330676293649) (lf 119310502125705) (lf 17114734831) (lf 10200973336))) (node (node (node (lf 13355786375) (lf 13087604776) (lf 13355786375) (lf 13355786375)) (lf 11879702671) (lf 102762089264516544363790356) (lf 17249067233)) (node (node (lf 83417800140907063963435012) (lf 1015875) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228358203) (lf 123160135041180) (lf 3350935)) (node (lf 87421711769747) (lf 141300197728433) (lf 13134568226422340206660) (lf 3408241)) (node (lf 123705863938193) (lf 1925327) (lf 13577312605488242360368) (lf 10469269532))) (node (node (node (lf 84122371432581) (lf 688180) (lf 84122371432581) (lf 84122371432581)) (lf 62126769446929) (lf 122060287959238) (lf 3350935)) (node (node (lf 87421443301523) (lf 1925204) (lf 87421443301523) (lf 87421443301523)) (lf 68723570810925) (lf 123710025195679) (lf 3195211)) (node (lf 8117414157133615890572) (lf 55530505183301) (lf 62129454227497) (lf 3473789)) (node (lf 55528894341157) (lf 5302181903) (lf 974947) (lf 10603487262))) (node (node (node (lf 112710479126669) (lf 12214632502) (lf 112710479126669) (lf 112710479126669)) (lf 8855234388183685070992) (lf 123709622509721) (lf 3277083)) (node (node (lf 6715326495144419672198) (lf 139653010145376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 69823216672799) (lf 9371950412022486253726) (lf 3473751)) (node (lf 1318945) (lf 14430036103) (lf 1007723) (lf 9664102416)) (node (lf 2751766537) (lf 53331750412305) (lf 17248887001) (lf 11274616867))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12215148598) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824393) (lf 62128917192721) (lf 8523833435)) (node (node (lf 87420906365063) (lf 139650191573046) (lf 87420906365063) (lf 87420906365063)) (lf 3557187621) (lf 123709622395033) (lf 3440927)) (node (node (lf 7896026205551422750854) (lf 16107044971) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 140200686117051) (lf 12986944728738600517712) (lf 3490139)) (node (lf 53328528793625) (lf 57729259986953) (lf 62129722662957) (lf 9664364560))) (node (node (node (lf 13221568645) (lf 1335403) (lf 13221568645) (lf 13221568645)) (lf 11879686309) (lf 8855446076609906966728) (lf 14093884494345342271550)) (node (node (lf 1812111379) (lf 1597524) (lf 1812111379) (lf 1812111379)) (lf 4362526773) (lf 68725987057749) (lf 3359031)) (node (lf 972865490711134356) (lf 9371810785588751483038) (lf 8302034753247350751392) (lf 3506533)) (node (lf 123705863954589) (lf 8560226109437932765320) (lf 9372026984762365821102) (lf 109961363914776))) (node (node (node (lf 1122313) (lf 11275108392) (lf 1122313) (lf 1122313)) (lf 12819226767) (lf 1761367) (lf 17248952513)) (node (node (lf 1237015) (lf 117661166649416) (lf 1237015) (lf 1237015)) (lf 104466222637210) (lf 69825498701911) (lf 3547567)) (node (lf 1286173) (lf 1153027620231053472) (lf 16040927431) (lf 3359091)) (node (lf 123708011454609) (lf 6241787981) (lf 141303419363505) (lf 105563585773596))) (node (node (node (lf 110512261111941) (lf 1925172) (lf 110512261111941) (lf 110512261111941)) (lf 132503030849681) (lf 53332287348821) (lf 3547567)) (node (node (lf 118208171548823) (lf 14362116182) (lf 118208171548823) (lf 118208171548823)) (lf 106115557073053) (lf 123710025097375) (lf 3359055)) (node (lf 86441664369572614550765582) (lf 97926681079912863791333380) (lf 16175145129) (lf 3408255)) (node (lf 100617059377319) (lf 16040730831) (lf 1007667) (lf 105563719991326)))) (node (node (node (node (lf 1597573) (lf 1335363) (lf 1597573) (lf 1597573)) (lf 1044931881915957384) (lf 132506252353743) (lf 68727731888189)) (node (node (lf 114908697059469) (lf 12885590080) (lf 114908697059469) (lf 114908697059469)) (lf 3557072917) (lf 1794139) (lf 3457321)) (node (node (lf 2214797335) (lf 17047576702) (lf 2214797335) (lf 2214797335)) (lf 106115691307167) (lf 12986944728738332016672) (lf 3408225)) (node (lf 18143888220177) (lf 99135754527527676485877828) (lf 68726792429613) (lf 9664692240))) (node (node (node (lf 13221666949) (lf 1335420) (lf 13221666949) (lf 13221666949)) (lf 12684992677) (lf 5839167571) (lf 141304358756543)) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (lf 4362526745) (lf 68725718556749) (lf 3211577)) (node (lf 1269787) (lf 35738356260897) (lf 13060772240729089523746) (lf 3342701)) (node (lf 106113677910161) (lf 12175328519692063703106) (lf 62129856913489) (lf 10201366552))) (node (node (node (lf 40133852274697) (lf 11275305000) (lf 40133852274697) (lf 40133852274697)) (lf 62125695688745) (lf 103367511405016791359471638) (lf 3187075)) (node (node (lf 47832447000599) (lf 131954818023496) (lf 47832447000599) (lf 47832447000599)) (lf 68723570860085) (lf 69825364451415) (lf 3227975)) (node (lf 85837127663781805736230924) (lf 581699) (lf 15973810374) (lf 3449251)) (node (lf 417827) (lf 14832771277) (lf 9445818464107210014928) (lf 10469670940))) (node (node (node (lf 110512261243017) (lf 105565330604086) (lf 110512261243017) (lf 110512261243017)) (lf 106114751766673) (lf 53332287348761) (lf 3178773)) (node (node (lf 100615985488019) (lf 14362312790) (lf 100615985488019) (lf 100615985488019)) (lf 69823350956091) (lf 140202699612319) (lf 3424597)) (node (lf 105014031999119) (lf 47833655336967) (lf 16175145161) (lf 3539327)) (node (lf 11342766215) (lf 13893165199) (lf 13651140118577370775602) (lf 10603888670)))) (node (node (node (node (lf 1335443) (lf 1335380) (lf 1335443) (lf 1335443)) (lf 1417379) (lf 114912724066449) (lf 14020088513050138345532)) (node (node (lf 97316510998665) (lf 12885778496) (lf 97316510998665) (lf 97316510998665)) (lf 34638307680279) (lf 14967070875) (lf 3244331)) (node (lf 84122774184073) (lf 140200551866551) (lf 123710025179297) (lf 3514795)) (node (lf 53330676293661) (lf 99135754527527676485877768) (lf 69826572574799) (lf 10200834072))) (node (node (node (lf 79187223900077411688054791) (lf 100066832859176) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7449468943) (lf 48933972254741) (lf 140754602934462)) (node (node (lf 46732801155093) (lf 1925315) (lf 46732801155093) (lf 46732801155093)) (lf 3557105689) (lf 123160135155916) (lf 3522875)) (node (lf 10404224882845128286226) (lf 106115691421873) (lf 55531981545509) (lf 3309935)) (node (lf 106113677893785) (lf 1925325) (lf 13577312605488510992432) (lf 10201563160))) (node (node (node (lf 92919001325703) (lf 548916) (lf 92919001325703) (lf 92919001325703)) (lf 35737416572945) (lf 122610110881943) (lf 3252619)) (node (node (lf 47832447049751) (lf 15033172052) (lf 47832447049751) (lf 47832447049751)) (lf 68723839311925) (lf 105785658223678075989245982) (lf 3424585)) (node (lf 8117414157133615939732) (lf 1630403) (lf 15973531814) (lf 3391869)) (node (lf 1351717) (lf 6376005711) (lf 9445818464106941382832) (lf 131951865233436))) (node (node (node (lf 86321394720901) (lf 12214501430) (lf 86321394720901) (lf 86321394720901)) (lf 132504104607913) (lf 53332287234073) (lf 3408153)) (node (node (lf 118208171532423) (lf 15772418144) (lf 118208171532423) (lf 118208171532423)) (lf 69823350956063) (lf 140202699514015) (lf 3359063)) (node (lf 8191210140627843104910) (lf 118210990497927) (lf 893035) (lf 9663963152)) (node (lf 1384489) (lf 53331750412361) (lf 2105577) (lf 131951999451166)))) (node (node (node (node (lf 4630683653) (lf 15033720928) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 132506252353737) (lf 14093884496544902529118)) (node (node (lf 7674638256168252850316) (lf 139650862661696) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12752183446) (lf 68725987057755) (lf 3424565)) (node (lf 119307280507017) (lf 140200551833759) (lf 141302345474257) (lf 3375461)) (node (lf 87045020344130017658339344) (lf 128106595147913) (lf 16175194319) (lf 100065759117336))) (node (node (node (lf 11208351879) (lf 109962437656616) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 12544200349672429731860) (lf 17249067201)) (node (node (lf 86321931657363) (lf 1597564) (lf 86321931657363) (lf 86321931657363)) (lf 94905178124558541550665754) (lf 1826911) (lf 3375425)) (node (lf 102815008792731) (lf 141300197630113) (lf 13134568226422340206628) (lf 3441009)) (node (lf 123708011454621) (lf 1794243) (lf 13577312604388730732592) (lf 10940022812))) (node (node (node (lf 92918464454789) (lf 14362001460) (lf 92918464454789) (lf 92918464454789)) (lf 106114751783081) (lf 122060287959190) (lf 3416479)) (node (node (lf 100615582834835) (lf 16107044948) (lf 100615582834835) (lf 100615582834835)) (lf 68723570810909) (lf 123710025162959) (lf 3244363)) (node (lf 1302559) (lf 55531042054213) (lf 57731139051561) (lf 3506557)) (node (lf 55528894275589) (lf 7449731087) (lf 974931) (lf 10940039198))) (node (node (node (lf 95118293049477) (lf 12214689846) (lf 95118293049477) (lf 95118293049477)) (lf 8855301943827497320592) (lf 14564384969) (lf 3293467)) (node (node (lf 7895918115861830975622) (lf 1925220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 69823216607263) (lf 1843297) (lf 3490135)) (node (lf 18144022470681) (lf 7896134315035445444742) (lf 1958123) (lf 100065222246416)) (node (lf 3288670217) (lf 62128917192781) (lf 17181769944) (lf 11275624488))))) (node (node (node (node (node (lf 1106053) (lf 12885426211) (lf 1106053) (lf 1106053)) (lf 792726454291169416) (lf 101553901283135817486237712) (lf 8523833403)) (node (node (lf 96217938927759) (lf 12885450816) (lf 96217938927759) (lf 96217938927759)) (lf 33538661834773) (lf 15101272217) (lf 3522847)) (node (node (lf 1253401) (lf 16108052592) (lf 1253401) (lf 1253401)) (lf 106115691372719) (lf 106389051217826615441096736) (lf 3211615)) (node (lf 35736342749201) (lf 57729796874309) (lf 68727060930637) (lf 117657408552976))) (node (node (node (lf 10000375941) (lf 16107044899) (lf 10000375941) (lf 10000375941)) (lf 12685025453) (lf 8265082710607389065360) (lf 115457101795695841518534718)) (node (node (lf 10134659219) (lf 14362001475) (lf 10134659219) (lf 10134659219)) (lf 3691421737) (lf 53332555767837) (lf 3408183)) (node (lf 972861642219094152) (lf 9371810785588483047582) (lf 9445746397716005191840) (lf 3539301)) (node (lf 88521357598865) (lf 8560262138234951729288) (lf 1974385) (lf 10201235480))) (node (node (node (lf 40134925950983) (lf 11275165736) (lf 40134925950983) (lf 40134925950983)) (lf 16040583343) (lf 103367511432038939215151174) (lf 17248821441)) (node (node (lf 47830433718291) (lf 123158724870216) (lf 47830433718291) (lf 47830433718291)) (lf 1548349) (lf 53332690001951) (lf 3178821)) (node (lf 33537051025429) (lf 1153027620096835744) (lf 16040927399) (lf 3391859)) (node (lf 1335331) (lf 7315529805) (lf 132507191877809) (lf 10469531676))) (node (node (node (lf 92919001391241) (lf 16107044916) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766697) (lf 48934106603593) (lf 3383707)) (node (node (lf 100615582834823) (lf 14362173526) (lf 100615582834823) (lf 100615582834823)) (lf 105565801365676) (lf 140202833862815) (lf 3293521)) (node (lf 105014166282391) (lf 112163408068740) (lf 1908937) (lf 3441023)) (node (lf 11745435815) (lf 14027448463) (lf 811091) (lf 10603749406)))) (node (node (node (node (lf 1204359) (lf 13422362659) (lf 1204359) (lf 1204359)) (lf 1044931881915941000) (lf 123709085573265) (lf 1711436586065690716)) (node (node (lf 97316511015049) (lf 117660629778496) (lf 97316511015049) (lf 97316511015049)) (lf 11363464594523139899412) (lf 104576584825608357357961242) (lf 3522857)) (node (node (lf 2214797333) (lf 16107143280) (lf 2214797333) (lf 2214797333)) (lf 140200686117039) (lf 12986944727638820388896) (lf 3440993)) (node (lf 53328528777241) (lf 99135164195684672269221896) (lf 110016382146554406048989228) (lf 139647641436176))) (node (node (node (lf 13221798021) (lf 17046683683) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 6107603027) (lf 140203773386943)) (node (node (lf 46732801122323) (lf 819267) (lf 46732801122323) (lf 46732801122323)) (lf 3691323417) (lf 68725718556701) (lf 3227961)) (node (lf 17044376608787) (lf 4362592305) (lf 57731139264549) (lf 3211631)) (node (lf 123705863954577) (lf 1695949) (lf 62129722695761) (lf 10201423896))) (node (node (node (lf 40134926016521) (lf 139649252048936) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446959) (lf 103367511432038939215052822) (lf 3195139)) (node (node (lf 47830836371475) (lf 13422788680) (lf 47830836371475) (lf 47830836371475)) (lf 68723570860061) (lf 69825364418639) (lf 3342663)) (node (lf 121508719730837) (lf 680003) (lf 15973810342) (lf 3187075)) (node (lf 811043) (lf 15906513101) (lf 9445818464107210014896) (lf 117658213859356))) (node (node (node (lf 7379454313395251101828) (lf 12214362166) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607917) (lf 53332287332425) (lf 3227925)) (node (node (lf 118208171532435) (lf 139652339056726) (lf 118208171532435) (lf 118208171532435)) (lf 35738356211743) (lf 140202699579599) (lf 3473749)) (node (lf 7010483411371519295630) (lf 12027628456416746422278) (lf 16175145129) (lf 83572547584016)) (node (lf 12282355879) (lf 16040845519) (lf 8523800663) (lf 117658348077086)))) (node (node (node (node (lf 1597587) (lf 14362001443) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 132506252353741) (lf 1711436585126035516)) (node (node (lf 114910844559497) (lf 15772155968) (lf 114910844559497) (lf 114910844559497)) (lf 93696104730988573316399126) (lf 122060556427418) (lf 3260715)) (node (lf 119307280507029) (lf 140200551866527) (lf 141302345490641) (lf 3539297)) (node (lf 53328528744465) (lf 99135754527527676485861384) (lf 69826572574767) (lf 10939990040))) (node (node (node (lf 10134560903) (lf 105564391079976) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 51132995510293) (lf 140203706269886)) (node (node (lf 46732801187861) (lf 16107044931) (lf 46732801187861) (lf 46732801187861)) (lf 4362412057) (lf 123160135155868) (lf 3178813)) (node (lf 10404368998033204142098) (lf 141300197744817) (lf 59930430971973) (lf 3342703)) (node (lf 123705863938201) (lf 1695939) (lf 111225344864161882050265136) (lf 139648178307096))) (node (node (node (lf 110511187370119) (lf 1597492) (lf 110511187370119) (lf 110511187370119)) (lf 62126769446953) (lf 119311441649815) (lf 3293443)) (node (node (lf 47832446984199) (lf 819284) (lf 47832446984199) (lf 47832446984199)) (lf 68723839311917) (lf 123710025195735) (lf 3457353)) (node (lf 8117414157133615939724) (lf 1613893) (lf 1908841) (lf 3416479)) (node (lf 55528894308389) (lf 7449747535) (lf 9445818463007429755056) (lf 10469998620))) (node (node (node (lf 95117487743109) (lf 117659958689846) (lf 95117487743109) (lf 95117487743109)) (lf 132503030800529) (lf 123709622509769) (lf 3522841)) (node (node (lf 118209782210711) (lf 131956428636256) (lf 118209782210711) (lf 118209782210711)) (lf 69823216705567) (lf 9371954918371161194702) (lf 3408215)) (node (lf 8191210140627843072142) (lf 13490512007) (lf 909419) (lf 10939924496)) (node (lf 3288670245) (lf 62127843434569) (lf 2105561) (lf 10604216350)))) (node (node (node (node (lf 9463472261) (lf 819235) (lf 9463472261) (lf 9463472261)) (lf 1053944579064430754) (lf 123709085524113) (lf 14093884496544902529086)) (node (node (lf 7674638256168252850312) (lf 13422362691) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282282134) (lf 53332555816989) (lf 3473717)) (node (lf 119307280490633) (lf 140200551768223) (lf 123709622460577) (lf 3391845)) (node (lf 88521357631641) (lf 119311039013001) (lf 16175194287) (lf 105563317338136))) (node (node (node (lf 11208417415) (lf 11274977320) (lf 11208417415) (lf 11208417415)) (lf 12819226791) (lf 12544182333624451366932) (lf 141304358904001)) (node (node (lf 86321931657349) (lf 17046683715) (lf 86321931657349) (lf 86321931657349)) (lf 12819341499) (lf 53332690034775) (lf 3408193)) (node (lf 120407194837147) (lf 869299194305052832) (lf 13134550210374361710628) (lf 3457393)) (node (lf 106113677861009) (lf 1925339) (lf 132507192074449) (lf 92369446043676))) (node (node (node (lf 110510650499205) (lf 15033172020) (lf 110510650499205) (lf 110510650499205)) (lf 132503030849705) (lf 118761685827734) (lf 3449251)) (node (node (lf 118207768879251) (lf 1015892) (lf 118207768879251) (lf 118207768879251)) (lf 68723570745373) (lf 140202833862871) (lf 3260747)) (node (lf 34636831121431) (lf 46734143692805) (lf 62129453998121) (lf 3539325)) (node (lf 95119098552453) (lf 100949364644900102929432590) (lf 974899) (lf 92369580261406))) (node (node (node (lf 1171471) (lf 15772074038) (lf 1171471) (lf 1171471)) (lf 3691421747) (lf 119311441666201) (lf 3440925)) (node (node (lf 7896026205551489900690) (lf 16107044964) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 96111964126363120197550110) (lf 53332690051153) (lf 3539287)) (node (lf 18144022470673) (lf 1646665) (lf 1941613) (lf 105562780467216)) (node (lf 7046832169) (lf 62128917192777) (lf 8523849851) (lf 426019))))) (node (node (node (node (node (lf 1204357) (lf 12886237248) (lf 1204357) (lf 1204357)) (lf 1044931881915957412) (lf 123709085573321) (lf 68727732019293)) (node (node (lf 927837190414786694) (lf 13087801408) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094074917) (lf 14564270233) (lf 3326241)) (node (node (lf 18143619768341) (lf 1015915) (lf 18143619768341) (lf 18143619768341)) (lf 106115691372703) (lf 12986944728738600517664) (lf 3318163)) (node (lf 53328528793617) (lf 44535120437257) (lf 68727060930605) (lf 9664495632))) (node (node (node (lf 11074117765) (lf 16107462768) (lf 11074117765) (lf 11074117765)) (lf 11879686285) (lf 8855378520966094717072) (lf 141304358887647)) (node (node (lf 10403094675) (lf 14362894422) (lf 10403094675) (lf 10403094675)) (lf 3691421721) (lf 68725987057741) (lf 3506487)) (node (lf 972865490711134344) (lf 9371806279240076607646) (lf 9445746397715736690848) (lf 3178861)) (node (lf 106113677910169) (lf 8560262142083443769480) (lf 62129856946281) (lf 117657945423896))) (node (node (node (lf 40133315338245) (lf 15771959336) (lf 40133315338245) (lf 40133315338245)) (lf 16040452239) (lf 103366625961301253300994070) (lf 1157564758318907584)) (node (node (lf 47830836387863) (lf 13422592072) (lf 47830836387863) (lf 47830836387863)) (lf 35738222026805) (lf 69825498701903) (lf 3227973)) (node (lf 33537319477269) (lf 1597507) (lf 15637995687) (lf 3506547)) (node (lf 303139) (lf 7315497029) (lf 141303419314385) (lf 13087506460))) (node (node (node (lf 110511187435657) (lf 1015860) (lf 110511187435657) (lf 110511187435657)) (lf 97318390276241) (lf 48934106603545) (lf 3457287)) (node (node (lf 118207768879239) (lf 15772336214) (lf 118207768879239) (lf 118207768879239)) (lf 103916332482716) (lf 140202699612375) (lf 3375445)) (node (lf 122608365609119) (lf 1630279) (lf 1908905) (lf 3473791)) (node (lf 100616656707719) (lf 14966972615) (lf 811059) (lf 13087522846)))) (node (node (node (node (lf 1335431) (lf 13423108168) (lf 1335431) (lf 1335431)) (lf 10994736881380318609442) (lf 123709085556937) (lf 1711436586065690684)) (node (node (lf 114908697059465) (lf 123158187999296) (lf 114908697059465) (lf 114908697059465)) (lf 1499191) (lf 14967087323) (lf 3162411)) (node (node (lf 2214797321) (lf 139654083887216) (lf 2214797321) (lf 2214797321)) (lf 140200686117023) (lf 141302345490653) (lf 3473761)) (node (lf 35736342732817) (lf 99135754491495030974873608) (lf 130307833036972) (lf 85772107743256))) (node (node (node (lf 4764803079) (lf 17046986878) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 5704933395) (lf 140754603065566)) (node (node (lf 46731190542357) (lf 1597540) (lf 46731190542357) (lf 46731190542357)) (lf 4362510377) (lf 123709890977949) (lf 3309881)) (node (lf 32437673631771) (lf 4362592289) (lf 59930162520133) (lf 3244399)) (node (lf 123708011454623) (lf 1679555) (lf 62129722499121) (lf 15771828248))) (node (node (node (lf 40134926082057) (lf 12214255668) (lf 40134926082057) (lf 40134926082057)) (lf 62125695672361) (lf 103367511432038389123694614) (lf 3219847)) (node (node (lf 47832446984211) (lf 139651399532616) (lf 47832446984211) (lf 47832446984211)) (lf 35738221977645) (lf 69825364418591) (lf 3375433)) (node (lf 6936696433977169445004) (lf 811075) (lf 15570878630) (lf 3219847)) (node (lf 1351843) (lf 1695823) (lf 8892402629997261095088) (lf 123155772080156))) (node (node (node (lf 1155085) (lf 13087719478) (lf 1155085) (lf 1155085)) (lf 132503030833297) (lf 53332287332377) (lf 3211543)) (node (node (lf 118209782145171) (lf 15033204832) (lf 118209782145171) (lf 118209782145171)) (lf 69823350956087) (lf 122609976598687) (lf 3490133)) (node (lf 8191075032088930599054) (lf 13893181639) (lf 132506789159081) (lf 85771570872336)) (node (lf 12282290311) (lf 16040714383) (lf 8523800631) (lf 123155906297886)))) (node (node (node (node (lf 873787397950718084) (lf 14362632278) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433763) (lf 123709085556881) (lf 2089087)) (node (node (lf 6493974569610265067656) (lf 131954281152576) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 105015642742935) (lf 1810525) (lf 3309867)) (node (lf 88520954929289) (lf 105015642808479) (lf 141302345490593) (lf 3228003)) (node (lf 53330676293657) (lf 119311039013063) (lf 13503521126143666798638) (lf 92369177608216))) (node (node (node (lf 11208302727) (lf 11274838056) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 12544200349672429731908) (lf 17249067249)) (node (node (lf 46732801122309) (lf 16107724912) (lf 46732801122309) (lf 46732801122309)) (lf 1405158271735889944) (lf 121510666272924) (lf 3211583)) (node (lf 10404369013426366930962) (lf 141300197744801) (lf 59930430971941) (lf 3375473)) (node (lf 106113677893777) (lf 1794255) (lf 13577312605488510795824) (lf 86871887822876))) (node (node (node (lf 110512261111943) (lf 13422362676) (lf 110512261111943) (lf 110512261111943)) (lf 62125695639569) (lf 122609976533143) (lf 3326211)) (node (node (lf 84022336846697872777953286) (lf 876628) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 68723839311901) (lf 140202833862875) (lf 3490121)) (node (lf 8117414155484147122316) (lf 46734412161093) (lf 62129454227529) (lf 3441021)) (node (lf 55528088969221) (lf 7449731143) (lf 1007735) (lf 139648446742556))) (node (node (node (lf 95118293082253) (lf 123157516910646) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607889) (lf 15101272279) (lf 3195163)) (node (node (lf 118209782145159) (lf 15033401440) (lf 118209782145159) (lf 118209782145159)) (lf 69823216672815) (lf 9371954918371161129118) (lf 3424599)) (node (lf 8191210140077751713934) (lf 14430101703) (lf 876643) (lf 92368640737296)) (node (lf 26940786647049) (lf 62128917192783) (lf 1908953) (lf 139648580960286)))) (node (node (node (node (lf 10000343173) (lf 1335396) (lf 10000343173) (lf 10000343173)) (lf 1417261) (lf 132505178546321) (lf 14093884496544902398014)) (node (node (lf 7674638256168252833928) (lf 13423370312) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104465886920854) (lf 68725718605909) (lf 3506485)) (node (lf 720660063086346376) (lf 9371810785588751548590) (lf 141302345375905) (lf 3424613)) (node (lf 88521357631633) (lf 128107132035209) (lf 17114718415) (lf 10201096216))) (node (node (node (lf 13355901063) (lf 117659019165736) (lf 13355901063) (lf 13355901063)) (lf 11745419407) (lf 12544200348022960848916) (lf 141304358772929)) (node (node (lf 83572884127876) (lf 17047249022) (lf 83572884127876) (lf 83572884127876)) (lf 12685107355) (lf 69825498701915) (lf 3506497)) (node (lf 981886983818403986) (lf 1153027620231151792) (lf 13134568224772871192612) (lf 3482023)) (node (lf 123705863905425) (lf 1053962173398220994) (lf 132507192074417) (lf 10469408796))) (node (node (node (lf 92919001325701) (lf 819252) (lf 92919001325701) (lf 92919001325701)) (lf 106114751783057) (lf 122060220711062) (lf 3482023)) (node (node (lf 87421443301511) (lf 17046683732) (lf 87421443301511) (lf 87421443301511)) (lf 95507501207548606221221916) (lf 123710025162911) (lf 3293515)) (node (lf 86441664234464075638292494) (lf 55531042086981) (lf 1974505) (lf 3359103)) (node (lf 94569074278532) (lf 14027448519) (lf 1007715) (lf 10603626526))) (node (node (node (lf 17043571204103) (lf 131953610063926) (lf 17043571204103) (lf 17043571204103)) (lf 3959857203) (lf 14564384921) (lf 3490077)) (node (node (lf 7896026202252887867526) (lf 1015908) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115691405495) (lf 53332690018385) (lf 3359067)) (node (lf 35736342749213) (lf 57729259987013) (lf 68727060930661) (lf 13087408144)) (node (lf 89464347790445215167578120) (lf 53331750363153) (lf 8389615707) (lf 1335348))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244e06780d50005 0x24560288059002d 0xbe448bc5fd0c3d 0x10ac22449198bde) (w 0x8ac116814e9237 0x18342f08436923b 0x197432f87570dda 0x155c2a0871f0e42)) (q (w 0x87248fc57f06b6 0x187a490c303061a 0xe8a491c5db0bc2 0x18400b43a38ad2) (w 0x1d5438e492580aa 0x11342ed8446924f 0x1136262846b088f 0x1b3c494c7610de5))) (q (q (w 0x24b626489189257 0x1c2c497c7550ea5 0x141c499c60d1263 0x91e1238086926b) (w 0x5440ac82bf0281 0x17742f48448926f 0x138426b83be9273 0x10ac232843a89af)) (q (w 0x24f6071845a9277 0x1d4449fc7610ebd 0x250e308861f1283 0x25162fe85ed099e) (w 0x251e06c80df002d 0x24bc39c494980e6 0x25362d8860d1297 0x2262226c0c70899)))) (q (q (q (w 0x49a4a7c8f70c8a 0xc2c10e49518352 0x69c093430b8602 0x255624388c092a7) (w 0x121446249578f4a 0x12043d44959890e 0x1b9a4adc9590f46 0x257e379895d8ec2)) (q (w 0x22624b0c7550d79 0x259648889638c76 0x1fba4b3c74f0db1 0x49c4b4c1c1034e) (w 0x25b6187816c92d7 0x1d7c4b7c7610e11 0x25ce4af843c92e3 0x1d0e33287430bd5))) (q (q (w 0x223a4bac74b0d35 0x6a43f1496b92d6 0x25ae093896b0382 0xa7a4bbc30f0c65) (w 0x15c42fd49798636 0x25f62f2853c92f7 0x1ba24bfc31b0535 0x260e38589818eaa)) (q (w 0x10ac23185050872 0x26164bf87b48873 0x14144b7c96f0de5 0x26264b78444930f) (w 0xdc44c5c1e90a9d 0x263e3898710931b 0x26143cd49918a12 0x226c4bf886a930b))))) (q (q (q (q (w 0x26561b8845c9327 0x116a4cbc74b0dd5 0x178430d499989be 0x25b24cec4451337) (w 0x120c447496d834e 0x120c47c499f9112 0xc6c3cd49a1919e 0x2696177861e9347)) (q (w 0x49c4a9819d0f85 0x26a60d987b6934f 0x17ea06bc66f01ad 0x6743ef466f8ad6) (w 0x26b6132821c9357 0x5ba4d7c48710ad 0x106c29449b1833a 0x1f2424187ce8837))) (q (q (w 0x26d63b087369367 0x1ce24dbc2730b99 0x1c2428549b98eaa 0x1a5c38386de9377) (w 0xa724dec20f0756 0xf6c4ce49bf83ce 0xc3c1a143d987b2 0x196434c499d834e)) (q (w 0x27063708699841e 0x1f2c44581b3024d 0x271606987c09387 0x271e18381e7053d) (w 0x24624e4c4f11279 0xe9a4e5c50912e2 0x8721e4c3a50792 0x1c4c34f49cd8446)))) (q (q (q (w 0x11fc46149cf8dde 0x1cfc37649d1890e 0x14f421e89d38e42 0x275e4c1850c93ab) (w 0x10fa4ecc3130439 0x11024edc28d0bd2 0x1c4c37749dd93ae 0x21740e0885093bf)) (q (w 0x278e139820c93c3 0x27960da81b3111d 0x279e0da819d0fdd 0x27a60e781d10411) (w 0x5b24f5c6030c3d 0x15bc41349ed814e 0x1a5c10749ef93d2 0x27ce25884d693e3))) (q (q (w 0x149a4fac4970a51 0x1d7a4fbc1a909ca 0x27e630e89b5936a 0x27ee2b481eb0415) (w 0x5a4fec2730685 0x5a4ffc0e701ba 0x3743edc7db0fce 0x1fb23f3c0e301ce)) (q (w 0x1f9c40b88a7128e 0x2806254814a8fcf 0x280e0e8829d1005 0x281607280db002d) (w 0x281e2b782730415 0x282645f8a051105 0x282e1bb836f1185 0x1d5a4bac9750ead)))))) (q (q (q (q (q (w 0x12a43084a0d8e96 0x284616d88ea941f 0x11bc460837111a1 0x18dc4764a1388e6) (w 0x18542fe857f11d2 0x7a441f4a158c22 0x285e15182af10ea 0x186450cc1910a11)) (q (w 0x92413885b70f0a 0xea410687cd07e2 0xa540158029017a 0x69c06189470252) (w 0x17bc49687ed12a6 0x1ac0f4887504fa 0xea250dc1e103a2 0x16ec0ff83f10086))) (q (q (w 0xa5c0338126943b 0x92412b833d0f0a 0x1f3443a81b3143a 0xa341628a11054a) (w 0x15042f383550866 0x20fc0ea85590a76 0x1ce434d871f1436 0x1a8c3af86890e16)) (q (w 0x1d5c332865b0cba 0x15fc30687510ea6 0x190c47688e90bfa 0x17ec50b888d0c76) (w 0x216c46888e30946 0xd4c1b887a711d6 0x284c230854703c2 0x230c23688d08867)))) (q (q (q (w 0x233423688dc8d47 0x215c23688589423 0x287e4a0860e942f 0x28863da86370f61) (w 0x288e438846d10e5 0x28963d1846d0f49 0x236a513c2af142d 0x222c46a86430afe)) (q (w 0x28a6308860f0946 0x28ae05e80bb002d 0x18ec46f4a2d8246 0x18ec4674a2f9116) (w 0x28c6517846d1112 0x19fc0c082db0295 0x2ec330806f0f92 0x5c036875b0136))) (q (q (w 0x2ac00f860d0846 0x48c093857f0762 0x232c04487e909ee 0x190c1838337066a) (w 0x11b425188c71112 0x142233fc46109f6 0x1f2c0c084a91266 0x15fc00f80170176)) (q (w 0x1fac091812707fa 0x190c183833711b6 0x19fc44588c111aa 0x7b414d845b0976) (w 0x17f41528a2301d2 0x11840e88a11142e 0x2894518861703e6 0xddc0208353144e))))) (q (q (q (q (w 0x19fe50984330d46 0x289e41d846d1079 0x27b24b0c9610ea5 0x187c043801705d2) (w 0x49c25d806500be 0x38c0d3845b0246 0x1d7c49687e913db 0x15fc30687510cca)) (q (w 0x17bc2fe86431196 0x231c1518a311112 0x28ce230846d0946 0x17bc49689ed0fd5) (w 0xb2c4de49ed8bfa 0x164c253849b05b2 0x16c4306860f0b2a 0x1d7c33287370ea2))) (q (q (w 0xff42bf855713da 0x222c2fe864311b6 0x228440884611462 0x235415188c111ae) (w 0x7a40f28a231466 0x28945088a17144e 0x1040e883530cfe 0x284c21986a306ee)) (q (w 0x10ce23085470bf6 0x5a33fc4610bf5 0x6cc09480a5017a 0x1a8e16d87cb1386) (w 0xfc42548a190f05 0x8341d487cb04e2 0x4a4014802b017a 0x1fac0d38953128e)))) (q (q (q (w 0x196c3af870b125a 0x1ac3a887530cca 0x27b4351860e93db 0x130c03588db0afe) (w 0x28bc41e86430bfa 0x21cc15182a51116 0x11a4460846103a2 0x235442c846b0f4a)) (q (w 0x2f409446a388c6 0x36c502892513db 0x48c05d89249427 0x6cc509ca13024e) (w 0xb6c44587cb1433 0x30c2274a3185a6 0xba42f2829b1467 0x1d7c38f89170a76))) (q (q (w 0x1d5c332865d0de6 0x15fc2ac8a290ea2 0x236c2fe85ed0986 0x23541948643145e) (w 0x28de157888a946b 0x20f40ea8a31146a 0x216446a86a303d2 0x11840e8836706a6)) (q (w 0x19fc3d284691182 0x151c219846308d6 0x10cc23188dd0082 0x19fe3a586f68867) (w 0x1d2c36946a38eca 0x194251ac70d1463 0xc3498a398e92 0x28e651c86da9477))))))) (q (q (q (q (q (q (w 0x245c30d82f10b2d 0x1d443064a3d8bfa 0x24cc2814a3f8cca 0x3444c287909267) (w 0x1e7c3c989130006 0x1d4c30849858186 0x24c43084a418cb6 0x1b6a522c50d1487)) (q (w 0x28e41d54a478e92 0x112c25e80cf130a 0x17c43cf87ad088a 0x26162ef853a897b) (w 0x18542fe857f1441 0x130c2224a218c22 0x1ed4524c5ed1473 0x2884169879d0c76))) (q (q (w 0x199432e86f30eae 0xd6c21b86e70dd6 0x1ecc3cc87ab0946 0x1d543684a4b8856) (w 0x293e1c58a4d8dd2 0x1e9421983671495 0x16e02d820c9497 0x187a528c1d50a79)) (q (w 0x13242858a5392e2 0xb0418f4a5585e6 0x195a18fc17502de 0xa8c3ce46578cb2) (w 0x1ec252bc6430cb3 0x1e643d58a570aae 0x179429c4a598f36 0x1ba438e843714b7)))) (q (q (q (w 0x15fc3688a5d8cb6 0x295c1ad87b10716 0xd9c52c87990f56 0x1e6c3d287b30946) (w 0x1ec452b879894b3 0x7a43cd8a5907fa 0x263c2814a598866 0x297e49684c90ed2)) (q (w 0x132432d870b0a0d 0x28843c887530312 0x1ed43cd82d301ea 0x190c31b8a570f3a) (w 0x1eac0ea891f0f62 0x1e5c2fa845b0f32 0x1e9c3d984a314b2 0x292e3d284331496))) (q (q (w 0x111452bc9290ea1 0xb4c2f684c31442 0x190c31b879d0f6a 0x1e6c4bf879094c3) (w 0x141c2f880c30312 0x1e42531c445088e 0x130426284bd1346 0x10dc1af836114c6)) (q (w 0x1974379870b0dd6 0x1d4c3ab86650cb6 0x185c31a8a210ea2 0x13ec3ce864705a6) (w 0x1e643d584a314c2 0x183225ec42b0f66 0x17f422289a394ae 0x18ec3da85ed0986))))) (q (q (q (q (w 0x29843d8857f097a 0x1ecc3cc87ab0946 0x16a430d44bd8856 0x1d443b285030c1a) (w 0x1bdc332865d0e12 0x128c530c4450de6 0x1ecc2f684c30bfa 0x2996215863b0f6a)) (q (w 0x1a9c533c7130df5 0xdc425e87a694d3 0x10cc3d28a4b0f46 0x245a25ec3670a92) (w 0x1d9428386110656 0x199432e87090ea2 0x17b422286f30dee 0x292e25185fd0856))) (q (q (w 0x29ae30882d30f31 0x28c0994a6d8ea2 0xeac216848d0876 0x197433b86d90dd6) (w 0x184439687570c9e 0xfcc0c9832b147a 0x128c2fe85030a0e 0x28e48b82f305d6)) (q (w 0x1c2c32d875314d5 0x13a41df83c10146 0x1ebc48b82f30f22 0x17f425d879f0f5a) (w 0xd6c3d540a38946 0x19743ab8a6a8657 0x176c19584370dd6 0x199437f875f0146)))) (q (q (q (w 0x1e9c1b887a314da 0x1ecc2fe84a31496 0x190c31b879d0f6a 0x10cc1b383530b4a) (w 0x12f41f384bb0f4a 0xcae0ea891e8147 0x29643cc87ab0f2e 0x1ec43d284330f66)) (q (w 0x1c2c531464f8146 0x1d4c332865b0de6 0x1eac1698a210ea2 0x1e743d986470f32) (w 0xdc43d3842b14ca 0x13ec1b3864f0f46 0x12f425d87a50866 0x1eca051c0a30f62))) (q (q (w 0x28e3d280a30946 0x12f625280b50875 0x17aa327c5cb0f61 0x10ec21b82850a5e) (w 0x128c2fe86110c1a 0x1d4437387b30f56 0x196c3a286f30cca 0x10cc2f684450dea)) (q (w 0x1e9421583670986 0x24c428646778f32 0x1e6c0f487968dff 0x14f2498c2a3055e) (w 0x26da510c1d50ab6 0x247c29f87b10afa 0x28843cb828b06b6 0x1c7c22084370bca)))))) (q (q (q (q (q (w 0x151c3ab865d0dd6 0x24c43ce80a30a92 0x1e9c1b887a306b6 0x1e643d584a30cee) (w 0x10cc3d287b50f66 0x296617f8340947b 0x9cc13681f1043a 0x15fc3d885cd046a)) (q (w 0x184430682c50afa 0x10451e87af03a2 0x17f405185490a8e 0x1eac25189310f3a) (w 0x1e943da87b30f32 0xff42be864e947b 0x1d5c286860d07e2 0x1bac32d865d0e16))) (q (q (w 0x28843cb464f8dd2 0x1e6c32d81e90e3a 0xffc2858a5f0e16 0x6dc3c8876d0992) (w 0x2d42f2878f0342 0x5e43278441086e 0xd6c498879d147a 0x1e643d584a30bfa)) (q (w 0x1e9c1b887a30f66 0x15242a387b50cee 0x193e05187a50866 0x18bc33bc4510bf5) (w 0x28f63a886109263 0x10ac531c9310f4d 0x34c187879094cb 0x1a9c15182950f3a)))) (q (q (q (w 0x17c422286fb0cc2 0x1e6c531827d05d2 0x10cc0f0836703d2 0x12ec3cc87a514ca) (w 0x28c327862f0c62 0x1e72531c5470a92 0x1e5c0f88309055e 0x18c43cc823d14c6)) (q (w 0x28c2a4804103a2 0x262428340a38c9e 0x298e08685068c9f 0x199437387090876) (w 0x10ac2f884450de6 0x12ec251836710b6 0x10cc2a3884f0cee 0x22441ad888894cb))) (q (q (w 0x29b64c1850694d7 0x141a33bc5470ced 0x1f84187886b032e 0x1c2c1538875089a) (w 0x1ba4332865b0de6 0x21d2537c4a30dce 0x10ec2158a71854e 0x12ec251836714de)) (q (w 0x10cc53286770166 0x29962f884448cef 0x29be43c857f10fd 0x18c2532c42b14c9) (w 0x19de05185490cee 0x18ba539c3fd0a19 0x10ea33bc5490cee 0x290c2834a758856))))) (q (q (q (q (w 0x174c11485ca94ef 0x212415988648453 0x29ee4b7850694f3 0x1f7a226c183089a) (w 0x216a53ec7dd0566 0x113453fc83f0566 0x12ec228831b14fa 0x7a42fd862f0c62)) (q (w 0x151c1b384a30cee 0x113605184330a92 0x21cc0f482b31079 0x163a228c859054e) (w 0x236a114c5cb0452 0x11421cbc3970ba6 0x183a226c0a3089a 0x1c4c36b46778b0e))) (q (q (w 0x19d633186748daf 0xd141a182e30615 0xb841a04a7d8342 0x2a06132821d0616) (w 0x142a541c1a114fa 0x11440514a858806 0x2a261b88870950f 0x1104215835b10ea)) (q (w 0x26dc5374a8b8876 0x19743ab860d0afa 0x21ac2fe8a8b0dd6 0xa9c158888310f2) (w 0x2192546c4a30166 0x26de2be857f136e 0xd6c42d837110ad 0x2a3e21d84410856)))) (q (q (q (w 0x1efa540c1a11501 0x1f7c54780af1506 0x19743af86eb125a 0x18343a887570cca) (w 0xaac2fe8851136e 0x213c431886910be 0x15242a381d1151a 0x7940f484a30866)) (q (w 0x2a0e1ad8436936f 0x2bc3df4a8d90ae 0x2a4e1f8850c9523 0x110454ac9970ead) (w 0x18442f0843a952f 0x19843ab86ef1533 0x1a6e34d869f0cba 0xa545ca8b10f1))) (q (q (w 0x10ea329c6530ca2 0x240254dc65d0dd6 0xe3254ec8cf06b6 0x21321c6c441149a) (w 0x28c22689b70566 0x7544714a9f950e 0x10ec4af8a389543 0x28a551c42b0bda)) (q (w 0xfc42e54aa58566 0x15fc29b88490716 0x1b443ab860d0afa 0x1ba4375865b0cba) (w 0x14de421835b0882 0xfc43bb81950a19 0x20d42e685cb04ee 0x184430682d30afa)))))))) (q (q (q (q (q (q (q (w 0x196c32e870b0eae 0x110442486e90dd6 0x2cc251835b123e 0xdc441d85371086) (w 0x17f45518aa5107e 0x151c1b380b3153e 0x26dc25184330a92 0x14de051844d150e)) (q (w 0x156c5478a4d0721 0x20c442f804f06b6 0xf342c74a8f86ce 0x2a3a1e6c5cd0ba6) (w 0x2a1c4db84a30866 0x163e29b80a3089a 0x2a4a547c55b0721 0x15fc43285cb021a))) (q (q (w 0x1d4c386860d0afa 0x1b44369865b0cba 0x156c2fe835b0722 0x20c4434885f009e) (w 0x15242a383670b1e 0x2a1c4db84a30866 0x163e29b80a3089a 0x1bcc332870914c5)) (q (w 0x17b42618aa31472 0xdc442d86658856 0x10cc1b3885710d2 0x15fc46549b78946) (w 0x163c4db4a39918e 0x28c2268a870a6e 0x30c25d845a889b 0x163e0278a8e8a6f)))) (q (q (q (w 0x26de42b835b10bd 0x21c2531c6990e69 0x1832543c87906b6 0xd6c4214a8f878e) (w 0x2a1c0f4883b153f 0x2a9e0558440954b 0x1a32554c3ff0ef1 0x198c354468d8cc6)) (q (w 0x20c40f4884e9557 0x2ab615882b50556 0x20c2557c1e50439 0x28a558c5390ab6) (w 0x2ac442f4aad955a 0x1c7c22080b310ae 0x18343ab865d0dd6 0x15fc32188649563))) (q (q (w 0x2122559c85f10a2 0x20d255ac8cb1442 0x2ad432188891442 0x157447e4ab78afe) (w 0x224402786430722 0x1c8455b8843118e 0x1bb432d865f0da2 0x2acc05984410dd2)) (q (w 0x17f41b385e51562 0x212255bc1e906e2 0x210c3218ab98afe 0x2acc1598abb906a) (w 0x1bac32e87570c1a 0x7a42fe8ab7086e 0x2af6174861c956f 0xe4a55fc35b1195))))) (q (q (q (q (w 0x2a92560c3fd0aba 0xa3c55b89b70566 0x2a9625183710866 0x1832331c6630d41) (w 0x1bac537865d0eae 0x19764358a8b0c86 0x197251dca3b041d 0x17f421980b3054e)) (q (w 0x1b441c54a8b8946 0x1d4c2ab83fd0cb6 0x26dc321860d10ca 0x217c55bc8511566) (w 0xd9c5528a8b10ae 0x128c1b885fd0866 0x128c55b88569517 0x113454580a2954b))) (q (q (w 0xac44184a8b955a 0x226a55bc835155b 0x293c2204ac38c6e 0x24042ab83fd06b6) (w 0xe2a527c8cf121e 0x22242ab8ac587fa 0x1104376865f0daa 0x18ec4488a6b112e)) (q (w 0x190c561465f949e 0xac4545865f8cbe 0x28c21983670166 0x2b0e22684a306e2) (w 0x10ea349c693041d 0x176c563c60d152a 0x17843064ac98bae 0x2b2e37387510876)))) (q (q (q (w 0x2b362f185e9158d 0x2b3e41d81e910e1 0x2b4642681e91105 0x23f2569c5df0a71) (w 0x1b6c1d54ad58ab6 0x183449786d095af 0xff42bf835b0716 0x1f4c3e48ad98aae)) (q (w 0x185256dc4a30fa2 0x1784308496192c2 0x196c3748753086e 0x2b7639f873c8cb7) (w 0x143456fc5bb0e1e 0x2b8e11e863495c3 0x155c2868a350715 0x2b9e1fe835b15cb))) (q (q (w 0x21940cb83fd15c9 0x26dc31d863710a2 0x2a2c42b886910be 0xd9c22684a31586) (w 0x2a2e1b880a30866 0x2b0e1ad85570715 0x2444572c6371219 0x13ac09e849495d3)) (q (w 0x2bb61fe8ac295d7 0x213a577c9270da1 0x2bce1588af18556 0x2bcc43582a710a1) (w 0x2bde39f86d495eb 0x562548c0b31521 0x108c04f4af980e6 0x2bf64c0867295f7)))))) (q (q (q (q (q (w 0xa57fc4a1086d 0x23fa324c64b0c92 0x212a325c8cd06b6 0xa9c159888103d2) (w 0x75447f4b0190ce 0x2a2c5804b0390ce 0xc243184a8b8146 0x2c0658080a2960b)) (q (w 0x111a525c4c31495 0x2bf421d4b078186 0x2c2e1aa84369613 0x1d4c50aca1511c5) (w 0x21d4153885a961b 0x2c3c0f48a7e961f 0x21a2545c0a31516 0x18ec587c883054e))) (q (q (w 0xacc4344b1195ea 0x7a431d8b13909a 0x2a2c1b386651622 0x28c580844d0946) (w 0xacc4284b158866 0x2c5455b82b5162f 0x2a2c3328b1103d2 0xd9c580844d0946)) (q (w 0x2922226c0a30866 0x2922332c4c314f6 0x23a44878a7b8856 0x2c0606387e09517) (w 0x8c42cb82eb14c5 0xdea175c61b0c3e 0x16942e9839707be 0xff4474439786a6)))) (q (q (q (w 0x1986330875a9623 0x114258ac0c30535 0x26a051c0a3089a 0x2c44505444d80ee) (w 0x25bc285445186ee 0x5a588c4471417 0x130c4264b19803a 0xc5431a4b1b907e)) (q (w 0x20d258fc21d163b 0x282a590c86b03d2 0x21c443f8a7b07fa 0x2a8a591c4c310e6) (w 0x172c4864b25894a 0xe2c2a083fd0afa 0x1bcc3b086cf0e36 0x2c0c1ad855b14f6))) (q (q (w 0x233442588ff1222 0x17d431788dd11d6 0x2ca6157888c964f 0xabc41e4b2b907e) (w 0x1b3c5614b2d9116 0x1bcc486876107fa 0x259444c8a7b0c86 0x233442588ff055e)) (q (w 0x2c9c2fd88dd11d6 0xd9c1bd83e707be 0x1f52593c04106a6 0x2ac515838d094a) (w 0x49c09183fd0086 0x22643218337121a 0x212c47f82af06b6 0x17ec14d88dd119a))))) (q (q (q (q (w 0x744593847f01d2 0xe36020835306ce 0x2c9e38987230a81 0xe32597c0590131) (w 0x10cc051886703d2 0x1f521c6c5470a92 0x1d8437384bd1432 0x259444c8a7b0de6)) (q (w 0x10ac243835306ce 0x2374475884b055e 0x7441b884870bf6 0x28c0f488670866) (w 0x2621c6c38d0a8e 0x1dec18f80651292 0x2526032809c863f 0x6643f0831f0f81))) (q (q (w 0x2c8c0bc81890326 0xd9c0e882a310ea 0xdec1f583df07ce 0xca430b804106a6) (w 0x28661518882863f 0x10ac25289d70979 0x2204152884a93af 0xd0c54087f49647)) (q (w 0x244c14a82e905f2 0xeac36d87490ca2 0x126425080b71132 0x10dc21e82a30faa) (w 0x1c4c37386a7097a 0x29ec37986fb0ec2 0xf3c1f3862f1222 0x121c466837b06b6)))) (q (q (q (w 0x78459181e50bf6 0x1041a9836703a2 0x28c21985490a8e 0x242448388b91052) (w 0x17c4433827d11fe 0x23ac215838d1102 0x6cc44c4b2391ba 0x1b9c25e82a30faa)) (q (w 0x10ac53d86f30ec2 0x2cce24385fa9663 0x244431783e706f6 0xd9c4758b231662) (w 0x15242a3804106a6 0x220443380a30866 0x17ea591c8dd071a 0x151c5918b3588fe))) (q (q (w 0x38c3fa4b238146 0x2cde25d84c908b6 0x243432182a31131 0x5e40944b3987fa) (w 0x48c02f89fe9677 0x12943ea8a2b0252 0x1c34285850302f2 0x243456186d30e96)) (q (w 0x226442586431672 0x74459b82a3054a 0x2204020835306ce 0x23342fa88dd11fe) (w 0x2cdc1518964966f 0x2204051843306e2 0x2cde5918867071a 0x2ce644082a312c5))))))) (q (q (q (q (q (q (w 0x212c3fa805f128d 0x30c14a82a505f2 0x1f5451581230252 0x1c4c37386a7097a) (w 0x2cc437986fb0ec2 0x10ac59c891114f6 0x17d459b88eb0be2 0x220446e827d1646)) (q (w 0x7440f08867071a 0x10cc020835306ce 0x1ac467438d8146 0x184430a85fd1576) (w 0x10ec21b828906b6 0x48a353c7510dce 0x1ac0d38a4f0156 0x226c42687f70c86))) (q (q (w 0x112c53d80c301a6 0x17d435387610de6 0xa8c21585f10946 0x254c3fb46a7854a) (w 0x29ec06180d31136 0x2c8e21585f10896 0x2cc644d8643121d 0x184430a85fd0afe)) (q (w 0x1d44373843b0512 0x1a9c59186f30ec2 0x10ac25185f50546 0x28ac0ce81228d4f) (w 0x1d843a88a289647 0x29ec55186f30512 0xa8c35389010bfa 0x230a353c4a306ce)))) (q (q (q (w 0x1ce43b18a1b15da 0x1d5435286d10e16 0x23a42bf860d0ea6 0xa94446883f0c86) (w 0x151c1a983670546 0x128c2fa80a30866 0x23b41c685fd11c6 0xe3405184330d4e)) (q (w 0x1bcc2548a3e8d4f 0x30c51584470f96 0x5ba50dc1270252 0xf9c1f58123014e) (w 0x17c1bd8017128e 0xd9c0d38a1b00d6 0xa5250dc8d106a6 0xbe4069876b1556))) (q (q (w 0x15fc50d87eb1232 0x222c41e864311b6 0x17f426182a3054a 0x234446f88d50be2) (w 0x1040e881e10d4e 0x17d41c680a30866 0x10c1c946a784fa 0x30c2ab83fd1386)) (q (w 0x28a414a88db05b6 0x1d4436786a90c86 0xa8c3b086c31116 0x246417c875f0ed6) (w 0x235413e85f50992 0xe4a4e1c5ef0bfa 0x10c368855707fa 0x190c4a9875511b6))))) (q (q (q (q (w 0xa8c514888b0ea6 0x38c59187cb05b6 0x23042fe89c30fd6 0x7440f088df11aa) (w 0x17d4020835306ce 0x21c03281f08727 0x187c174816d047e 0x17bc05387550ec6)) (q (w 0x28a432f80170ea6 0x48c16d80b5003e 0x190c0d3895315b6 0x2c8c25183670652) (w 0x7441a980410bea 0x2d454b8a289387 0x128c53587c305b6 0x2c8c4e182a31437))) (q (q (w 0x7441a980410bea 0x2d4151865e9387 0x12ec4e185fd0fae 0x744071845b1646) (w 0x17d4020835306ce 0x243a4e1c3930946 0xa8c44d864315da 0x10dc37487550da2)) (q (w 0x17f448088cf06b6 0x213251fc4a30bc2 0x754094878d00ca 0x2b9c48f81b3030e) (w 0x2ac05a890f15b6 0x233c44d865f0c86 0x128c2fa89010fee 0x194515876e966f)))) (q (q (q (w 0x61c06181270246 0xa5416d8abb02f2 0x1aa4514860d0a0e 0x1d8436187510e12) (w 0xbe43af876b054a 0x7440f084c9125a 0x9f42fa804106a6 0x2b643f946a98bde)) (q (w 0x1fc43f487e30c86 0x28fc2518b370d52 0xe4c4e182a306ce 0x10cc353837106ee) (w 0x29da1c9c38d0146 0x2a22353c2d30312 0x29ec281887507fa 0x1d4c3aa86f50e16))) (q (q (w 0x190c537887f0c1a 0xd9c26486a710d6 0x29ea354c5fd0946 0x1d4c43a87550dea) (w 0x29bc091860d01c6 0x197432181a70156 0x128c2fa836710d6 0x110232ec5fd10e6)) (q (w 0x2c8c37587c1016a 0xdc4071874b150e 0x292c30888750eae 0x1aa43f0865d05a6) (w 0x21cc44184a30bfa 0xd4c1b381d10726 0xe3405184330082 0x2ac21d43938bea)))))) (q (q (q (q (q (w 0x12ec0b389230246 0x116c595416785d2 0x1d2c3b186eb02ce 0x18443a987570eaa) (w 0x59e16984a31496 0x59c32ec2af1099 0x2c944464167965a 0x1f0c50d80b506e2)) (q (w 0xd9c0b3888b1326 0x59e1a985f51646 0x59c2fe865d1135 0xa3c070829b060e) (w 0x14ec4e9843a82cf 0x48c2bf85590156 0x226c3218337121e 0x17d42ef85e1055e))) (q (q (w 0x24040ea88df0946 0x1aa634d828c8cbb 0x2ac3eb8acd05b6 0x243c0918a130afe) (w 0x2cdc44d8643066e 0x24042fa835306ce 0x23b24c9c8df0946 0x1a9c25d84c508b6)) (q (w 0x17d414d865d1326 0x75446f84a30fee 0x284c467465d9202 0x141c3eb835b02f2) (w 0x1b9c38484bd086e 0x131422386f30ec2 0x30c07488ed0856 0x1fdc42684a30cba)))) (q (q (q (w 0xd4c1b3890111be 0xd6c510465d8bea 0x163420281cd1022 0x1a4439486e5041e) (w 0x1cb4399874f0e0e 0xbec1ea85a90b2e 0xf1411082cb030e 0x140c30f861b0ae6)) (q (w 0x1d9430686110a0e 0x1d2c3a887090e36 0x111c37986f70ec2 0xf1626485fd0bda) (w 0x5e40c08a130f99 0x1d4c3aa870b0a0e 0x15fc48f860d1186 0x238c32181d511d2))) (q (q (w 0x1a9c1e288d1111a 0x13242fe835306ce 0x562202c0e90186 0x6cc1628129003a) (w 0x187c179888b1452 0x1d843a587510eca 0x17b422386f30dee 0x12a43e588d11456)) (q (w 0x281420284970946 0xd4c1b380c301d2 0x55a202c4c90bfa 0xb0415e80a91632) (w 0x48c09281b30646 0x128c25487cb1456 0x60453b4157892e 0xcdc51646e585b6))))) (q (q (q (q (w 0x10da394c88b0f96 0x2494491873394d6 0x1d5405487690dd2 0x1c4438582c10e26) (w 0x5e40d985070646 0xba45158123024a 0x2ac55187cc9327 0xcdc56d812306e2)) (q (w 0x1ca44c987c30c86 0xa6c0ab86a70dca 0x17f42fa835306ce 0x2aec4d141578992) (w 0x20f452584470946 0x30c0748405107e 0x17d41b384c902ae 0x18320abc65d0bfa))) (q (q (w 0x1fcc3a884058afe 0x1f8c37986430ec2 0x1fb452584c3088e 0x128c2fe80c301d2) (w 0x1a6c566828c8e53 0x1fcc16d80b50afe 0x1f8c4c986430f6e 0x75415784a30fe2)) (q (w 0x116c3f649938fe2 0xa6c4c984bb0986 0x1fac3f887dd0e52 0x7b40b3865d02ae) (w 0x7442fa839303d2 0x10cc020835306ce 0x298a0abc38d0146 0x8c42f58597039a)))) (q (q (q (w 0x16a4165828507aa 0x186c48b85730442 0x1d1c30686110a06 0x1c4c3a887090eca) (w 0x1bdc37d87610e96 0x10ac53d8aa30de6 0x59e25185fd0bda 0xb6430743938986)) (q (w 0x83c2cb865d8b0e 0xbec17a872d0d2e 0x186c48b874f0e0e 0x1d443b286d90dbe) (w 0x126c3b0874b0756 0xf1437986f7094e 0x235c2f685fd088e 0x13240b388111142))) (q (q (w 0x30c021811e82cf 0x24ec2238ac10156 0x1d2c37486f30da6 0x1c2438687550ec2) (w 0xf161fe85030e16 0x1a9c28385d71311 0x111234bc4c50312 0x1d6c379860d0bae)) (q (w 0x224438987610afe 0x128c28387110e12 0xf1444446a78856 0x4a40328067106a) (w 0x1df43e18a2b0bea 0x1a9c0bc81870302 0x10ac2628697112e 0x1041a9836703a2))))))))) (q (q (q (q (q (q (q (q (w 0x18ec31b80a30866 0x1a5e1c684a302ae 0x1f3443a81b11425 0x1bac22080b50546) (w 0xd5450a87570e96 0x230c3c280670752 0xfc41fe840313a2 0x2c343aa870b0a1a)) (q (w 0x23a444682d30312 0x151c1a981d10d2e 0x18ec31b80a30866 0x1a5e1c684a302ae) (w 0x134c1d589670e09 0xd543758437085a 0x19c3ab83a90e96 0x27444618785142a))) (q (q (w 0xf4c1fd83fd0806 0x128c283850d07e2 0x4a21e9c8e5114a 0x5e44e888c300ce) (w 0x2cba269c1990f0a 0x2b0c47146d980e6 0x28ac26983fd0df7 0x1c2c1e981930f9a)) (q (w 0xb4c58687550da2 0xd9c0e888e9111a 0xf4e251804106a6 0x54411282bf05c9) (w 0x4a204dc09b02b2 0x18d2049c0930bea 0x74410c81f10626 0x1fc419587dc89a7)))) (q (q (q (w 0x134c17281530272 0x1dc049809d00ca 0x28ac36c80170136 0x1ef2049c63b03a2) (w 0x2c7a04dc065055e 0x27404c8235044e 0x24c04dc7b70136 0x64c0bc84a303a2)) (q (w 0x4e402f801689a7 0xa8c3bd4705823e 0x1ca2472c31b0e53 0x1dc4472817501c2) (w 0xf7c1f584b309a6 0xee41d683b707ce 0x1041a9837d06f6 0x5d60cc817909f6))) (q (q (w 0x21a269c8e50c69 0x1ac0944729847e 0x284a4b3c48711cb 0xabc3bb4989890e) (w 0x1dbc3c08a2b12ce 0x28c020835303a2 0x264e0cc819302f2 0x124c3db8a2b02a5)) (q (w 0xefc31a84eb091e 0x8f4172809d0826 0x86410d8235047e 0xb9603381d10422) (w 0x28ac4c4896703e1 0x104e020835303a2 0x1f42249c4870251 0x1d2c3ab86150afe))))) (q (q (q (q (w 0x124c055843b0dd6 0xdbc03382e50826 0x10cc2a4804106a6 0x124e1c684a30146) (w 0x5c4a3813902dd 0xf9c1ef83eb0db2 0xdec3f487c90db3 0x7440ba89930926)) (q (w 0x10ac2a4804106a6 0x18dc31d869707a6 0x10cc05181570c2e 0x5e41c682d30a8e) (w 0xd4c36c41758326 0x251e17284128db3 0x1fcc3c486d906f6 0x64c0cc81750fa6))) (q (q (w 0x1041a981d102f2 0x18ec31b80a30a92 0x1f4a0bac69702ae 0xd4c24982e50826) (w 0xdbc05185490082 0x49c061844a85cb 0x1bd43ab86110bae 0x1ba437587550e96)) (q (w 0x10cc1b382e5097a 0x121c215838d0946 0x1fc2172c0a300ce 0x1d2c3ab86150afe) (w 0x1fcc3db84bd0dd6 0x10cc17281a50362 0x10ac1c684a30146 0x1edc1fe89d685cb)))) (q (q (q (w 0x6940d887f30fd2 0xff403288488927 0xabc0378acf0132 0x1d2c33e814b0546) (w 0x12f405a89d70dd6 0x1be169842b0946 0x52e3e986d90fe5 0x74436c80930fd1)) (q (w 0xf7c1f3804106a6 0x1bc0a5809b07d6 0xf7c1f584b30926 0xee41d683b707ce) (w 0xd4c0e882e506f6 0x128c27d85490082 0x18dc31d869707a6 0x10cc05181570c2e))) (q (q (w 0x5d41c682d30a8e 0x1e1c12c833080df 0x1c4c35f863505d2 0xff4573850d0e22) (w 0xabc56740938946 0x15241b380930546 0x24e1c682d30866 0x1ba421b835b11f9)) (q (w 0xffc286870b0eaa 0xf9c04987891196 0x10cc020835306f6 0x21fa049c38d0946) (w 0x12ec571409b8546 0x1f4c222819d0826 0x1bcc30884bd0bae 0x1d543b0875b0dd2)))))) (q (q (q (q (q (w 0x1c4438587090e26 0x52e21584a306ce 0x12ec31a831b0135 0x128c3f9814b0a0e) (w 0x134c3b8414b85a6 0x141c28684bb0806 0x1dea249c4a30e22 0xc6c19882a304b2)) (q (w 0x9643b844d385d2 0x18d417484d30662 0x18442eb864f0976 0x124c38986bf0eb6) (w 0x5d403780930296 0x128c2a4836705a6 0x18ec34b83d30856 0xe340ab86170c6e))) (q (q (w 0x1be2a384330146 0x67437489670e65 0x1c2c3e187551456 0x10ac251850d13ae) (w 0x104c16d87c28127 0x1df444481a505ca 0x7c4049840307fa 0xd4c0e8823d0636)) (q (w 0xe3405184330082 0x152431a88970fc6 0xb6c4a387c28127 0x1524020835305ca) (w 0x52e1b7838d0146 0x5d643582a51069 0x1f0c515898912ce 0x7440a5877d0322)))) (q (q (q (w 0x5e4051804106a6 0x7b40ba42e58126 0x29a4225417583ca 0x1c12249c5f1052a) (w 0x17d409144d39456 0x5bc269813f014e 0x7c413e84930186 0x18d4174831b10d6)) (q (w 0xdec1db83eb02ea 0x2c74049817905ca 0xd4c1b381d103c2 0xf4c21585490082) (w 0x10cc051838d0c2e 0x1bc34b87e30a8e 0x24e0ab86370c76 0x1d8443586f314c9))) (q (q (w 0x140c3e187091312 0x52c3be84030322 0xf9c353837b02f2 0x1bc44b80930976) (w 0x744251869707a6 0x151c020835306ce 0x185c1c680a30866 0x1be0ab863b0c6e)) (q (w 0x1bc0ab863b1115 0x49c0b586348127 0xdec0d28067090e 0xd4c11f83eb010e) (w 0xa8c049413f8082 0x52e070897e8127 0x24c43981e91659 0x1be03781570c76))))) (q (q (q (q (w 0x18ac151829b10e5 0x3a422d409388ae 0x24c151887302d7 0x624573409388fe) (w 0x1f84438887902eb 0x11fc22d89c901d2 0x11fc0b542e58946 0xa8c172887e87a7)) (q (w 0xff43f942e587a6 0x140c28381890fd2 0x10dc14d8a868927 0x1d6c37486110bc2) (w 0x1c4438587130eaa 0x13c431582a30926 0x128c17284bb08ae 0x124e169863706ce))) (q (q (w 0x24e30b8093145d 0x2b9c055805f1675 0x116c448865f13fe 0x222431a823d03e2) (w 0x7441e982e5112e 0x11fc31d86370c2e 0x2b0c44842e58946 0x140c386874b0da6)) (q (w 0x12ec44b888907fa 0x24c25182e50926 0x18dc31d806f06e2 0x1041a9836702ae) (w 0xe3405184330a92 0x217c0ba87de80df 0x2194428847f1392 0x128c42b86370c76)))) (q (q (q (w 0xb5c0c98a768127 0x116c59184bb0f7e 0x248c21b415781c6 0x1c4c3aa87690dd2) (w 0x62428387110e16 0x55c3ef84c905e6 0x1041a981d1136e 0x11fc43485fd0946)) (q (w 0x55c552885e82af 0xd9c04988690bfa 0x28c219837110b2 0x213a049c06f071a) (w 0x7940f688310552 0x1b641bd415780de 0x1f7c3df87790826 0x5e40c481930332))) (q (q (w 0x5d6020835303a2 0x217c172c75b0809 0x175c1e9c7110e26 0x10ac251864f0a0e) (w 0x292c31a88688827 0x21640ba84130976 0x134a249c85b06ce 0x30c3df89b1033a)) (q (w 0x1bcc198844b05ae 0x1c2438987610d7e 0x964201850d0e22 0x834116809689a7) (w 0x1de40d2826700ca 0x7c409f85f109a6 0xba418d821d109e 0x13143ef8493163a))))))) (q (q (q (q (q (q (w 0x55c0ba84130976 0x292c434863710ca 0x1041a9836703a2 0x128c43184330a92) (w 0x28c42c842b071a 0x1bc049885b0a8e 0x130c2f68a60827f 0x190c43488650bfa)) (q (w 0x10ac09f88510c76 0xd9c42d88590946 0x24c037838d0866 0x23a448f88e280df) (w 0x9d44a4409393a2 0x292c18f885a827f 0x1040e881f106ce 0x55c50c886882af))) (q (q (w 0x226c1c9888c82af 0x55e1b3815710a2 0x2164445831f11bd 0x1040e881f102ae) (w 0x5e40b987ea82af 0x17f42548a770dca 0x234446f87cb0986 0x114437d417590b2)) (q (w 0x1bd45458a7b13a2 0x18443a987550da2 0x8b625183670bfa 0x21a43eb80b5149d) (w 0x5d4116c4a3045a 0xd9c17082bd057e 0x5d616283eb07ce 0x29da116c3670459)))) (q (q (q (w 0x130c2fe84a90322 0x234446f87cb0f06 0x8941068065045a 0x5d410e82e30456) (w 0xc9a0bac3b9058a 0xd141a082c11502 0x99e51581b302a6 0x15fc2fe84a91265)) (q (w 0x236c3e584c307fa 0x234446088d511be 0x2a8c0a38664863f 0xb6c42d88690856) (w 0xe4c3e643eb8946 0x8b41f587bf0fae 0x55c0ba8267063e 0xf7c259862f0452))) (q (q (w 0xee41d683b707ce 0x17ec23f848706f6 0xd4c1b381d103e2 0x13ec2a485470082) (w 0x1bc1c680a30866 0x20c40bc83c482af 0xe4c33289af10ca 0x5d6251842b0986)) (q (w 0x216c0498aa1107d 0x128c23f836702ea 0x243c195884c8127 0x24c43488cf1202) (w 0x16ca049c4870946 0x1654125861b136a 0x14ec2f28a4882eb 0x1d843a5871b0dee))))) (q (q (q (q (w 0x1faa116c75f0eca 0xa6c06180e102ce 0x17f4116861f05d2 0x17b42bf855b03aa) (w 0x237c46d883d0986 0x216446888c111aa 0xf7c31782290126 0xee41d683cf07ce)) (q (w 0x17ec23f848706f6 0x1041a9836703d2 0x28c21985490a8e 0x222a0b3c06f071a) (w 0x24b44d287eb14fa 0x99e2f684c30bfa 0x75c37b8913088d 0x99c3b2822d0e96))) (q (q (w 0xeac36d87490ca2 0x22844088873063e 0x130c221861711ae 0x15fc49984a70936) (w 0xff42ae84c30bfa 0xf3c46a88db1182 0x110c1a9836706f6 0x110c2fd8487072e)) (q (w 0x2342116c04103a2 0x20f446f822d166a 0xe4c5258850845b 0xf7c2e9809284cf) (w 0xd4c23f848706f6 0x8f4318822d0bf6 0x86c11a81e50082 0x28c037816702ae)))) (q (q (q (w 0xe342a385490866 0x24e24285fa80df 0xf9c1bd40a391f2 0x17ec49884870c5e) (w 0x28e02080a306a6 0x1e6442c846710b5 0x7a4159884082af 0x86e153887682cf)) (q (w 0x12044ad885d02ce 0x18bc1f3837b06fa 0x1041a985fb1262 0x59e03785490a8e) (w 0x28c0b38b0f0f69 0x8b62a3854900de 0x1ed411681e91625 0x15242a380a302ce))) (q (q (w 0xabc56840a380de 0x191444d88690546 0x59e051806f11f2 0xd6c30a8a95086d) (w 0x21dc151885c845b 0x1bc31d888f03d2 0xcae05181670c72 0xcac42082af10b9)) (q (w 0x18e4037863b111e 0x259a051c0a302ce 0xbcc30f4167833a 0x38414d432b899e) (w 0xe5e2f3853a871b 0x24ec1e2ca950c21 0xfae16d80b5095a 0x1504209c2870c1d)))))) (q (q (q (q (q (w 0x28b2219c71d0ea6 0x222228c0e913ca 0x27e42d9423f847e 0x129e22c885a8927) (w 0x134e009800f01f5 0x13c605784ad1275 0xd041a2826b1241 0x193e256843a8c6b)) (q (w 0x1892328cafd0221 0xc8a32fc91b0d46 0x2fa191c211042a 0x1407d467d800a) (w 0x164432f4697800e 0x154c0ab88590bfa 0x110c06182b310ce 0x197e26785ed020a))) (q (q (w 0xba4353c299109d 0x197e15682b30cbe 0x2144427830910d1 0xab4159865f0d4e) (w 0x8ec11282788cbf 0xe5235fc3430682 0xc1c42746d9949a 0x197c3ef86a710a2)) (q (w 0x213a32fc2ad0566 0x194421e46db853a 0x1b6a0bdc17b015e 0x194615682b30cbe) (w 0x183c32fca0d0e3d 0x136c22c46fb8a82 0x157c2fb85a30e0b 0x214442d8309060a)))) (q (q (q (w 0x1a9c2a7855310c6 0xab41598651109e 0x12b42f28ab08ca3 0xb8410e471182f6) (w 0x6ec1a18341044a 0x11c438887bf0e67 0x215c4db857f009e 0x7b42af856510ca)) (q (w 0x218c42c81d103e6 0x219c2fe864510be 0x3d426e87df10d2 0x17ec22c80c3052e) (w 0x216c322847708ba 0x1c4632882b310a2 0x11723c3c4d508b1 0x1374319491381de))) (q (q (w 0x257c21d49318612 0x1b9c21d49479236 0x2a4437984ad0ec2 0x21640ab842b1236) (w 0x25263df8443020a 0x133c171899390ce 0x21a410e80c70bda 0xc1c18482ff0fbe)) (q (w 0xb8c10e49a390c6 0x18cc43449c385c2 0x21924fcc4bb099e 0x184c318857f0b32) (w 0x175c2f6875710d2 0x27e437589490e96 0x10ac54884ad0876 0x219c42f885902ae))))) (q (q (q (q (w 0xb143228443020a 0x74443189c30f7e 0x139431949498186 0xf161e2843a93f3) (w 0x10ac54889ff895a 0x110c082885902ae 0x27e443485fd0f7e 0xa6c4a487df10ce)) (q (w 0x270c4d182c50c8a 0x7b415981d110c6 0x56425781409293 0x6ec1a28227029e) (w 0x1d2c3b289168283 0x21640ab891b0dee 0x17b4221810510ce 0x1f7c43480c7099e))) (q (q (w 0x89e17483070612 0x2a444d1cb090221 0x21640ab84ad0856 0x1de4063804910ce) (w 0x6bc0e187bf0fbe 0x89c1a081790376 0xacc08286451292 0x29ac21e49498886)) (q (w 0x284e2fe89fe941b 0xacc388894910a1 0x2bc50946518ca2 0x28560dd83448e23) (w 0xab41598651109d 0xab4159884e8ca3 0x1914498885a9437 0x28a44a482989453)))) (q (q (q (w 0xacc50d88690612 0xfc020829c945b 0x28fe1f485a28083 0x18341f884970a41) (w 0x157c432857f0b76 0x216c23b84570bf6 0x191435386db044e 0x1b6e43385fd10be)) (q (w 0x216c527c4770bf5 0x194450d89490a8e 0x1b6a4a4c2b30c8a 0x1b4c3a587570e76) (w 0x13c2ad84710722 0x216c1b88857136e 0x1a9c42f8859044e 0x28b450d894906ce))) (q (q (w 0x194632882ad0566 0x2c5a36dc92b0721 0x1d2c39d46518ca2 0x286e01b81269293) (w 0x276a516c4cf1231 0x276e05a82db095a 0xd0c1a283051385 0x8744e18a5894c3)) (q (w 0x2966530826d04c2 0x10fc531ca950c25 0x2a061af858914d3 0x14ea545c74b0e3d) (w 0x274c29c4aa18cbe 0x25764ae875e9547 0xd041a2826d0615 0x26dc232843c954b)))))))) (q (q (q (q (q (w 0x280a558c37d0856 0xfc44fa4a0381d2 0x2b3603089ec9583 0x2b3e44182a510d1) (w 0x2b4643382a51101 0x2b6643c82a510bd 0xb6c56dc4ad1289 0x1fc0408a3a95c7)) (q (w 0x5840b1812f025a 0x15fc307407f82fa 0x4be4af8436825b 0x5f625681619236) (w 0x28ee2c883670aa5 0x7fc2da838f03c2 0x16ea1c7c04d0802 0x2b062fe860d1582))) (q (q (w 0x27ce29389f30a51 0x16d426b85910c5d 0x2b3c4f983f1082e 0x1f041c7877b1582) (w 0x1d5c376869d13b6 0x1cfc34486d10e72 0x1c7c39087550e96 0x2a1c53785410e3a)) (q (w 0x21fc438886f10fa 0x2b6415281d510e6 0xe54495844893e7 0x10ac23280d30be2) (w 0x1374272885b0fbe 0x1de4292804d0976 0x10da495c4170796 0x1cfc21584650dda)))) (q (q (q (w 0x16d422c873d10b6 0x18bc24b85910a86 0x4ba2dac5550a4a 0x17c42948449092e) (w 0x1f7c215846501a6 0x135c272885b1256 0x15542da84bb09ba 0x245a097c86310aa)) (q (w 0x14941a084bb05d2 0x18343078497058a 0x1cf439f87590ece 0x2b3c2fe85ef0b76) (w 0x4be4278555025e 0x10dc26bc46510b5 0x14e43ef85e509be 0x1d8c375871f1232))) (q (q (w 0x1d4c3ab87550e96 0x12ec2bf85fd0c1a 0x34c2f881608b6b 0x1f7c42d842b08ca) (w 0x16d456789f709ba 0x149c29484bb092e 0x26dc2bf812f07e2 0x2164432884f10ae)) (q (w 0x7045688ad913e6 0x17ec2b2855f0aaa 0xa62097c4850c8a 0xc240b0c6310a8a) (w 0x1efc0558a128a8b 0x270c21584650252 0x215c42d8869122a 0x219c42c885510c6))))) (q (q (q (q (w 0x270c3e845b5858a 0x1d44307857f11f6 0xfac22486f30ec2 0xb1421584650bda) (w 0x15fc37d46eb8bfa 0x238c0ea86f386b6 0x1bae16285fd0dd6 0x12b439f86ed1275)) (q (w 0x4a43eb87210156 0x15fc48a89c30a82 0x242c47681d506b6 0x1bae3758901117e) (w 0x11942f6817d0fa5 0x243c4e1835b0856 0x1bac48288fd11d2 0x1c7c1cb828c82fb))) (q (q (w 0x1d5c361874b0d42 0x1f2430780b50eba 0x233c0ea89c30bfa 0x5f446388c91472) (w 0xe1c2a0417d858a 0x1ce438f81ff0b76 0x1d5c3aa874b0d12 0x15fc2fe860f0ea6)) (q (w 0x235446088df03aa 0x5f6162817d11b6 0x1f5422480b512e5 0xd6c21584650bda) (w 0x233447589111386 0x5f448488dd11fe 0x244426787f482fb 0xfac3db438791d6)))) (q (q (q (w 0x17f426787e90fd6 0x10cc4dc85ba872f 0x230c471835b0afe 0x17f41cb88d111d2) (w 0x1bae59386ee8d43 0x7541ad86fb8afe 0x233c48088ed1276 0xe1c350890f11be)) (q (w 0x125c09480ab029a 0x149c29283f1012a 0x9e42da817d0976 0x7b406180db01d2) (w 0xa6c11281e103a2 0xd0c1a0838d0532 0x157c2aa81c103e6 0x17ec09785450aca))) (w 0x4ac645090a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(32,13356163207),(45,8560081976655388745861),(55,13356032097),(63,3189150858733221330172583010611119795462086660),(73,140753059455129),(74,8301904132361253421097),(77,1080963973643771957),(81,13356032126),(107,118476722705714804257079302),(150,14020088513050473963580),(151,8301904127963206909993),(159,72845455238512379174199438),(160,42539859885179811099413892770227716242),(165,140200014766233),(171,117657945448500),(176,1153061707977310391),(179,7416352313389977116820),(181,999917878961954969),(186,2576168112700828905866535981408297),(189,1785062519713513710875546589773832),(269,1008906378532003865),(275,7121303500591867527193),(276,77380144857965164930662604),(278,2535568626033715987675235796721724),(287,927833343063613574),(291,1076473570304057478),(307,475407363092481706013154254918),(370,15790975944126590918748),(373,519972560624373217060127971893758233247778),(389,8633945526239057166495),(399,5152326315231292019856965930516564),(401,1144019871287582878),(405,115457101795695839974793247),(451,1144031963700494431),(454,104465886863513),(455,4103783616178762953060219296334041930801643537),(457,314474552489414261887409373237),(459,495223774039983064687959531573),(465,7674750867053080813704),(482,309521885453440587979123294228),(484,8560262140434176327816),(486,77380144857965164930400428),(489,13023964333070158102580),(492,7748727257969557929808502066896911),(501,37783433260371048564957213),(514,14020088513050473963612),(521,14020088513050138026021),(525,77380144799410672119652512),(537,1025052135961649824704454230069),(540,1967626492090101650069814245589012),(547,12617996333166656798742),(550,62870636653085369849487502),(552,35893517084633563253971084377223594048),(585,2576168112700828914875934930616368),(595,999917877820309556),(606,102762273731957281459183645),(617,963859941059395735),(619,963819254229573684),(632,102763306745121808962527257),(667,118761684983831),(674,1153061707977334967),(711,812119194395110487953636663321),(794,633902377769060657947357741201),(804,14351864145614343290884),(805,109959484973125),(807,102763306749625409193877524),(808,1013345103752011801),(809,14647012050793696116740),(811,3350787),(812,864774695030267928),(813,126035128795223068785541180),(814,14020088513050473570349),(815,3121509),(816,3498365),(817,3547445),(818,314466089824209518745889587232),(823,140753663361225),(826,3547417),(827,14020088513050473627693),(830,83572884127879),(831,3449175),(838,3547433),(841,14610298719827390726178),(843,963857191877664901),(844,15089914065743839068194),(845,93394131665628081068408852),(849,3137879),(851,104464745152564),(852,2535529008023191561223478373023764),(863,633897844481704544924962390160),(875,3514697),(876,103064763441275221303656456),(877,103669226351078687398985736),(882,2535603287145963963700644466122781),(885,12581165904211053412388),(889,2535603291982036217571384077287460),(893,103065538317129503807668260),(895,14056855883913974382624),(898,1013428677844263110),(904,314474552157359355011298205721),(916,927833342124089478),(921,633896030576466288917735555229),(929,15237560108916392214578),(963,1013430327178879174),(1005,711649014467035166),(1011,689133764974657566),(1138,7969898756287098986644),(1161,972895730301067411),(1162,7158066367861378654345),(1163,14093884498194169839678),(1164,14093884498192558907423),(1165,103367511432038939215175702),(1166,6383316631413488566420),(1167,309519165702405864438230491172),(1168,9408893426020367302818),(1169,1720444882952806462),(1170,7416464905029660328073),(1171,3416421),(1172,3383639),(1174,14093884498192760234015),(1175,3416445),(1176,9445881507353758015671),(1177,309521886043776935682948923472),(1178,309521886043776935682948923424),(1179,544759509646406076895413289100),(1180,12617996333166656643094),(1181,12544200349122673844244),(1182,999917878961758361),(1183,3383679),(1184,3137917),(1185,314474553411886577410468462652),(1186,38388006873161902319960095),(1187,2393557093766823631470802914951188),(1188,3432817),(1189,3121521),(1190,309521886228302930912586989648),(1191,141295566454848),(1192,8302007698110253547656),(1193,7969862721992052097160),(1194,119307279958088),(1195,119302649348120),(1196,119307280056392),(1197,119303454654488),(1198,3137877),(1199,2810197),(1200,1445724207111176252),(1201,141304357945408),(1202,141295700901952),(1203,905316444572688532),(1204,869283249036984350),(1205,65287639638491247896166430),(1206,77076142159802075190575246),(1207,2892119),(1208,3137889),(1210,3121461),(1211,1153061707239137439),(1212,1148518521434792086),(1213,140751985516713),(1214,13134550210373355077668),(1215,140200014766230),(1216,3416405),(1217,2892117),(1218,13134635782615975370788),(1219,103668968123693699798007840),(1220,60755680596583518324367513),(1221,127556637876393),(1222,1044953324540321961),(1223,3514721),(1224,15827743316089871400992),(1225,47152460819958130486222870),(1226,118761685852310),(1227,3449173),(1228,1013428677843869846),(1229,14093884494345342271571),(1230,9445881489758954447001),(1231,8006751703237483102272),(1232,9371923354684687646792),(1233,1866199586675566982899421140910088),(1234,115457101795695840444555319),(1235,65287861012938630558646300),(1236,7121168378863580069916),(1237,725165861937512478),(1238,70729281728435107755532450),(1239,119307279859764),(1240,67101249760377172994998414),(1241,8006589573650897764380),(1242,3137905),(1243,109956867596340),(1245,15200554017583478210592),(1246,2150158270771006118241827568320546),(1247,100616656568455),(1248,12212221990245149016098),(1249,8633945525139679756445),(1250,6715317452202982998039),(1251,7121267464103099809927),(1252,1148536666664984729),(1253,2576175533993503016825790451154975),(1254,8633913993345218420898),(1255,2793781),(1256,119307279974472),(1257,2924885),(1258,2109620692289638961272484285153300),(1259,240186967199511613950084251677),(1260,77077654936947251777732770),(1261,841892318614237775160523653149),(1262,240188176162224716727684694036),(1263,3514709),(1264,725163659089150004),(1265,8892375584755768656008),(1266,725165861937872960),(1267,725165861937872926),(1268,127554691555464),(1269,14093884494344268505150),(1270,7969714102104837128325),(1271,905316444773875824),(1272,14905446625006743552034),(1274,9445746394416664543325),(1276,1153061707440439455),(1277,905320293467226247),(1278,9445818439365110866080),(1279,309521885305853122939820679188),(1280,703187724824897537175839735820),(1281,968374536138596406),(1282,7158160948401825570948),(1283,8892235973167320187016),(1284,76772766979742599463551030),(1285,12654903335411560087584),(1286,841859680088985406196563836948),(1287,14020088513049399885853),(1288,109959485071449),(1289,314474552157359355011298205716),(1290,9445746381770938777757),(1291,109957673066548),(1292,1144014369366482997),(1293,7969745628951496278151),(1294,33617838484718079386676422246883893412003494281252),(1295,1724947384947802172),(1296,107598124629397786098835497),(1297,900819987542515766),(1298,900803494868099096),(1299,900812290961121320),(1300,9408852893623183392820),(1301,7158066370060871704710),(1302,14093884498192089145375),(1303,141295700574272),(1304,3449161),(1305,103368729025237493637333062),(1306,2892105),(1307,105558753845289),(1308,1080973870121197640),(1309,11140980807),(1310,1855551774141415484),(1311,9372026984762365763758),(1312,1878069772278267964),(1313,1589839396126556220),(1314,309521885637926044763861516320),(1315,3236171),(1316,103367843486943064869191750),(1317,314474552489414261887409373249),(1318,2793801),(1319,140753059455191),(1320,107598235323386771133603881),(1321,13023973340269748404286),(1322,2576168112700238519970988642533407),(1323,3121495),(1324,633898146528692003996467200157),(1325,13134568226422340083780),(1326,1032474637598514425730978979908),(1327,314474552489432276835339001887),(1328,633896029395829624506663829661),(1329,12581242475300793319484),(1330,103366625961301253502320695),(1331,3514711),(1332,2535603290470436149136084938752020),(1333,900825484295184448),(1334,12581116359116990382112),(1335,1080963974516547638),(1336,963870381587210265),(1337,106389641527147773028802592),(1338,12544200349672563974164),(1339,309521885637935054162676383776),(1340,131952670539801),(1341,103367843486943064869216326),(1342,77379886400854259230040221),(1343,117659019165721),(1344,2535603288354815964810484486995988),(1345,102762421323925919114084425),(1346,106389641527148872540094481),(1347,900819986737045558),(1348,968383333506023478),(1349,3449189),(1350,841859676731696000829403840564),(1351,14020088513049064480837),(1352,85767611424789),(1353,12987449133546133454880),(1354,3121493),(1355,14056833363716612849684),(1356,940937193163656650380506791956),(1357,15532572889613377093652),(1358,1144024264971296837),(1359,756651471541936168),(1360,14056905430107817787428),(1361,12581165904211053658180),(1362,633898146528692006745246269599),(1363,12544457057050414456900),(1364,648571678091714612),(1365,3547447),(1366,92363339137049),(1367,8633913990596103823522),(1368,12544177830024219885588),(1369,1157493831026343988),(1370,7221132090571341244656088362025013),(1371,105564390883353),(1372,8855193828844775448616),(1373,9482383127350899900456),(1374,14094172729670101811310),(1375,8855337936885488721989),(1376,4237642525904785960426592808097413038166835248),(1377,812122821652252239999162458182),(1378,812122821762973238486863757380),(1379,309521886043754414385807376404),(1380,37783322674486047780020244),(1381,124523971592764575579807764),(1382,7969898751339095335045),(1383,139650191573033),(1384,12214829097),(1385,13134635782615975370820),(1386,1080925490267103273),(1387,14610298737421724516418),(1388,12214632489),(1389,314474552120465855868762841117),(1390,3481969),(1391,13023910282177444184112),(1392,2292179711696774792755625400336416),(1393,314474552120465855868293079069),(1394,141304357945456),(1396,141295700902000),(1397,1148538865956675741),(1398,812122821652292774045411778630),(1399,2924873),(1400,100059920629785),(1401,12214345753),(1402,12886392857),(1403,3481929),(1404,66497856775238581375606917),(1405,39881383643391652943156546327947608200),(1407,102762273731957281459380292),(1408,6715326459403781218327),(1409,8321835045),(1410,1153061708312879287),(1411,12618253041644019048518),(1413,12544673229832528240722),(1416,240188780625143531241661005846),(1418,12752183319),(1421,9371909852130196578344),(1424,864782941971464232),(1428,963875879145349161),(1429,963875884648546357),(1430,105564391243829),(1431,62870046267194771252543621),(1432,1157564750667579456),(1433,140753059258521),(1434,140753059373209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1548710,get4 s1548710 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1548710 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5c0a6c26b14c1 0x1a741c789db0f1a 0x1a2436887390dda 0x1c7439087550e7e) (w 0xd6c2bf821d0a82 0x2404417890b03aa 0x5f648788df119e 0x1ce43a587571581)) (q (w 0x10cc2a087550e3e 0x17f40ea835b0afe 0x5360a6821c84f3 0x16d6482827911f5) (w 0x1a862a0865f0c25 0x1a76376869d13b5 0x179414689cf087d 0x1cfc3908ab50bce))) (q (q (w 0x1f4c25680b50d3a 0x7cc0ea835b04f2 0x11742a3829c8e3f 0x1f424b9c0e91257) (w 0x238c0a689b987d6 0x273e2fe88fb118e 0x1c7e3e982db0e3d 0x276e2da8279029a)) (q (w 0xb6c25689451185 0x23243f4814d0f92 0x287a4e7c9cf13b6 0x133c3e5891705b6) (w 0x1fac0a6857f0bda 0x236446d88d511a2 0x203a4e7c5fd139e 0x207c409882704f2)))) (q (q (q (w 0x1d4439b8ac093b7 0x133c48b875f0ec2 0x230c3f487378bda 0x1b23afc2790afe) (w 0x48c14e8037003e 0x1c7c46549f3824e 0x26d42dd471f8ebe 0x17b41cb8401122e)) (q (w 0x230446887830afe 0x154a1cbc71f11b6 0x22cc1da83530b46 0x8744e181408e3f) (w 0x23642da88c88283 0x23544dc88e28b6b 0xe5e2fe8397118e 0x16d41cb8a2b0281))) (q (q (w 0x36c07282970e3e 0x5f44ed89cf13e6 0xc1c17481c103e6 0x1fa0bec30505fe) (w 0x1e2c3ea874b0d06 0x24540a080190dee 0x30c06d8a051236 0x20a40e081290246)) (q (w 0x1fd445d89071172 0x20ac484821d043e 0x28842ef861e80ff 0x1d5438987630e46) (w 0x2ac21e86e90dde 0x11942f6842b00fe 0x23ac488838706b6 0x5f446e88ff119a))))) (q (q (q (q (w 0x15142b2855f0aaa 0xc1417f830705d2 0x17ec0978973012a 0x1cda03fc4850c8a) (w 0x216c43487df0afe 0x1fc433886510be 0x254174830712e6 0x15542af812f0a8a)) (q (w 0x121432281c10bf6 0x48c06d891480ff 0x1df405581b50252 0x1a741c7843d0f86) (w 0x1a2436887390dda 0x1c7439087550e7e 0x15fc2a0842b08ca 0x21440ea835b111a))) (q (q (w 0x22244b988991116 0x17ec2aa85651122 0x2564038887090a 0x245444484010ef9) (w 0x4a409180db124a 0x2872097c807110e 0x22243ae83550d1a 0x12b41f5860f0d42)) (q (w 0x4bc51587c305b6 0x152c2a6804103c2 0x221c2dd85b30b22 0x4be2bf81d5100e) (w 0x29ac25689890f85 0x1d543ac84330c1a 0x4bc39e87390e7e 0x22442bf8807110e)))) (q (q (q (w 0xea408b829a825f 0x2514444835505d2 0xb6c25683eb0d42 0x6d428f87e30f86) (w 0x17f4242812f0352 0x15fc0ea86391136 0x2542f988991122 0x1c8204ac07f1116)) (q (w 0x4be34e81178e7e 0x114453587c30a82 0x3a422e804106e2 0x12144458095111a) (w 0x15fc0ea8807110e 0x1fc27d88991122 0x49c00f8122812b 0x5062af85fa803f))) (q (q (w 0x254428417d8c82 0x22440be88970ab2 0x214204ac07f090a 0x1fc04a886b054a) (w 0x2564a486d280ff 0x13420083950b76 0x15040fc8394872f 0x1d543a5871d0da6)) (q (w 0x7e62dd87390e76 0xc2a219c2350685 0x11461a0834504d6 0x1a72160c2c10439) (w 0x6ec390878f0e7e 0x15fc13c835b0a82 0x15143d887a30f6a 0x15542af85650bee)))))) (q (q (q (q (q (w 0x1ecc152879b0c8a 0x1e643d581d50f4a 0xd0411b82c084f3 0x6ec530815304d6) (w 0x1e3c3b684970156 0x1a741c78437087a 0x1a2436887390dda 0x1c7439087550e7e)) (q (w 0x1ebc3ca857f0a82 0xb061ad855b03aa 0xbfc182826d0439 0x153a1c7c341068a) (w 0xe440f0851f86ce 0x1cfc34586d503fe 0x1e3c3b6869d009a 0x1ec41c781bb0386))) (q (q (w 0x156c1ad842b0582 0x118423b895b0f4e 0x1e940ea82790bf6 0x1e5427d87b30f56) (w 0xa943cd86450f5e 0x1a7c14642c18f32 0x1bbc51087130bce 0x2d439f84370e42)) (q (w 0x7541ad869d095a 0x1a0e0f682988b6b 0x6ec53089c30666 0x1e9c21585b50f1e) (w 0x17ec230847712b6 0x9e43d987ab0f4a 0x19143d7879509f6 0xb143cc82a50f36)))) (q (q (q (w 0x194403f879d0582 0xb0617f821c84f3 0x246a161c13b0585 0xc2414c46898d46) (w 0x1a7e11b89cc8d17 0x34c26786891459 0xe42a746a18be2 0x18344a585ba8da7)) (q (w 0x1bde3b1861c8dab 0x18c238fc4010729 0x1cde49083430476 0x1a8232bc6570005) (w 0x17f436a473d88ca 0x1d7e02683948e97 0x22ce18284330531 0x164c1fa87390b61))) (q (q (w 0x127c38e83ab0eaa 0x15fc48f85410956 0x34c3f9471d86b6 0x17b4195492590fe) (w 0x252e2cc86309293 0x27624dcc2f31289 0x90414c49cd8632 0x1c0028102939f)) (q (w 0x954129878893b3 0xb5c25689b893b7 0x1b0636186c093e7 0x16ea4fbc76b0662) (w 0x1a8c2244a1d8802 0x17b42fe84cf0656 0x2ad62fe86108d47 0x2b063b682570f61))))) (q (q (q (q (w 0x2b9e3c1825711b5 0x2bf601b803b012d 0x3f6080800d01f9 0x4060d7830b0685) (w 0x10f2584c3170d05 0x119448d46fb8df6 0x280e1478a02961b 0x5a587c4bb0a49)) (q (w 0x2c4e093801f006e 0xb9a58bc0b50c9d 0x251a173c2110432 0x258419849478856) (w 0x5f443249618afe 0x58417489611633 0x94c25689b910d2 0x219c42f885905ae))) (q (q (w 0x21443ef87bf0ef2 0x5f444b42538bf6 0xabc03f877d04ae 0x6d40d4817904a6) (w 0x94e24281c1037e 0x1fc3be8257112d 0x27dc1954b1d855e 0x27de2f682f30bfa)) (q (w 0x219c43489db05ae 0x2c7442887df0f7e 0x70412986390c82 0x5e40d481b5037e) (w 0x13840448b2e84a7 0x5844e6831900ea 0xfc443487790a4e 0x11940fc86a3072e)))) (q (q (q (w 0x15fc2b28857136e 0x1f7c0be886504aa 0x30c07080e5140a 0x21542fd855504a6) (w 0x10ac42f886710c6 0x185203ac48510b2 0x12b4044c6ef0cc2 0x1efc2bf8ab105ae)) (q (w 0x1594515886510ae 0xa74055803702fa 0x216403a8123024e 0x214442a886710be) (w 0x1d624285fb04a6 0x107444484650b69 0x943e1809f05b6 0x10ac02c8129017a))) (q (q (w 0xc6616d85b482c3 0x28ac44487c308ca 0x49c14e803700ce 0x1df40b08a050246) (w 0x9240be889704ae 0x221c44c88910856 0x1d41578b2d00fe 0x1d6242825303e6)) (q (w 0x1f7c5308adb0f7d 0x218c433885910d2 0xd0c183830905d2 0x1fc1248345058a) (w 0x58612980750652 0x17ea270c48502f9 0x276e24286618aca 0x1c8c1ca85af0a81))))))) (q (q (q (q (q (q (w 0x1bbc3aa87130da2 0x1f5405a843d0dd2 0x2334530846506b6 0x92448488ff121a) (w 0x16d43e946ef8856 0x232c47e8a6108ca 0x10ac1a282c5120a 0x298457187c89457)) (q (w 0xba446488cf0fd2 0x2ac61a183070612 0x2d42da8a131201 0x2b6e2fe86f28b6b) (w 0x23ea58ec7d70fa2 0x2c74530890b15b6 0x28ac55884650b6a 0x10ac27089db0dde))) (q (q (w 0x7ec24285fb0aaa 0xb141a1830903ea 0xca403f8249068a 0x5860b0825300ea) (w 0x245a2dac6c30d09 0x138446d857f143e 0x23542f684cf0bfa 0x58446e88df0fd6)) (q (w 0xba41848307058a 0x1fc1248343068a 0x1d612980750652 0xba43bc818f0661) (w 0x1d5414d80670d7a 0x1f7c3a980e112a2 0xb5c25689b9156a 0x215424289890f7e)))) (q (q (q (w 0x1f7c070812282c3 0x12b450989b90156 0x1f7a342c42b05ae 0x1bbe06180e10d46) (w 0x217c4db857f03f1 0x1de420088570aba 0x48c09380bb122a 0x119434287bf0dde)) (q (w 0x219412a816110ae 0x214442a886710d2 0x18e43228253090a 0x58621580750c82) (w 0x4a404f80251409 0x7e6033841d024e 0x1bcc38e82cb1381 0x119444886858bfa))) (q (q (w 0x93c3be81f91112 0x7d40fe824b04ae 0x226444d88970492 0x221c40288851126) (w 0x12140b082af00fe 0x190431c864504a6 0x2cb442c816180ea 0x7cc03a864502c2)) (q (w 0x12144b985fa80eb 0x3a4242845a82c3 0xb5c25689608497 0x1efc42c885f02fe) (w 0xbcc14e8b130176 0x137c28b87df0246 0x219c432824b04aa 0x58431c864110d2))))) (q (q (q (q (w 0x214442a885b01d2 0x2242127c075090a 0x1f0c59682db0de6 0x7e448a88890176) (w 0x49c2fe82570efa 0x226c44c88970246 0x7f431c86410a2e 0x584125824903ea)) (q (w 0x2cac03f888701d2 0x12140f9824f055e 0x7e4461424b80ea 0x17f412b87850de6) (w 0xb1427088ed11d2 0xd1447188d10612 0x7f447588a70686 0x1fc0b0824903ea))) (q (q (w 0x92c19481c10c8a 0x198203ac48500ea 0x7e624281618c8a 0xb142fe86f310bd) (w 0x1bac21b424b868a 0x2b644db84ad0afe 0x2b3c49082e30f7e 0x215c23288670496)) (q (w 0x7d4431842b03f2 0x191412483450686 0x7f40be886510a2 0x1fc24284fb13c2) (w 0x216403a884f0552 0x11642a1862e8497 0x2b6c56784dd049f 0x138443281f910ae)))) (q (q (q (w 0x216c5688ad910b2 0xd142fd82c50496 0x9240fa81fd0c8a 0xaa403f89e110a2) (w 0x1d424284fb109e 0x94e24b8b0e8497 0x248434e82e30f81 0x2b6c3908acf0e7e)) (q (w 0x7e454388710a82 0x2b4456c8a6f10e6 0xd1416284e110fe 0x7f40e086450686) (w 0x21ac43e824903ea 0x92c15782a500fe 0x1204337407580ea 0x215c278886680ff))) (q (q (w 0x19cc3aa86e900fe 0x31c12b811110ca 0x1f7c3bc87bf1522 0x5e40d781c30376) (w 0x2144322865103f6 0xd0a0fdc467056a 0x924156884f044e 0xad442886450ca2)) (q (w 0x21640fd80750f32 0x2c620fdc0750f32 0x19440e1877904ae 0x89e23b82b510a2) (w 0x159442b8adb1631 0x217c1138345058a 0x11dc43388690bf6 0x21640fd885b1452)))))) (q (q (q (q (q (w 0x9240fa81fd0c8a 0xab43288851109e 0x7ee03a8799056a 0x11943d983190f55) (w 0x2b043c7807f0f46 0x10ac13c81c30376 0xabc3ce86450f4a 0x89e03a81fb0566)) (q (w 0x1ed43c88ae30f65 0xba418483070f1e 0x1ebc113834314c2 0x1e6c3d282790492) (w 0xabc3ce8645054a 0x89e0fd80750566 0x92e0e1817d1581 0x1ec456d85650f45))) (q (q (w 0x92c1a282c502fa 0x24c43d987ab0f6a 0x89c3d384770bf6 0x9240fa81fd0f4a) (w 0x1e7413c879b0c8a 0x7ec15782b3054a 0x2b6c407407580ea 0x207c270882713b6)) (q (w 0x20bc16288131056 0x7d40fe868b068a 0x200c0e086450492 0xa9440382790f2a) (w 0x7443ff82af0566 0x17f4195407580ea 0xeac52386c683f7 0x7f62bf858506c6)))) (q (q (q (w 0x89e3fa80d31101 0x91a125c4cf122d 0xec11f424787de 0xee01d8728847f) (w 0xd9213cc35306f5 0x7440f8432b86a2 0xd962bd85a283e3 0x1a7a0efc1cf03bd)) (q (w 0x15ec51f437b839e 0x1fe320807e8b47 0xd8a2c6c5730b19 0xd2c1b643638692) (w 0x165e2ba859686db 0x271a295c5770a55 0x15c4fd457781e2 0x19be4178a088ca3))) (q (q (w 0x2692339c46314f5 0x17b40fd469d8bde 0x92e2f6824a83f7 0x275a34fc4631495) (w 0x6ac22846c788c6 0x1ba62ab8ada88a3 0xf62375c4ab1501 0x118c1c943d9899a)) (q (w 0x99e23182668727 0xe5a372c4a90dc9 0x155c379439784ae 0x7f62b981fc8ddf) (w 0xa0a6c1b70299 0x193400146558caa 0xce33380328007 0x83a326c68f041d))))) (q (q (q (q (w 0x1a5410746678d22 0xaee35982ba841f 0xeaa347c6dd0755 0x1b841d546918dbe) (w 0xf7637183dc8757 0x123234ac7030919 0x1c5c295448d8e02 0x14ae38c852a8d67)) (q (w 0x17aa36ec7450bd5 0x1d841ee45eb8e8e 0x1b763aa86dc87bb 0x1a52019c73f0065) (w 0x1b0c34046958e26 0xaee36182ba8d03 0xa326c74d0c99 0x1d3c33340038e9e))) (q (q (w 0x19b63a4866c8ccf 0x1b2a356c7490d59 0x1d2435946c38e92 0x83e398820e8d67) (w 0x19ea347c7310d1d 0x1c1c32a467b8e0e 0x1a4638386908cab 0x1a1a334c6b90cd1)) (q (w 0x1ae435846878d72 0xed61da80168d63 0x5a1a8c351002d 0x22c400b46b99012) (w 0xd1e1a380168d97 0x5a1a9c353002d 0xeec00b43af875e 0x1b7e41c80168777)))) (q (q (q (w 0x5a370c8af002d 0x228c00b46e3913e 0x1c0644380168de7 0x5a381c8bb002d) (w 0x22dc00b4707917e 0x1c5e45380168e27 0x5a38cc86f002d 0x22ac00b471d8f42)) (q (w 0x1ca642a80168e43 0x5a398c77f002d 0x541df40178f8e 0x2e00583be802b) (w 0x1ae2008c011077d 0x208c36543bf838a 0xd1e40583468d73 0x1aca295c1cd0a55))) (q (q (w 0x1fec36f46b3839a 0x1b7e40f86e08d97 0x1bca371c80f0dc5 0x201c38046f39026) (w 0x1c0e41587028e03 0x1c4a383c82f0e0d 0x205c38b4713904e 0x1c6640187188e2f)) (q (w 0x1c8238ec7950e39 0x1ffc39447219036 0x1cc63ba87308e53 0xf6200bc7bb002d) (w 0x62452a43d98bda 0xe5e2ae83968e7f 0x1a120fec34903f9 0x36c38046858aae)))))))) (q (q (q (q (q (q (q (w 0x7542a0474581ca 0xb4416987d48e8f 0x39406d83508e93 0x1d3e11181de8e9b) (w 0x7ac2b486510412 0x9642bf8a1c8ca3 0x10c41b586528ea7 0xe923aac449088e)) (q (w 0x36c072874d06a6 0xb4c16b87be8e9b 0x39406d86ca8ec3 0x39406d87288eeb) (w 0x1e860f4854c8eff 0xd0a3ddc1170a75 0x9ac16047c7861a 0xb061a2834104be))) (q (q (w 0x1832404c47314e5 0x249c497853b0bbe 0x20e605784409017 0x277242ac3fd0729) (w 0x117a437c4a5015e 0x97c10e48878976 0xfec1d5489f84d6 0x16042d848a387ee)) (q (w 0x128426383aa8b03 0x229e451850d0a16 0xa6a455c9710a0d 0x12fc28348af860e) (w 0x1f8245bc4991163 0x1fda45dc883061e 0x22ee45d83070612 0x260449f89230875)))) (q (q (q (w 0x22fe283870b0e12 0x229a48ac5910b71 0x127445848a7916e 0x25604a8394893b) (w 0x2c00880150e01 0x24c6039809e9163 0x2626027835b0729 0x242c00580110e0d)) (q (w 0x1cc02e809e934b 0xbd617a861e9383 0x71c0e6853b1039 0x275e1b88458938f) (w 0x22b445c857f0a71 0x14324edc349069e 0x17f409649fb8946 0x282646e88d5140b))) (q (q (w 0x202a16fc6b505bd 0x183235ac57f0946 0x18043084a1d8af2 0x10da166c2cd143f) (w 0x1c0a514c34d0692 0x2872515c0f701de 0xb2450f4a1d8ae6 0x28fe184833e943f)) (q (w 0x15e62bc85750c35 0x1fd2523c3710a95 0x14c43a14a4b8636 0x2b4c30746078c0e) (w 0x73c016835094ab 0x22c644a88b0805b 0x2af2397c72f0b2d 0x1cd42cb4a738b22))))) (q (q (q (q (w 0x2c008871694f7 0xe52473c8e7002a 0x117251ac50b146a 0x10da540c37301ee) (w 0x175c3104ab1885a 0x248431946218c46 0x197c29c46238c7a 0x2b0617b89f0957b)) (q (w 0x2b462b08371074d 0x2b4e31b85990c5d 0x132456cc5fd14ed 0x131c25f869095b7) (w 0x242c00a89a4897f 0x242e2f7861c898f 0x141a4d2c55d15a9 0x98410e4ad58946))) (q (q (w 0x100c3a54b0f84da 0x2c6638585049627 0x2c76251857f14b9 0xe9258fc9270a71) (w 0x7c2591c3c90656 0x2c962a7854b0482 0x2c9e1d380230741 0x10ea595c32b0741)) (q (w 0x2cde2838b2f9306 0x186a59cc98f0a0d 0x186a59dc50712e2 0xc543184b3d8bfa) (w 0x98e1378263043a 0x174a137c4bb15a5 0xf8c1b2426384c6 0x2d06251891e967f)))) (q (q (q (w 0xd661ac85890a71 0x15322c4c36708b1 0x2d0e30b854b0146 0xfc1f3845704f1) (w 0x260454f8436968b 0x10ac48d86f5168f 0x12e41d884b49693 0x12e62cc8b04896b)) (q (w 0x15ac5a5c6430bf5 0x17ec1cf8528969b 0x212c25687bc873f 0x15436580bb107a) (w 0x121400f8123024e 0x5860b08834969f 0x38441988310546 0x90c0434b51890a))) (q (q (w 0x1364121c17102de 0x101c207801509b3 0x13661db84d896a7 0x5427184b70a45) (w 0x138e1518832896f 0x1aec49f89171095 0x9640c782d10662 0x1d8a35dc07f1092)) (q (w 0x1aec0b04b558dba 0x19141a146bb85d2 0x8e441982a3106a 0x1aec0b6838d010e) (w 0x139441f884d0bda 0xeb412184bb09be 0x1ef441884d9096e 0x1ddc05380bb16a6)))))) (q (q (q (q (q (w 0x49c02a80670d96 0x211c5a8801f0246 0x2b8c3de42398906 0x1dd441e883f159a) (w 0x4b2121c29b01d2 0x90a25bc763125e 0x212c31c884d05e6 0xa8c41986610906)) (q (w 0x1f7424181f9106a 0x20c20fcc8310472 0x13663ba824389c6 0x1ddc5668067024e) (w 0x138e0bf81850f7a 0x13660938acd09b1 0x1dd401585650751 0xa8c41844e580ce))) (q (q (w 0x49c27282428d77 0x120c20e80670252 0x212c4f9884c8487 0x86419244e58c72) (w 0x258442143218642 0x20c416984ad064b 0x212426c87bd107a 0x1f7427182e900fe)) (q (w 0x120c11c81f91096 0x2ec3b0832489b3 0x1dd43658123169e 0x212426c806100aa) (w 0x1f7427182e900fe 0x7e435d88331096 0x1ddc12c84830472 0x18603f88490486)))) (q (q (q (w 0x7e62bf85fd0925 0x186241806102c1 0x49c05d80550d95 0x58656687750246) (w 0x2b8c41f83711225 0x49c02a86cb107a 0x5860b087bd003e 0x17ec2c885550b65)) (q (w 0x2b7442686390c62 0x25843ac82e905e6 0x20f42bf84ad0c2a 0x96442582d71086) (w 0x1ddc41a807f1092 0x6fc0e087dd0f7a 0x1840bc81a9036a 0x3403640618906))) (q (q (w 0x7c09181270182 0x2b743a98848801b 0x12b449d86ed0abe 0x20fa11cc0b50aaa) (w 0xa8c419823912e6 0x12142fd88311086 0x1ef442580611076 0x20d40df8777036a)) (q (w 0x210a11cc83d0382 0xcc435e892f025a 0x21242fe82f304b2 0x90e31c8641109a) (w 0x1ddc41a82d70472 0x6fc0e087dd0f7a 0x212c0bc81a9036a 0x1ef41f5883e8473))))) (q (q (q (q (w 0x151c41e80bb1226 0x1dd414e80370d96 0x210c2c881f8864b 0x296c21f44938aa6) (w 0x18543ab89971516 0x15fc3de84d9895a 0x1b2c42480bb0aae 0x20f401b835b02fa)) (q (w 0x49c055829d1086 0xb4c24287750246 0x2543a944e39062 0x5f442440958802) (w 0x210c232835b012a 0x90c2fd8555107a 0x10c02c8777030a 0x15fc52a4185890a))) (q (q (w 0x1d6c421884906b6 0x277c2aa817d022e 0x139449d85fb0dda 0x2f43de883d095a) (w 0x1f740c281290156 0x7c07480e1107e 0xa8c169883309c6 0x18441d84851062)) (q (w 0x14920c2c2391096 0x94c3094243892e 0x17642ef82871236 0x45c3ad85390a82) (w 0x1b9c37689df1252 0xd6c2158465087a 0x177c2f28a6884a7 0x10fc2f0861289c7)))) (q (q (q (w 0x1c8c08b89df0eb2 0xb6c26c44e58a72 0x39c36580bd0f7a 0x30c4188253107e) (w 0x4a409380ab014a 0x20d411c84850c8a 0x212c424857f030a 0x18441d884306b6)) (q (w 0x1c8c4ef843e89b3 0x138c30985390bc2 0x121432285fa8a8f 0x150414388308d77) (w 0x136626c883c8d7b 0x1364534c5550d75 0x20d226cc185106a 0x13625a7c18514d2))) (q (q (w 0x27d430944d989c2 0xa341ca853107e2 0x198c3a18af70eb6 0x1bc437386ed13be) (w 0x184e421835b087a 0xb141c6883304fa 0x11942f685fd0682 0x184a4fac6450856)) (q (w 0x11942f685fd058a 0x124a309c6450856 0x212403680370072 0xd1455284510492) (w 0xc1c419827d0c26 0x1fec42389f505d2 0x191441d85ed0086 0x48c00f80ab1062))))))) (q (q (q (q (q (q (w 0x20d411c884b00c2 0x124e24284d9030a 0x94c144828b0dd1 0x5f442188490afe) (w 0x20ec42582391062 0x124c061848500c2 0x124e0c288350c8a 0xe44056836b0005)) (q (w 0x1be44c08af7087a 0x7c061891b0dea 0x184e21584650032 0x184c3ba83250245) (w 0x1aac418884306b6 0x20dc3fc8833056e 0x17f40218239020a 0x1aec24284cf0bda))) (q (q (w 0x212c26c84930fba 0x61441a80611076 0x20ec24987dd0e7a 0x4b2192c84b00c2) (w 0x15fc493892f0d7a 0x11e407189988927 0x124c3b189188c27 0x5f44b988491066)) (q (w 0x1aec23c884b0bfa 0x18441d884306b6 0x61441a86130fba 0x109a249c325107e) (w 0x374365817d00b2 0x116c01f83cb07be 0x11e429284590a4e 0x11e425d849288f3)))) (q (q (q (w 0x20d411c80610c8a 0xc9441f84d9030a 0x124e01b86d2864b 0x61441a8a690649) (w 0xa2c4938540864b 0x34c1ca82530da2 0xc3c3bb87dd0802 0x1fec42383410c6a)) (q (w 0x15fc1ad84650c7e 0x94c05a87bc8d57 0x1f742d080d31386 0x1fec42389f90c62) (w 0x2d412946bd8c7e 0x270c3ee87bd01a6 0x1aac35e830d061e 0x21242bf85451066))) (q (q (w 0x18fc41d87fb108e 0x1aec418817d1086 0x8e44258061090a 0x61441a84d90086) (w 0x94e192884d169e 0x94c41f84dd08f1 0x184192884d0c7e 0x13640c288350472)) (q (w 0x616331828c80c3 0x492030c0611079 0x112211cc29d006e 0x20fa129c50712de) (w 0xc9625d84c502d6 0x11e626485fd0dc9 0x13662fe8a410ec5 0x1aae25482db122e))))) (q (q (q (q (w 0x2c5c16d85e114ed 0x128c283870b1302 0x13140a587dc8d7b 0x4a2369c83f1636) (w 0x1ef43bb80bd00b2 0x3843ee8181030e 0xa6c3bac1790eea 0x18ec2a285fa9333)) (q (w 0x118c2f6825293eb 0x30c074883f0856 0xe343ee829b064a 0x27d442684a31332) (w 0x20f403088411096 0x17ec2b28a269333 0x29dc14488be9483 0x1dda534c5fd0946))) (q (q (w 0x1ef4534814d030e 0x1fec4238a4108f2 0xbfc18282e9107a 0x212c18387dd0992) (w 0xc2442680611082 0x2ec3654a419332 0x7c3bb8051169f 0x1dd40c381270246)) (q (w 0x20f423c8a690f7a 0xc1c3ee84c905d2 0x213403088411096 0x266452083370612) (w 0x20fc07481608eeb 0xcdc3ba8463144e 0x184420884b1482 0xc2442682e9107a)))) (q (q (q (w 0x5864cc83070fba 0x141c3bac4a31095 0xb4c54c499988da 0x2604236884b0946) (w 0x6244cc870b125e 0x128c54f865a9483 0x1c2c52082891096 0x62441e846d1332)) (q (w 0x58441a80611082 0x185431b8ab89333 0x1c2c2fe892f109a 0xa72520c50714ee) (w 0x3a422e8a6980de 0x210c5208463107e 0xb4c2b284a30bf6 0x1844208189107a))) (q (q (w 0x266441d8161106a 0x2906074845c9333 0x210419289991095 0x1bc22e432580c2) (w 0x38414e80e11333 0x2a7e070829c9533 0x64c17488bf1099 0x1ef41c6897f094a)) (q (w 0xdc05586cb0176 0x1b4c00f81270246 0xde41f846301c2 0x2c6c369c6370bf5) (w 0x20ec42485070ad6 0x26041ff84030e16 0x1ddc25284bd0d8e 0x5e40ce81a50f7a)))))) (q (q (q (q (q (w 0x10ac2318a9f006e 0xc943ee8a99107e 0x1844208161106a 0x18ec4bb4037907a) (w 0xc9625d8b1b02c3 0x1ef42bf80890979 0xb144e184a31092 0x212c421823b0b7e)) (q (w 0x17ec1a186310682 0x1fec423863b061e 0x187a2dfc4630856 0x24a449f84490522) (w 0xa2421d42918be2 0x1d4437386111533 0x128c2fe8291153f 0x212c148c4630856))) (q (q (w 0xc942df8ab9909a 0x21041518835034e 0x20cc41f883d00c2 0x1ad44244325806e) (w 0x15545a4883b0ad6 0xa2c31d85fb1086 0x128c496843b109a 0x299c4c087691096)) (q (w 0x34c26284490dea 0x118c2f883250fba 0x184420883f0856 0x20cc1518835107a) (w 0x100c2dd4325806e 0x18d41a287770492 0x270a2dfc7fb108e 0x264239bc2e30e6e)))) (q (q (q (w 0x12ec2df87410806 0x1ddc2aa857f049e 0x212442387fb0c6a 0xc0c3bb8187161e) (w 0x1cdc1a08635068a 0x1fec42389c90fba 0xe45a743038366 0x254c00f812308ba)) (q (w 0x140a2dfc1b301c6 0x20ec513877707fe 0x21241a2856b04ee 0x1834308857f058a) (w 0x1d8c3b4892f131e 0x16fc3ee84c9125a 0x6cc181884d0bfa 0x17ec41e884b0946))) (q (q (w 0x19a403843039086 0x142420183fb1146 0x4c4426824f0976 0x52449681db03b2) (w 0x24fc4c7828d1402 0x1d443ad86630d02 0x21242bf86150eba 0x211441b81810abe)) (q (w 0x2d442184a304fa 0xd0a038c2db107a 0x29c006816d011a 0x254c00f81230182) (w 0x17bc35582e9034e 0x116c426839b0976 0x38c4e4895308ba 0xc0c3de80710fba))))) (q (q (q (q (w 0x2bb2006c84b0bf6 0xdc4421883b144e 0x1f74071845d06ce 0x1d5c49f8a31125a) (w 0x128c16d86110ea2 0x17f43218849107a 0x212c006863b109a 0x24bc55d860c80e3)) (q (w 0x16fc3ee892d0ec6 0x21342fe80710f7a 0x212c251800d0c76 0x20cc1518835064a) (w 0x184420883d006e 0xde2628252801b 0x1c612c840315c1 0x1a4c25f85951675))) (q (q (w 0x184430682dd0b0a 0x229c385892f059a 0x4a2046c5fd094a 0x20c2098c123006a) (w 0x1b141b1400d801a 0x1bfc30a41d98c92 0xb76243800c859b 0x18ec181c4bb0c65)) (q (w 0x17f4385884d0a06 0x12a458b83eb1302 0x20fc23088310856 0x232192c83d08fe) (w 0x1f7442681810bda 0x1ab419283070612 0x20fc41e86af0d62 0x20dc3fc847f056e)))) (q (q (q (w 0x342308105108a 0x20ec1fe828f0652 0x184420884b05ba 0x140c5a3870a811b) (w 0x270a15bc42b0946 0xd040708979046a 0x18ec18487dd14c2 0x20f415b8b1b098a)) (q (w 0x1ef40d9847f107e 0x211c1fe884b011a 0x118403088410ff6 0x23616e883b001a) (w 0x188c3ee826d1339 0x211c25d8b1b098a 0x12e211ac83f0ff6 0xba435543258c86))) (q (q (w 0xd0c41887bd0737 0x1ddc0de827714c2 0x1fec42382b707fe 0xc9442685ed0c86) (w 0x20fc41e82351096 0x8d6230847f0c86 0x212225fc2e30679 0xb7441d808d046a)) (q (w 0x2360308841001a 0x1f7211ac63b0c65 0x210441f84c502c2 0x3423f84bb00c2) (w 0x16fc23f8b1a8b7f 0x16fe00680611082 0x26743ee80d31691 0xff43bb884904ee))))))))) (q (q (q (q (q (q (q (q (w 0x128c31d85f107fe 0x19a606989468c47 0x2ae44258623056d 0x20c423f883f107a) (w 0x3423080611082 0x23441982dd1076 0x34c586408d8b7e 0x1ddc0c387dc856f)) (q (w 0x211c1a08635061e 0x1d2a2dfc1790ff6 0x24a458646238afe 0x10f4145853c8c6b) (w 0x152c037854c8d5b 0x1ab2358c5910d5f 0x1122356c981124e 0x16408f46c59252))) (q (q (w 0x52c41946ff817a 0x2c6c26287dd0546 0x20d4006847f107e 0x20c40308841011a) (w 0x229e2f689169147 0x21342cc863704c5 0x21243ee855f114e 0xff40c4832f0eee)) (q (w 0x140c28383f107fe 0x228c5a3870b0ec6 0x20fc41e842b0946 0x23441a884b08fe) (w 0x3423082dd1076 0x1fec42380611082 0x1862378ad4801b 0x1b12046c245139d)))) (q (q (q (w 0x142c39f87090bc2 0x2ab43cb42638bda 0xfc42e842dd801a 0xd6c41c432f8afa) (w 0x1b160f6868a8ba3 0x18241cc4a31079 0x23438589c30b7e 0x20cc21d8b051302)) (q (w 0x20fc15380b30856 0x17ec41e847b1062 0x1e5c3fd88470aca 0x20d431d8839001a) (w 0x114c14d45bf85ba 0x20cc229c3090c66 0x17ec4188489054e 0x228e31d800d0f2e))) (q (q (w 0x20c415385451065 0x24b631d800d0f2e 0x228a4bcc55f1091 0x20d427d85bf125a) (w 0x166442445bf85ba 0x1854184857f0c62 0x20c415382db1066 0x141c385892f0c76)) (q (w 0x20e42df87bd031a 0xb7441a800d0f2e 0xb8444f8a7c8b7f 0x16fe2df88429147) (w 0x343cb846f1079 0x164412485b2925b 0x24b42df884a9323 0x272652985068b7f))))) (q (q (q (q (w 0x1f743b481831671 0x273e1748307122e 0x26f41ed8b1502bd 0x10bc21683c7026e) (w 0x16d441b843b0882 0x141c38589810e2a 0x24d4110820f0cf2 0x1fe442285fd14ee)) (q (w 0x199c35b82fd107a 0x2cec48b89cf0462 0xb7441a88450ff2 0x8842838709127e) (w 0xa2416582db126a 0x16fc42685fd14ee 0x1e5c41882a71066 0x10ec41e4137801a))) (q (q (w 0x20c414481370bb6 0x141c385898114ee 0x212c2df884d0bfa 0xda41ec83dc826f) (w 0x57e49f89290b26 0x20f2107c4890bf5 0xd1209bc1370eea 0xe8217ec1b7113e)) (q (w 0x20fc23d83d986e2 0x11045648355128e 0x1d5c4cb8565107a 0x17f41f885010c1a) (w 0x10b64da85b087bb 0xf74280c8391265 0xff428043dd8bfa 0x43455d83dd1076)))) (q (q (q (w 0x1e5c49681370216 0x17f43218849001a 0x213416e88351096 0x17b44a343dd8b7e) (w 0x16fe45184508a03 0x1ddc0c687bd07ba 0x4dc0c187dd032a 0x1fec0068797125a)) (q (w 0x4de16e8835108e 0xb760068ab70f2d 0xf760d5889f0679 0x1f7235bc12b0291) (w 0xc24183884d0992 0x1f7407a829a8eeb 0x8d44268b1b0992 0x20c415388330eea))) (q (q (w 0x4dc25d800d0f2e 0x2bc088413785ba 0x6ec3bb87bd0096 0x343cb81790386) (w 0x18d2057c1371082 0x2bc3ee8671099e 0x17b409b8841035e 0x12b416d89428387)) (q (w 0x28c43b242358bfa 0x10042ab8917072a 0x29643bb88490096 0x1ef40dd82e305fa) (w 0x20f4238835b046a 0xba409b88410c8a 0xbfc10e8309109a 0xa9c4198305108e)))))) (q (q (q (q (q (w 0x1fec00687971062 0xbf6240866085bb 0x210432282dd1076 0xb764258843026e) (w 0x19d452e80af0485 0x17ec2aa876b0ec6 0x191441e835b08e2 0x343cb81371082)) (q (w 0x2bc12184408803 0x1d743ab8675132e 0x191441e84710166 0x1e5c41881371082) (w 0x165434240af801a 0x4b420082870c3a 0x211441b87f90afe 0x211c17f821d043e))) (q (q (w 0x11c42fe87fb060a 0x20ec41e835b015e 0x17ec42588430aca 0x191422d80c305d2) (w 0x1f74267883f08ee 0x20cc184884d060e 0x343cb8831054e 0xb7425d81371082)) (q (w 0x20fc23b85fb12f2 0x210432282dd099e 0x1f74184884d026e 0x20c41538833060e) (w 0x10f2057c00d0f2e 0x11c41ad82439546 0x1594425857f1076 0x17ec42488430aaa)))) (q (q (q (w 0x17b441f847702fa 0x213405785d90bb6 0x20cc41e80b30612 0x4dc4208645054e) (w 0x2be418800d0f2e 0x1d6c2a0828714a9 0xb7637689df022e 0x110425687330f79)) (q (w 0x11c41ad81ed05ba 0x2cc3fd88471076 0x2bc14c8555107a 0x20cc421857f0bf6) (w 0x4dc4208645054e 0x159400687971062 0x4dc42086450bf6 0x210432285fb12f2))) (q (q (w 0x91c0b94401826e 0x133c15f854b0fba 0x2c3c13b83670976 0xd041a1844b1236) (w 0x1b9c2f681c31252 0xd6c4a5843d109a 0xa6442180c3007a 0x1fec423855f0536)) (q (w 0x20ec23080af0166 0x11dc41f842b0902 0x19141538833107a 0x1e5c41881371082) (w 0xb7421e40af801a 0x210c1ad857f0aae 0x120441d84610166 0x20f423b883f0856))))) (q (q (q (q (w 0x1e5c41881371082 0x10040578849001a 0x24a422540af9096 0x70e23885d0826f) (w 0x296c21e4277895a 0x1e5c0578ab685bb 0xd6c220400d801a 0x32c22540af88da)) (q (w 0x174632285248803 0x93c2fd46718382 0x1a1602f89ec849f 0x1cce44282a310a5) (w 0x22d23bac4a31451 0x64c28347778abe 0x1ef623184c3094a 0x94a338c4850ce1))) (q (q (w 0x20e606984c50302 0x9f416987431479 0x48a422c34f069a 0x1ac092489f834e) (w 0x24b65938b2a9147 0x229437389290ce5 0xd2c230847f086e 0x22724a1c349069a)) (q (w 0xd24528494b8aca 0x10342934979869e 0x12140e08122936b 0x694032811e939f) (w 0x280623d89d693db 0x141a513c1b30245 0x60c2834a298312 0xdc42b283c8947b)))) (q (q (q (w 0x294e2fe869c94a3 0x294a52dc6390bf5 0x276a52ec5fd16aa 0x9f42f54aad924e) (w 0x17f42f7834f069a 0x2b1255bca6710a6 0x2ae61a4834b08da 0x117255dc3790a9d)) (q (w 0x1dd2562c03d08f6 0x2ab43684ad588da 0x1dd42518088955b 0x214c45082d308c6) (w 0x2b8645c88ad0afe 0x118c532895f0ee9 0x2bb61a588a11172 0x10f2399c6450e65))) (q (q (w 0x2c161a4834d0166 0x1bb42ab811713b5 0x22b42cc8775116a 0x10da587cb431172) (w 0x277c532838b09fa 0x1c6c39189290dae 0xd341a58a210ab6 0xe2a27ec34f0692)) (q (w 0xd2c4568557155a 0x9bc5764aad8692 0x11ac55b840084df 0x2ade2f8834d0696) (w 0x141a58ac4c314a5 0x2c144294b1b82f2 0x81c11e8342960b 0x21162fe88449657))))))) (q (q (q (q (q (q (w 0x19da59cc06b074d 0x1d441b467785aa 0x17f43a14b478ace 0x1ccc5a385fa9693) (w 0x15b445a473390da 0x2d3e2b385fa968f 0x100437a89811609 0x2294450879f0be2)) (q (w 0x1ccc2308477090a 0x1cce436834d0696 0x1ccc4548ab91141 0x252e4a58af70aaa) (w 0x17ea55cc2a710d9 0x2ae43cf847f1296 0x198444e494b90a6 0x11fc4a586ed15aa))) (q (q (w 0x22e44298ab90f3e 0x252e45087331152 0x131445e89770fc9 0x2bb444284bb0986) (w 0x21b44a588a515c2 0x276a4a5c7331152 0x153a4bbc8ad0ab2 0x15941b88b25158a)) (q (w 0x2b56151886c958b 0x1d0c3a884051159 0x22e42f785fd0946 0x2b54442863b117a) (w 0xd3c1a6827d1142 0x252c39988a910da 0x17bc422494b90a6 0x190c31b8885117a)))) (q (q (q (w 0x22e425185fb108b 0x22d42b587331152 0x21b4429847b1296 0x130c52e4ad59142) (w 0x1ccc454834f069a 0x2976436827d0be2 0x21b452e826f1179 0x252c45a87331152)) (q (w 0x22e44298ad5114a 0x22a4137886c94bb 0x22944a588b50e66 0x2adc436426f95aa) (w 0x2b5445287331152 0x9be45c826f117a 0x190c1378b330f3d 0x22d42b58a5d110a))) (q (q (w 0x190c0a0426f9296 0x1dde4a5877694bb 0x214c42284a31141 0x22e439988a910da) (w 0x22b2422c94b116a 0x21142fd44fd89fa 0x13f442947778eee 0x227439988a910da)) (q (w 0x11fc452846104de 0x22f227ec7771142 0x2bb42618845961e 0x227427e88370ada) (w 0x11fc45288a104de 0x1ccc454894b116a 0x9be436877708c2 0x1e7a27ec079013d))))) (q (q (q (q (w 0x9be429826f1572 0x822399c4c50a0d 0x7a414e477783d6 0x9bc4a5c0e910db) (w 0x2ae60f48208956f 0x2b560728055024d 0x2ab211cc0e50471 0x1dd2556c46307fa)) (q (w 0x118c45c89db13a6 0x2bb631d85a28eeb 0x1abc4c58885011a 0x15642fd883715c2) (w 0x227424387750aaa 0x9bc2d288ad155a 0x118c45047759142 0x18dc13388bc955b))) (q (q (w 0xd2c2fd88b90c86 0x2112133c55f1142 0x227445c84a31286 0x157c4508267090e) (w 0x99e3ba88b5155a 0x9bc23f80e91331 0x3a414e8267114a 0x99e13388a504de)) (q (w 0x22141578ab7106d 0x214c13388a90d76 0x99c45484851256 0x49a3bac26f01d2) (w 0x1f1444e81b5073e 0x10f424b84ad08ca 0x12141a4834d087e 0x2d1c41b439f9172)))) (q (q (q (w 0x1554456897913b6 0x48c0da87c4908b 0x12141cf80ab016a 0x22742328390873f) (w 0x6d40948acd0086 0x10fa495c3490696 0xd241a680b5095a 0x1f1405e892a8693)) (q (w 0x39406d83470692 0x1c8c36b89df073e 0x12142aa85f3108a 0x9bc13388a91172) (w 0x22844298775114a 0x2544035889c868f 0x1f942ab883701c2 0x2a2c0fd89db12ee))) (q (q (w 0x4b43a88757127e 0x22d445e82d30bfa 0x1aec3208639110a 0x229442983470bf6) (w 0x9bc24288b90eea 0x99e13388a9115a 0x4921a3c06b0751 0x2902011c0230056)) (q (w 0x8dc2d143498072 0x82c4c5854d0532 0x49a1a6c06b03d2 0x1dd6241839f80d6) (w 0x1f162b480630411 0x2334475846511b9 0x2ec05e86f28fcb 0x8ee11d8364906f)))))) (q (q (q (q (q (w 0x82a422c25b1359 0x29b212ec1e504ba 0x227625284bd0302 0x229625185fd1269) (w 0x22f625185fd1675 0xac4495c2a30f35 0x2b405b86569287 0x25e6251865a92ef)) (q (w 0x2c00880150e39 0xb6c50749998f5e 0xb6430849ad8bfa 0xffc0c3850a93b7) (w 0x1cde39b8340941f 0x1fe2556c3090c7e 0x247c40e4ab78ace 0x1cb6396859695c3))) (q (q (w 0x2c1625482d714ed 0x20b2587c1e90531 0x197c3064b259692 0x197e40e857f138e) (w 0xa724dfc0f7137d 0xefa5a3c1e701ca 0x11221dfc0e501b6 0xd24093499b9336)) (q (w 0x2d460d383409693 0x20925a9c249067d 0x128c0e3856d15c2 0x72c21586dc95c3) (w 0x130c30d4b55839a 0x128c53a4b578bfa 0x2d661ff850c94eb 0x2d6e40e857f138d)))) (q (q (q (w 0x27f2024c0490ee5 0xfa413c4b5d8612 0x15fc4124b5f8a9a 0x15542b6881d138e) (w 0x2d8615887fc938f 0x1ff2399c1830e65 0xa9c3fe4b63855e 0x140c2d5865e96cb)) (q (w 0x1c2c2fe84c316ae 0x204423184a30ec6 0x207448f880c96cf 0x18ec2fd848716d3) (w 0x118c5b38b6b905a 0x71c35d88190946 0xa8c3fe4b6d9022 0x118c2fe8b6a96df))) (q (q (w 0x2db440c8b550946 0x71c5b788050d76 0x16645a14b6b9022 0x1d0c2fe882d16df) (w 0x20744068a830dce 0x7340e585fb090e 0x204423184a30856 0x2dce151880496e3)) (q (w 0x20945b887fd0c86 0x1aec5b94b6b96d6 0x2dae3fe8b6b1032 0x1ff42b382a50ff1) (w 0x131435e4b6b96d6 0x6cc40c87d90f72 0x1ff40bc81c1034e 0x2d425686a88d7b))))) (q (q (q (q (w 0x1ff40e381cb05b6 0x71c0e586a896e7 0x9c410546a98ffa 0x94c0c3877303d2) (w 0x121440c8ae1098a 0x38402f87d90252 0x200421580c3077e 0x2ac4b3880d16d6)) (q (w 0x21b440886bd0d52 0x20321dfcb6b1002 0x20b4412881d0dd2 0x1aec556855f0ae2) (w 0x7141df84a31032 0x2dac40081c71042 0x20445b987b90d7a 0x1aec38d89c6877f))) (q (q (w 0x128c30588190e86 0x2092305c1cd0396 0x71c2af857116d2 0x20643218b708ee7) (w 0x260454c49c78d76 0x1dcc4e3882516da 0x10ac3fe83bf0c16 0x15c435d43bf9022)) (q (w 0x118c2328819101a 0x1cda1dfc811077e 0x17f441683090c76 0x1af45b98b550f72) (w 0x2064412846316da 0x20840e286bb138e 0x182e5b588011022 0x17f441683090e6d)))) (q (q (q (w 0x2a7a39bc821038a 0x7340e587370e86 0x1cde5b987b90ffa 0x20b42fe86dd16cd) (w 0x72c25187370c76 0x2dac400842b039a 0x1af4305855f104a 0x1d440c460b9022)) (q (w 0xefc3fc860b0d7b 0x182c23186bc8c17 0xefe40883bf0ff2 0x17ec2b382af0ff1) (w 0x157c5b8460b8ffa 0x203440e8b41104a 0x118424284871032 0x201440881c70c16))) (q (q (w 0x18dc59246bd877e 0x2d0454188250dce 0x7340e381cb0946 0x20b437488248e6f) (w 0x1cdc40c86390c82 0x204421581c708ca 0x1ff41df880505a6 0x1d4409647378d7a)) (q (w 0x20b441285fd0e86 0x7340e586390c82 0x1f6406180368ee7 0x1ac0bc819d024a) (w 0x1ee415787f912ce 0x118c3548b730156 0x121c3b988190946 0xb4c2158737101a)))))))) (q (q (q (q (q (q (w 0x20441df88050ffa 0x1e4a01bc81d0d7a 0x1ff21dfc03716ca 0xb4c40246a98566) (w 0x1af63fe86450ee6 0x45c14686090a7d 0x1b9c37686630e86 0x71c0e5843d0de2)) (q (w 0x1a2a304c7fd039a 0x17f4416868b83d2 0x1fe40e681cb0e86 0x10ac01b87930d52) (w 0x20141df88011022 0x17ea1dfc7fd05a6 0xa3235ec6bd0902 0x1bc43738663077e))) (q (q (w 0x1af440c84a30876 0x159c304835b101a 0x72c40e86a90ff2 0x1ff4059842b038e) (w 0x204401b879308ce 0xefe241841a806f 0x239220dc2c50519 0xdc41446098906)) (q (w 0x1af61f08528806f 0x1e4a39bc6030db9 0x4640db81ff0092 0x270c19f83410492) (w 0x1a344ef8b170f72 0x15645ad87250e46 0x7a42fd87f908c2 0xa642a28811103a)))) (q (q (q (w 0x20840e281c90536 0x1b142ed87fd038e 0x17c4400863b0612 0x20a401b85ed105a) (w 0x12425c88248093 0x20b42f888010c76 0x2dba024c0370bda 0x121c30541c58abe)) (q (w 0xa645b086290f26 0x20342b381e91686 0xb4c15786ef0ff2 0x71c408881d1052) (w 0x17c440085d70ffa 0x7144128049100a 0xde01b85ed105a 0x20043fc894b0f25))) (q (q (w 0x1ff41518b6316c2 0x72601b88150093 0x17540bc83f113b9 0x14fc162857d068a) (w 0x1bb43318117051a 0xd6c05980af0de2 0x20643c9880d0946 0x11fc23d8829103a)) (q (w 0x17ec408846108ee 0x71c0e582730ada 0xdc40a87fd039a 0x72e0e488050c86) (w 0x17ec23f82b30f25 0x20143218037102a 0x1ff40e587f90392 0x72e1b383a48393))))) (q (q (q (q (w 0x20020e4c55f0391 0x159c3fc8973054a 0x1ff401b881508fe 0x1e4c3548ab683ff) (w 0x263440641ff83fe 0x191440c846f1682 0x209401b8815038e 0x1aa43fc81ff0392)) (q (w 0x1ff440882a71002 0x203225cc829103a 0x11dc23d88191682 0x20a425c85fb08c2) (w 0xdc40a81c7103a 0x7fc40881c9104a 0xdc41aa83a48973 0x1fe4406853f00d6))) (q (q (w 0x1d5c2ac85571516 0x15fc2fe860d0cbe 0x18ec251881d105a 0x1aec2fd88291032) (w 0x71c25c879308fe 0x209401b8815039a 0x71e0ff88110392 0x20540e380491009)) (q (w 0x17c0944037806e 0x71e06e89948093 0xd120e4c47d1329 0x99c3cf41cd858a) (w 0x99e1a786b283ff 0x71a1a7c34f0a55 0x11ec52841c788fa 0x9762b1825c8973)))) (q (q (q (w 0x1002295c5570ea5 0x11b45a044018be2 0x158e00286508a7f 0xa42305c55b1311) (w 0x96c59542918986 0x197e0c6886e8ca3 0x57a04ac5570129 0x17b44cd415f899a)) (q (w 0x98e26182628d1b 0x158a354c5ed16ad 0x11c4305405780ae 0x182e237865e8ac7) (w 0x2c8a0afc3f502bd 0xeaa32fc3a50056 0x1a4a359c4990942 0x88411882b904ce))) (q (q (w 0x287430688a70c36 0x299c49786dd0ed2 0xa04067891b0dea 0x99e01b842b0bde) (w 0x88411882b90d25 0x287430688a70c36 0x1bd4533892f0ed2 0x19241b580d50896)) (q (w 0xa3c137866b0cda 0x2b02140c0370bde 0x183445382210572 0x299c4978769143a) (w 0x1a4a336c0370dea 0x1d442bc860d0442 0xbdc36e87430ec6 0xdc2f782930572)))))) (q (q (q (q (w 0x2e40a286948e4b 0x1b7450e82850756 0x187c3b18769125e 0x11141b4834f0e4a) (w 0x194c32a86570cda 0xa3c13780d50196 0xa0601b82810bde 0x1a4424681450265)) (q (w 0x1934393858d0b26 0x186c11082b905ee 0x19ec50e860d114e 0x19fc336892f0ed2) (w 0xa0448d86f514ce 0x17bc147826f04ce 0xd6c23286a10856 0x4ce01b835706ba))) (q (q (w 0xa4c32b834f0e85 0x1124453836b019e 0x9bc494893f088a 0x51601b85ef051e) (w 0x1b9c30881330875 0xd6c1ae81450ea2 0x165a099c42b08ca 0x1a6439a834f0afe)) (q (w 0xae417b82210bd6 0x183430883690526 0x1124453861b0af2 0x24a449f875b088a) (w 0x4cc21b86e713be 0xdc21584650bde 0x51636c84368267 0x99e215846506b6)))) (q (q (q (w 0x1aca0ecc03703b1 0xdc541843d12ee 0xff42bf82cc8503 0x14c0f382088527) (w 0x12ac547843685ef 0x2e2246c92f1302 0x2e601b86490cd6 0x17ae26484c511d9)) (q (w 0x17ac3f684c30fed 0x19264b784468bd7 0x232a335c9850259 0x1492336c40307fe) (w 0x25bc48d467b8d7a 0x1a5625184630a06 0x32c06780d50171 0x1b6618789f88d7b))) (w 0x26f2392c2d50c21 0x14f429d83c70b06 0x583806e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14499438098204019703812),(5,1053962173398220933),(6,1376296),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(15,972865490711134341),(17,972885831676248197),(22,108312969494662),(25,128450951049373550557331463),(27,35),(29,113260906021007),(32,13356163207),(36,7969754636150751002757),(43,13490266247),(45,8560081976655388745861),(48,106390084249006641368006681),(55,13356032097),(56,2292179711696774792755624393572369),(58,1843241),(63,16175079625),(68,1535796199658586172),(70,16040517807),(73,140753059455129),(74,2535581005433961199962053710848008),(77,1080963973643771957),(81,13356032126),(87,102762421346446116274118676),(92,163423802254450952530827460612),(107,118476722705714804257079302),(126,963870386419859607),(128,633896030576466281221019943071),(139,3481957),(150,14020088513050473963580),(151,107901241469467436509331485),(152,972865490711117959),(153,2576175541549289389421073097367607),(155,124825944703176459210506262),(159,72845455238512379174199438),(160,17181843672),(162,2109598406346506581414622848909320),(165,140200014766233),(166,5192876272810746995954826945470609),(171,117657945448500),(175,124826276857160326758129737),(176,140202632290463),(179,7416352313389977116820),(181,999917878961954969),(186,2576168112700828905866535981408297),(189,1785062519713513710875546589773832),(190,16175079640),(194,15975150612950527803412),(225,102762421323924269040902169),(226,2089201),(227,118210990121107),(228,118210990121110),(229,8560262138234817019975),(230,1153027619291398205),(236,247610980104290664207699984388),(239,11544076420),(248,819750800968704134),(252,2576175540341064627155385100779568),(253,14093884498192089227295),(254,309519165997544756919897989124),(255,548888),(263,9445777924012505628824),(269,1008906378532003865),(275,819742001922236439),(276,77380144857965164930662604),(278,2535568626033715987675235796721724),(282,314474553264204533479919493149),(284,972878135094837383),(285,1144046262788145329),(287,113260906135695),(289,2190757759251544668354817846444052),(291,131401304367238),(293,14093884498192089202719),(295,1153061707239325911),(297,2393564522011669832017055712542742),(302,132502896582792),(305,2576106206630961632929005114220566),(307,257522056942897136030431387656),(311,1491011),(315,102763306808172203745714201),(316,963883583378350214),(320,31058091870267404045425355146334599523536998932486),(328,38388006895679902000275509),(329,2535581005434293326934769056317472),(347,846786653651258485350775316511),(349,130870721258093759498174490),(352,633896029395852146353091379345),(353,855787295844065437),(358,309517654397557393561750044704),(366,7221379650771543236786418746949652),(367,117268165960611931365933084),(370,15790975944126590918748),(371,12685009052),(373,519972560624373217060127971893758233247778),(378,115457101795695840444506143),(379,8560113501852780404871),(382,17181712585),(385,140754602672223),(389,8633945526239057166495),(396,2535551290943898797158613677056029),(399,5152326315231292019856965930516564),(400,1144019871287656606),(401,1144019871287582878),(402,140203907358903),(405,13691822212),(407,9445818464103182475345),(419,70125667467947571225632921),(420,7969961814377993674887),(422,76775645027629959929471129),(423,27381235811),(424,887298196832829572),(425,896305396087570564),(428,107599010100150317097787465),(433,11953940561512800755716),(434,1144046262788145326),(438,1468216364308684806),(445,1053947328648847525),(451,1144031963700494431),(454,104465886863513),(455,633898146528692006746655572128),(457,38388006895679902000398389),(459,34156139297190099395354641),(461,472931483014005526003802611741),(463,7969898756287098986646),(465,7674750867053080813704),(469,15053020595190753755202),(471,923326993851793540),(474,932334193106534532),(477,986377388634980484),(479,77380144799410671112683673),(482,309521885453440587979123294228),(484,8560262140434176327816),(486,77380144857965164930400428),(489,13023964333070158102580),(492,8560262145932204253380),(494,579414276066963901515499298961),(501,37783433260371048564957213),(512,103366404595866019574505497),(514,14020088513050473963612),(521,14020088513050138026021),(525,11364045558875070693396),(534,14130714927699797540944),(537,9445602264932722991264),(540,1967626492090101650069814245589012),(547,12617996333166656798742),(550,62870636653085369849487502),(552,77379886400860856299806865),(553,9445881502955711504567),(572,38388006895680449608409117),(582,126035128930331057606770765),(585,15570378887),(590,106390158035981287140098077),(595,999917877820309556),(602,15034196124),(603,14130768977492731273276),(604,118211258949768),(606,102762273731957281459183645),(607,7121298993149721706653),(611,1144034165945630846),(617,963859941059395735),(619,963819254229573684),(620,1724948484660625468),(624,16175079577),(625,309517654471344368206515503124),(626,20771378191898562058808354532296720404),(632,102763306745121808962527257),(638,62871706577752443885592712),(640,314465183129844807774209490964),(655,15570616391),(661,111225787599526599590420497),(667,118761684983831),(671,37783101282034714451451940),(674,1153061707977334967),(675,63140865368410444705342629295335899156),(689,99135643833552435346219033),(699,869295344739147911),(700,1720444884563615838),(704,111225344864159682825683021),(705,3969686470582679748221268326546125840978395172),(708,122060287959111),(710,13429734148748914294828),(711,812119194395110487953636663321),(715,1648379043718479918),(721,1144046262788087982),(730,3547423),(735,77379886400846562447302801),(744,8302034753247350628512),(757,1144031963700273247),(771,8376944686985294753913264056713253),(772,8301940149613870915732),(773,3579051200253008257049),(777,123709487833241),(784,1720444884026638398),(785,314474553079782137537204191280),(794,124825944730198057176080406),(804,13023824702788266934294),(805,109959484973125),(806,14352044302795457003554),(807,102763306749625409193877524),(808,77379812613877415105822880),(809,14647012050793696116740),(810,14942159955973048942596),(811,15089733908562725355524),(812,864774695030267928),(813,126035128795223068785541180),(814,14020088513050473570349),(815,8560262138234951344264),(816,17181638857),(817,3547445),(818,314466089824209518745889587232),(819,14499618255385133416482),(820,2393557093766823631470801103085588),(821,7708197100478707265419444872511524),(822,1080973868241920017),(823,9371635123209427206198),(824,1013431976714576025),(825,12618144956902162473030),(826,3547417),(827,14020088513050473668653),(829,9445746396616225054880),(830,83572884127879),(831,3449175),(832,3547421),(833,12752183471),(834,7969754636151019479173),(835,3350817),(836,115759001083088888255914006),(837,140200686051497),(838,945889557857576023181557948438),(839,14794766178158820032578),(840,14942340130748496445506),(841,14610298719827390726178),(842,309520676712115436784521445398),(843,963857191877664901),(844,15089914065743839068194),(845,93394131665628081068408852),(846,14093884496543291547703),(847,38388006895679902000398401),(848,38388006855147505353941023),(849,314474552157368362210888507414),(851,104464745152564),(852,14093884498193632993367),(853,314474553264218049226603929629),(854,8458022326779910829354518493823029),(855,15973810273),(856,15570165857),(857,123314344747336099095494722),(858,1032479775865302696979031826468),(859,85839452097665674579779604),(860,80273342496875),(861,127558449897625),(862,215421516141055859897210675204),(863,633897844481704544924962390160),(864,3547457),(865,3252551),(866,140200686051503),(867,29319661241973535297241117),(869,756685010740740136),(873,140203907678424),(874,309521886228293921513503588400),(875,3514697),(876,1153061707440464031),(877,103669226351078687398985736),(878,15385134061506068627506),(879,80273342496868),(880,729663412976517220),(881,900800198816596040),(882,309521885637935051961304080413),(884,314474553079768617940953825316),(885,309521885785468468857410125844),(887,309521886228262385869476298788),(889,80273342496852),(891,15348263093557152038974),(893,20771479603946579948194065947702886420),(895,5903665252851260727429),(896,864771401797632064),(897,80273342496892),(898,1013428677844263110),(899,1143994578694602878),(904,314474552157359355011298205721),(905,1080944183911415920),(907,963850593599782998),(908,819735405523927094),(910,684627416702812184),(911,812122821762932697843544236040),(912,1008886589873487968),(914,14020088513049064382509),(916,80273342496820),(918,1765472634030112814),(919,1783487032539594798),(920,657604719426961424),(921,106389051208817217095589913),(923,126035202699298451896287282),(926,38388006850642805409636383),(927,314473646569853334957396074527),(929,15237560108916392214578),(930,7084373967159050666048),(931,107598382910851808959569961),(932,85766269542453),(933,314474553079800153584981114928),(934,4706053878899433496267874852995204),(935,11879620740),(938,540425225560827177691266369660657860788228),(943,812120101089506725772176728081),(944,85770296107069),(954,8301940149613870915734),(955,1044928033289470087),(959,824242854582845492),(963,1013430327178879174),(976,130857454461097),(989,15680218908594258329636),(990,106390158035979087915786269),(994,905316444975431813),(995,9445881489758954578080),(1005,711649014467035166),(1010,117661166960729),(1011,689133764974657566),(1028,106389641527147772021833753),(1029,126035128867289459990429732),(1051,707149264137011284),(1052,2393564521407059343750801230389277),(1058,8633945523490613698722),(1066,812122821762973238486863740936),(1078,12282306710),(1091,118210788769887),(1102,240188780625134525140777033757),(1103,7969862721992052097172),(1105,7969898756286629200020),(1106,314474552895283167754157989920),(1107,14093884498192559169598),(1109,14130642861308592717856),(1111,106115154305174),(1112,981897982156210240),(1113,1153027619761283232),(1115,106390158035981287140532256),(1117,869299739899117598),(1118,2576175540340953888138649257287712),(1119,2576106208444534865831480120311828),(1139,981902380337037398),(1157,14093884496544365264951),(1161,972895730301067411),(1162,13577880060690558484528),(1163,14093884498194169839678),(1164,14093884498192558907423),(1165,103367511432038939215175702),(1166,6383316631413488566420),(1167,309519165702405864438230491172),(1168,9408893426020367302818),(1169,1720444882952806462),(1170,8855256897381701705751),(1171,3416421),(1172,3383639),(1173,819738699427651608),(1174,8560262142083645120710),(1175,3416445),(1176,62870636594536924620849285),(1177,309521886043776935682948923472),(1178,309521886043776935682948923424),(1179,544759509646406076895413289100),(1180,12617996333166656643094),(1181,12544200349122673844244),(1182,999917878961758361),(1183,3383679),(1184,3137917),(1185,100065759207477),(1186,38388006873161902319960095),(1187,292182262422707962826025254932),(1188,14093884496542821785631),(1189,118209782292633),(1190,309521886228302930912586989648),(1191,141295566454848),(1192,8302007698110253547656),(1193,7969862721992052097160),(1194,119307279958088),(1195,119302649348120),(1196,119307280056392),(1197,119303454654488),(1198,3137877),(1199,2810197),(1200,2535581005434108737882547498123296),(1201,141304357945408),(1202,141295700901952),(1203,905316444572688532),(1204,869283249036984350),(1205,65287639638491247896166430),(1206,77076142159802075190575246),(1207,2892119),(1208,3137889),(1209,1049457474863030425),(1210,3121461),(1211,123615801299355078483943430),(1212,126035128817741066922393660),(1213,140751985516713),(1214,13134550210373355077668),(1215,140200014766230),(1216,3416405),(1217,2892117),(1219,103668968123693699798007840),(1221,127556637876393),(1222,1044953324540321961),(1223,3514721),(1224,13577880095875534782568),(1225,47152460819958130486222870),(1226,118761685852310),(1227,3449173),(1228,981897982155882520),(1230,9445881489758954447001),(1231,8006751703237483102272),(1232,9371923354684687646792),(1233,1866199586675566982899421140910088),(1234,131948442361897),(1235,65287861012938630558646300),(1236,7121168378863580069916),(1237,725165861937512478),(1238,14020097521897922011165),(1239,119307279859764),(1240,67101249760377172994998414),(1241,8006589573650897764380),(1242,77379554490087314904318097),(1243,109956867596340),(1244,38388006873161902521286687),(1245,15200554017583478210592),(1246,2150158270771006118241827568320546),(1247,118209782292615),(1248,62871559003799854209179781),(1249,8633945525139679756445),(1250,6715317452202982998039),(1252,2576168112700238546999185020272672),(1253,2576175533993503016825790451154975),(1254,9408893424920318804130),(1255,1013416029299327124),(1256,119307279974472),(1257,2924885),(1258,2109620692289638961272484285153300),(1259,122060287959241),(1260,963870386419851397),(1261,14020088513049064284205),(1262,240188176162224716727684694036),(1263,3514709),(1264,725163659089150004),(1265,8892375584755768656008),(1266,725165861937872960),(1267,725165861937872926),(1268,127554691555464),(1269,14093884494344268505150),(1270,6235715653377287422097),(1271,905316444773875824),(1272,14905446625006743552034),(1273,38388006850642804872568861),(1274,140202229637303),(1275,314474552120375782775898505247),(1277,106390084249003342833516576),(1278,9445818439365110866080),(1279,309521885305853122939820679188),(1280,14899929289),(1281,118209782243481),(1282,14020097521898996146236),(1283,8892235973167320187016),(1284,1711437684973142076),(1285,12654903335411560087584),(1286,841859680088985406196563836948),(1287,106389051217824415410806801),(1288,109959485071449),(1289,314474552157359355011298205716),(1290,9445746381770938777757),(1291,109957673066548),(1292,1144014369366482997),(1293,7969745628951496278151),(1294,208915598762076),(1295,1711436584052072507),(1296,107598124629397786098835497),(1297,900819987542515766),(1298,900803494868099096),(1299,7969862720892540469396),(1300,106389051217826615440973855),(1301,968374535333118076),(1302,14093884498192089145375),(1303,141295700574272),(1304,3449161),(1305,103368729025237493637333062),(1306,2109610787560398836092709978243080),(1307,105558753845289),(1308,1080973870121197640),(1309,11140980807),(1310,106389051217826615440695321),(1311,9445881489759759950000),(1312,972895730301067417),(1313,1589839396126556220),(1314,309521885637926044763861516320),(1315,130857454723273),(1316,103367843486943064869191750),(1317,1148522920621867038),(1318,2793801),(1319,140753059455191),(1321,14093884498192558989367),(1322,940942028867007175288410374204),(1323,3121495),(1324,633898146528692003996467200157),(1325,140203303641304),(1326,16175005889),(1327,314474552489432276835339001887),(1328,633896029395829624506663829661),(1329,12581242475300793319484),(1330,103366625961301253502320695),(1331,3514711),(1332,109413689114721),(1333,900825484295184448),(1334,12581116359116990382112),(1335,1080963974516547638),(1336,963870381587210265),(1337,14094388937636923261046),(1338,102763306790159455443656724),(1339,309521885637935054162676383776),(1340,131952670539801),(1341,1837530228068040750),(1342,77379886400854259230040221),(1343,117659019165721),(1344,972895730502393991),(1345,102762421323925919114084425),(1346,106389641527148872540094481),(1347,900819986737045558),(1348,968383333506023478),(1349,3449189),(1350,841859676731696000829403840564),(1352,85767611424789),(1353,12987449133546133454880),(1354,3121493),(1355,14056833363716612849684),(1357,15532572889613377093652),(1358,1144024264971296837),(1360,14056905430107817787428),(1361,12581165904211053658180),(1362,633898146528692006745246269599),(1363,12544457057050414456900),(1364,648571678091714612),(1365,3547447),(1367,8633913990596103823522),(1368,12544200351321898524740),(1369,1157493831026343988),(1370,1711437685778513980),(1372,1044935730206638216),(1373,127557778587783),(1374,14056905430107817787460),(1375,8855337936885488721989),(1377,812122821652252239999162458182),(1378,118210990358696),(1379,309521886043754414385807376404),(1380,37783322674486047780020244),(1381,124523971592764575579807764),(1382,7969898751339095335045),(1383,139650191573033),(1384,8892303539258976182408),(1385,17114734814),(1386,7969898763983680381063),(1387,14610298737421724516418),(1388,314474552489441286234153910304),(1389,314474552489432276833996636191),(1390,3481969),(1391,13023910282177444184112),(1393,314474552120465855868293079069),(1394,141304357945456),(1395,1080943081043664937),(1396,141295700902000),(1397,1148538865956675741),(1398,9482707449202274214062),(1399,2924873),(1400,100059920629785),(1401,12214345753),(1402,12886392857),(1403,3481929),(1404,66497856775238581375606917),(1405,39881383643391652943156546327947608200),(1406,6494006103054195196039),(1407,102762273731957281459380292),(1408,6715326459403781218327),(1409,8321835045),(1410,309521885637935051962109394973),(1411,12618253041644019048518),(1412,12282355871),(1413,12544673229832528240722),(1414,103367511432038389325045782),(1415,12752183465),(1416,240188780625143531241661005846),(1417,2576175538829722858170914877866001),(1418,115457101809195093984813111),(1419,102763306749625409194074141),(1420,125731864331660682236395552),(1421,12987232960764153921624),(1422,8458074323888559693652228924153924),(1423,15385071003414905503812),(1424,864782941971464232),(1425,8560262138234951237764),(1427,8560262142083443769477),(1428,963875879145349161),(1430,105564391243829),(1431,13023815695588878073876),(1432,1157564750667579456),(1433,140753059258521),(1434,140753059373209),(1435,240188780772721990180549165076),(1436,70125667467947571359850649),(1437,2576168112700718175857000131002400),(1438,14093884498194169970782),(1439,1144046262788169902),(1441,17114710248),(1442,122608969900183),(1443,100616656593031),(1444,65289927183388373549236359),(1445,132506722173121),(1446,132505648308417),(1447,17181638825),(1448,9445602264933595340953),(1449,1153027620231151665),(1452,106389051208817216156074001),(1454,77380661380287484403196064),(1455,8560253130486008037510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1548710 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x323a9c6cd06d9 0x1dce2418075073e 0xdc26584cd1379 0x142c1e185068f27) (w 0xbae01b82ea8787 0x195a001c0370005 0xdc3294657806e 0x195601b86548ca7)) (q (w 0x1a623cfc03713e1 0xdc3494699806e 0x193601b864c8d27 0x1d52333c0370ccd) (w 0xdc4de4755806e 0xde01b89768f73 0x77a3ecc3f10ba9 0x49414d80290646))) (q (q (w 0x118c10688eb01d2 0x220450888dd00d6 0x1aba191c4610f66 0x132431085910ace) (w 0x11fc3d247f985e6 0x1fe400647fd91a2 0x159c00647f9855e 0xabc0064801855e)) (q (w 0x195632a879e900b 0x20362b8806b0419 0x204643984a31101 0x141a40ac06f0415) (w 0xe9a408c4c91022 0x2066035846100de 0x142443984a30645 0x1ac105881907e2)))) (q (q (q (w 0x20442b38a230c2e 0x13240ad83291286 0xcc41248769131e 0x1b0440282b10546) (w 0x62417987f90ed6 0x141c55a83229023 0x1e9240cc6170652 0x200440c87b30946)) (q (w 0x92415182b1100a 0xbcc3b586c10662 0x1d8c4978769131e 0x56c26481890ff2) (w 0x20860f4820a903b 0x2004410482580d6 0xcc412488051022 0xbcc3fc876b0d82))) (q (q (w 0xffc3c548218312 0x20840328829919a 0x1da44c7850b104a 0x2044400881d0992) (w 0x1b041988249100a 0x62417987f90ed6 0x2741f7823e9043 0x173c03281b10416)) (q (w 0x16bc1ff88db0f06 0x183c3e588c10afa 0x20842fe86e50946 0x206428583f1104a) (w 0x92415182b1100a 0x24bc3b4898f0662 0x20740ad84c90ec6 0x1fe43b586c11002))))) (q (q (q (q (w 0x276408818905e6 0x11a42d7c94b11a1 0xc8c25188251182 0x200440c881d013a) (w 0x56c30b83291022 0x263c3b1892f0992 0xa8c19882490ed2 0x1dac36088050562)) (q (w 0x2760c482f30ff2 0xc8e21e80370755 0x16e2372c065024d 0x4439047f987fa) (w 0x200647980150016 0xc436e82850171 0x6c0a3852f0142 0x184430684451236))) (q (q (w 0x24bc33f843b086e 0x1aa43b187651302 0x10ac0ff85fd117a 0xeaa297c5ed0986) (w 0xc41e888118cae 0x140c00d835f0142 0x10ec21b84451236 0x1da44c0867f131e)) (q (w 0x130c21587630eca 0xda41c548198bda 0x2852410c3f3103b 0x14c427148259386) (w 0x198c3a1882d851a 0x21be21f86f10dce 0x81a416c5e71059 0x2aba010c20b0042)))) (q (q (q (w 0x246a472c55103a2 0xc06b494388ce 0x35e0f58aba8007 0x20424bbc0a10171) (w 0x128c514498586ae 0x266e0ea853e9313 0x9e22a9c1e90aa5 0x1b0c1b649bd8072)) (q (w 0x130c09946c395ae 0x29409441338bfa 0x15fc27249c7824e 0x10da272c2db095a) (w 0x161c3dc49f19302 0x27e606e81228b0f 0x1d4a17ec64505f9 0xd9c58347538cae))) (q (q (w 0x1abc4004a118542 0xee41d9857b0d76 0x2f408f43b3877a 0xef606784488773) (w 0x286a50ac0750019 0x2ec1a94a1b807a 0x29460d88121017a 0x29922bdc57b0f41)) (q (w 0x120413c4a8f9252 0x3844a84a9988ee 0x117a54fc06b0906 0x118c2834aad81ea) (w 0x15ec4234aaf8946 0x2aee1538862956f 0x21f443182b3156d 0xece1d987af1576)))))) (q (q (q (q (q (w 0x218c2bd82a310f9 0x218c40283b3112a 0x8321d9c3b3112a 0x266c431457b83a6) (w 0x232447d884711b2 0x23cc2af89050aca 0x24241d98567142a 0x1ebe26185028767)) (q (w 0xe2a423c3fd08d2 0x2a0a431c53915de 0x2256306887d952a 0xe5429e80430af5) (w 0xd6c24f8ab08a7b 0x1c9e32687268af7 0x195a027c04f0729 0x1232464c0c50192))) (q (q (w 0x126c3dc448d8856 0xee602f83b88937 0x25f246cc47d1145 0x76421b48f386b6) (w 0x11141eb8b3c83b3 0x15ec1b644cd899a 0xdb632b86cd0756 0x183a366c58b0c1d)) (q (w 0x6ec3f746018c02 0x25fc43448fb8342 0xb5436649058fbe 0x180616486008d9b) (w 0x20461ae83691021 0x153a484c3090535 0x74410e497d83de 0xa6c14e82ff060a)))) (q (q (q (w 0xf5c2d8497f8766 0x181417a4ab187a2 0x180e30183aa85eb 0x181632b836d069d) (w 0x2ade255849f15ad 0x220c48781b314b1 0xecc3da882f0fae 0x2b060d487b69577)) (q (w 0xa62570c4c50fe9 0xc243194aef83a2 0xdac0228390960f 0x2cae0728702964b) (w 0x872490c3b31241 0xecc185421d8766 0x29f61d98a7c8617 0x270a1e6c3b30799))) (q (q (w 0xecc11449c38766 0x29861d98a608453 0x2a920a6c3b30299 0xecc1bd4aa58766) (w 0x27361d989cc86f7 0x11421c7c3b3071d 0xecc08044518766 0x2e1d9800a8203)) (q (w 0x42160c3b30581 0xecc00a40118766 0x29661d98a58802b 0x16fa1eec3b307b9) (w 0xecc42245bf8766 0x20961d98824908b 0xa1d9c3b311c9 0x1c0a001c1ff0142))))) (q (q (q (q (w 0x6bc3c840a181b2 0x1f3a472c9690f52 0x1ca25a0c1b30382 0x3c414f4b558016) (w 0xb7e32682de96af 0x193600580150e31 0x103e2078407098d 0x131e44b81a10fa5)) (q (w 0x1eda5adc9811505 0x2d8647d87cf035e 0x2d5600a801116a9 0xd041a282651241) (w 0xc2c422833c96c7 0x2484422834296cb 0x26a60d389a89243 0xd141a082ff1089))) (q (q (w 0xc7618e821c96cf 0x2da642780b30f35 0x1e025b5c2d30c29 0xb3c3cf4b6d80ca) (w 0x2cc42e479f858e 0xdac2254b6f8f52 0x1e3c05a879896e3 0x2cc3d54b739522)) (q (w 0x72c2254b7590be 0x2dc606a8b708397 0x279e4f38ac10f9d 0x1dbe0ce81a50edd) (w 0x1dbc3db81b10ee1 0x1dc603281288edf 0x15441f882491229 0x7a42b483a30042)))) (q (q (q (w 0x15062bf85408747 0x134e0e884d30539 0x2d8c17082e31241 0x21404b47b78c7e) (w 0x2ec05e8720922b 0x26a40ce87e29243 0x2dde01b843c9583 0x21aa5bcc1bb0f6d)) (q (w 0x200c41987c10f6e 0x7040da87c28f6f 0x267c1cf888896f7 0x181e3038a54933f) (w 0xc4618b83110439 0x1a14035866f024d 0x12fa18bc9a1119e 0x2dc00144bf84ca))) (q (q (w 0x2686201877c8007 0x5a5bec0bb0245 0x2dfe00580150022 0x21dc43581bb0f6d) (w 0x1ffc5bc47b78286 0x14ea5c0c85d10a2 0x120c4a84b8383a6 0x1fa454187f0970b)) (q (w 0x2cae5958880970f 0x1d0a3dbc7b70f81 0x443264b898a66 0x2e2e17f821c8c9b) (w 0xf0c46483d10755 0x41c058850b116e 0x2d92058c34b0986 0x9940a983c38276))))))) (q (q (q (q (q (q (w 0x79c5ab43d1867a 0x14c06f811e83cf 0x2326132830a916f 0x2e2a5a8cb51068a) (w 0xd744c24b57860a 0x3ac0788720930b 0x2e2e2ca861c96cb 0x2e3643b860910e1)) (q (w 0x1c845c2c06b1709 0x26cc1cf4b8f8dc6 0x1cda4d9c9e70f92 0x1dc0ef4737869e) (w 0x2e4e2ca85b29723 0x1c741b380630745 0x2e5606180eb0896 0x2b405b8653156d))) (q (q (w 0x1b7255bc43d086e 0x77c103434f869e 0x195c39b46dd8042 0xd761ae835b130a) (w 0x298439bc25b1385 0x2e5e0d9898596ce 0x2c5c25682db14c5 0x2e66242812294c7)) (q (w 0x2e6e07081a90245 0x21745cec4850fbe 0x217c4cb8a8c973f 0x2ad4102875700c6) (w 0x53c24b82c5044a 0x5a448e807b02a2 0x3ac39482990622 0x10ac0f4807b81e2)))) (q (q (q (w 0x21b40d1c1a30ffe 0x2d7c2a7491d8156 0x2dca5afc567151b 0x133c5cf87df123a) (w 0x130c42e80ab0986 0x1a143bf491d90ce 0x153a5cfc1b5090a 0x159c5d0cb5f0082)) (q (w 0x25ea5d1c44306fa 0xa5c5d14ba58902 0x18e45d288570c66 0x2e660da8b989747) (w 0x2e8e4348ba310d9 0x1f7c5d3c31b161d 0x21742628ba990d2 0x24745d5c4bb1746))) (q (q (w 0x39406d8702923b 0x1a8c0d187de975b 0x2ac436842b0186 0x3843cc41a390ce) (w 0x1a8c12987df032e 0x128c43685ed0186 0x2c42224baf8856 0x10ac533898f1236)) (q (w 0x2ebc43340b18bda 0x24740d18baf90ba 0x219c4f98b9c8347 0x2ebc5b987bf0156) (w 0x262a0d1c91d0346 0x2e944368b450ace 0x2d164348ba30c72 0x10145cec1c510c9))))) (q (q (q (q (w 0x1c2c129892f0bae 0x3843ef89890312 0x128c42f842b0186 0x2174434886d10ce) (w 0xd9c4c54baf968a 0x31c4824bb1888e 0x26dc2b88bb10186 0x1c244c08929086e)) (q (w 0x219c2518aaf0e16 0x1e640cb89058856 0x68c5a2885d175e 0x1cdc5b341a3923a) (w 0x23ec32283070686 0x130c267885d0fbe 0x24765cf89ce91f7 0xf942fc823f0041))) (q (q (w 0x1cc04b8a61013e 0x1c24507877904e2 0x17c34287df1252 0x30c3bf80e11236) (w 0x247442e886d0366 0x17b40d9896710ae 0x19144c2409791f6 0x88416f423f8376)) (q (w 0x184430682b90462 0x17f42518917167a 0x1d6c3b488670443 0x1e6411f885d0162) (w 0x2ac0a188fb012e 0x273a04bc8510bda 0x133c42e87df01c2 0x1243bf40b18986)))) (q (q (q (w 0x1264e784850382 0x38412981810fbd 0x263c24e42df8186 0x1f7c3b488190302) (w 0x217c1748307114e 0x129442988670536 0x12442e84a505be 0x25c3df8b730162)) (q (w 0x1ffc21585ed10a2 0x131448240498156 0x6cc0d087990fbe 0x18ec5c0898502f2) (w 0x214204bc85110d2 0x68c02488690d16 0x2c606386a28093 0x10ac3de84a5165d))) (q (q (w 0x17f416b89fe8347 0xd6c025809485bf 0xf9631c8ba4812b 0x1a8c3ef816500f5) (w 0xa3c21588670d4e 0x2d7a03dc0c30ffe 0x21720b2c1dd0f8a 0x24a45d187091312)) (q (w 0x159c2a68bb10c5a 0x219c353831b0fbe 0x1ec5d58869051e 0x2fa03dc1e90186) (w 0x384078831102ca 0x219c35386a30fbe 0x30c3ff828f0886 0x2fe03d842b014a)))))) (q (q (q (q (q (w 0x1041a980bd01f5 0x1a9c18d85671316 0x2943ff828f0886 0x7a403d80bf10d2) (w 0x121c1cf407b853a 0x1ee0f4807a817f 0x3ee21582df10cd 0x1d6c30a857f1739)) (q (w 0x1d84256864f13be 0x21a4215886710be 0x12403d87bf01f6 0x24fc3ad822080f7) (w 0x128c21d86e713be 0x17b447d885d10ce 0x10ac0a18097047e 0x173204bc8510ffe))) (q (q (w 0x9cc2b6833f14e6 0x15fc3088865058a 0x24fc3ad857d1566 0x17f437389df158e) (w 0x219c42f84ad0c9e 0x10ac2f680fb90a2 0x594345886882cb 0x1ec42880970f7e)) (q (w 0x2e7c09340498092 0x21444f987bf036a 0xf943ef86bb10d2 0x1ac4338a9f0ae2) (w 0x11940ab885d10ae 0x110c024846108c6 0x1ee43e8ab48093 0x88204bc2d7095a)))) (q (q (q (w 0x1da43088a53028e 0x94c37a8a67125e 0x130c25189471236 0x15320a3c5fd0856) (w 0x6645ac41658b3a 0x13140c482528443 0x252224ec0d3073f 0x9644b0462d8d12)) (q (w 0x1a261b3844e8c9f 0x1ef6061817904a5 0x184240cc0d90e31 0x19042fd487d90fa) (w 0x250452948fb8ada 0x4ce2518132920b 0x24762b385a11685 0x1d6c321840511e9))) (q (q (w 0x277c162896916a2 0x25c541887d111e 0x206c3e787ef095a 0x1a842fe842b0266) (w 0x17c029870292c3 0x1b7c06c87f093ff 0x29ce3f888b70246 0x20e2559c05316bd)) (q (w 0x260c54148398be2 0x51e2f68146965f 0x161a5a2c18304a5 0x36439445878b0a) (w 0x1a145cc88b716b3 0x14c3bb48b7890a 0x2ec37d872903a6 0x279c34288b70156))))) (q (q (q (q (w 0x1cf404b87df0f7e 0x17ec428863910d2 0x23ec43285670d76 0x215c215885d090a) (w 0x219204bc9b710be 0x1abc0e285910ff2 0x2e723bbc20d0492 0x2aa413347f98a7e)) (q (w 0x1dda45bc04300ca 0x4cc43487f903a6 0x2a0c376856715ba 0x22dc024884f0856) (w 0x1e6404b87990946 0x217c42b8049109e 0xb8438887be812f 0x21141858341058a))) (q (q (w 0x214432281af04ca 0x1ffc215820d0556 0xd123bbc6a10fbe 0x4060d781010456) (w 0x88c5af800503bd 0x191408082010ff3 0x110c3bb8af110a2 0x21a435087df0ffe)) (q (w 0x1245784101909e 0x1efc54880fa8403 0x2d7c1018a7c81f7 0x214432280fb0926) (w 0x1a843ef81010402 0x17c43ff844310d2 0x12442780970ace 0x1fe410540fb8856)))) (q (q (q (w 0x28c438f41018412 0x16cc3bc873b0096 0x1bea025c24904e2 0x83441281d31522) (w 0x15fc10088510096 0x24745a188650b22 0x25c2b387ff038a 0x10ac42b885f136e)) (q (w 0x12e42e80fb0c72 0x20943ef817b0f7d 0x80c10088510db2 0x10c48e849316be) (w 0x110c07d86390096 0x25c06585670ffe 0x10ac4db8049109e 0x2142025c86710ba))) (q (q (w 0x17ec31d80fb8556 0x13ec099848910d2 0x25c08285670096 0x219c024884f0886) (w 0x2f43df404b90ae 0x37c055872905be 0x6a45c28967138e 0x21a442886a10fbe)) (q (w 0x15c421583e50d76 0x1d8453b409780d6 0x254c0bc89ab10a2 0x1a8406187df024e) (w 0x128c26181470bfa 0x806551843682f7 0x8044ef85df05c9 0x1ad2101c57f086e)))))))) (q (q (q (q (q (q (q (w 0x16c4104873903a6 0xea41d283f10146 0x1abc2c8820306aa 0x128c215885f0afe) (w 0x17ec434863710ca 0x25c42e817b0ae2 0x12442789af00d6 0x25e025837d10ce)) (q (w 0x12c5d2864515e9 0x12e02480970f32 0x25c051c2ab0f31 0x1f7a0bdc049109e) (w 0x1ccc25d82e582c2 0x2604494870b1236 0x13145a244938dce 0x68439b83408e77))) (q (q (w 0x10ec5b9830f14fa 0x1f7c3ff863b0926 0xc3e21587990e76 0x21a4187817b10a1) (w 0x12c42e84a3028e 0x219c04b87990196 0x126024884f0be2 0x2082025c5df0b05)) (q (w 0x1ca204bc15f0d9e 0x51e0da8acd138e 0xea412483f10da9 0x304014802b101a) (w 0x1f7c0d48967138e 0x51c3df84ad13e6 0x1ac42f857f00ae 0x1aec42888fb10ca)))) (q (q (q (w 0xf9443485fd0ae2 0x55c42e885710ce 0x124230846308ca 0x257c5b840498886) (w 0x1b6a0abc42b1506 0x5ee2f88b7106d6 0x802187c48511f5 0x121c4bd420186b6)) (q (w 0x160e0f48ba08927 0x270c1a1823d02c9 0x71443441658376 0x1dde2b386ba8db7) (w 0xb9625d84c505c9 0x2ac41b580ad0c09 0x2b74225843d0a72 0x1d6449489971516))) (q (q (w 0x4b40ed87510eae 0x8b4255835b0dde 0xdb2302c42b0afe 0x1ce42258ab106d6) (w 0x1c8c493892913be 0x14e405680b70e36 0x12ac30285df0486 0x15fc215835b045a)) (q (w 0x277c3ad8b6a845b 0x15321b6cb17095a 0x30c35146059322 0x2e6c3e987f31732) (w 0x121421580ab016a 0x2ec02987128e37 0x1a140708b9b024e 0x2afc21e47f9836a))))) (q (q (q (q (w 0x1d8c06189810eea 0x1fe43f989490d46 0x1c6c16f87d3036a 0x243c04d84850856) (w 0x259c5cd8b868e37 0x121427d89e7171a 0x22de0da83168ff3 0x1fe44a4895f8fae)) (q (w 0xa2c3778541086a 0x15fc1b684fb0156 0x265c3a8893f0856 0xb4c09687571516) (w 0x409a44358546 0x1e4c361827f0576 0x16ec128824d065a 0x1a3c291867907e2))) (q (q (w 0x112c48d8ab10976 0x2ec5c740018856 0x48c4d987e900a6 0x30c3ba8127003e) (w 0x13ec0fd89e70002 0xdb408281ff05a6 0xd6c4af842b0092 0x2b1c21e8497093e)) (q (w 0x13ec15184350dd6 0x10ac2bf836d090a 0x1d4449f89290eba 0x1d6456e8757132e) (w 0x602482d3025a 0x1c6a09ac24d1725 0x90a000c0490002 0x19bc1ad81230156)))) (q (q (q (w 0x6d41518685062e 0x243c2bf836d0fae 0x121400085df0bfa 0x627d80490856) (w 0x1ec2126c0c310d9 0x94602486410562 0xd5443680571729 0x10ac37785410f46)) (q (w 0x1d5c54587511252 0x17f4096875915ba 0x2e2421e427f8f6a 0x1e4413f828b0506) (w 0x1d5c49f899703f6 0x1e6c2fe812d0ea2 0x10ac15882a30f6a 0x18e4000825105a6))) (q (q (w 0x81a000c0490c82 0x2b7429d81d30c0a 0x7a43ab87591516 0x220c2bf812d0ace) (w 0x17642f685f1121e 0x190431c80010bae 0x2e62000c04905a6 0x1f540da8685175a)) (q (w 0x94624280ab016a 0x7a4080cab30201 0x9fe221837d0ace 0x2a7c3fa83870c59) (w 0x17b4221827f119a 0xa8c440824d1222 0xa0e070886c84ff 0x1ab437a891b070e)))))) (q (q (q (q (q (w 0x17b4215844306b6 0x74c55c428b9222 0x246c37e8663051a 0x15c454f806b070e) (w 0x17b4221828b119a 0xa8c44082511222 0x177c1518881049a 0x946024827f0bc6)) (q (w 0x2eb44ea87750c95 0xa2413f88810bbe 0x1a1421582a3050e 0x9fe3a481b5090a) (w 0x942050c0df0141 0xd92128c04904fe 0x262c584854d06de 0x1eca13fc57103d2))) (q (q (w 0x12412882878562 0x1b7a000c6390002 0x1a145cc813101b6 0x2dd43e88485036a) (w 0x1b7a098c0ab016a 0x38405d895100a6 0x6d434287f114e6 0x111440888c684a3)) (q (w 0x260433f8775087a 0x1d9406184ab093e 0x133c06680d10ec6 0x9444a486a31372) (w 0x17b44568485036a 0x10ac16f87d10bfa 0xa2e2b3858284a3 0x190413f82bb8886)))) (q (q (q (w 0x9443d580b10fe2 0x18e4480813105a6 0x21e2128c42b0092 0x12412882df8546) (w 0x1c4a000c00111fe 0x6d43428ad5138e 0x1ac3f989f30fa6 0x9463d888cb153e)) (q (w 0xd3218bc2830fd1 0xc5e18b832d8ae2 0xc5c3d1827f0f21 0x4b43a8893f03f6) (w 0x119c23085fd04a2 0x6d43eb425188ca 0xc5e05580b512ce 0x103a1a6c4fb116d))) (q (q (w 0xea428d8515092a 0x52421f812b06aa 0x1d743ab8681132e 0x1f5c256817f16d6) (w 0x1ac3fb8317069a 0x233c2bf8571153e 0xa3c128890f0f6a 0x118432086390856)) (q (w 0x946169846508ce 0x16ea18bc2a310e1 0xea440683f10492 0x271c38c802b0052) (w 0x15c403581a912ce 0x7ec3f080570f36 0x1d443ac893f15ba 0xa8c43f8a6f025a))))) (q (q (q (q (w 0x119c23085fd062e 0x94450c82d308ca 0x2202128c6410c72 0xfc381434d8546) (w 0x1ecc196834c870f 0x18e422182510fca 0x1b7a128c4670c82 0x6d43428ad5138e)) (q (w 0x2a7c3f889f30fa2 0x231c151806b10f2 0x94447f89010f56 0x119423384610c72) (w 0x2d7a000c0490002 0xc4414d425183d2 0x103e3428702865b 0x1fba21ac0df1031))) (q (q (w 0x29da21fc8f90d46 0x14561cf81890bae 0x160e55a8a571235 0x17ac28a87f70bda) (w 0x10ac221843f0946 0x18161518876887f 0xa8c43c807b1105 0x1ee25182d30856)) (q (w 0x160e25184c30b05 0x220a316c2d31432 0x18b433cc5ed0be2 0x18dc21f80e10c0a) (w 0x10fe061804905a6 0x7a45a186290531 0xb4c11688c50ae2 0x18b6024810503fe)))) (q (q (q (w 0x159c55c8a8b1705 0x175c2ec812d0eae 0x23d402f857f0c5a 0x12416988ef0e42) (w 0x121c49481ca8c5b 0xd543f487510ae2 0x80c116805f16d6 0x1fc43f987db0afe)) (q (w 0x124169842b073e 0x72e251810503fe 0x2ae228ac4c50a29 0x2a2c2b3857f1706) (w 0x1fc4347c6110eae 0x14543f987db00be 0x128c0e585d70bb2 0x38407280db0c5a))) (q (q (w 0x30c02482d30856 0x26c02441cb887e 0x21c40b387c08137 0x2ac15187e10c5b) (w 0x2dac3ab89970876 0x26c2bf822d06da 0x128c28a810503fe 0x1ab6215804905a6)) (q (w 0x1bae02480c305be 0xdb456480ab0c59 0x21e43f08a6f10fa 0x145437585d70be2) (w 0x191c0e586050946 0xca421580c3087e 0x72e02482d30002 0xc43ab80031535))))))) (q (q (q (q (q (q (w 0x10ac34f809d156a 0x2414001c4a305a6 0x28642618583156a 0x128c082804905a6) (w 0x12443686050cf2 0x28a221fc1cb0002 0x1b445614679898a 0x1c6e30280488ddf)) (q (w 0x10ac1ad82030135 0x66403847498946 0x2e1c4f6878080e3 0x1dd424388a28eeb) (w 0x265c21d80ab00e2 0x26c2bf8b6b0eae 0x1d2425180490856 0x1c2c4978b6a8137))) (q (q (w 0x26c069867914de 0xb7c25180490d5a 0x6c44b3409b8092 0x1f04055877b05bf) (w 0xdb4564807110e2 0x21e443f8a6f10fa 0x128c04d85d70be2 0x10fc31b886d0e36)) (q (w 0xb4c000842b0396 0xac43d441cb8092 0x72c024800106db 0x24a456e8b94887f) (w 0xd543d187510eb2 0x15fc101822d16d6 0x1e4431b80f10f62 0x30c2c1839f0f6a)))) (q (q (q (w 0x12415881ff05a6 0x160a356c42b0946 0x21b2001c2d30006 0x124158892b0d5a) (w 0x1a4038876c8b07 0x18dc3d8868f0afe 0x21f43da879b0f46 0x175c2ec85ed0be2)) (q (w 0x128c15887ab0b06 0x10ac16981cb087e 0x8cc3dc40718092 0x98c0b1862107aa) (w 0xb3c16384a10932 0x62417985b50ed2 0x1bf4533809d073e 0x30c070891b0fea))) (q (q (w 0x21b426188b90856 0x447b80491222 0xb7c3c541cb80e2 0x142c1fe8403119a) (w 0x1f5449480bd0e12 0x13140c4889d1236 0x38406d87f51656 0x21b4147842b0186)) (q (w 0x23dc02481cb15ca 0x1c41a680710002 0x100c58841cb8092 0x2c8c262878b06ce) (w 0x27643fa81790362 0x30c221816712ce 0xb1e03584870ae2 0x29432f80bd070d))))) (q (q (q (q (w 0x1ac2438571058e 0x273414c42c7919a 0x2cac55c81dd059f 0x7a443680db13fe) (w 0x17c448888810ace 0x1c441581cb0bda 0x1c60248071050e 0xd920e5c19d0771)) (q (w 0xfa404685c30c52 0x262c2a680210532 0x206c3a682df83d2 0x119c3d4839f80d6) (w 0x118423288c50ae2 0x1a121eac86d08c6 0x181221fc7cf13ce 0x4038846307aa))) (q (q (w 0x1a143e140018092 0x1bd44c08b1716f6 0x226c26785ed1236 0x121431c87450fc6) (w 0x384061842b0c8a 0x92c1748b0e80e3 0x133c48d8a670ed2 0x1fbc31d88f90bda)) (q (w 0x30c0708071111e 0x1c0405d87c280e3 0x1c443643d587d6 0x5a40a940718092) (w 0xb6c509415387a2 0x4a43e183d18156 0x364380805f0d0a 0x1a843f181a901be)))) (q (q (q (w 0x121431c886b1136 0x54a2c1c42b0c8a 0x80c1168497058a 0x30c024842b06b6) (w 0xfac2fa843e8c0b 0x37c06c87210bfa 0x18ec47c86a10fde 0x1c42c18877111e)) (q (w 0x10fa347c0490002 0x23144ad896707a2 0x37c06c87210d1e 0x23e435087ef12d2) (w 0x160c44788770c76 0x1c408280490856 0xf5409143d18002 0x6a402f8053133e))) (q (q (w 0x17f435087e312d6 0x121431c886b1136 0x293455b43d58c8a 0x5ee215817b0e3e) (w 0x254c44f80531241 0x17f41f587cf0bea 0x18ec47c86a10fde 0xf441ea8877111e)) (q (w 0x160e024800100e2 0x23144ad806b12a5 0x23e435087ef0b06 0xf5444788770c76) (w 0x124082807107a2 0x9242dc40718002 0x29433e80fe87a3 0xbec2c987b8814b)))))) (q (q (q (q (q (w 0x1974125861b05ea 0x12ac24f892f0ed2 0x250c4a386f514ce 0xf562fe80b3099e) (w 0x99419c83c302a9 0xf0e2bf824282ab 0xa3c0788b2116bd 0x160e1be81f30886)) (q (w 0x1f8c2c182a710d5 0x18e444d85ed07aa 0x22143ce8641112e 0x191400080490186) (w 0x12ac24f87b88b07 0x222413f8af4893f 0x17b41ea87e30b06 0x221444b879d1136))) (q (q (w 0x12432286390c82 0x9fe06180710002 0x3c41be844304a1 0x29430288ee8b07) (w 0xfac3e78b610b06 0x1fbc2fe881b0886 0x22a43d485ed07aa 0x82052c0490186)) (q (w 0x160e19c89c303c6 0x54c19e802502a9 0x2d8424b80258b06 0x206c5318ac70f9e) (w 0x54e3f78b65060e 0x86c0a9857f11dd 0xf5405288c50ae2 0x23e447a85ed0bfa)))) (q (q (q (w 0x2dbc3d4863b0c86 0x30c13f88a9111e 0x1c400080490856 0x54e16d8710814b) (w 0x1220aac0c707a9 0x1e74436886b054e 0xcb213fc0010c8a 0x86c1eac307097e)) (q (w 0x5543e787ef16c2 0x23e447a85ed02a6 0x223c3d4863b0c86 0x29413f88a91036) (w 0x4024842b00e2 0x2702038c001129e 0xd6c10140a584e2 0x8c4393858c84ff))) (q (q (w 0x245c444835b0596 0x184430689db0d52 0x12343b48967086e 0x299c0bc8981125e) (w 0x246c12980ab0dea 0x17f4251842b128e 0xa44435448d8986 0x1243ce848d049a)) (q (w 0x9a42e7448d9136 0x140c196859107e2 0x1c2c43587e30d52 0x30c06580c7127e) (w 0x251c37389810afa 0x1234059843b158e 0x16942b685fd0986 0x12421586471136))))) (q (q (q (q (w 0x2264251880709f6 0x2222246c0710002 0x2ac0bc83fd12ce 0x10ac4a382530d2a) (w 0x29ac10144bf8946 0x17d434245b99122 0x173e05a87c31582 0x10ac2dcc37d0b71)) (q (w 0x19f644b88990c0b 0xe9444883550405 0x19f44448571090e 0x1b9c494844b06ce) (w 0x1c0402f85cf0876 0x13143f180df01b2 0x128c21580c3097e 0x173e3ce88971132))) (q (q (w 0x22240218a6b02f5 0x2b043be8167023e 0x2ac05a89ed0f86 0x18dc44b88850092) (w 0x225a0bdc86b0fc6 0x10ac25186370b72 0xf24011832a8b73 0x15c4243806b074a)) (q (w 0x112c1b385b91112 0x5ec21d86e71252 0x12fc26284c110da 0x18dc44b84a30856) (w 0x6944d086c68047 0x1ac09389a702f2 0x1f8c2dc8889090e 0x8c436886b01a6)))) (q (q (q (w 0x1c4024879d0b9e 0x123431b88971132 0xd541d140238002 0x222444880630406) (w 0x3c407587010c0a 0x1bb456e8637112e 0x444c84a30876 0xd9c57a842b00e2)) (q (w 0x24a424680c30896 0x1c2c39987e30dce 0x10ac059843b1302 0x1c444c84a30092) (w 0x2bd443680010046 0x9c449840238046 0x17c3e9878902f7 0x2d40bc818707e2))) (q (q (w 0x94c34a87f30e26 0x38407280db128e 0x21b4251842b0186 0x1243d8890f0986) (w 0x1db2195c6430c76 0xff420187a3014a 0x1a545b9817907e2 0x1ed4261894704a6)) (q (w 0x15dc07080eb0e3a 0x29606184a30856 0x1b8c3c0805f02f5 0x39406d89670f92) (w 0x1aa42d4860c82f7 0x5ec3da83a38bfa 0xff4201892f0ed2 0x1bd4533817907e2))))))))) (q (q (q (q (q (q (q (q (w 0x94c34a80ab016a 0x2942f589471236 0x128c21584430186 0x47c4b38b6c814b) (w 0x22f42c9875282f7 0x1fa40c380d10cca 0x128c215896702f6 0x1aa42d48ac68897)) (q (w 0x1236251842b0bfa 0x12419580a510d9 0x29603880230c76 0xcae43f8291121d) (w 0x2ac1b381371595 0x15c424389670cbe 0x24042bf8203153a 0x37c06c870700be))) (q (q (w 0x110c26185eb034e 0x4de06184a30856 0x24bc3b483a3119d 0x299c0bc83fd12ce) (w 0x94c34a80ab0dea 0x10ac09b89471236 0x1ed209bc0c30946 0x4dc101c79b0522)) (q (w 0x18ec32180a50656 0x4de02480710046 0x10ac1d1c27f1201 0x69c05f88cf0946) (w 0x18ec22184c30bd6 0xff4201817a897f 0x94c34a80ab02f2 0x16e6251842b128e)))) (q (q (q (w 0x10ac099827f10f1 0x26040ec45cf8946 0x24cc38585850afe 0x2dc0bd866d0a06) (w 0x5ee05f84a30156 0x24fc385848d0a05 0x10ac21d86e71302 0x3540bd41d98946)) (q (w 0x2ac21581a70c5a 0x26a20bdc0b5015a 0x5ec22581b3138a 0x2ac05680b5016e) (w 0x16e42fe85cf03b2 0x2fc1d188ce82f7 0x220c06987f7034e 0x10ac25f85b902f6))) (q (q (w 0x8c321863b0092 0x4dc10180710946 0x1c402480a50656 0x7fc01186430c76) (w 0x125c57c878a814b 0x160c4668847141e 0x1a1405e85f9090e 0x36c0708b2b0fea)) (q (w 0x190c486882b051e 0xa0209bc1b30986 0x25c42a838b005e 0x2604215864b11fe) (w 0xdf437c8af70dea 0x2434024802f87fa 0x12f43ea8137058e 0x1bd449489810e12))))) (q (q (q (q (w 0x12421580c31236 0x8c321890d03fe 0x2944b284c30f66 0xa6a04bc0710002) (w 0x11c0cd4137866e 0x2bdc38588550a16 0x195c21e86ed1302 0x1acc4088687006e)) (q (w 0x10ac25284a10932 0x11e1b483fd03fe 0x1c2c4c0835d086d 0x34c1b480470a06) (w 0x246c2228b71019e 0x7fc21583fd005e 0x1f52023c27d0986 0x254c0d987f5113a))) (q (q (w 0x2334243806b017e 0x25c4368881008e 0x259448687b30986 0x4024842b014a) (w 0x25e011864300e2 0x30c06583d510fd 0x26b44a384c70fa6 0x209c48787f30986)) (q (w 0x128c21d89df0eb6 0x762052c42b0166 0x100c286417b8986 0x24020ecc1950337) (w 0xcf416286150afe 0x220a101c28f1176 0x9c40d58203054e 0x5ec3fb81d90f1a)))) (q (q (q (w 0x1c2c3ad8733014a 0x128c21d898113be 0x1c0a052c0b30856 0xc1c07581a1004a) (w 0x832012c82b0aee 0x9c40db809f1722 0x2a1402183f10f16 0x1a5c0c181110a16)) (q (w 0x1f542b880250fea 0x129433a8709119a 0x1bf4494802f092e 0x110c0618943128e) (w 0x243445c80b3020a 0x25c05289650986 0x124011863b0c86 0xf52012c0710002))) (q (q (w 0x634536402f8342 0x21b2101c4bd094a 0xa9c4404025804a 0x25c05280250503) (w 0x124011863b0c86 0x1012011c0710002 0x74c448857f1542 0x963a2805f1572)) (q (w 0x2cc564857f1121 0x225c43680250f3a 0x175c44d886b0c6e 0x962b389650bb2) (w 0x1fda04bc3350531 0x3ac05989a30306 0xd433787070f6a 0x25c10580210086)))))) (q (q (q (q (q (w 0x220c43681e90186 0x128c2b380250c76 0x8c2f685f112ca 0x4024842b00e2) (w 0xb7c3a7820a8047 0x1ac2b881e91572 0x9241f88622804b 0xea444884ad00e3)) (q (w 0xa401587c3101a 0x3644b38701017a 0x1ac2b881a901be 0x197a04bc8fb112e) (w 0xb1e227896706ce 0x1d94571867f16f6 0x1f8c51684cf05f2 0x15c421580c3012e))) (q (q (w 0x25e43585ed00d6 0x2dec16fc2f915c5 0x21ac04b812712d6 0x18e4035889b004a) (w 0x253c447879d1112 0xe7c09b8126804b 0x25e03585710c8a 0xea4256807111dd)) (q (w 0xa4015843f101a 0x37c06c89670e42 0x15c447a87ef12d2 0x2d04163407180d6) (w 0xbe43b28ae30cfe 0x30c0388a2d099e 0x17b403585710856 0xb7c5a0407190ee)))) (q (q (q (w 0x21dc038812712d6 0x231447c806b012e 0x191431d86430f52 0x118c232894f004a) (w 0x4011846108ce 0x1b241b140018092 0x2dc01b85850afe 0x24bc4bc843b16d6)) (q (w 0x145438580d11302 0xb4c21584c51312 0xccc31940238946 0x10ec4c18502804b) (w 0x1314069869480e3 0x3660c886c6812f 0x18342818591065d 0x4de2fe84c30d52))) (q (q (w 0x21b40f480f116bd 0xb1e0008ba50886 0x12416fc6590f35 0xb1e163830f15ea) (w 0x1e743c8824d0d45 0x18d4373432b8856 0x1f8c50680c7099e 0x2cc2f6842b0562)) (q (w 0x222405887e8865f 0x124215832b065e 0xcae158889a8163 0x1245d280b10f6a) (w 0xb7a058c30f0002 0x12416380b115ea 0x2262058c1c5061e 0x12418780b1050e))))) (q (q (q (q (w 0xa1e2428b4e8163 0x93411642c78f3a 0xb4c0ff87b10f46 0x2e9409882870092) (w 0x181a116c0010092 0x277c2f381170eb6 0x1bec12186e70dda 0x9fc2bf835b087a)) (q (w 0xa1c3d887a30f56 0xb4c5d2842b045a 0x4b2116c0010092 0x1e8c2bf835b157a) (w 0x2e9409882870f62 0xd6c1e1413185a6 0x12144ad87b10f56 0x176409885670bf6))) (q (q (w 0x124215822d0bae 0x4163800109f6 0x414340b18162 0x2c416380491256) (w 0xa1c3d940b18002 0xaea058c0010162 0x8b60008131974a 0x2bd2121cba50515)) (q (w 0x2262058c0b1045a 0xdf4145422d8562 0x17b4001424d8886 0xa1e0e287b48007) (w 0x256c15d84930006 0x17ec024828f049a 0xa2a163c0010ada 0x2e9c3da42df8926)))) (q (q (q (w 0x1ec401180030f22 0xdf44bd849312b6 0xa3c00080490576 0x1e72001c2c703fe) (w 0x4221800305be 0x8e189837a8007 0x226a163c2b10091 0x1aa455c820b0046)) (q (w 0x262c14c85910732 0x7a414585fb0d5e 0x10ec373893f0ace 0x2cc163888f0946) (w 0x12421584430006 0x26a001c0b10002 0x71443f40238dd6 0x10ac13f807b0546))) (q (q (w 0x1c6c18b84a30092 0x124c495409b8092 0x26e02480010136 0x1eac03d81c50045) (w 0x26c47788790be2 0x124c46340238092 0x8c189c7ab00f7 0x2c457a80010136)) (q (w 0x9fc44b40238006 0x1644354889b038a 0x1b9c49f85670d5e 0x223c251842b1506) (w 0x1e7424988890162 0x8c44880230002 0xaea001c00315ea 0x43d980238926))))))) (q (q (q (q (q (q (w 0x12444c834d0006 0x714488409b8006 0x2264163809a8163 0xdf44ad40038006) (w 0x110c2b3828b0bf6 0xb1e39b8a7c8137 0x5941a2431796a2 0xb6c43741658376)) (q (w 0xcbe5b9878f095a 0x211418582e10585 0x1cf43c88a7d04ca 0xd6c21585fd065e) (w 0x1392161c27d0f2a 0x2dcc3c7832f0bbe 0x1ed40e287b116f2 0x1e543cd827d0586))) (q (q (w 0x159c1ad842b0d76 0x1fbc4b483168587 0xc5e40d873d12c2 0x2794197c9c316c5) (w 0x138c27243338652 0xcd605a84ad05b6 0x23d42bf83330f9e 0xc5c47c81c5123a)) (q (w 0xb0c40d87a910ee 0x1e6a161c35b0136 0xb0c2f888770d76 0x2d3a04dc09b0ace) (w 0x4024809b12b6 0x128c13f409b8006 0xb0e0e2888284ff 0xc5e0d989c30689)))) (q (q (q (w 0xcce29e857d0fb1 0x2d416d882d0a8e 0x167441783170fae 0x9cc09b86af038a) (w 0x2bdc378866306b6 0x277c3ad86ed022e 0x1b9c49f89810e16 0x10ac2b384a31506)) (q (w 0xcbe0d9832e86bb 0x2c345b184bb0049 0x1fcc06781a7133a 0x76c56b88390ca6) (w 0x21bc14683590bfe 0x1f4c05a82db105a 0x55c487891d065e 0x209c2f8827d0266))) (q (q (w 0x12415d835d10fe 0xdf40ff80030002 0x1b9c49486f10cc6 0x1bb457b8821022e) (w 0x9fc1ad84a31506 0x159c107842b0136 0x13ec000844306fa 0x128c29740cf8136)) (q (w 0x12f416d808882af 0xcba13fc4a303b7 0x28e413f87c9101e 0x55c46781c5123a) (w 0x10ac24986af0b22 0x100c04b43598ace 0x6dc0d0876d0f22 0x9fc3c789c316c6))))) (q (q (q (q (w 0x1e6c3d885f10afe 0x1ed434581c5123a 0x1e54357859102ae 0x25e215856706b2) (w 0xcbc186825b0685 0x26c067809682af 0x25e00180010092 0xcca04dc7d90a79)) (q (w 0x12b416d8a63105a 0x45c57b86f10cc6 0x33e1ad843d0dda 0x81a12dc2a70f81) (w 0x96a186c1cf03a2 0x10ac2fe80cf0516 0x110c2b682730166 0xa9c16140cf86fa))) (q (q (w 0xc340b280cf049a 0x15b413985fb0912 0x33e1be81050886 0xa9c3f0815510fd) (w 0x9bc17083410602 0x840ef424d8bda 0xd0c108823d0ca2 0x6ec1268845104a)) (q (w 0x9340a9825a849b 0x177c531424d8856 0x220c53787b70a72 0x1bb408b81f3054e) (w 0x124059842b087a 0x3c0e88b5e84b7 0x122415d825b049a 0xd6c06785670bf6)))) (q (q (q (w 0xca4000844306fa 0x12404b81050006 0xa9c1458870819f 0xe64105424d8886) (w 0x86c12dc1e91316 0x2e942b682730bf6 0x25c0018001049a 0x21c2170c0cf0092)) (q (w 0x9340244301854e 0x2612067c0cf012e 0x54c0aa87cf16c2 0x22a440d842b0bda) (w 0x1a2c47c415391ea 0x33c5d2821b02a6 0x25c001800105c2 0x9cc12d40cf8092))) (q (q (w 0xa9c24482c302a7 0x15b413981370bf6 0x41400180010886 0x1c2c373893f09f6) (w 0x10ec4ef875b1302 0x25c05980cf0946 0x2920aac0490856 0x2d3a10dc3290bda)) (q (w 0x185c10d424d8912 0x15fc56480a48437 0x128c0598329121e 0x16fc3e040a58436) (w 0x1ccc13f877b0fc2 0x29bc401887f03b2 0x554052868b054e 0x128c21d89810e16)))))) (q (q (q (q (q (w 0x10ac04b80b3019e 0x25e00180010092 0x296477830f0f55 0x1eaa067cb970fa1) (w 0x1ea0aac44305be 0x55443c87ab0266 0x1ec0e2890080f7 0x1ee04b8001014a)) (q (w 0x29647786bb0f55 0x55600180970ace 0x122443c881f019d 0x4cc1f585670bf6) (w 0x17f427d844306fa 0xc00080490626 0x2672067c155012e 0x1bb43f88add07a2))) (q (q (w 0xcbc3e884bd1072 0x159c357891d0b22 0x24041fe82bb10f2 0x124215881f11fa) (w 0x1eac251807b0006 0x55404b80cf06fa 0x25c00083130002 0xaec153887880f7)) (q (w 0x12403d809706fa 0x23bc5d288c6819f 0x21dc5d2887082ab 0x4067815484ff) (w 0x9cc09b40cf812e 0x1c2c373893f0436 0x10ec4ef875b1302 0x4de21580b30946)))) (q (q (q (w 0xa9c480868b10f1 0x25c03d80cf026e 0x1ee00180010092 0x189411785df0135) (w 0x2d441a182e90616 0x2bdc08b8227034e 0x1b9c3768947127e 0x1f5405a84bd094a)) (q (w 0x1abc2c8859d062e 0x20ac215856d04e6 0x23dc01184c30bda 0x124c466835b0eee) (w 0x11e2f68046812f 0x11c486809711fd 0x1ddc47b80231102 0x1243d98493119a))) (q (q (w 0x1ec00183290002 0x40988280808f 0x25e024804700f6 0x26e221837d0499) (w 0x31c542896f1285 0x5e40db87f50f16 0x80c3ea89850342 0x20ac2158153121a)) (q (w 0x25ec2b884c30bda 0x26c46682a71102 0x11c082809711ee 0x1ec00180010092) (w 0x25e0d98156808f 0x1e2c25d81910871 0x74c1068271004a 0x129405a82c5051a))))) (q (q (q (q (w 0x69c5708504804b 0x159c0128b6302f2 0x24341fe88550086 0x8c440827d038a) (w 0x129424988cd06b6 0x1bb457b86f10cc6 0x1f5425e89810e16 0x1ddc47b882b012e)) (q (w 0x1a2c48840238856 0x23fc01187b30502 0xc03d80471222 0x2d3a001c0010092) (w 0x600184610002 0x2a12001c0370d65 0xb140ac4023830e 0x11e2628668804b))) (q (q (w 0x149a001c003086d 0x13cc326407b890a 0x2d43eb409b89d6 0x4c64648340819f) (w 0xd1209bc1a114fa 0x140a098c1af0262 0x55624b8153965e 0x1d1a0abc3ff0ebd)) (q (w 0x157c43241b793a6 0x86e159800c8407 0x93643b848110e1 0x187c2ca85930095) (w 0x2cda025c2f50c42 0x100c58c42df8322 0x186a170c4c51302 0x1c243b485030b56)))) (q (q (q (w 0x82a189c92914ce 0x2272197c9e9108a 0x1ac4f44333898a 0xd76385850286b3) (w 0x5400580110dc5 0x461838aee8017 0xc720f1c1e30db9 0x19bc5be4315862a)) (q (w 0x220c5668ad50e0e 0xd8e0708126863b 0x6c4566877f024d 0xe2e0a18ac086f7) (w 0x1b621cfc0e10869 0x7fc05c43a38c7e 0xf0e0ff89768173 0x2d721e8c34b0ea5))) (q (q (w 0x132401143d58c7a 0x98e0c482628047 0x68a1a5c34b0d85 0x69c5a841a388c6) (w 0x2562388094886b 0x161a12dc56904b5 0x120c0a344398ae6 0x10fe2f8849c828f)) (q (w 0xbaa225c46b0e75 0x31c22542eb8af2 0x120e1ad843c8897 0xf42246c5570001) (w 0x2d43e0449d8b26 0x2d442b44bf909e 0x33c43444c78f92 0x24a428f8a48819f)))))))) (q (q (q (q (q (q (w 0x13ae54985d489cb 0x167412e89bd0765 0x7a416742198432 0x37e06f8b5884bb) (w 0xb3e3d8806b1195 0xece418855b10bd 0x201400682b50f31 0x14560e8829c89e7)) (q (w 0xcb21e8c3d707a1 0xfc4c545158a2a 0x872128c56704a2 0x16443464237846e) (w 0x1c242a88929127e 0x130c588850b06ce 0x164450885508a3f 0x1784491861b05d2))) (q (q (w 0x24fc49484c309ca 0x149e1a9898a89cb 0x149c18881dd1571 0x872078c0f101d6) (w 0x4426943118456 0x111c51d868c8023 0x1392269c929127e 0x1cba272c5ed03d2)) (q (w 0x111c346875507ae 0x8c449143d78bda 0x17b41eb868d0892 0x111e0c5877887af) (w 0x26944658559118d 0x24a449f83d68a5f 0x14f62ae804e87af 0x1d522a3c0cb1601)))) (q (q (q (w 0xef22a8c65301a2 0x36c43643bd8862 0x26604180988863 0xa6a2b9c69914f5) (w 0xa94006457796ae 0x86c402879c8af3 0x161615387b48b07 0x15a459c45879106)) (q (w 0x16ae13a820a8b2b 0x3363aa80cd0aa1 0x154630d82310b2d 0x111422480310695) (w 0xab42bc87988697 0x27ac0254597801a 0x155c1ad8b1c8097 0x72607481c88b73))) (q (q (w 0x93a2e7c47f08b9 0x93e23b863909ba 0xba2e8c1bb0ba1 0x3d4457460581ea) (w 0x188e2b2854a8c0f 0x2432312c57f1149 0x1632316c8f70c82 0x125400a43c7878e)) (q (w 0x16362b686d2802b 0x2822149c4a90525 0x16ca31ac1fb1282 0x9e231ec57f0ab2) (w 0xa742cd84550082 0xada020c54d0a9e 0x10ca13cc5ef099e 0xb7442f42b7847a))))) (q (q (q (q (w 0x136c4da42dd936e 0x3dc07783508867 0x1de403388568c7f 0x194e1a984588ca3) (w 0x160232bc47702f9 0x11e446e43fb87f6 0x21644578b2c8b03 0xb4404e466990da)) (q (w 0x1d742ee818485a3 0x237416d89ad0d56 0x242451b41858992 0x285446945dd90b2) (w 0x177446f81850cdb 0x23540ea86690fd6 0x7bc41e88370f96 0xa6c14e886d05d2))) (q (q (w 0x28220c2c0ab10b2 0x177616d828d12ea 0xabc51785451115 0x159c41e885911be) (w 0x179c545853a8cd3 0xb6c09685dd0eae 0x177646a85fd0afe 0xb4646982d11115)) (q (w 0x75433485dd11b9 0x157c2b388db107a 0x1f2c05588590aaa 0x61446a80e5106e) (w 0x7542ac85dc8cfb 0x190c16845dd91aa 0xb462ee88db02fa 0x237416882af145d)))) (q (q (q (w 0x19f42fd8ab9107a 0x20dc37987cb0052 0x36c08a81130fd6 0x2ac0c280e101ca) (w 0x2c3c41e411390b2 0x28bc5a182af0c52 0x237c42c86690bf6 0x121c23f828a822b)) (q (w 0x270c3e54185822a 0x202c08c83410952 0x222c39c89090612 0x7542bf82af0b62) (w 0x2d0c46a8591011a 0x216440988dd0bea 0x157424288d307fa 0x4544ab8185107a))) (q (q (w 0x237c0e288db020a 0x17e42a28b2c85a3 0x237c08a818505a2 0x1643c1411590b2) (w 0x6160bc8187023e 0xbd402582fb0d25 0x249c494893f019a 0x614285870b0e12)) (q (w 0x130c2f688d71142 0x47a025c01907fa 0x1f2c0a681b300da 0x7bc3f5804b0b02) (w 0x85410f829d115e 0x44c40985770422 0x157c46d8555022a 0x23540ea85651182)))))) (q (q (q (q (w 0x11842b3883d10b2 0x121446981050ffa 0x53401187828097 0x160426987cb0e12) (w 0x204c14b82ff060a 0x157c46d846110b2 0x45424288d30986 0x1fac06181050ffa)) (q (w 0x2372066c04b01c2 0xa640f689c3063e 0x12c08c80cd0682 0x118423f848511a6) (w 0x159408a86171026 0x270c0ac404b8abe 0x4a445986f3003a 0x289c0d9849701b6))) (q (q (w 0xff4234831f1266 0x230430b88130986 0x236c46a857f0aca 0x45446e85fd0abe) (w 0x25cc46881130472 0x222c2b3866d0096 0x2b9c56f80228097 0x6cc09480590f06)) (q (w 0x1fac3798469063e 0x38407280db11a2 0x23542bf861701d2 0x33646088db07fa) (w 0x1f2c57384a90e95 0x3340918a27037a 0x2374469857f07fa 0x222c02585f90c8a)))) (w 0x236c2aa81150226 0x23042b3883d0abe 0x20f415788d50aca 0x25c8590ace)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,761166618121920597),(1,3791270979592454923381399418954843681475174406),(5,981897982156275784),(6,1376296),(8,963876435411624088),(10,8191345273908451557523),(11,702641815212294172),(15,972865490711134341),(16,1044931881915957381),(17,106390158108042179712901137),(18,8117288054694178029629),(22,108312969494662),(23,58337423065934243514523798),(25,128450951049373550557331463),(27,15089819494550180372486),(29,113260906021007),(32,8892375597951988719782),(35,2393564521407059343752450497830932),(36,6235476935654773530676),(37,128105386811476),(39,812120101089506725772176728089),(43,13490266247),(45,8560081976655388745861),(48,106390084249006641368006681),(55,13356032097),(56,240188780772721990180549558292),(58,1843241),(61,9445746397715199426713),(63,16175079625),(68,1535796199658586172),(70,16040517807),(73,140753059455129),(74,309519165702374330993159118865),(75,77380661164101506740494489),(76,62870046294216368882516103),(77,9408843892471176093750),(78,4685909879624235917343),(80,716156463525953660),(81,83567246237748),(82,1044941223133708312),(87,102762421346446116274118676),(88,16174268540),(92,15717068780756244143063044),(95,905316444572688534),(103,1144000075715485717),(107,127557778612359),(108,29319661241973535297216529),(111,716156463525953588),(120,574461911188572574482120761480),(125,105556807680025),(126,963870386419859607),(128,8560253130483994771609),(137,100615582818388),(138,100615582629972),(139,3481957),(150,14020088513050473963580),(151,107901241469467436509331485),(152,77379554359467529997664415),(153,38388006895679902000422967),(154,111225861386506744799698991),(155,77378373745318368619258013),(159,72845455238512379174199438),(160,17181843672),(162,2109598406346506581414622848909320),(163,68009493651589785581568052),(165,140200014766233),(169,2048763558749591434808852929445961),(170,4482662615614874320411988995997769),(171,812120101421584147895967621137),(175,124826276857160326758129737),(176,140202632290463),(178,633898146455049148388202528925),(179,7416352313389977116820),(181,999917878961954969),(186,2576168112700828905866535981408297),(189,314474553079750605192651513876),(190,16175079640),(205,106389641527147773028466705),(209,38386973832974677137661972),(219,103064911087296949554421801),(225,102762421323924269040902169),(226,2089201),(227,118210990121107),(228,118210990366873),(229,6235715655576512020613),(230,1153027619291398205),(236,106389641527147773028409361),(237,2535568624824790168060606621851677),(239,11544076420),(241,8560113505701809455273),(243,855784545857036423),(248,819750800968704134),(252,2576175540341064627155385100779568),(253,14093884498192089227295),(254,309519165997544756919897989124),(255,548888),(256,2190757759251544686370865824809033),(257,15637282868),(263,9445777924012505628824),(268,596757224529225256027345485993),(269,11274723353),(270,102266259734690),(272,106389051208817216156344337),(275,819742001922236439),(276,9445818464106941382860),(278,105561438199833),(282,314474553264204533479919493149),(283,860289795288826018),(285,1144046262788145329),(287,8301904128514037399709),(289,1153045214027767977),(291,131401304367238),(293,14093884498192089202719),(294,977381181140566070),(295,17114603735),(296,963880283702370455),(297,2393564522011669832017055712542742),(301,977391632340353193),(302,1148518521837527202),(305,314466089676631058707153936406),(307,257522056942897136030431387656),(311,1491011),(315,102763306808172203745714201),(316,103367843441905418388299807),(319,9445552713786647445558),(320,100063880060953),(321,100616656642201),(323,132501352726552),(325,117661167444137),(328,38388006895679902000275509),(329,2535581005434293308912123336982557),(347,1153027619224346784),(349,109963445084247),(352,77378373745326065200660625),(353,132503365992502),(355,77378373749821968246628509),(358,309517654397557393561750044704),(359,8855198339041673674776),(366,7221379678576984675386278323585044),(367,1967626492090138543559058558976017),(368,6916581478613943833437058046877713),(370,9408708725652643831860),(371,12685009052),(373,7748194942241508022840100198555692),(379,8560113501852780404871),(382,15101141185),(384,900819985864499225),(385,140754602672223),(389,869299742987010207),(390,127555161366691),(391,132506252026009),(392,851282595832701090),(393,56993226487390968879643079598328741976),(394,1148522919883980959),(395,77378373691277921869865113),(396,2535551290943898797158613677056029),(398,628938829367544149517739737142),(400,1144019871287656606),(401,3791270978429380427069598030200042401133142022),(402,140203907358903),(405,1144019866924523545),(406,824253300681728150),(407,8560158547195238596744),(409,240186967199511615049595871261),(410,2535581007550171806208149089067037),(419,70125667467947571225632921),(420,7969961814377993674887),(421,465525886210949823445562470695269825085512),(422,100063880159285),(423,126045569787493270894034994),(424,887298196832829572),(425,896305396087570564),(428,1044945625811280025),(430,15348127970173423124560),(433,7969817686545936883848),(434,1144046262788145326),(438,1008889885857685557),(445,534850852245935394114015133748),(451,896299348773601404),(453,725165861937610782),(454,104465886863513),(455,77380144655277889642840224),(457,38388006895679902000398389),(459,34156139297190099395354641),(461,472931483014005526003802611741),(463,716156463525953590),(465,140202833617055),(469,15053020595190753755202),(471,923326993851793540),(473,92366023761972),(474,932334193106534532),(476,6235720159176139391109),(477,986377388634980484),(478,103367511432038939214929939),(479,77380144799410671112683673),(481,15717068780757343856017412),(482,309521885453440587979123294228),(483,13429734148748914237484),(484,8560262140434176327816),(486,9445818464106941120684),(488,4095501482570561929220),(489,13023964333070158102580),(490,9408924951217222000800),(491,68623971425742927504507816427961630724),(492,8560262145932204253380),(494,58337681405932862709162129),(498,140202833682601),(501,37783433260371048564957213),(509,111225344864159682825822285),(512,103366404595866019574505497),(514,14020088513050473963612),(519,534841179990828249690045202556),(521,14020088513050138026021),(525,11364045558875070693396),(534,14130714927699797540944),(536,100616656593043),(537,77379554463065167384281233),(538,77378373745318368619258009),(540,309519165997544756919495245870),(543,240188176162233725026249924639),(547,648546935858503705),(549,35666890761360860283920409),(550,62870636653085369849487502),(552,9445602263832338882705),(553,9445881502955711504567),(572,38388006895680449608409117),(577,102762421305909871135760404),(582,51081285320315832667643977),(585,140750978621593),(589,20771337609745775615891122542405337132),(590,314470926228392185669124931588),(591,2535563671855448907461402672087084),(595,999917877820309556),(602,15034196124),(603,14130768977492731273276),(604,118211258949768),(606,102762273731957281459183645),(607,819740899793092629),(611,900805693085909013),(614,7748727257969816292311925057536079),(619,963819254229573684),(620,1724948484660625468),(624,16175079577),(625,309517654471344368206515503124),(626,1022608596899531264699029717079),(629,58491224708153267354388533839487762464),(632,102763306745121808962527257),(633,11275534401),(638,62871706577752443885592712),(640,314465183129844807774209490964),(650,100616857968790),(655,4705930062527204122086406090915862),(659,70124449807176877095305348),(661,111225787599526599590420497),(663,131954817966121),(667,118761684983831),(670,812122821172600858687819816985),(671,37783101282034714451451940),(672,107599010140684363212816420),(674,1153061707977334967),(675,819741999438700567),(680,7748786679091591310113872567451711),(681,130855172759721),(689,99135643833552435346219033),(697,33854018603818425759678508),(699,869295344940499094),(700,11274739765),(701,102763306808175503287689289),(705,105564391800885),(706,1143997876691984437),(707,1144014371111813173),(708,122060287959111),(710,140203907547305),(711,812119194395110487953636663321),(714,7969930299079226892441),(715,11275534391),(721,1144046262788087982),(725,8892375571561427640456),(727,824251650809708628),(730,3547423),(732,1032479775865289183980522479689),(735,9445602249538486378641),(743,118210788794518),(744,8302034753247350628509),(757,1144031963700273247),(768,1711436585125814331),(769,123315119627687931564097602),(770,64986884071750421441667229),(771,118210453495967),(772,8301940149613870915732),(773,3579051200253008257049),(777,123709487833241),(784,1720444884026638398),(785,15973556422),(786,2576175538829464572227036016975904),(790,141295566585952),(794,314474553079705566995877953567),(798,111225787599531549271654441),(799,7932987261437885997188),(804,13023824702788266934294),(805,109959484973125),(806,981897982156128310),(807,2535581005434108737882547497992209),(808,689126064366452752),(809,67103352950414751847989380),(810,262463237744553761983627837444),(811,16175079639),(812,864774695030267928),(813,126035128795223068785541180),(814,14020088513050473570349),(815,8560262138234951344264),(816,17181638857),(817,3547445),(818,314466089824209518745889587232),(819,1769972931565568044),(821,7708197100478707265419444872511524),(823,9371635123209427206198),(824,1013431976714576025),(825,12618144956902162473030),(826,3547417),(827,14020088513050473668653),(828,106389051208817217095868447),(829,9445746396616225054880),(831,3449175),(832,3547421),(833,12752183471),(834,7969754636151019479173),(836,103370499912668569754288150),(837,140200686051497),(840,14942340130748496445506),(843,963857191877664901),(844,1842030525603495980),(845,93394131665628081068408852),(846,14093884496543291547703),(847,38388006895679902000398401),(848,38388006855147505353941023),(851,104464745152564),(852,14093884498193632993367),(855,15973810273),(856,15570165857),(858,1032479775865302696979031826468),(859,85839452097665674579779604),(860,80273342496875),(861,127558449897625),(862,215421516141055859897210675204),(863,633897844481704544924962390160),(864,3547457),(866,140200686051503),(869,756685010740740136),(870,14020088513049668362285),(874,309521886228293921513503588400),(875,3514697),(877,16174268468),(878,1044931882117308582),(879,80273342496868),(880,729663412976517220),(881,900800198816596040),(882,7969754636150751019153),(884,314474553079768617940953825316),(887,1030000268566479168381408321606),(889,80273342496852),(891,15348263093557152038974),(895,5903665252851260727429),(896,864771401797632064),(897,80273342496892),(898,1013428677844263110),(899,1143994578694602878),(905,1080944183911415920),(907,963850593599782998),(908,819735405523927094),(910,684627416702812184),(912,1008886589873487968),(914,14020088513049064382509),(916,80273342496820),(918,1765472634030112814),(920,657604719426961424),(926,38388006850642805409636383),(927,314473646569853334957396074527),(929,15237560108916392214578),(930,7084373967159050666048),(931,107598382910851808959569961),(933,314474553079800153584981114928),(944,85770296107069),(951,725163654659670032),(952,7969754636150751002769),(953,1013420427815624854),(955,123708011520153),(959,824242854582845492),(963,1013430327178879174),(975,14905446628856040955950),(976,130857454461097),(983,106390158035981836896362576),(989,15680218908594258329636),(990,3265841839746673893469335713407058),(994,905316444975431813),(995,9445881489758954578080),(1005,711649014467035166),(1011,689133764974657566),(1022,119302783664152),(1024,1008926177124515936),(1026,11274821685),(1028,106389641527147772021833753),(1030,905320293467455641),(1034,8560185563295444435041),(1038,812120101089538254818597478468),(1042,77379554359460933263442077),(1044,900799098633592913),(1051,707149264137011284),(1052,240188176162233725025578639389),(1058,869296994543542434),(1059,106390158108042179981795401),(1066,812122821762973238486863740936),(1073,2190757759251544668352068463411268),(1078,12282306710),(1091,118210788769887),(1098,2535603290470768222057908778188873),(1102,240188780625134525140777033757),(1106,314474552895283167754157989920),(1107,14093884498192559169598),(1109,14130642861308592717856),(1111,106115154305174),(1112,981897982156210240),(1118,2576175540340953888138649257287712),(1119,2576106208444534865831480120311828),(1132,7933005268139210096788),(1138,869283245211238424),(1139,981902380337037398),(1145,107598235323379625314820132),(1149,132506252411049),(1156,140200686051478),(1157,14093884496544365264951),(1161,972895730301067411),(1162,53199193144132843315757192),(1163,14093884498194169839678),(1164,14093884498192558907423),(1165,103367511432038939215175702),(1166,17114194089),(1167,309519165702405864438230491172),(1168,8264848494286016135264),(1170,8855256897381701705751),(1171,3416421),(1172,3383639),(1174,8560262142083645120710),(1175,3416445),(1177,309521886043776935682948923472),(1178,309521886043776935682948923424),(1179,544759509646406076895413289100),(1180,12617996333166656643094),(1181,12544200349122673844244),(1182,999917878961758361),(1183,3383679),(1184,3137917),(1185,103367511432038389324652566),(1186,38388006873161902319960095),(1187,292182262422707962826025254932),(1189,118209782292633),(1190,309521886228302930912586989648),(1191,141295566454848),(1194,119307279958088),(1195,119302649348120),(1196,119307280056392),(1197,119303454654488),(1198,3137877),(1201,141304357945408),(1202,141295700901952),(1203,905316444572688532),(1206,77076142159802075190575246),(1208,3137889),(1209,1049457474863030425),(1212,126035128817741066922393660),(1213,140751985516713),(1214,127556637876359),(1215,106115154411670),(1216,3416405),(1217,2892117),(1218,77378373722800370482413725),(1219,103668968123693699798007840),(1220,871547570167862407739535269919),(1221,127556637876393),(1222,1044953324540321961),(1223,3514721),(1225,47152460819958130486222870),(1226,118761685852310),(1227,3449173),(1228,981897982155882520),(1229,309519165702428380786294431785),(1230,9445881489758954447001),(1238,14020097521897922011165),(1239,119307279859764),(1240,67101249760377172994998414),(1243,109956867596340),(1245,15200554017583478210592),(1247,118209782292615),(1249,869298643609600157),(1251,972865490711109768),(1252,2576168112700238546999185020272672),(1253,2576175533993503016825790451154975),(1255,1013416029299327124),(1256,119307279974472),(1259,122060287959241),(1262,240188176162224716727684694036),(1263,3514709),(1264,725163659089150004),(1265,8892375584755768656008),(1268,127554691555464),(1271,905316444773875824),(1272,15384998937023700680772),(1273,38388006850642804872568861),(1274,140202229637303),(1275,314474552120375782775898505247),(1276,7969961801733610045587),(1277,106390084249003342833516576),(1278,9445818439365110866080),(1280,14899929289),(1281,118209782243481),(1282,14020097521898996146236),(1283,8892235973167320187016),(1284,1711437684973142076),(1285,12654903335411560087584),(1290,1843368),(1291,109957673066548),(1293,972869339471618183),(1294,208915598762076),(1295,1711436584052072507),(1296,107598124629397786098835497),(1297,900819987542515766),(1298,900803494868099096),(1299,7969862720892540469396),(1301,968374535333118076),(1302,14093884498192089145375),(1303,141295700574272),(1304,3449161),(1305,103368729025237493637333062),(1306,2109610787560398836092709978243080),(1308,1080973870121197640),(1310,106389051217826615440695321),(1311,9445881489759759950000),(1312,972895730301067417),(1313,1589839396126556220),(1314,309521885637926044763861516320),(1315,130857454723273),(1317,1148522920621867038),(1319,140753059455191),(1320,4381493223491685054086858595696774),(1321,14093884498192558989367),(1322,940942028867007175288410374204),(1324,77380144655275139454468253),(1325,140203303641304),(1326,16175005889),(1327,314474552489432276835339001887),(1328,77378373722804218773110941),(1329,309521886043736398337828888605),(1330,103366625961301253502320695),(1332,109413689114721),(1333,900825484295184448),(1336,963870381587210265),(1338,102763306790159455443656724),(1339,309521885637935054162676383776),(1340,131952670539801),(1342,9445602257235269116061),(1343,117659019165721),(1344,972895730502393991),(1345,102762421323925919114084425),(1347,900819986737045558),(1348,968383333506023478),(1349,3449189),(1350,1044952774717259910),(1351,124825059259460921353355319),(1352,85767611424789),(1354,3121493),(1355,14056833363716612849684),(1356,1013429226996031622),(1362,77380144655277888233537695),(1363,12544457057050414456900),(1364,648571678091714612),(1365,3547447),(1366,999917328065290399),(1367,106390084249006641502658592),(1370,1711437685778513980),(1372,1044935730206638216),(1373,633902074024670957282156314648),(1374,14056905430107817787460),(1377,812122821652252239999162458182),(1378,118210990358696),(1379,309521886043754414385807376404),(1380,37783322674486047780020244),(1381,124523971592764575579807764),(1382,7969898751339095335045),(1383,139650191573033),(1384,8892303539258976182408),(1385,17114734814),(1386,7969898763983680381063),(1388,314474552489441286234153910304),(1389,314474552489432276833996636191),(1390,3481969),(1395,1080943081043664937),(1396,141295700902000),(1397,1148538865956675741),(1398,9482707449202274214062),(1400,100059920629785),(1401,12214345753),(1402,12886392857),(1403,3481929),(1405,39881383643391652943156546327947608200),(1406,6494006103054195196039),(1407,102762273731957281459380292),(1409,8321835045),(1410,309521885637935051962109394973),(1411,1153061707239137463),(1413,12544673229832528240722),(1415,12752183465),(1417,2576175538829722858170914877866001),(1418,115457101809195093984813111),(1419,102763306749625409194074141),(1421,12987232960764153921624),(1423,15385071003414905503812),(1424,864782941971464232),(1425,8560262138234951237764),(1426,812120101089538250969568321543),(1427,8560262142083443769477),(1428,963875879145349161),(1429,5645383810372063952950),(1430,105564391243829),(1431,106691430237673463931879497),(1432,1157564750667579456),(1433,140753059258521),(1434,140753059373209),(1435,240188780772721990180549165076),(1437,2576168112700718175857000131002400),(1438,14093884498194169970782),(1439,1144046262788169902),(1440,869283249036984348),(1441,17114710248),(1443,100616656593031),(1444,65289927183388373549236359),(1445,132506722173121),(1446,132505648308417),(1447,17181638825),(1449,1153027620231151665),(1450,119860593524788),(1451,869299743725289634),(1453,126034243351507530727178313),(1455,963880282762821766),(1457,77380661164111952570761376),(1460,819738700769837077),(1461,14020088505352482988085),(1465,85772108210197),(1467,8296347353719751609328286917107718),(1468,9408852893622244491421),(1469,1013398437112578076),(1471,981897982155915292),(1474,8301940149613803806870),(1477,115457101795695841719599151),(1484,1013396238090027156),(1485,8302007711304795758740),(1486,17113677876),(1490,140752589496489),(1492,824251648997490718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1548710 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfec0ba82cb0935 0x1564504860d0cba 0x1d9c41e892f15ba 0x1aa41e7898b0ec6) (w 0x2341b285a30afe 0x17f435788d50b22 0x23442f585ed11ba 0x235c45080e901c2)) (q (w 0x1694025861710b2 0x6cc226408d822a 0x222c1248ae70aee 0xabc2ac83ef03f2) (w 0x16441b28b3f05d2 0x2164357829b11aa 0x20f42f685a50096 0x23408a861710da))) (q (q (w 0x7b414e40cd9026 0x33604680cd029b 0x1d4449f86b11679 0x216406687cb135a) (w 0x45426185ed0096 0x29a42e740cd91ba 0x23406688d102eb 0x18d42d7883c811b)) (q (w 0x222c3f582d3055e 0x121435d8b9b11ba 0x44c42c808d11a6 0x2cb2046c04b022a) (w 0xb4c04e87eb0506 0x21640258b4b1116 0x1384469811511ba 0x2012025c08d11b6)))) (q (q (q (w 0x1f2a066c85910da 0x9b418b829b0736 0x33444586430aee 0x237442c8813029a) (w 0x12c3fe84c30bda 0x13844698115020a 0x2962066c08d11b6 0xb4c04e41138c86)) (q (w 0x1f2c089888b029b 0x38408c87eb08f2 0x234c0258461019a 0x23446d88dd09c2) (w 0x12e42c8813022a 0xd02046c1b30225 0xa2c10d40cd9386 0x110c1be88590227))) (q (q (w 0x2ae208ac04b0f4a 0x11dc47d41858ace 0xbdc02f852683f3 0x85621881e90412) (w 0xea211cc56d13c5 0x18c10685c90056 0x20c41d9804e8507 0x13e42c89b710ae)) (q (w 0xdc414bc1d10a9d 0x139c5aa42d1902e 0x15ac59942f589da 0xbee139830c85ef) (w 0x4c50182a30e31 0x1c04394800f0012 0xc7e00780090026 0x1b2a1cdc63705ed))))) (q (q (q (q (w 0x159c1ac43cf855e 0xf3c0e8800f16be 0x1c043ca831f0e52 0xc7e00780090026) (w 0xd660e8800f1519 0xbda1e7c4bb0b11 0x16e41ae43ef8c86 0x1fea1fdc3fd0946)) (q (w 0x92402181f7040a 0x1b4439c85bb072a 0x73c2dc853f0afe 0xd6c2ab83fd03a2) (w 0x4c36f882b1026 0x1bca0fbc00f0012 0x2400981f708da 0x2bb42fd41f7801e))) (q (q (w 0xc7c2b2854f0a9a 0x9ea102c21703a2 0x9ee104830d00d2 0x1b7a186c5df0f75) (w 0x24009882b0afe 0x84c13d4395801e 0x84e10b81d1039e 0x8163ca84870409)) (q (w 0x208c15a80010ff5 0x113610d87fe84f7 0x12415380110e31 0x204c13d8807089a) (w 0x24009847b102e 0x460828823001e 0x128c3988b13105d 0xe5412482710c76)))) (q (q (q (w 0x15c4103897b1056 0x240098813089a 0x440e881cf001e 0x7dc40785a5040a) (w 0x1fec2b882128023 0x4c0088701056a 0x203c102800f0012 0x84a008c5a503ee)) (q (w 0x203c19480110aaa 0x207a102c5a503ee 0x4c10286cb0ab2 0x816008800f0012) (w 0x168c1cc863b0bf5 0x1fec357854f13d2 0x81440386df0ab2 0x7dc40780110aaa))) (q (q (w 0x3c00480130b4a 0x2e92008c21703a2 0x1d440d41f78c8a 0x296c2d142058022) (w 0x7442d2854d0a9e 0x4440d8477042e 0x81610286ca840f 0x4c10382138ace)) (q (w 0xa5a103c00f0012 0x169431c85a30be6 0x85e008881b042e 0x3c00480130409) (w 0x8144bd8b5e840b 0x3c0e88217040e 0x12042fb8358840b 0x81c008881b040a)))))) (q (q (q (q (q (w 0x44109854c8023 0x3c004801303a2 0x3e23b84588013 0x1c72008c35309ba) (w 0x1c62009c47f0562 0xa8c00989991482 0x11b41fd40138562 0xd4c0098728840b)) (q (w 0x241dd83af076a 0x1b7c2b186ca8027 0x18842c886af0ace 0x1c24386893f1462) (w 0x1b8c37983fd0a16 0x81e329846108f6 0xd4c31085910aa5 0xbe438c42138012))) (q (q (w 0x85e22180e90fce 0x85c004835308b9 0x9041b2421788fe 0x1b2a120c54f0a96) (w 0x79413dc719055a 0x7b610b871d03da 0x185c120856703e1 0x16940048353076a)) (q (w 0x86c39441ed83da 0x1c740f681e903e3 0xba414c41ed842e 0x159c13d41ed83da) (w 0x90410b871d03da 0x241da861706a6 0x60c10341ed8b4a 0x1c743ed84f70992)))) (q (q (q (w 0xed41dd80e901ea 0x13ec0f686170012 0x21604289c2840f 0x81c22f88af09ed) (w 0x22c430b835309f6 0xebc1dd83b50026 0x260413b42078012 0x7dc3b180170dc6)) (q (w 0x1d43658213047e 0x1bcc07486df0e3a 0x11dc38184bb08ba 0xd4c1038801001e) (w 0xeec1da80131162 0x5e0f68009075e 0x3e435d85671429 0x3c23b84df08ba))) (q (q (w 0xed400988b106a6 0x5c00483af0776 0x1c741538728801f 0xd4c22e87e701f3) (w 0x2400b87190886 0x3e623f80f883db 0x185c27b815b03da 0xed400780170e32)) (q (w 0x194a007c0090776 0x5c38c800f01f2 0x814371400f8012 0x3a438c85790926) (w 0x1bcc22e87290dbe 0x200431d847f0e06 0x22c41a984bb09ba 0xebc1dd83b50026))))) (q (q (q (q (w 0x5e00787070012 0xd4c00b847f08b1 0x43c28640178012 0x16e4368870b10aa) (w 0x155c23983fd0946 0x1c7438180f986b6 0x7c2087c6df002e 0x2c31d847b12f6)) (q (w 0x5c38e86f3021e 0x4c458800f0e0e 0x241d783bb076a 0xeec1da80111002) (w 0x3c3838009075e 0x120c05589ce801f 0x1c8c2a289df0206 0xe8c35d85550e8e))) (q (q (w 0xacc38e401186b6 0xc343764013890e 0x16ea00bc43b158e 0x19c398840304ae) (w 0x26645bf81b30252 0x5c05580b3016a 0xabc35a88b10e72 0x1b7c2bf855903aa)) (q (w 0x10ac23187030946 0x200400788e70de6 0xeec1d783b500ea 0xeec00580130012) (w 0x4e00483af076a 0xe841d280690851 0x43e00486e08207 0x1c1c34582a70e31)))) (q (q (q (w 0xac456388b10bfa 0x200438e84a30166 0x43c2bf8481090e 0x10ac00986cb0016) (w 0x3c38186f311ce 0x241da83af0776 0xac4380410f88c2 0x40c03581f70e3a)) (q (w 0x1b2c0878571074a 0xd4c1a885a50026 0xebc1da83bb0016 0x1bba005c7290012) (w 0x1b2a009c3fd0b72 0x1ae415781038002 0xebc1da800f11ce 0x2c2ab80090776))) (q (q (w 0x17442df84f8821f 0x19142428011092e 0x247c5bf87311332 0xc641cb82b31002) (w 0x22c41ad899b03aa 0x1c0c36f857f021e 0x3c473842b08ca 0x241dd83af076a)) (q (w 0x155c081800b0e52 0x3c47386b90dbe 0x241dd83af076a 0x802007c6f30016) (w 0x1834008c5e10bbe 0x15941b7892c8207 0x178c2f483c4821f 0x19e20adc69b051a))))))) (q (q (q (q (q (q (w 0x128c48841ed88c6 0x249c479843683e3 0x97c4e142019302 0xd0c115830a840f) (w 0x84e0d5845104e2 0x85e2a583ed08b1 0x2a211fc3770e09 0x37422e425f8176)) (q (w 0x9ee2618ad884ef 0x1e6214bc0690ef1 0xab60cc81970ca2 0xea2185c46f13f5) (w 0xf8c0874297852e 0xc363118241075a 0x123c1f083cb16a9 0xba41c687de86a3))) (q (q (w 0x1a7430f81fb109e 0x294a1cac5ed0bfa 0x28521d1c76109b2 0x155443083af8092) (w 0x184c42d84850bf6 0x135c1cb43b590b2 0x105c2068b54872f 0xf162328a828777)) (q (w 0xcc420e818f0ef1 0x1efc01582ef0752 0x3845668609109e 0x155c3ef88570352) (w 0x17c430804903f6 0x5fc34287be87c3 0x213c176833102f2 0x216c30980e90fbe)))) (q (q (q (w 0x6fc094417f87c2 0x96410687790052 0x5fa176c05f0492 0x1d743a886c1127e) (w 0xbb42fe857f0c1e 0x1d840da868482ff 0x121403a883102fe 0x219c35d885110be)) (q (w 0x296c434417f90b2 0x5fe242817f05db 0x5fc198c4e110c9 0x216c12c89f682ff) (w 0x116c3bc87df0ec2 0x145c0df81a9036a 0x12142fd801f02f2 0x5fc43386bb10a2))) (q (q (w 0x121417684e110ca 0xbb62b3883082ff 0x4444a43e184aa 0xfee215846507db) (w 0x103648c89410809 0x1d417644178bfa 0x18e4049417f82fe 0x1136024885885db)) (q (w 0xbb42aa8a1510c2 0x18c2176c85b10d2 0x15fc1fd44518d7e 0x21a426e82ec87f7) (w 0x265c1e2885685db 0x219420287570aca 0x10ac43385fd0abe 0x125c176885f10b2))))) (q (q (q (q (w 0xf16242850f0bf6 0x1f7c2af840d10c9 0x217c2fd85fd09be 0x219c24b84bb05da) (w 0xf1442d84850a1e 0x10344b9884e881b 0x143c1e2885b0bf6 0x21b450a43c5890a)) (q (w 0x5fc427877f081b 0x126e2958856891f 0xed43ef84170405 0xe8c42886bb0c8a) (w 0x217c17684bb091e 0x216c13388588747 0x2d543bc84d5009a 0xfc420a84210766))) (q (q (w 0x20c4294867b10ae 0x12141878641077e 0xece0da83c510be 0xed434e864510a1) (w 0x24fc25d84170fbe 0xecc43284050ea2 0x217c17685fd0746 0x215c49d885a877f)) (q (w 0x21643948ad50692 0x2e6409380ab0176 0x265c1df884f0efe 0xecc43284050eae) (w 0x5fc24283a3036a 0xe8e17685fd10be 0x215c4db83971061 0x2b5402983490ef2)))) (q (q (q (w 0x2ec42c872900a2 0x12140da8b99024e 0x1460bf884f0efe 0x14e3df84ad10b1) (w 0x217c2bf83a300a2 0x294c3b084b680a3 0x14c1d143498bfa 0x1de432884fc80a7)) (q (w 0x92412c83f107ea 0x127c2c985b30b62 0x4b433b81350592 0x1d8c3b3892f15ba) (w 0x13543ef8b551232 0x12442d84db09be 0x17f425d886110a6 0x51a09ac1b50afe))) (q (q (w 0x155c42b806b00ae 0x20c43bb8851026a 0x144029885900ea 0xcc41d182ed10be) (w 0x15542dd405190ce 0x18543ac8add0bf6 0x219c2bf8761095a 0xfc43bc87bf04b2)) (q (w 0x148442881bf036a 0x217c24286710a4a 0x14e42c886500a2 0x285456e897b0935) (w 0x1de43b086150eb2 0x13ec4f081bf036a 0x4d642f857f090a 0x249c29c8565136d)))))) (q (q (q (q (q (w 0x16ec36a87390bbe 0x219442f857f04b2 0x109a0a3c3f10aaa 0x17ec31783e30aca) (w 0x95c41842ed890a 0xbb4434874b0eee 0x21643bc814710a2 0x17ec2aa885f0afe)) (q (w 0x1ec1e583f1090a 0x1444328497026a 0x25cc42d414780a6 0xb9c15e824b064e) (w 0xd0c1a2893f05d2 0x1d2c20282490ea2 0x217c2bf86170bfa 0x17ec2aa83b50fbe))) (q (q (w 0x4d403d83f1090a 0x129a125c05110ce 0x217c31783fb0a86 0x12142fd855510b2) (w 0x1ec0a3841d10ae 0x21940298497026a 0xf8442842e780a2 0xb9c434874b0496)) (q (w 0xfc40a383bb095e 0x17ec2aa813500f6 0x14c24b8051090a 0x219442f88670afe) (w 0x1ee06e872880a7 0x1ea029c4e100a5 0x4d622d807b81ce 0x2164120842b0d11)))) (q (q (q (w 0x21a42f68565080e 0x215c13c8858828f 0x6d424b8523028e 0x1d941a484170cfe) (w 0x213c3ef8a2d099e 0x216c061877f01be 0x19144288867026a 0x1904432863910d2)) (q (w 0x217c0bf805100a6 0xebc42c4147890a 0x4d442d88610aae 0x144029864110ca) (w 0x6d6242885f02fe 0x1dca125c0bb1731 0x1efc4f987df0352 0xc341ba87290496))) (q (q (w 0x6d442b856510b2 0x219c09a885b028e 0x18e4434864510a2 0x5fc02880530c82) (w 0x177c58f4051890a 0x15fc2d8894d0e72 0x4d6122821c80a7 0x116c07980ed0ca5)) (q (w 0x14a426a83ba81e7 0x12c45aa41478a4a 0x6e40a384af0866 0x11d426e89d6828f) (w 0x12042d2830c82ff 0x6d642b83710aca 0x2852125c3710619 0x8bc09a4279969e))))) (q (q (q (q (w 0x4d615e85d50ba6 0x218423b844d10b5 0xb9e2ab885e845f 0x111a176c645169d) (w 0xe0c09a81110842 0x6bc09884010686 0x1b9c3ef86751252 0x264c27884cf0de2)) (q (w 0x32c0b287bf1522 0x21a42f6828b109e 0x10ac4328273038a 0x216c42c855505ce) (w 0xbb42308477045e 0x285402886450f32 0x4461be88670ffe 0x18744cb85db086d))) (q (q (w 0x196c30887630eae 0xd141a182c505d2 0x1c2c275422f8bfa 0x10dc44a89810afa) (w 0x182a193c35b0bfa 0x1f7c3cc81ab1552 0x2cec42d84c908fe 0x5e419385db0856)) (q (w 0x21641ad8591045e 0x9cc2fe885f0d5e 0x190c2b685fb08c2 0x44442e88670952) (w 0xc9c2ed88bc8663 0x1abc2c8822f02f2 0x217c42c835b0946 0x1efc53e87df0992)))) (q (q (q (w 0x9cc2fd84610662 0x21743ff86430ada 0x117a193c8670222 0x1e6442d87df01c6) (w 0x12425d84c906ce 0x155c102801301f2 0x218442f8859142e 0x16a07cc86706fa)) (q (w 0x3e4432405b84e2 0x3e6088885d064e 0x2174193c20510b1 0x2e74433885f0222) (w 0x18bc2c880528663 0x217c0e2886505ce 0x26dc43384a30976 0x44442e833110b2))) (q (q (w 0x2e72029c37d0c76 0x3e4434805307fa 0x1b52029c11110ba 0x128c29f801103ea) (w 0x3e62bf83fd0aba 0x7d642c8a1710be 0xcc6433883106fa 0x7140fac1f510c9)) (q (w 0x44442e837d10ce 0x5e445543499062 0x9b4264822f0c42 0xba41838b570fbe) (w 0x2cba117c4a30ffe 0x22f4283826d8bb6 0x29643df43838946 0x13241c181790302)))))))) (q (q (q (q (q (q (q (w 0x3d424443838ffe 0x17ec1c187df071a 0x2194117829b0abe 0x216450b835b01f2) (w 0x21741be886710be 0xd2443488310222 0x4cc42c422f8b22 0x80c2fd438390ce)) (q (w 0xe0c42d847f0662 0x21a4117884f0b2e 0x80e088885d0692 0x2194117c55f0d5d) (w 0x216450b885f01f2 0x44442e837d10ce 0x2162101c2031062 0xc9c42f43318946))) (q (q (w 0x190c0fa432790ce 0x217402988310406 0x14e433837d0222 0x213c2648331082d) (w 0x265407180e90fbe 0x2194243886710be 0x1422088c85707de 0x1de4254840307a6)) (q (w 0x5e40d981bd0f7e 0xb7a0fac8670bfa 0x1efc25184630856 0x2ac00580bb10b2) (w 0x7c091865100aa 0xf4a02ac857024e 0x37a101c8670bfa 0x1f7c3df80df959a)))) (q (q (q (w 0x100c28481870322 0x130c231850085bf 0x4a405588590693 0x30c10182df0ca2) (w 0x216c26181f500aa 0x121c1f788650222 0x219c198886710ae 0xd24086825280ab)) (q (w 0x219c42c84a30856 0x1543cc846b0bda 0x14c42b82fd10ba 0x128c2158b368223) (w 0x42c084885903eb 0x1e64433846b0222 0x215c17e885d00aa 0x15941ec410b80a6))) (q (q (w 0xfc44cb844106aa 0x101408689330eae 0x11ec2fe86250afe 0x11bc43384a310be) (w 0x4345a68864821b 0x42c42d847b10b2 0xbf442e80550f32 0x216a02ac05310ae)) (q (w 0x15425d84c31402 0x14c42b82fd10ba 0x18ec23d866080ab 0x6340fa410b90ae) (w 0x1e6423187bf16e6 0x1f7c2eb844a821b 0x4460bc81a1126a 0xd042cb8309109d))))) (q (q (q (q (w 0x4344e1811116c6 0x2d0c42f85a10afe 0x10ac243879905ca 0x21642fd84a308c6) (w 0x1ffc085885b0aca 0x215c17e885d10ce 0x154434863b00a6 0x14e02a8869173a)) (q (w 0x1562518a430a05 0x42e0d987c7062d 0x2192086c47b12f5 0x218402481c505ce) (w 0x80e35886a88223 0x163a16fc33110cd 0xd9c1b88857136e 0x26dc42c42e590be))) (q (q (w 0xd261fe85b08663 0xf321c1c2110db9 0x270c17183978b3a 0x2a9413089c28747) (w 0xebe2f28abc84c3 0x15fc2ab8a83080a 0xece1be885f136e 0x81e53082070581)) (q (w 0x21619e808502e5 0xf0a1dac47d02d5 0x246c00d83bf8062 0x24a421d8437088a) (w 0x140c38587091302 0x272a1e2c42b0986 0x146c13c43cd8992 0x108a13cc85d0a32)))) (q (q (q (w 0x159421143d395a6 0x21621ecc62f0b7a 0xf642fd43e188c6 0xf2c13c84fb076e) (w 0x11ec1e943d986a2 0x71421143d390b6 0x9e427d83cb090e 0x1f7c18d8af287c7)) (q (w 0x14d430685d70896 0x21842158049086e 0x24bc15a883107a6 0x65c185870b1302) (w 0x217c42c83e30f32 0xfc431983d908c2 0x13ec1e58351092e 0x14c428886704f2))) (q (q (w 0xbbc48543d3876e 0x213c0f4804087b3 0x9d42e6859107b2 0x219c43485fd0ada) (w 0x28c4306857d009e 0x1c24386892f127e 0x143421184250e16 0x125c1f8846108f6)) (q (w 0x17f41db84fb0796 0x65c43383d310d2 0xf66029885104f2 0x1c9433384390e59) (w 0xf6c1198a1f0c1a 0x24bc49f81630c42 0x1c5438587090b6a 0x17f426482f30a12)))))) (q (q (q (q (q (w 0x1f7c07a8af28467 0xf6422d80c30466 0x125c1f8886110a6 0xf4c434848b06a2) (w 0x214413c819710ce 0x250c42c43d980a6 0xa821edc4c30bda 0x5c40bb80910076)) (q (w 0x245c17483db0186 0x213c3ef8929127e 0x1424155873f0e12 0x216c2f684c308d6) (w 0x125c1f8819707b2 0x14c428827906a2 0x21a42fe8491076e 0xe5201dc86707a6))) (q (q (w 0x24fc3cc88670986 0x297c3ef40918e12 0x5ac22d884f01c6 0x1434048885b08fe) (w 0x1f7a0b5c79910ce 0x116c06180e30466 0x122c433886110a6 0x130c048850882e3)) (q (w 0x5ac230817110b6 0x24f442d40918f32 0x24f20b5c46108c6 0x17b41e2417188fe) (w 0x21640b5817110b6 0x2440c981890fbe 0xf4c434803b0f32 0x9e41a8849707e2)))) (q (q (q (w 0xf2c259805310a2 0x97201dc27909f6 0x21a410580918446 0x1ffc27281e91572) (w 0x17f42258ba882d7 0x10dc29a860d0bae 0x2164215800110be 0x11ac433849710c2)) (q (w 0x2604082884f09e6 0x11ac286870b125e 0x9e40cb83f1092e 0x21420bbc05310a2) (w 0x1aba150c053056a 0xedc25942ab8b82 0xf4a1ecc42307a7 0x9e427d83db8796))) (q (q (w 0xdee033837a87c7 0x108c2148487096a 0xfee13c84fb0796 0x12d423181430789) (w 0x18dc43485ed10b2 0x5dc3cc83e307f6 0x13ec24b83f1109e 0x140a0bbc03b04f2)) (q (w 0x2c543b4898f07c2 0x2a1e2c4970986 0x26c405d80bd0106 0x121c06f819f0242) (w 0x21440cb82ad0f32 0xdf431b886500a6 0xc540b9400b833e 0xb140a780770116))))) (q (q (q (q (w 0x94c26081fd0c2a 0x10ec00d80ab0d7a 0x1c2c4c0892f086e 0x1f7c0cf800b0a1a) (w 0x2164231842b087e 0x125c3ff88530286 0x124424585f106a2 0x108c1be842910ca)) (q (w 0x2d541e288690c6e 0x219c029885102ee 0x13ec1e5803b07e2 0x9e427d84b504f2) (w 0x9e427d83cb07a6 0x20e1e583d88017 0x5c407a8af10f31 0x214c06182330fbe))) (q (q (w 0x22e433848b10c2 0x23c037820b009d 0x28c42e4819f02de 0x124421284b50e1a) (w 0x116c23f879908be 0x171c50b850d0116 0xec041863710d2 0xfc424b805310a2)) (q (w 0x9e427d83db16aa 0x2c42d83cb06a2 0xbcc08488be809f 0x13c3ef84c90466) (w 0x22c22d847f0f32 0x122c24b886110a6 0x18dc4348859142e 0xf6c5aa803b0106)))) (q (q (q (w 0x2144005885b0796 0x219c1f8835100a6 0x1f7a01dc27909f6 0x65c0c4879902e2) (w 0x13c500803a809f 0x214413c800b10b6 0xd1a005c35100a6 0x13a43ef403b8ade)) (q (w 0x13a42778b548107 0x23e01683a48117 0x187a06fc35715fd 0x3bc14e41098aa2) (w 0x128c215844a8243 0x5be2648a3c8287 0x2d5201cc0390131 0x295204cc4d509b6))) (q (q (w 0x16c439c8927125e 0xd920b8c57f0aae 0x15fc16e4173848a 0x5de493898110be) (w 0x1ac1b885691645 0x71c1b8808e833f 0x89411b408f88fa 0x64c58241c7857a)) (q (w 0x89603285aa83fb 0x159c243847f0201 0x8de07a886c8203 0x1532122c37512f9) (w 0x3c389427982e6 0xb761bc897c855b 0xf1a18ac009104d 0x3bc43643478e56))))))) (q (q (q (q (q (q (w 0x229c1188b3c86a3 0xd960e2831486af 0xc52004c00913dd 0x17c41de42fb85f6) (w 0xde607485ce86eb 0x8921dec47b1329 0x11b42dc42258ada 0x73e0e78212878b)) (q (w 0x86a109c377042d 0x11b4009421783e6 0x4d60e381348027 0x37a072c0e51691) (w 0x15d42b940df88da 0x78e10881e2838f 0x7d2087c3ad021d 0xd6c10041f588c6))) (q (q (w 0x3e623680f88403 0xa0a10cc2110431 0x62411942838ade 0xdde5ab8b0e8467) (w 0x1cd41d584cb0211 0x12a44a241098c06 0xf2e2fe8404878f 0x23940e086a111ed)) (q (w 0x39c39043d3820a 0xae40e340dd81ba 0x71e151886681cf 0x1a5c07f80f1161d) (w 0x190413c40f1800e 0x25ec0f48b0f0c72 0x7dc11642b98902 0xa9c43343d990ce)))) (q (q (q (w 0xf8e4a78b4e87b7 0x7a458788fb04f1 0x93c11f83db1102 0xa0211fc56708ee) (w 0x219c1ec823f04a2 0x10ac2328482847f 0x12140e383e2849f 0xdbc15c41c789f6)) (q (w 0x71c440898b04a2 0x3a41a641c78ace 0x1ecc24283e3038e 0x212c43384fb047e) (w 0x219c436834c838f 0x13ec425847707c6 0xa8c1f1423f838e 0x220443384fb0902))) (q (q (w 0x1234316427990da 0xdbe46e88ff120e 0xdbc04982a70f65 0x219c2b384fb119a) (w 0x21b4440827911d6 0x71e42581c7047e 0x71a11fc1bf0ee1 0x714486427980ea)) (q (w 0xf6607088ae86df 0x1fd21edc2e90535 0xe3617482f3071a 0xf8e0f4825b0081) (w 0x118c0ca84030a3d 0x1ac46e878b0f66 0x28ac46688eb00d2 0x23fc19780210aae))))) (q (q (q (q (w 0x21b417f82650186 0x24440f48b0f06ee 0x1554415890d0d16 0xf8a0cac27911ee) (w 0x65417fcb4b04e6 0x292c31941958aaa 0x1aba197c4bb098a 0x201443343fb8b32)) (q (w 0x23fc2ac890c880b 0x156c47f440787de 0x108e1598866882f 0x233420384258f66) (w 0x212c2028899082e 0x101e2bc8866880b 0x12f220bc3fd02a5 0x1fd43c584a505c2))) (q (q (w 0x6cc0d381bd0faa 0x23dc231842b02f2 0xc2422842e184f2 0xa341978938884f) (w 0x30c33189291606 0x2d448486f10dce 0x109c10387d5097a 0x219c1708341058a)) (q (w 0x23dc231842b1056 0xc24486884b04f2 0x212a197c4071102 0xcbc3d983418846) (w 0x23fa197c89912c6 0x121c24b88cd082e 0x1c0c05d8a2702b2 0x1bfc03b82e315fa)))) (q (q (q (w 0x1fd4135889d0faa 0x10ac457897f053a 0x130c203888108c6 0x9e447b890d1222) (w 0x47c243806c80ef 0x1b600380bb144e 0xb8c47f815502b1 0x121c00e88cd0aee)) (q (w 0x20ac05e801f023e 0x23dc26184630856 0x1b4381401d84f2 0x192c0c38a3480db) (w 0x7bc14f83070fea 0x212c23188cd009a 0x130c2038881080a 0x13613c88f70806))) (q (q (w 0x2204026848715a9 0x74036404d880e 0x1e2c20184071102 0x1f5200ec27911ee) (w 0x100c026801d01b2 0x243448880770f16 0x2bea00ec27911ee 0x24dc19c83b70762)) (q (w 0x2334423849702b2 0x1cc1038129090e 0x8c05e878b00b2 0x24a444e87090faa) (w 0x36c595891b0fea 0x20ac00e80c301c2 0x101c44084630856 0x243448884c30bda)))))) (q (q (q (q (q (w 0x219c170827911ee 0x243419783410f66 0x106c160401d9132 0x2d43c585e7037a) (w 0x219c58181571442 0x1bb43318af7022e 0x1f542528a830de2 0xfbc04688cd0c96)) (q (w 0x23dc231842b1056 0x190c202884b04f2 0x101c440801d11fe 0x7642584251132) (w 0x212c00e82af10cd 0x744838000803b 0x1362ab88fe8047 0x1b63d98493119a))) (q (q (w 0x57c1bf80030879 0x30c06a80bf119a 0x26044948a651236 0x130c285870b0e12) (w 0xb8444085f112ca 0x22e44838329032a 0x9e447b84630856 0x271c2074003803a)) (q (w 0x18a4587834c80ef 0xc32388990d5e 0x16943d9827911ee 0x74011806d0aaa) (w 0x1f5419987f48007 0x118c21581b1034a 0xe1a036c27911ee 0x259c05f89c70056)))) (q (q (q (w 0x121c1d383a900da 0xff43c588cd00ca 0x155400183f10806 0x1ecc13c88f70046) (w 0xac3814003803a 0x107c01d89c71436 0x894032848712ce 0x68c3ea40d98f66)) (q (w 0x9e447b80ab0176 0x47c06d834c822f 0x26ea0aac7b3022e 0x27c06183f107ae) (w 0x640148027023e 0x2ba426184631172 0x9d4106827911ee 0x23342b687b300ca))) (q (q (w 0x6600e890d01b2 0x55400c81eb0e05 0x1ecc00e8065044a 0x2ba448686431132) (w 0x2ddc08440198006 0x37c339836906fe 0x1c244c08929127e 0x10ac1ff850b0e16)) (q (w 0x9e26185ed08c6 0x1a1204fc86d0039 0x98c3ea8829090e 0x38412987f5094a) (w 0x27c06180db1656 0x130c00c82a31102 0x190c57488990bda 0x9e447b84630856))))) (q (q (q (q (w 0xc486801d0f66 0x27e15d801c8033 0x1c2c33983810a09 0x118c37389811252) (w 0x261c33940d98986 0x36421b837f070a 0x36626184630856 0xdc0f080d50065)) (q (w 0xeac21e822500fa 0xe241c28829027e 0x241c50583f107e6 0x1264231842b1172) (w 0x220401180d90942 0xbdc46684c3013e 0xc486801d0032 0x1be413c88f70f66))) (q (q (w 0xc8a019c6f51302 0xcc1b5836906fe 0x22e448386f51302 0x128424c84630856) (w 0xbdc466802301b2 0x1ecc001890d0032 0x97a019c27911ee 0x4040f587030272)) (q (w 0x246c06182270772 0x36425287d50066 0x17b4261809f0046 0x17ec13c88f708c6) (w 0x6417b88cd0ada 0x1ecc001890d003a 0x66001890d0162 0x9a019c00306dd)))) (q (q (q (w 0x20a43fa826301a2 0x6c40ce88990f16 0x36425287d50366 0x118c45c8907119a) (w 0x1c0a013c27911ee 0x67405e8227168e 0x2ac08b81a30faa 0x9e447b80c3024a)) (q (w 0x1e7a03ec01d0f66 0x1a4404e81630102 0x6741fc87f5071a 0x16d438487d50a16) (w 0x126425284a11102 0x94c15186fd1252 0x1b43c5807d1236 0x1ac1f784871132))) (q (q (w 0x17b42618023004e 0x243400c80331222 0x10ac45c89070006 0x7413c88f708c6) (w 0x9c43c540038f66 0x82c0c481871132 0x1dc050803d0fea 0x660358179159a)) (q (w 0xa444c805b0f15 0x1f5406081930322 0x259c05f89c70032 0x5e40358571090e) (w 0x8e2b3801c8033 0x259432188471219 0x9c4011820d039e 0x1fd43c5870b00ca))))))))) (q (q (q (q (q (q (q (q (w 0x6040c888991302 0x10ac2528193097a 0xc00c88cd08c6 0x9e447b801d0f66) (w 0x9e02680008047 0x2432019c2c70869 0x644668907004e 0x9e447b801d0f66)) (q (w 0x740f4834c8033 0x1ecc0cc878b044a 0x6413c88f7003a 0x8943c540278006) (w 0xc5c3fa82b7030e 0x226432182730066 0x23dc4158019004e 0x5e400e87b304f2))) (q (q (w 0xe01187d50006 0x241c00081950501 0xc116801d0006 0x9e447b400390ce) (w 0x8342e28a468033 0x761b8856f164e 0x1982011c5ff0695 0x216407c8857135e)) (q (w 0x13cc4338a1510ba 0x9e029885103e6 0x285442e80f910b1 0x19e201ec86703e6) (w 0x1f7c3a08463131e 0x7240a5863d10b6 0x1abc42c85910946 0x191c01e88570aca)))) (q (q (q (w 0x217443385a5004e 0x7cc2798255142a 0x14c42882a9109e 0xf60bf81b4804f) (w 0xab2026c1970615 0x49c56689c7007e 0x1b6013885e80b7 0x1f60e2807790ca)) (q (w 0x2060298af310a1 0xae204ec06d1061 0x215c4c5854d07d2 0x15540f4885f0aae) (w 0x216403688310092 0x1443cc88610102 0x27e040879880db 0x1904221824300a2))) (q (q (w 0x1b650a806d10ca 0x286036865710b5 0x1d8425680890385 0x2543bc81470f7e) (w 0x214442c885f0afe 0x11dc028879900a6 0x284432806d10b6 0xf442b408990ce)) (q (w 0x2194036885b0112 0x2a541e5403d8142 0x217c2fe83b30113 0x1b4405581768163) (w 0xd9c0398ac302a2 0xeec3c3813d01e6 0x137c0d6852307e2 0x215c42f85570ffe))))) (q (q (q (q (w 0x245c268849e817f 0x24fc33b86011716 0x1b4436785d9125e 0x1e1c1b38ac310c6) (w 0x214c43083f10776 0x155c2bf89b70bfa 0x1efc05f87df05e6 0x1de40588497095a)) (q (w 0x215c238885f012a 0x219442c80510f32 0x1b442d84770142 0x21a4029885110ce) (w 0x92060c03d0c72 0x24bc0bb812d0156 0x9642b885f0aae 0x1644068c5670f41))) (q (q (w 0x2464310884f01ab 0x26403c80250ec6 0xbcc06085230976 0x1efc05f81b90fbe) (w 0x1de40588497095a 0x217c01380951062 0x14c428885708e2 0x219423b80510f32)) (q (w 0x216443385fd0142 0x216c01e863910d2 0xdf40da402580da 0x219401e8639004a) (w 0x96036885b0142 0x3ea01ec3f1052d 0x1ac25c405180a6 0x1b4028879880db)))) (q (q (q (w 0x116417a824080a3 0x16942b883710426 0x1ec051405180a2 0x1174036c05310a2) (w 0x1f7a04ac37100f7 0x66422c83cd0116 0xf241f8841f0ef2 0x128c0298851164e)) (q (w 0x9442e886710b2 0x144432806306e2 0x20a031c0950ae2 0x1b6a027c04f0312) (w 0x146028886500c6 0x18e0c484c91391 0x214422d80e30145 0x1f7c4e484bb00a6))) (q (q (w 0x285c42c84a300c6 0x17f42f782ef00a2 0x2144012885d10ce 0x38c0e5408380a6) (w 0x64c3cc808b8f7e 0x18c3ef8083032e 0xbbc42c8a170946 0x9442e85fd0bde)) (q (w 0x144029885110ce 0x1e6404587de8107 0x21440cb81890326 0x22e012885d00a6) (w 0x143438583c510bd 0x9442e886707fa 0x215c0e2886510b2 0x22c041886900a2)))))) (q (q (q (q (q (w 0x9416f885c8107 0x20241e2870a812b 0x28617980628133 0x28438585db13e1) (w 0x17f411b87df02de 0x21742fd863710d2 0x2540298851004a 0x21942b689b710ce)) (q (w 0x9442e88670132 0x20c427885f0116 0x21a2051c857012a 0x1d6c4328ab50b1a) (w 0x27743b089df07fa 0x49405580bd015e 0x28c3cc80e900be 0x9442e8857136e))) (q (q (w 0x217c045805310a2 0x219c04a8083109e 0x213c2b8898c8117 0x2162041c0950106) (w 0x191a041c0830116 0xa6c014862b0506 0x1e6407488d9076a 0x213c4bd885908de)) (q (w 0x14c0418a1700a2 0x213a041c02510ba 0x1462b88051131a 0x20c4df83510e51) (w 0x8141e780128117 0x20c036845a8147 0x2e72036c08b109e 0x215c42c885f0146)))) (q (q (q (w 0x219c012885d00a2 0x1e6437287788163 0x27240bc81970332 0x21a42fe85ef05de) (w 0x214443384570162 0x14450b809500a6 0x22c427802510ba 0x213c03d806d0976)) (q (w 0x20c2028c0830116 0x14c42880510552 0x21441bc84f280db 0x1b4427805100a6) (w 0x1ee2b5807680db 0x20e028807d1061 0x11bc3868a3105c9 0x21743cc819700c2))) (q (q (w 0x20c40298851004a 0x216403684bb00a2 0x11405c408b90ce 0x2bc0eb8391085e) (w 0x26041008a311506 0x141c0fe870b0e1a 0x215c50b89b70ab6 0x14c428802510ba)) (q (w 0x20c41b88867012a 0x1b41b384bb00a2 0x20c43488590bfa 0x116045810510ce) (w 0x19e1b9806714a1 0x2ec32d82c5029d 0xe4439486d10272 0x1ffc528804300b2))))) (q (q (q (q (w 0x156c01c836710ce 0x19c42b8a17136e 0x1de43df841900f2 0x6640c98b5509ee) (w 0x21940228179009e 0x14c42887ff004e 0x20c404a802510ba 0x1b422b83e700a2)) (q (w 0x217c045808310b2 0x116a022c9d70073 0x17bc050404f8072 0x219456988690bfa) (w 0x213c3ef885f004e 0x1e6402780e901c6 0x254029885110ce 0x285c01c80511062))) (q (q (w 0xa84012885d008a 0xf201cc0511062 0x14c428804d03b2 0xd5401c885b08d6) (w 0x128c15088310ae2 0x9442e886710b2 0x10040b5884e807b 0xd5423583a506ce)) (q (w 0x217415088310ae2 0x216c42c842b004a 0x16da022c9290072 0x96442f857f01aa) (w 0x1a43bc8af50806 0x1c243878add008a 0x219c012885d007a 0xa84418805310a2)))) (q (q (q (w 0x14d426188a4807b 0x219c2c6885f10d2 0x11ac0298851032e 0x2164024802510ba) (w 0xa84418803910b6 0xcc401e886510c2 0x191c31486a6807b 0x20c2022c0d103d2)) (q (w 0x1c34518853d0516 0x21440cb80951012 0xe442d846b00a6 0x21741fe837d007a) (w 0x21445798865004a 0x1144bd404d80a6 0x14c0408045851e 0x20c40268857004a))) (q (q (w 0x260c557404d8542 0x128c21584c3086e 0x219c2c6885910d2 0x11ac0298851032e) (w 0xe442d802510ba 0x20c201ec04d007a 0x14c428803d056a 0x1f7c32f8166807b)) (q (w 0x7f405083670f7e 0x17f42f684c30d3e 0xf43cc805310a2 0x216423188670946) (w 0x9442e803910b6 0x1ef4092404d8ae2 0xd9c547404f92ce 0x13c055865f1596))))))) (q (q (q (q (q (q (w 0x15c421584630946 0xa40ef404f8be2 0x1bc10582090446 0x1de2028c5710cbe) (w 0x5e40d282cd0806 0x1440b389670ec2 0x114427843f0fbe 0x21a41cd88650afe)) (q (w 0x128c0298851009a 0x9442e846310ce 0x216c01e87990856 0x11642f88590072) (w 0x1360c9827b0db5 0x14c42887bf0ec2 0x217423188670946 0x219401c885b004a))) (q (q (w 0x2c5436d4059804e 0x128c21b86e7127e 0x9442e846310ce 0xe442d88590856) (w 0x20c442f802710ca 0x14c4288043008a 0x2d54575886880cf 0x2c1ef84110d3e)) (q (w 0xd541d283a906ce 0x214421f87df00ce 0x118c43384a300a6 0x216c215802510ba) (w 0x9c432807b0072 0x114418885f00b2 0x2aba005c04310b2 0x664261839512e2)))) (q (q (q (w 0xdec1cd877910d2 0x219402c800b109e 0x114418885f004e 0x219c012885d10b2) (w 0xe442d805310a2 0x2e021803d0f32 0x1f7c3df819d06c5 0x17b426180a103fa)) (q (w 0x1e6402988510bfa 0x215c2348043007a 0x128c01c885b0016 0x9e012885d10ce) (w 0x216c43082e70091 0x2194024c09d0072 0x213c0138869038a 0x215a013c00b10ae))) (q (q (w 0x21a45ce800b0092 0x217443380270266 0x215c01c885b004a 0xb5c149400b8016) (w 0x2c42c40278326 0x1e641cd80768017 0xd841df4049807a 0x19fc21b843b1236)) (q (w 0x118c215869f1302 0x21643b187650946 0x1e640298851072a 0x217426185ed007a) (w 0x219c01c885b004a 0x215c024886900b3 0x1ac022406790be 0x215c03380459062))))) (q (q (q (q (w 0x512033c03d0f32 0x71443283fd0aae 0x216443484a30856 0x219c42f833100b2) (w 0x19c234837d0016 0x9442e803910b6 0x131432486788017 0x214416b804c80b3)) (q (w 0x219c00584a900a6 0x217401c885b08d2 0x9c42f404d804a 0x219c234804d10ca) (w 0x9442e805310a2 0x9e005803910b6 0x9ec43480490089 0xf43cc803910b6))) (q (q (w 0x14c42882d70326 0x2174433800b0952 0xf840138857004a 0x9442e803910b6) (w 0x112400d83c28017 0x260433f893b086e 0x87c17587630eca 0xda43ef80e10a2a)) (q (w 0x284193884f06d6 0x130c099869f03fa 0x14c42885fd0bda 0x128c082885708c2) (w 0x10ac012885d10ce 0x2c23f885b10b2 0x1f40888830804f 0x216c42c802710d2)))) (q (q (q (w 0x9e42b800b08fe 0xe600580250911 0x2a0c21b8699068d 0x2cf431085db05e2) (w 0x260449f86af0b22 0x1c2416482d50abe 0x229453b88650e16 0x1184430832700c2)) (q (w 0x9442e81970016 0x17f442c805310a2 0x84394403d90ce 0x7a4196812104d2) (w 0x13cc2af87ff01ea 0x21942af808105ba 0x14c42881970132 0x13243ef886710b2))) (q (q (w 0x21743cc8095007a 0x215c434885f004a 0x26442f40398072 0x216401c81c510ca) (w 0x65c42b8867012a 0x2144012885d0f32 0x213a013c02700a6 0x216c06180cb10da)) (q (w 0x121c3cc82b51062 0x9c23d805310a2 0x121c04f40398016 0x1f1201ec00b004e) (w 0x79c075872903ba 0xc6c0f4886d04ba 0x21a415a88310ffe 0x1e640cb842b0cca)))))) (q (q (q (q (q (w 0xe402c87df090e 0x216c42c84a308c2 0x219c005802708f6 0x14c428802510ba) (w 0x262c01e4025807a 0x20c42b8802506ce 0x9c2438799056a 0x2e02988510016)) (q (w 0x109a012c6cd05d5 0xdc42ca4027840e 0x53c09d83dc8073 0x1161828682807b) (w 0xd72024c2b10015 0x10ec56389810b52 0x13341a5404d8946 0x20fc4cd88e280a7))) (q (q (w 0x1784522405991d2 0x1c2c4c082db097a 0x1f44030c4a30a1a 0xff4286870b078a) (w 0x19e0d981790946 0x243c3e984790fe5 0x164074890900ce 0x233a02cc1b3034e)) (q (w 0x1fa2033c90f07de 0x2552034c7f307de 0x121c407808d098e 0x246c061890880db) (w 0x26b403383090606 0x277c494875b0016 0x1f24036843b0dce 0x10ac4078461011a)))) (q (q (q (w 0x128c24388cb0c86 0x25544ac89d10006 0x1de1308a7c80db 0x1a203cc2910005) (w 0x42c4ce84c7008e 0x15e4139807900ce 0x190c40784610016 0xc25184871196)) (q (w 0x27442f8895512b2 0x17b40e28066808f 0x232c023887100da 0x11e2023c48713a2) (w 0x2974465406d88c6 0x18ec3304079808e 0xe4a03dc079008e 0x2b1418688e906ce))) (q (q (w 0x23d40f9856511b6 0xfbc330890d0c8a 0xc3419d881480fb 0x15c41f780510252) (w 0x1f442482cf0103 0x198432288f5020a 0xfbc023807b00ce 0x236a03ec00b00f2)) (q (w 0x23d407488e900da 0x23a2041c7d3121a 0x20c1ed83c7077a 0x1a43e9800b05b6) (w 0x7040d381b311ea 0x1f4486807b00ce 0x23d2041c07907de 0xef435d88e9078e))))) (q (q (q (q (w 0x1a417482db0aca 0x2ec1ec829b0fa6 0x19c091801f055a 0x2b541f7890d00f6) (w 0x11c03e80790106 0x1b417e88f48117 0xab456687d311b6 0x3a406d806911d2)) (q (w 0xfbc486808b01c2 0x20c56a807b00ce 0x2c023807d00f2 0x23ac00188dc808f) (w 0x1a617e88ca80cf 0x25ec036c21b0f61 0x1f4c4d6890e80f3 0xa9c43f89850d16))) (q (q (w 0x277c3ad821b062a 0xc21584a30876 0x11ec47488db0166 0x23d43d8807908c2) (w 0x1ee23788da80f3 0x1b6005804700d9 0x1fca03ec2a710fd 0x130c26488e90c0a)) (q (w 0x9941bb4083862a 0x22fc16282e9067a 0x2cc2fe831514ee 0x23a2045c8db0946) (w 0xbc06180f50a02 0x20c04581830fe6 0xc5446d80b30946 0x243431d890f00fa)))) (q (q (q (w 0xa9c303887e805f 0x11e413d87f311d2 0x1f4c0c682db0952 0x2434036807b005e) (w 0x23d403c863b121e 0x11c46587b100d2 0x8f4188402f8016 0x4d41ce8a070472)) (q (w 0x25ec1a18345057a 0x15ac321827305f6 0x2202036c21b00d3 0x1b400540798d52) (w 0x11e4467407b805e 0x181c1ea87c90fd2 0x2334407864314b2 0x190c2b6820f0602))) (q (q (w 0x11c03d821b09f6 0x2d2a03dc02f0016 0x2304041c56b08c2 0x1ee017807b08de) (w 0x1e8a045c0470f56 0xb140ad4095969a 0x1e6c52c838f16e6 0x11ec03384a30af2)) (q (w 0x22c0ea87a5012a 0x1e8c03487970106 0x2c023807b0f2a 0x1e8a034c02f0c86) (w 0xa9c03dc7a905fa 0x20e023800b00d2 0x22e05984670a01 0xbc034806d00f5)))))))) (q (q (q (q (w 0x44a036c0470016 0x20c4388a5d08ee 0x1a403d806d118a 0xbe023800b005e) (w 0x233c26780c70115 0x7e458387e91186 0x15b42fd8513035e 0x233a034c6431182)) (q (w 0x181c3f48adb08a6 0x12b403488c5041e 0xb6c15388711182 0x15b42fd846102f2) (w 0x22fa034c8cd0c86 0xcfc46782e90992 0x21c40f189c3147e 0x230405984a3054e))) (q (q (w 0x17ec2308273101e 0x15b446688c50c86 0x1f240dd81a10fd2 0xbc10d817900d2) (w 0x2cc0fa4069808e 0xa9c13f88730986 0x7d2036c17914e2 0x96c036407b8986)) (q (w 0x190c4bd810d04e6 0x86c086802f00ce 0x220a036c64300d2 0x25ec13982a707c6) (w 0x1b40e286430ad6 0x1952034c0690436 0xb6416582310062 0x94c05680b71392)))) (q (q (q (w 0x19942fe827b117a 0x10ac261807b0bda 0xc143806d8946 0x118423d895b0f4e) (w 0x1eb40ff8b4d0f4a 0x5e402380690f46 0x20e0058069805e 0x1ec487868b0435)) (q (w 0x236c0bc80b3121a 0x11c04187b1005e 0xacc424407b8016 0x232c03d88f503ee) (w 0x2c02380830f62 0x43419b8b0e80f7 0xbc03d88e90436 0x11c04187b11196))) (w 0x1ec4005807d0016 0x17c083008e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,761166618121920597),(1,8322211925),(4,110512261324936),(5,52),(6,1376296),(7,80273342496881),(8,304565894498710824090293936201),(9,37783101282034714451451974),(10,8191345273908451557523),(11,20771378191898561837429411250211946516),(12,1015904),(14,596752388862817750616760189061),(15,972865490711134341),(16,1044931881915957381),(17,3813597590571471048432353287213022318984527944),(18,520014597561169297226174254207406032142401),(19,5192928280497533616811998910349469),(22,108312969494662),(23,12952928328),(25,77378373659746127207178393),(27,15089819494550180372486),(28,7969961828125110509721),(29,72845750562080486868721817),(30,32071479521650211421856533400058470540),(32,8892375597951988719782),(34,12953510063),(36,532505),(37,12282175572),(38,20771662167918956166995692017179836436),(39,2408754096547356690193662249718198964432052279),(40,7969898756286360649825),(41,34897165191588469885527861671137484410467102851144),(42,309521885637935051963451965500),(43,13490266247),(44,21924676830989811618073662798529940741184398368821),(45,594276508267729143855567806600),(48,309514329519480530407497400349),(49,2576168112700238537989785198772255),(51,1753212),(52,1085473620585152565),(54,21104029996758603967796020398598299680),(55,13356032097),(56,240188780772721990180549558292),(58,1843241),(59,77380144655263594448150685),(60,115459130960057548787081270),(63,16175079625),(64,5213208206967846991729346093318241),(65,132504104075336),(66,36889991858555333887445759131617804433),(68,12581251484149651120220),(69,314465183129840303072923033622),(70,8892199938872273248409),(71,70125630542914432319684742),(72,9408663733641801932962),(73,140753059455129),(75,77380661164101506740494489),(76,2535581005434293326933119788646425),(77,9408843892471176093750),(81,534855081346283545791690350665),(82,1044941223133708312),(87,102762421346446116274118676),(102,77378373754328316653076637),(103,1144000075715485717),(104,15973408937),(107,127557778612359),(110,8265109703064537825376),(114,7969961814378463568007),(115,33854018477709390057422892),(120,4706048917467094989541549265698949),(126,963870386419859607),(128,119308354371737),(129,7707625167042290613445145379119177),(135,118761216139465),(138,100611153100873),(144,118209782268051),(151,107901241469467436509331485),(152,77379554359467529997664415),(153,38388006895679902000422967),(154,77380144830929270763659426),(155,77378373745318368619258013),(160,17181843672),(161,37783285731455555479003161),(166,4686035998006323879967),(169,2048763558749591434808852929445961),(176,140202632290463),(178,633898146455049148388202528925),(183,106390158035981836895903769),(184,309519166034487785762796896316),(185,1144046262788145343),(186,968374535467483233),(189,314474553079750605192651513876),(190,16175079640),(194,100616656683144),(205,106389641527147773028466705),(207,7969961824274672197764),(219,103064911087296949554421801),(226,2089201),(227,15100510248),(230,1153027619291398205),(237,2535568624824790168060606621851677),(239,11544076420),(246,106389051208816667205836831),(248,1143983581094977621),(251,123708548587689),(252,132506252402857),(253,14093884498192089227295),(255,548888),(256,1032473428561973812063675949092),(257,14094357377255025156183),(258,37783101282034715055530057),(259,77378373722796522057474193),(263,9445777924012505628824),(265,127557846098127),(266,8560113501852780478617),(267,3557105689),(268,72846340884915192386150569),(269,11274723353),(270,102266259734690),(272,106389051208817216156344337),(276,9445818464106941382860),(279,16175186017),(281,172884213733446484913221476666391371440150),(282,314474553264204533479919493149),(283,118209782292639),(284,1085473624411111560),(285,1144046262788145329),(287,8302007703607811670161),(288,1144046262318383302),(290,127556839202951),(291,131401304367238),(293,9372026980912867238089),(294,977381181140566070),(295,12544240881519320178708),(296,963880283702370455),(297,2393564522011669832017055712542742),(301,977391632340353193),(307,257522056942897136030431387656),(310,106692094360994713346678857),(311,1491011),(315,972895730300821651),(316,1843324),(325,117661167444137),(341,1157557610956333153),(342,131951194325124),(353,132503365992502),(355,77378373749821968246628509),(360,127556839039062),(366,127557778727047),(374,123709555220649),(381,127556302217379),(383,1085495066498621609),(390,9372026980912867123398),(391,132506252026009),(393,56993226487390968879643079598328741976),(394,1966243),(395,77378373691277921869865113),(396,2535551290943898797158613677056029),(398,628938829367544149517739737142),(399,12886237208),(400,1144019871287656606),(402,140203907358903),(405,1144019866924523545),(410,2535581007550171806208149089067037),(420,111225344864161882050404425),(423,126045569787493270894034994),(425,896305396087570564),(427,115457101809206639326847023),(428,127557711757475),(434,2089123),(438,1008889885857685557),(442,12617996333166656675859),(449,1044931882318635174),(453,725165861937610782),(457,38388006895679902000398389),(459,9445818460804648132780),(463,716156463525953590),(465,633898146454905031001103417501),(469,15053020595190753755202),(471,14056905430107817664580),(478,14430052502),(485,14020097521898996146268),(488,4095501482570561929220),(489,3914903716443520789918573753180215),(492,106115154305177),(497,8892375597950847811753),(498,140202833682601),(501,37783433260371048564957213),(502,2535568626940742411795582428004425),(509,140203907678305),(518,15100993686),(521,14020088513050138026021),(530,10201563177),(531,633902377990421584083495944336),(534,14130714927699797540944),(536,100616656593043),(538,77378373745318368619258009),(572,38388006895680449608409117),(582,51081285320315832667643977),(585,140750978621593),(590,314470926228392185669124931588),(606,102762273731957281459183645),(607,819740899793092629),(611,900805693085909013),(614,7748727257969816292311925057536079),(624,16175079577),(625,309517654471344368206515503124),(633,11275534401),(661,111225787599526599590420497),(663,131954817966121),(667,118761684983831),(672,107599010140684363212816420),(675,819741999438700567),(700,11274739765),(701,102763306808175503287689289),(705,105564391800885),(706,1143997876691984437),(707,1144014371111813173),(714,7969930299079226892441),(721,1144046262788087982),(735,9445602249538486378641),(757,1144031963700273247),(771,118210453495967),(772,8301940149613870915732),(777,123709487833241),(798,111225787599531549271654441),(799,7932987261437885997188),(806,981897982156128310),(807,2535581005434108737882547497992209),(812,864774695030267928),(813,126035128795223068785541180),(817,3547445),(821,7708197100478707265419444872511524),(823,9371635123209427206198),(825,12618144956902162473030),(832,3547421),(834,7969754636151019479173),(847,38388006895679902000398401),(852,14093884498193632993367),(855,15973810273),(856,15570165857),(858,1032479775865302696979031826468),(859,85839452097665674579779604),(861,127558449897625),(866,140200686051503),(875,3514697),(884,314474553079768617940953825316),(889,80273342496852),(891,15348263093557152038974),(896,864771401797632064),(899,1143994578694602878),(907,963850593599782998),(908,819735405523927094),(926,38388006850642805409636383),(929,15237560108916392214578),(930,7084373967159050666048),(931,107598382910851808959569961),(951,725163654659670032),(983,106390158035981836896362576),(1022,119302783664152),(1026,11274821685),(1030,905320293467455641),(1038,812120101089538254818597478468),(1042,77379554359460933263442077),(1051,707149264137011284),(1052,240188176162233725025578639389),(1058,869296994543542434),(1059,106390158108042179981795401),(1078,12282306710),(1091,118210788769887),(1098,2535603290470768222057908778188873),(1102,240188780625134525140777033757),(1106,314474552895283167754157989920),(1107,14093884498192559169598),(1118,2576175540340953888138649257287712),(1156,140200686051478),(1161,972895730301067411),(1162,53199193144132843315757192),(1164,14093884498192558907423),(1165,103367511432038939215175702),(1166,17114194089),(1168,8264848494286016135264),(1170,8855256897381701705751),(1171,3416421),(1172,3383639),(1174,8560262142083645120710),(1175,3416445),(1183,3383679),(1187,292182262422707962826025254932),(1189,118209782292633),(1190,309521886228302930912586989648),(1194,119307279958088),(1195,119302649348120),(1196,119307280056392),(1197,119303454654488),(1198,3137877),(1201,141304357945408),(1206,77076142159802075190575246),(1208,3137889),(1212,126035128817741066922393660),(1213,140751985516713),(1216,3416405),(1220,871547570167862407739535269919),(1221,127556637876393),(1223,3514721),(1226,118761685852310),(1227,3449173),(1229,309519165702428380786294431785),(1230,9445881489758954447001),(1238,14020097521897922011165),(1249,869298643609600157),(1251,972865490711109768),(1256,119307279974472),(1263,3514709),(1274,140202229637303),(1276,7969961801733610045587),(1278,9445818439365110866080),(1282,14020097521898996146236),(1290,1843368),(1294,208915598762076),(1297,900819987542515766),(1298,900803494868099096),(1299,7969862720892540469396),(1303,141295700574272),(1305,103368729025237493637333062),(1308,1080973870121197640),(1319,140753059455191),(1324,77380144655275139454468253),(1326,16175005889),(1329,309521886043736398337828888605),(1333,900825484295184448),(1338,102763306790159455443656724),(1340,131952670539801),(1342,9445602257235269116061),(1343,117659019165721),(1344,972895730502393991),(1345,102762421323925919114084425),(1347,900819986737045558),(1348,968383333506023478),(1349,3449189),(1354,3121493),(1355,14056833363716612849684),(1356,1013429226996031622),(1363,12544457057050414456900),(1365,3547447),(1366,999917328065290399),(1367,106390084249006641502658592),(1373,633902074024670957282156314648),(1378,118210990358696),(1379,309521886043754414385807376404),(1380,37783322674486047780020244),(1381,124523971592764575579807764),(1382,7969898751339095335045),(1383,139650191573033),(1384,8892303539258976182408),(1385,17114734814),(1390,3481969),(1402,12886392857),(1413,12544673229832528240722),(1419,102763306749625409194074141),(1421,12987232960764153921624),(1424,864782941971464232),(1426,812120101089538250969568321543),(1427,8560262142083443769477),(1428,963875879145349161),(1432,1157564750667579456),(1434,140753059373209),(1440,869283249036984348),(1441,17114710248),(1447,17181638825),(1449,1153027620231151665),(1453,126034243351507530727178313),(1457,77380661164111952570761376),(1460,819738700769837077),(1461,14020088505352482988085),(1465,85772108210197),(1468,9408852893622244491421),(1469,1013398437112578076),(1474,8301940149613803806870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1548710 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xf44e183391229 0xf62df805d00e6 0x11e2b08371164d 0x3bc31f83530741) (w 0x1584168405d81ee 0x128c25487ca80e7 0x23e44cd890080f7 0x1f6467890f109a)) (q (w 0x814038842b11c5 0x6da04ac4a307fa 0x93c2bf835b0aae 0x231447088ef1082) (w 0x27e02587a4813b 0x28623580b314e9 0x2a62058c93f0d51 0x2440c240b987d2))) (q (q (w 0x96c1f483990476 0x159c18a898b0a9a 0x18a40b9409183d2 0x153404883e912f6) (w 0x7a42b382991316 0x115431485fa8123 0x21b41f4825102e6 0x159c14c898b0a9a)) (q (w 0x123444840bb83d2 0x224c44b8889111a 0x2fe08a88c0817b 0x246a048c0910175) (w 0x17f400084a30626 0x21ec43984c30bda 0x220443b846110fe 0x2ba05dc0911106)))) (q (q (q (w 0x21c45b484a30112 0x21d423d847f10e6 0x21fc43c88830176 0x226048888110ee) (w 0x2be0578a950205 0x11fc4388b690aae 0x2ee2bf846108f6 0x3062bf855707d9)) (q (w 0x1f84063c4bb02c1 0x2b244358143128e 0x121c3cd8b690562 0x21d421580c110e2) (w 0x2c2bf84610176 0x21ca05dc87910e6 0x220404480bb0946 0x226048887f10ee))) (q (q (w 0x21d205dc04910d5 0x21ec23f88730002 0x35605d879a8197 0x21fc43c85570196) (w 0x1243cd40cb8122 0x21ac0658871090e 0x10ac06040cb8122 0x21cc43888750946)) (q (w 0x366230848708fe 0x220406c84430911 0x21dc43f887906fa 0xd9c44340df8122) (w 0x21cc075c013040a 0x220443c80df10ea 0x30c048887f10ee 0x58444140df8112))))) (q (q (q (q (w 0x2b1a077c4bb0986 0x128c2fe88a5020e 0x24a41fb802281e7 0x2b2c0388ac70782) (w 0x5845b4809b1592 0x151c07780f31106 0x21cc43a84a30856 0x1e6c06f887108f6)) (q (w 0x15fc04480cb01b2 0x21fc43c887b1102 0x8e048887708c2 0x1c653188250f81) (w 0x934439848d10e9 0x21ec01184fb08ee 0x8e048887f10f2 0x84c0518a890481))) (q (q (w 0x1d4449f86a910ea 0x21cc25185910796 0x191444188770d5e 0x159c5a788810c76) (w 0x8c048887f10f2 0x116431386468113 0xac43cd84930d5e 0x8c2b383710016)) (q (w 0x24443b808910d6 0x5e40cd876e8137 0x1440948b1703da 0x1d6c0358997131e) (w 0xac45b5879b0eae 0x128c43c857f0016 0x26c43a842b08c6 0x21ac011887f1102)))) (q (q (q (w 0x26e048808910ee 0x21d4065c0a31101 0x26c43885570002 0x8c43f887910f6) (w 0x244439809110ee 0x2a1c238843c8137 0x2ea06cc87116d2 0x193a05dc0910112)) (q (w 0x16dc3bd8619031e 0x12b412483f1083a 0xac3e0880d0752 0x182402d844f0052) (w 0x2e140d480c3073e 0x24fc56e81fb0fc2 0x10ac3a887591252 0xb4c43a8a050bda))) (q (q (w 0x2c441836706e2 0x1ac1f28873061a 0x22042bf80bb0f36 0x8c43f88790ace) (w 0x26c048808910d6 0x12b434287c08053 0x271c27181eb001e 0x1940df80ab0412)) (q (w 0x3643cd402b847e 0x14ac2f2877b0056 0x265c5458add0a72 0x28140e987570eb2) (w 0x220c16986e9150e 0x18e400588730afe 0x159c0f985fb038e 0xa443c88710aae)))))) (q (q (q (q (q (w 0x8c044886b0136 0x2a011c09110fe 0xae4358029855e 0x2a044c4a30181) (w 0x86c0054091842e 0x19ba05dc0230137 0x18ec35481b3159a 0x1d8c05584bf144e)) (q (w 0xabc35a801710d6 0x1abc005859103aa 0x21c42b284870bf6 0x156425184630182) (w 0x21e4001857f0856 0x36450a887681b3 0x1e6c43f80231066 0x8c50a40d98176))) (q (q (w 0x37c065887681bf 0x21d4562847f10e2 0x8c05d879b01b2 0x1aa205dc87910fe) (w 0x2ec43940cb885a 0x75409787468177 0x3be0118a7881b3 0x18ec18481b30199)) (q (w 0x1b418c807d0fa6 0x23f418a88db0856 0xdf44248903116a 0x1b647a802f08d2) (w 0x1d8c48d815d114d 0x11a425182010dea 0x243c02585ed098a 0x1f4c3c482070c76)))) (q (q (q (w 0x1b40bc8181030e 0xf64022855b0fe6 0x75447a8315005e 0x243442488fd0016) (w 0x201444b40458f62 0x37c00580ef008a 0x1fca022c0230176 0x130c262890f02c2)) (q (w 0x2014005406d8976 0x33644b802300fb 0xab41c8836704ed 0x49c07286d10086) (w 0x128c02c8201003e 0x1ec423f80e9121a 0x236c10b846d06b6 0x23a4066802f0ab6))) (q (q (w 0x2c0ea88f5008a 0x212447e80bb01be 0x11ec12540458046 0x8043b140598aca) (w 0x2662518098819b 0x11642fd862700b1 0x159423d83710d5e 0xd9c55687dc81df)) (q (w 0x26400984bb0306 0x210c077883b040a 0x212a009c84b107a 0xef404f883b0146) (w 0x4c3cb847f01d2 0x11405d80231086 0x26623681528027 0x1eca079c1750175))))) (q (q (q (q (w 0x1e8c04f87ab0146 0xef402280bb01e6 0x1e8c07587b281e7 0x3cc23f87fd0f56) (w 0x3ae2218045077a 0x40c044835b075d 0x128c0778a250f46 0x27c079c7ab0afe)) (q (w 0x3a43d987ab0ab2 0x4c02280bb01d6 0x2442009c0230136 0x86a04dc8cf0146) (w 0xc424e40eb8046 0x17b433986a91236 0x9a018c4630986 0x6cc01888cf0c76))) (q (q (w 0x1d8c05680b7098e 0x128c35a80170dea 0x10ac23180670afe 0x230c3d18315013e) (w 0xabc444402783aa 0x14bc463802701eb 0x2ec075809e804f 0x3e6402889081ef)) (q (w 0x3e407dc99b00cd 0x4c075802701ee 0x3de01180bb008a 0x3ac01380fb013d) (w 0x8c05d80450026 0xdc1a7870a81f7 0x1541b58285108e 0x10ac1c980950946)))) (q (q (q (w 0x17b4261846907fa 0x7fc04f85fd11c6 0x81c44e87d080ab 0x1fc4213842b098a) (w 0x24240708119022a 0x154480863b13ea 0x1eac471846911fe 0x3ac01380f701f6)) (q (w 0x11405d8023062a 0x27d407c40278026 0x86c3d54055890e 0x134058405580aa) (w 0x118c05080b30dce 0x1362fe84c30856 0x1343d584870619 0x154480839306ce))) (q (q (w 0x159447188d511fe 0x2b405b8030809b 0x1ad400b86f50ec6 0x15fc21584630946) (w 0x28610d809e80ab 0x19c0ea855900aa 0x4c013804d06fa 0x15601180bb008a)) (q (w 0x21401e8139001d 0x2c5c0d580ab0f9a 0xba427f8785158e 0x92412b84bb0bd6) (w 0x18f430d861d0b62 0x179412286af0b22 0x265c545853b0bb2 0xf2c39c87630eae))))))) (q (q (q (q (q (q (w 0x15fc2fe84a30d6a 0x1544688b2900ce 0x15642b283150c2e 0x4c013804d03aa) (w 0xf601180bb008a 0x17ec243821b0f4d 0x15944768b290c76 0xf40118013004e)) (q (w 0x18f44e18b5280ab 0x1abc24385910f1e 0x18ec18486c50bf6 0x6cc18e40858aca) (w 0x2143da87d7090e 0x21602280bb062a 0x1bc3a283f1164d 0x18a414c829b0b62))) (q (q (w 0x121c2fd86af0b22 0x2d4042879d1136 0x1ad400b87390166 0x159421584630946) (w 0x15401e81d50ab2 0x9c026857f055e 0x8c05d80450026 0x19c01180bb0142)) (q (w 0x2c011800d0026 0x249c497866a801b 0x248451340138afe 0x1f3c23f80e901ca) (w 0xfd440e40179682 0x15ec01b84ab0756 0x10ac2328b25086e 0x277c00b88e1013a)))) (q (q (q (w 0x3642a087230dae 0x23c4454837d06b6 0x223c2bf81d50ab2 0x5e4778841055e) (w 0x248400780db144d 0x3e3e78b41159a 0x4c14d86f51465 0x3c11a82db05d2)) (q (w 0x1fbc21585ed099e 0xc341ec88e106ce 0x27d447c824500b2 0x5c46289590aca) (w 0xabc44781d50ab2 0x3e477800b1082 0x2c007821b0f51 0x11405d88d311ee))) (q (q (w 0x3601180df001a 0x2382007c1f31009 0x23423f87cf07d6 0x17f446982170f52) (w 0x20c19288f90032 0x1694007888f14ba 0x3e43b881b001a 0xdb2009c42b0631)) (q (w 0x170401d40179296 0x124c4ac802d01a2 0x15c1b682150862 0x21dc006855f118a) (w 0x8e00788411036 0x21b4011837d04a1 0x21dc0078841002e 0x5c17f888e802f))))) (q (q (q (q (w 0x342af800f1082 0x8a2007c00b10ee 0x5e54c83ad0816 0x2342011c2170f39) (w 0x2e400b4027817e 0xa2c50a40178c82 0x340be807f08ee 0xc3c0fc80fe805b)) (q (w 0x3403a802d1066 0x102002c005000e 0x21340f4817d00fe 0x1ed2003c55f038a) (w 0x1d4003402d842e 0xb44264007801a 0x3400382c2805b 0x5628c8014800f))) (q (q (w 0x5200bc03f002d 0x12ec2ea8169082a 0x22c2be83430e32 0x298c13981eb0b36) (w 0x20cc2a5854f095a 0x1dc10b80170f82 0x3540d7800b02fa 0x10ac23382790bfa)) (q (w 0x14061887501fa 0x19044398803000e 0x1e6c007800d0abe 0x342af8641149e) (w 0x3c00684e1001e 0x1e0118834800b 0x1fc23b82511429 0x3c006800502fa)))) (q (q (q (w 0x32002c00f081a 0x1dea00ac00f00fe 0x4d43e084210316 0x5e41a183450746) (w 0x12b40a440179006 0x209424a87c10256 0x146428882190c9a 0x9cc401840b082a)) (q (w 0x16742be80708047 0xde40185d30baa 0xdc28e81cd0045 0x1a0457a8273002e) (w 0x17f4215824f0de2 0xb0c0fc827910ea 0x2da410b883302fa 0x11c408288790016))) (q (q (w 0x14439801510e2 0x3c006855f0c82 0x54270879a802b 0x16006800f000a) (w 0x1e2007c1410019 0x15f449f85cb0b22 0x10ac21b88950dce 0xd6c251837d1446)) (q (w 0x1e6a00ac5fd10e6 0x5e43a847f0122 0x130c00a83f10131 0x157c00780170856) (w 0x21cc2518879001a 0x130c04c400f800a 0x190c01540158856 0x34161800d001e)))))) (q (q (q (q (q (w 0x4a423f8874801f 0x1940d2842b0156 0x265c3bd8a830882 0x1f8438587570442) (w 0xb4c0a689790c22 0x2c1ad84a30bfa 0x5e439837d1446 0x21d418b83eb0f81)) (q (w 0x8bc23f800b0b3a 0x21ac3218b4f04e6 0xb0c43985fd002e 0x200c002800d0f36) (w 0x5e007883310f2 0x1f843e082c5026d 0x1d6c0b789ad0c22 0x11044c089df0e16))) (q (q (w 0x17f4251835b0166 0x190c161800b10e6 0x20cc43c8803001a 0x1400b8473001e) (w 0x21ac0248016801f 0x1044326400f801e 0x30c11940178812 0x24b44ca87e107e2)) (q (w 0x9bc24583b109d2 0x21cc251837110f6 0xd407687188047 0x11c08784f708ba) (w 0x157c011801715a2 0xbc435800509f6 0x71444183710b4a 0x3c438887508f6)))) (q (q (q (w 0x11ec1b88459001a 0x8e007887110ea 0xae1b3869f10e5 0x24fc3ad84cd0049) (w 0x10dc37389df1252 0x17f4251842b08c6 0x21cc012c5ed0986 0x5c43c83a106aa)) (q (w 0x21ac0118ad31106 0x3c43885a5005e 0xac006855f000a 0x220c2d2802f10d6) (w 0x3c002802315a6 0x3241e8402b801a 0x94c1b088bd018a 0x10ac34f8025032e))) (q (q (w 0x121c439879b0946 0xbc435887108c2 0x14a01ac5ed0986 0x1ebc3848929127e) (w 0xd9c1af892d07e2 0x10ac34f8463004a 0x21e443d88730946 0x962f684c310e2)) (q (w 0xd4015848b0762 0x21e42af8ad31106 0x1694007802f10d6 0xae0118005001a) (w 0x340e2810f09e9 0x220a01bc00509f6 0xdc01ac03507f6 0x21c443c855f002e))))) (q (q (q (q (w 0x1400685a5001e 0x5e01580230886 0x3c43c855f0069 0x8c002800d0b4a) (w 0x71401288828057 0x5c24583b10056 0x3c017886b0046 0x14006855f0b4a)) (q (w 0x3c40ef400f9102 0xe641348009030a 0x104436803f06e2 0x17ec080854f07c6) (w 0x342af800f03d2 0x29d44ae86a88013 0xac4059889b111a 0xdf40178582802f))) (q (q (w 0x2c27d85a5041e 0x342af80050012 0x9607a883a8047 0x156c0ea80cd0d51) (w 0x226c41a8891111a 0x128c2308025100a 0x1f445ad8762804b 0x128c1f586a90856)) (q (w 0x11e43e6402b8bfa 0x2132015c02b0fda 0x240455d88ed0026 0x20c1ec808d0056) (w 0x4140258487004a 0x16942fd84610046 0x714004800f0016 0x157c00286af0b22)))) (q (q (q (w 0x5a009c067001a 0x121c1ac401788de 0x157c2fd80230026 0x2c6c52c4013801a) (w 0x11e4100878f0e16 0x1e442ad81d50992 0x86c25187970f56 0x160c2d280830c0e)) (q (w 0x1040e880a1005a 0x17ec230847b08fe 0x157c007800b000a 0x4c00681c50012) (w 0x85c59a87b28047 0x2c00980231096 0x26004800d0abe 0x2432180070015))) (q (q (w 0x1e0f98105001a 0xd4a009c28b001d 0x262c16e85c30042 0x14006855f0d5e) (w 0x8e00781210012 0x1c41a8b210026 0x24321880706fa 0xaac5934007801a)) (q (w 0xdc44898a810e02 0x3c002855f08f6 0x9600680090c86 0xae006822f0009) (w 0xac2c880170015 0x222401288990c6e 0x24321888b000e 0xe82003c005001a)))))))) (q (q (q (q (q (q (q (w 0x1d8c1b389811616 0x118c21586a90726 0x22342c885c10016 0x157c24380250d5e) (w 0x1c3ce804b0946 0x190c44c8005001e 0x1842012c00d0012 0x229c354835701ce)) (q (w 0x1b9c4ef893f0eb6 0xfcc44a8a830b16 0x130c2f680150856 0x5623684a30bfa) (w 0x2234015c0e902e9 0x12c0128889002a 0x224444c80070f3a 0x190c00780050b4a))) (q (q (w 0x12003c00d0012 0x262200ac00f0056 0x17ac3f6806304da 0xa7414c80e105d2) (w 0x9623684a30bfa 0x18dc01281e900f9 0x3c003800d0012 0x238c4618015000a)) (q (w 0x4c53f4025802a 0x13cc003402b8f4e 0xac411b8790805b 0x3c002800b029a) (w 0x94015802d000e 0x20f415a8006804b 0x94007809f004a 0x9e013800e8057)))) (q (q (q (w 0x53401382370fd5 0x1c00780050016 0x1092012c02b004a 0x8a00ac8eb002a) (w 0x23ac00a884b03d2 0x5600780251056 0x201400a84430025 0x27a009c00b000e)) (q (w 0x1744ca40158562 0x1c5c21888048047 0x1d4449f86a90f4e 0x17f416984a30c22) (w 0x16440058245000e 0x190c18f8023013e 0x17d400286af0b82 0x157c00780130012))) (q (q (w 0x3c0118067001a 0x1abc2e085f50026 0x190c18f855f000a 0x1fb2011c00d0012) (w 0xe4c14e87a701c2 0x19c1b3806f029a 0x27c0118047164e 0x17d40098007001e)) (q (w 0x1435785c10016 0x8e004800d0abe 0x5603380170029 0x2654023807300b9) (w 0x170401180150886 0x17d4357800b0b22 0x142af80070026 0x2431b8643001e))))) (q (q (q (q (w 0x12444d4007801a 0x243218637000e 0x843374013801a 0xa442681e910da) (w 0x4c3da86af0b86 0x226c002855f001e 0x243218637000e 0x16140054005801a)) (q (w 0x161a003c005090e 0x1ada004c28f090a 0x1c1c3c680a90322 0x46c02f811d00ca) (w 0xb6c14681d30472 0x9cc18b87d7019e 0x226a006c00b105e 0x1a04006800f8546))) (q (q (w 0x2a0c48786f10cc6 0x24040f281eb0112 0x1184001842b0202 0x2447c81f104fa) (w 0x1400388cf0016 0x2c00484890bea 0x1e4768005000e 0x240404482a31661)) (q (w 0x10ac00180050bf6 0xe46784650ace 0x226c004c2a30009 0xc47c800d85da) (w 0x4e176800e8007 0x124c0358081001d 0xc00688f90b0a 0x1c47680050016)))) (q (q (q (w 0xc567884c8007 0x12001c005051e 0x11dc0094007854a 0xc04d8900801b) (w 0x11dc176401391f2 0x155c2bf80ae802b 0x11fc3da80b31202 0x23e4009846d0946)) (q (w 0x2444d8911002a 0x1c42688cf0006 0x297423f8586800f 0x3c0028003051e) (w 0x2c003890f000a 0x1694034832a800f 0x1c005837d00b2 0x23c00e40098006))) (q (q (w 0x1ac0cf805701de 0x11ec2b280090f6a 0x23e2004c003000e 0x140058009001a) (w 0x141478ac50006 0xe46f8003000e 0x1e2af8211072d 0x255c2bf85570691)) (q (w 0x1314557400991aa 0x4dc5b1879102f2 0x1f42006c78f1386 0xb6c30a400f8182) (w 0x1ce43e5807b125e 0x235400480970afe 0x31c3f840098f4a 0x185451c857f012a)))))) (q (q (q (q (q (w 0x12f441c89df0eb6 0x110c00280b505b6 0x2d3c23081c50016 0x4e251842b0c76) (w 0x25c009800f0f91 0x2d3c23083650926 0x3e251842b0c76 0x24bc53a82890c29)) (q (w 0x32009c4a31302 0x15fc009870b03b6 0x10ac251800f0f56 0x247400583650012) (w 0x164431d8b4f08c2 0x25b2004c5670d5e 0x9c44228087057e 0x30c4928435133a))) (q (q (w 0x7ac3e980b5128e 0x236c08080970946 0x167c00487b100da 0x714357891d08c2) (w 0xa3c31d8b4f0016 0x142f8856706ca 0x71415188968013 0x3600480050016)) (q (w 0x3e00282a30015 0xc2009c57f0f55 0x265c1ba84370036 0x1d443ab8929127e) (w 0x128c0bd860d002f 0x143d284630856 0x6e00185fd0986 0x4c00d81330f49)))) (q (q (q (w 0x32a009c003000a 0x15fc1fe85570d62 0x7603580808037 0x235400d89551182) (w 0x204c019864311b6 0x234c46880090006 0x23743d285670d76 0x17ea010c00f1116)) (q (w 0x2554460801d803a 0x1aec46988dd0036 0x6e00185671116 0x6c46d810114b9) (w 0x2aac14a81e111aa 0x246406982f90ed6 0xc26180210fd6 0x237446885f10012))) (q (q (w 0x3c44586bb11a6 0x2c13e87a50ace 0x20dc4fc401b800a 0x11fc34280d70de6) (w 0x1e940d9801b0ace 0x80a00dc00f1116 0x2c4d68751127e 0x1f2c46880090006)) (q (w 0x1aec46988dd0036 0x1e942b3800f1116 0xff42ab894c8043 0x236c2fe857f1182) (w 0x28bc46a80ef0b22 0x11fc2fd86af14ba 0x234c00d807b0042 0x1e9444586bb11ba))))) (q (q (q (q (w 0xba00dc00f0ace 0x2400181330026 0x6c03380050f4e 0x10ac25180168027) (w 0x4cc261846302f6 0x1ebc4b886a8802f 0x183400085ad0b4e 0xc2fe8017143a)) (q (w 0x128c002800908c6 0x7446140018036 0xeba00bc56713a2 0xd6c2bf83cb0aae) (w 0x5c23688e30112 0x5e03384a30006 0xd6c1fe82db02e1 0x238c4e887cd0b22))) (q (q (w 0x2d3c04b800b1686 0x19c00080170c76 0x4c2b382fb0036 0x240e288e88003) (w 0x26b2004c00100ce 0x1f341ad80b5152e 0x2c003831711c6 0x4cc474864304e6)) (q (w 0xbc23680090006 0x1425180130002 0x159c17d801b00ce 0x1e9c35d88e08003) (w 0x99c296828c800f 0x1b9c02186630e86 0x2d458b820d0de2 0x8743e7822b095a)))) (q (q (q (w 0xaf416283a307e2 0x29413e81e5026a 0x2c08089fd068a 0x23d452e864304e6) (w 0x159c17d86bb07a6 0x17f400285ef0856 0x2600d802f08ca 0x198c3a185310519)) (q (w 0xb6c53186f10dce 0x10ac5b9878f049e 0x594009c00b08ca 0x9cc00580a504fa) (w 0x243d487b10c8a 0x159c17d801b005e 0x262fe80050bde 0x9f409882c70025))) (q (q (w 0x1cf4052800b0f22 0x1ea40fb86450f46 0x17bc2b382fb0036 0x1232009c5fd000a) (w 0x14cc271401791e2 0x1d443318743051a 0x2d416d86110eba 0x2d0402d401d895a)) (q (w 0xc3413e801d0f9e 0x23144ad806b0016 0x10ac052857f002e 0x17f400285ef0036) (w 0x4c35d80090b4a 0x1c03385670006 0x298a004c5670002 0x155c2bf84ad0022))))))) (q (q (q (q (q (w 0x1ea404b87ce8023 0x1aec5bc878e8027 0x4e31d82fb0026 0x443d886bb11e9) (w 0x294230895b0026 0x71431d8b4f0016 0x4003842b0012 0x600d856700ce)) (q (w 0xa8c3ce84e1112d 0x2a003c00b000a 0x1a004c0050cb2 0x3c44740078002) (w 0x1e00080070023 0xc32008c0010021 0x2f42b3806b00b6 0x15fc00e87c316f6))) (q (q (w 0xc448827d0bfa 0x24c24286390016 0x22343ce85f10856 0x1c2d28011001e) (w 0x400d8567000a 0xa8c44640078032 0x182008c0050016 0x6943e1877d0806)) (q (w 0x13140bc87e30716 0x1ac028804f0252 0xa8c44880bd0afe 0x13ec0028647001a) (w 0x19c2b385fb0016 0x6c000801108c6 0xa8c4444013800e 0x4cc1c983670b2a)))) (q (q (q (w 0x4c0e285c10006 0x17ec00580670022 0x6c2b380050d5e 0x2242009c0070002) (w 0x4cc001800d0182 0x14215800f1112 0x4c24384610002 0x44003801b0946)) (q (w 0x22003c0670002 0x3ca000c0070002 0x15241c140078aae 0x3ba004c5a30476) (w 0x1ea42308a2514ba 0x4007879d002a 0x3bc05187a2801b 0x6c52e87b10f56))) (q (q (w 0x1e7400a87a90f66 0x1eaa008c001001e 0x1ea43d9801b000e 0x1e8c007879d002a) (w 0x1ec4000801108f6 0x1db41ff8060800f 0x1e4453e81ab0f1e 0x1e540bc88bd0992)) (q (w 0xba44bc86f68027 0x4c1a28343058a 0x16441ad85ef0bfa 0x2c11787ab0006) (w 0x1c3218273038a 0x34008847b0f46 0x1e7400a87b30f52 0x3c000801b000a))))) (q (q (q (q (w 0x48c4c08aa6800f 0xc8430e80e30ec6 0xa24220400d85d2 0x18743b189810cb6) (w 0x11b42fe85ef0946 0x91c0b6401186b6 0x48c0328701014e 0x16440068127003e)) (q (w 0x12ec45e817901c6 0xbe43f180e308b6 0xa3c236835b0022 0x17f42f784a30b22) (w 0x3401c8888801b 0x170444888990006 0x6c0028a5d038a 0x1abc06b85fb0016))) (q (q (w 0x159c000800708fe 0x24120400d801e 0x222405189628013 0x2431d8891112e) (w 0x6c357800d01de 0x11fc109800f0bf6 0x360008567000e 0x1d8c14a85371231)) (q (w 0x462f782f90d4a 0x249c49784130a81 0x15342ab81e10022 0x15fc2fe888914d6) (w 0x225c00180590012 0x184c27086390fc6 0x17ec00d8891111e 0x9f423f8213001e)))) (q (q (w 0x6400285670016 0xe0008007001a 0x248434280dd0245 0x155c19a87cf1682) (w 0x1642bf88c506b6 0x297431d80a511ea 0x3400c8003002a 0x11fc2fd800b01ae)) (q (w 0x159c00d8001000e 0x142bc800a8003 0xa9c00540018002 0x1000a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h64 h115 h122 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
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
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1548710 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3985,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1016,Z2030,(R u57 Z3112 57)⟩,⟨⟨Z308,(R Z4063 u126 126),Z308,Z308⟩,(R u57 Z1251 57),(R u124 Z2266 124),Z3458⟩,⟨⟨Z563,(R Z4147 u114 114),Z563,Z563⟩,Z1582,Z2450,Z3737⟩,⟨Z781,Z1824,Z2765,Z3906⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4006,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1085 21),Z2057,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4081 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1393 u89 89) u123 123),Z2340,Z3570⟩,⟨Z613,Z1602,Z2482,Z3780⟩,⟨Z806,Z1865,(R u115 Z2850 115),Z3927⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4025,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1168 85),(R Z2143 u58 58),(R u124 Z3307 124)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4103 u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,(R u85 Z1487 85),Z2387,Z3619⟩,⟨(R Z670 u69 69),(R Z1655 u92 92),(R Z2567 u58 58),Z3831⟩,⟨Z822,Z1905,Z2893,Z3945⟩⟩,⟨⟨⟨Z182,(R Z4044 u90 90),Z182,Z182⟩,Z1217,Z2223,Z3337⟩,⟨⟨Z544,Z4124,Z544,Z544⟩,Z1529,Z2416,Z3670⟩,⟨Z747,Z1732,(R u115 Z2679 115),Z3881⟩,⟨Z936,(R u101 Z1986 101),(R u57 Z2924 57),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1039 u92 92),Z2043,Z3167⟩,⟨⟨(R Z352 u69 69),Z4067,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 Z1300 28),(R Z2271 u106 106),Z3509⟩,⟨⟨(R u28 Z568 28),(R Z4159 u126 126),(R u28 Z568 28),(R u28 Z568 28)⟩,Z1586,(R Z2459 u64 64),Z3758⟩,⟨Z787,Z1837,Z2770,Z3914⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4013 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),Z2061,Z3246⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4085,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u28 Z1399 28),Z2345,Z3579⟩,⟨(R Z617 u92 92),Z1606,Z2487,Z3811⟩,⟨Z810,Z1870,Z2862,Z3931⟩⟩,⟨⟨⟨Z158,Z4030,Z158,Z158⟩,Z1182,Z2193,Z3317⟩,⟨⟨Z521,Z4109,Z521,Z521⟩,Z1504,Z2392,Z3641⟩,⟨Z694,(R u37 (R u1 Z1666 1) 37),(R u115 Z2639 115),Z3854⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),Z2905,Z3949⟩⟩,⟨⟨⟨Z186,(R Z4049 u90 90),Z186,Z186⟩,Z1221,Z2228,Z3380⟩,⟨⟨Z548,Z4129,Z548,Z548⟩,Z1553,Z2421,Z3708⟩,⟨Z762,Z1770,(R u115 Z2683 115),Z3885⟩,⟨(R u115 Z971 115),(R u101 Z1996 101),(R u57 Z2928 57),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3995 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),Z2049,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z388,(R Z4071 u114 114),Z388,Z388⟩,(R u28 Z1347 28),(R u101 Z2311 101),Z3519⟩,⟨⟨Z587,(R Z4167 u126 126),Z587,Z587⟩,Z1591,Z2466,Z3762⟩,⟨Z792,Z1842,Z2806,Z3919⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4017 u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1144 21),(R u57 Z2080 57),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z474,Z4093,Z474,Z474⟩,(R u28 Z1406 28),Z2370,Z3587⟩,⟨Z622,(R Z1630 u64 64),Z2548,Z3823⟩,⟨Z814,(R u101 Z1891 101),(R Z2880 u64 64),Z3936⟩⟩,⟨⟨⟨Z172,(R Z4035 u90 90),Z172,Z172⟩,Z1197,Z2201,Z3321⟩,⟨⟨Z530,(R Z4114 u106 106),Z530,Z530⟩,Z1512,Z2402,Z3653⟩,⟨Z719,(R u101 (R u65 Z1692 65) 101),(R (R u115 Z2645 115) u123 123),Z3873⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1959 37),Z2909,(R Z3953 u114 114)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4053,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1225,Z2238,Z3432⟩,⟨⟨Z555,Z4135,Z555,Z555⟩,Z1562,Z2427,Z3715⟩,⟨Z773,(R u115 Z1799 115),(R u124 Z2693 124),Z3897⟩,⟨Z983,Z2011,(R u57 Z3015 57),(R Z3973 u114 114)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3999,Z35,Z35⟩,(R u85 Z1066 85),Z2053,Z3231⟩,⟨⟨Z401,(R Z4077 u126 126),Z401,Z401⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2330,Z3525⟩,⟨Z598,Z1597,Z2472,Z3774⟩,⟨Z797,Z1853,(R u115 Z2837 115),(R Z3923 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4021,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1158 85),Z2139,(R u124 Z3296 124)⟩,⟨⟨Z480,(R Z4099 u126 126),Z480,Z480⟩,(R u21 Z1449 21),(R (R Z2381 u106 106) u126 126),Z3613⟩,⟨Z645,Z1647,(R Z2562 u58 58),Z3827⟩,⟨Z818,(R u101 Z1896 101),(R Z2884 u64 64),Z3941⟩⟩,⟨⟨⟨Z178,(R (R Z4039 u90 90) u106 106),Z178,Z178⟩,Z1202,(R (R Z2217 u105 105) u123 123),Z3328⟩,⟨⟨Z539,(R Z4119 u106 106),Z539,Z539⟩,Z1518,Z2412,Z3663⟩,⟨Z723,Z1724,Z2660,Z3877⟩,⟨Z901,(R u37 Z1971 37),(R u57 Z2920 57),Z3961⟩⟩,⟨⟨⟨Z288,(R Z4057 u114 114),Z288,Z288⟩,Z1231,Z2256,Z3446⟩,⟨⟨Z559,Z4140,Z559,Z559⟩,Z1572,Z2434,Z3721⟩,⟨Z777,(R u115 Z1811 115),(R u37 (R u21 Z2720 21) 37),(R Z3901 u90 90)⟩,⟨(R u28 Z1003 28),Z2020,(R u124 Z3095 124),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3986,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1021,Z2031,(R u57 Z3117 57)⟩,⟨⟨Z331,Z4064,Z331,Z331⟩,(R u28 Z1290 28),Z2267,Z3463⟩,⟨⟨Z564,Z4154,Z564,Z564⟩,Z1583,(R Z2456 u64 64),Z3739⟩,⟨Z784,Z1828,Z2766,(R Z3907 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4007,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1103 85),Z2058,(R Z3236 u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z4082 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u28 Z1395 28),Z2341,Z3572⟩,⟨(R Z614 u92 92),Z1603,Z2483,Z3782⟩,⟨Z807,Z1867,Z2856,Z3928⟩⟩,⟨⟨⟨Z141,(R Z4026 u114 114),Z141,Z141⟩,(R u85 Z1169 85),Z2170,(R u124 Z3308 124)⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,(R (R Z1496 u89 89) u125 125),Z2388,Z3620⟩,⟨Z671,(R Z1657 u92 92),(R u115 Z2626 115),Z3833⟩,⟨Z823,(R u37 Z1907 37),Z2894,Z3946⟩⟩,⟨⟨⟨Z183,(R Z4045 u90 90),Z183,Z183⟩,Z1218,Z2224,Z3339⟩,⟨⟨Z545,(R Z4125 u114 114),Z545,Z545⟩,Z1540,Z2417,Z3680⟩,⟨Z749,Z1735,(R u115 Z2680 115),Z3882⟩,⟨Z967,(R u101 Z1987 101),(R u57 Z2925 57),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1040 u92 92),Z2045,Z3168⟩,⟨⟨Z383,(R Z4068 u106 106),Z383,Z383⟩,(R u28 Z1302 28),Z2276,Z3512⟩,⟨⟨(R u28 Z571 28),Z4161,(R u28 Z571 28),(R u28 Z571 28)⟩,Z1587,(R Z2460 u64 64),Z3759⟩,⟨Z788,Z1839,Z2771,(R Z3916 u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4014 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1107 85),(R u57 Z2067 57),Z3247⟩,⟨⟨Z459,Z4086,Z459,Z459⟩,(R u28 Z1400 28),Z2346,Z3582⟩,⟨Z618,Z1609,(R Z2511 u51 51),Z3817⟩,⟨Z811,(R u37 (R Z1888 u5 5) 37),Z2865,(R Z3932 u114 114)⟩⟩,⟨⟨⟨Z159,(R Z4032 u126 126),Z159,Z159⟩,Z1189,Z2194,Z3318⟩,⟨⟨Z522,Z4110,Z522,Z522⟩,Z1507,Z2394,Z3645⟩,⟨Z697,(R u37 (R u1 Z1672 1) 37),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3861⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1933 101),Z2906,(R Z3950 u106 106)⟩⟩,⟨⟨⟨Z187,Z4050,Z187,Z187⟩,Z1222,Z2230,Z3412⟩,⟨⟨Z550,(R Z4131 u126 126),Z550,Z550⟩,Z1557,Z2424,Z3710⟩,⟨Z767,Z1774,(R u124 Z2690 124),Z3886⟩,⟨(R u115 Z972 115),(R u101 Z1997 101),(R (R u57 Z2929 57) u58 58),(R Z3970 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3996 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1061 85),Z2050,(R Z3183 u58 58)⟩,⟨⟨Z391,Z4073,Z391,Z391⟩,Z1353,(R u101 Z2317 101),Z3521⟩,⟨Z593,Z1592,Z2468,Z3763⟩,⟨Z793,Z1843,Z2814,Z3920⟩⟩,⟨⟨⟨Z113,Z4018,Z113,Z113⟩,(R u21 Z1145 21),Z2132,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z475,Z4094,Z475,Z475⟩,(R u28 Z1408 28),(R (R Z2376 u106 106) u126 126),Z3596⟩,⟨(R Z639 u5 5),Z1634,Z2551,Z3824⟩,⟨Z815,(R u101 Z1892 101),(R Z2881 u64 64),(R Z3938 u126 126)⟩⟩,⟨⟨⟨Z175,(R Z4036 u90 90),Z175,Z175⟩,Z1199,Z2203,Z3322⟩,⟨⟨Z531,(R Z4115 u106 106),Z531,Z531⟩,Z1513,Z2408,Z3654⟩,⟨Z720,(R u101 (R u65 Z1698 65) 101),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3874⟩,⟨Z883,(R u37 Z1960 37),Z2910,Z3957⟩⟩,⟨⟨⟨Z284,(R Z4054 u106 106),Z284,Z284⟩,Z1226,Z2241,Z3433⟩,⟨⟨Z556,Z4136,Z556,Z556⟩,Z1563,Z2428,Z3716⟩,⟨Z774,Z1800,(R u37 (R u21 Z2710 21) 37),Z3898⟩,⟨Z989,Z2016,(R u124 (R u122 Z3089 122) 124),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4000,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),Z2054,(R Z3232 u64 64)⟩,⟨⟨Z403,Z4078,Z403,Z403⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2332,Z3566⟩,⟨Z600,Z1598,Z2475,Z3775⟩,⟨Z798,Z1854,(R u115 Z2838 115),Z3924⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4022,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),(R Z2140 u58 58),(R u124 Z3297 124)⟩,⟨⟨Z486,(R Z4100 u126 126),Z486,Z486⟩,Z1470,Z2382,Z3614⟩,⟨Z647,Z1652,(R Z2563 u58 58),Z3828⟩,⟨Z819,(R u101 Z1898 101),(R Z2885 u64 64),Z3942⟩⟩,⟨⟨⟨Z179,(R Z4040 u90 90),Z179,Z179⟩,Z1213,(R (R Z2219 u105 105) u123 123),Z3331⟩,⟨⟨Z541,(R Z4120 u106 106),Z541,Z541⟩,Z1519,Z2413,Z3665⟩,⟨Z724,Z1726,Z2663,Z3878⟩,⟨Z903,(R u37 Z1974 37),(R u57 Z2921 57),Z3962⟩⟩,⟨⟨⟨Z290,Z4059,Z290,Z290⟩,Z1232,(R u124 Z2257 124),Z3447⟩,⟨⟨Z560,(R Z4143 u114 114),Z560,Z560⟩,Z1573,Z2435,Z3722⟩,⟨Z778,Z1813,(R u101 (R u85 Z2742 85) 101),Z3902⟩,⟨(R u28 Z1006 28),Z2025,(R u124 (R (R Z3103 u92 92) u123 123) 124),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3987,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1036 u92 92),Z2034,(R u57 Z3118 57)⟩,⟨⟨Z334,Z4065,Z334,Z334⟩,Z1294,(R u124 Z2268 124),Z3467⟩,⟨⟨Z565,Z4155,Z565,Z565⟩,Z1584,Z2457,Z3752⟩,⟨Z785,Z1830,Z2767,Z3908⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4009,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1104 85),Z2059,Z3237⟩,⟨⟨(R u65 Z434 65),Z4083,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u28 Z1396 28),Z2342,Z3574⟩,⟨(R Z615 u92 92),Z1604,Z2484,Z3783⟩,⟨Z808,Z1868,Z2859,(R Z3929 u106 106)⟩⟩,⟨⟨⟨Z151,Z4028,Z151,Z151⟩,(R u85 Z1170 85),Z2191,(R u124 Z3309 124)⟩,⟨⟨Z516,Z4105,Z516,Z516⟩,Z1500,Z2389,Z3632⟩,⟨Z677,(R Z1658 u92 92),(R u115 Z2627 115),Z3835⟩,⟨Z830,(R u37 Z1908 37),Z2895,Z3947⟩⟩,⟨⟨⟨Z184,(R Z4046 u90 90),Z184,Z184⟩,Z1219,Z2225,Z3341⟩,⟨⟨Z546,Z4127,Z546,Z546⟩,(R (R Z1548 u90 90) u126 126),Z2418,Z3694⟩,⟨Z756,(R (R Z1763 u106 106) u114 114),(R u124 (R u115 Z2681 115) 124),Z3883⟩,⟨(R u115 Z969 115),(R u101 Z1988 101),(R u57 Z2926 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3993,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1041 u92 92),Z2046,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z385,Z4069,Z385,Z385⟩,(R Z1313 u58 58),Z2299,Z3515⟩,⟨⟨(R u28 Z577 28),(R Z4163 u126 126),(R u28 Z577 28),(R u28 Z577 28)⟩,Z1588,(R Z2461 u64 64),Z3760⟩,⟨Z790,Z1840,Z2776,Z3917⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4015,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),(R u57 Z2070 57),Z3257⟩,⟨⟨Z469,(R Z4087 u114 114),Z469,Z469⟩,(R u28 Z1402 28),Z2348,Z3583⟩,⟨Z619,(R u28 Z1611 28),Z2545,Z3820⟩,⟨Z812,(R u101 Z1889 101),Z2871,Z3934⟩⟩,⟨⟨⟨Z160,Z4033,Z160,Z160⟩,Z1191,Z2195,Z3319⟩,⟨⟨Z525,(R Z4112 u126 126),Z525,Z525⟩,Z1510,Z2399,Z3651⟩,⟨Z716,(R u37 (R u1 Z1677 1) 37),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3866⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1934 101),Z2907,Z3951⟩⟩,⟨⟨⟨Z190,Z4051,Z190,Z190⟩,Z1223,Z2234,Z3415⟩,⟨⟨Z551,Z4132,Z551,Z551⟩,Z1559,Z2425,Z3712⟩,⟨Z771,(R Z1788 u51 51),(R u124 Z2691 124),Z3895⟩,⟨(R u115 Z980 115),(R u101 Z1998 101),(R u57 Z3011 57),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3997,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),Z2051,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z398,Z4074,Z398,Z398⟩,Z1367,(R (R Z2325 u105 105) u125 125),Z3522⟩,⟨Z595,Z1595,Z2469,Z3764⟩,⟨Z795,Z1844,Z2815,Z3921⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4019,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),Z2135,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z478,Z4095,Z478,Z478⟩,(R u28 Z1411 28),(R (R Z2378 u106 106) u126 126),Z3598⟩,⟨(R Z640 u5 5),Z1641,Z2553,Z3825⟩,⟨Z816,(R u101 Z1894 101),Z2882,Z3939⟩⟩,⟨⟨⟨Z176,(R Z4037 u90 90),Z176,Z176⟩,Z1200,Z2205,Z3325⟩,⟨⟨Z532,(R (R Z4116 u106 106) u114 114),Z532,Z532⟩,Z1515,Z2409,Z3656⟩,⟨Z721,Z1712,Z2647,Z3875⟩,⟨Z898,(R u37 Z1961 37),Z2911,(R Z3959 u126 126)⟩⟩,⟨⟨⟨Z285,Z4055,Z285,Z285⟩,Z1227,Z2254,Z3439⟩,⟨⟨Z557,Z4137,Z557,Z557⟩,Z1569,Z2429,Z3718⟩,⟨Z775,(R u115 Z1801 115),(R u37 (R u21 Z2716 21) 37),Z3899⟩,⟨(R u28 Z1000 28),Z2017,(R u124 (R u122 Z3090 122) 124),(R Z3979 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4001 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2055,(R Z3233 u64 64)⟩,⟨⟨Z404,Z4079,Z404,Z404⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2333,Z3568⟩,⟨Z606,Z1599,Z2479,Z3776⟩,⟨Z804,Z1862,(R u115 Z2839 115),Z3925⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4023 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1166 85),(R Z2141 u58 58),Z3299⟩,⟨⟨Z496,Z4101,Z496,Z496⟩,(R u85 Z1475 85),Z2383,Z3615⟩,⟨Z648,(R Z1653 u92 92),(R Z2565 u58 58),Z3829⟩,⟨Z820,(R u101 Z1901 101),Z2891,Z3943⟩⟩,⟨⟨⟨Z180,(R Z4041 u90 90),Z180,Z180⟩,Z1215,(R (R Z2220 u105 105) u123 123),Z3333⟩,⟨⟨Z542,(R (R Z4122 u106 106) u126 126),Z542,Z542⟩,Z1520,Z2414,Z3666⟩,⟨Z730,Z1727,Z2666,Z3879⟩,⟨Z921,Z1983,(R u57 Z2922 57),Z3963⟩⟩,⟨⟨⟨Z300,Z4060,Z300,Z300⟩,(R u57 Z1239 57),Z2258,Z3454⟩,⟨⟨Z561,(R Z4144 u114 114),Z561,Z561⟩,Z1574,Z2437,Z3724⟩,⟨Z779,Z1818,Z2753,Z3903⟩,⟨(R u28 Z1007 28),Z2028,(R u57 Z3106 57),(R Z3983 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3988,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1037 u92 92),Z2042,Z3166⟩,⟨⟨(R Z349 u69 69),Z4066,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u28 Z1299 28),(R u124 Z2269 124),Z3475⟩,⟨⟨Z566,(R Z4158 u126 126),Z566,Z566⟩,Z1585,(R Z2458 u64 64),Z3756⟩,⟨Z786,Z1831,Z2768,(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4010,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1105 85),Z2060,Z3245⟩,⟨⟨(R u65 Z437 65),Z4084,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u28 Z1397 28),Z2343,Z3578⟩,⟨(R Z616 u92 92),Z1605,Z2486,Z3810⟩,⟨Z809,Z1869,Z2860,Z3930⟩⟩,⟨⟨⟨Z154,Z4029,Z154,Z154⟩,(R u85 Z1171 85),Z2192,(R Z3314 u126 126)⟩,⟨⟨Z519,(R Z4106 u114 114),Z519,Z519⟩,Z1501,Z2390,Z3635⟩,⟨Z683,Z1659,(R u115 Z2630 115),Z3840⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),Z2902,Z3948⟩⟩,⟨⟨⟨Z185,(R (R Z4048 u90 90) u126 126),Z185,Z185⟩,Z1220,Z2227,Z3345⟩,⟨⟨Z547,Z4128,Z547,Z547⟩,(R (R Z1551 u90 90) u126 126),Z2420,Z3707⟩,⟨Z760,Z1765,(R u124 (R u115 Z2682 115) 124),Z3884⟩,⟨Z970,(R u101 Z1995 101),(R u57 Z2927 57),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3994,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2048,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z386,Z4070,Z386,Z386⟩,Z1341,(R u101 Z2304 101),Z3517⟩,⟨⟨(R u28 Z582 28),Z4164,(R u28 Z582 28),(R u28 Z582 28)⟩,Z1589,Z2464,Z3761⟩,⟨Z791,Z1841,(R (R Z2804 u114 114) u126 126),Z3918⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4016,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),(R u57 Z2074 57),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z472,(R Z4088 u114 114),Z472,Z472⟩,(R u28 Z1405 28),Z2359,Z3586⟩,⟨Z621,(R u28 Z1612 28),Z2547,Z3821⟩,⟨Z813,(R u101 Z1890 101),Z2875,Z3935⟩⟩,⟨⟨⟨Z161,(R Z4034 u90 90),Z161,Z161⟩,Z1195,Z2196,Z3320⟩,⟨⟨Z528,Z4113,Z528,Z528⟩,Z1511,Z2401,Z3652⟩,⟨Z718,(R u37 (R u1 Z1678 1) 37),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3868⟩,⟨(R u85 (R u65 Z862 65) 85),Z1958,Z2908,Z3952⟩⟩,⟨⟨⟨Z247,Z4052,Z247,Z247⟩,Z1224,Z2236,Z3424⟩,⟨⟨Z554,(R Z4133 u114 114),Z554,Z554⟩,Z1560,Z2426,Z3713⟩,⟨Z772,(R u115 Z1797 115),Z2692,Z3896⟩,⟨(R u115 Z982 115),(R u101 Z2000 101),(R u57 Z3012 57),Z3972⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3998,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1065 85),Z2052,Z3211⟩,⟨⟨Z400,Z4075,Z400,Z400⟩,Z1384,Z2329,Z3524⟩,⟨Z596,Z1596,Z2471,Z3769⟩,⟨Z796,Z1849,(R Z2829 u51 51),Z3922⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),(R Z2138 u58 58),(R u124 Z3295 124)⟩,⟨⟨Z479,Z4096,Z479,Z479⟩,(R (R u28 Z1419 28) u60 60),(R (R Z2380 u106 106) u126 126),Z3608⟩,⟨(R Z643 u5 5),Z1642,Z2554,Z3826⟩,⟨Z817,(R u101 Z1895 101),(R Z2883 u64 64),Z3940⟩⟩,⟨⟨⟨Z177,(R Z4038 u90 90),Z177,Z177⟩,Z1201,Z2214,Z3327⟩,⟨⟨Z533,(R Z4118 u106 106),Z533,Z533⟩,Z1516,Z2411,Z3658⟩,⟨Z722,Z1723,Z2659,Z3876⟩,⟨Z899,(R u37 Z1970 37),(R u57 Z2919 57),Z3960⟩⟩,⟨⟨⟨Z287,Z4056,Z287,Z287⟩,Z1228,(R u124 Z2255 124),Z3443⟩,⟨⟨Z558,(R Z4139 u126 126),Z558,Z558⟩,Z1571,Z2432,Z3719⟩,⟨Z776,(R u115 Z1808 115),(R u37 (R u21 Z2719 21) 37),Z3900⟩,⟨Z1001,Z2019,(R u124 (R u122 Z3092 122) 124),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4002 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,Z2056,(R Z3234 u64 64)⟩,⟨⟨Z405,Z4080,Z405,Z405⟩,(R (R Z1392 u92 92) u123 123),Z2335,Z3569⟩,⟨(R Z612 u92 92),Z1601,Z2481,Z3778⟩,⟨Z805,Z1863,(R u115 Z2849 115),Z3926⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4024,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1167 85),(R Z2142 u58 58),Z3300⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4102,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,(R u85 Z1481 85),Z2385,Z3618⟩,⟨(R Z669 u69 69),(R Z1654 u92 92),(R Z2566 u58 58),Z3830⟩,⟨Z821,(R u101 (R Z1904 u69 69) 101),Z2892,(R Z3944 u90 90)⟩⟩,⟨⟨⟨Z181,(R (R Z4042 u90 90) u114 114),Z181,Z181⟩,Z1216,(R (R Z2222 u105 105) u123 123),Z3335⟩,⟨⟨Z543,(R Z4123 u106 106),Z543,Z543⟩,Z1521,Z2415,Z3668⟩,⟨Z746,Z1729,(R u124 (R u115 Z2678 115) 124),Z3880⟩,⟨(R (R Z934 u90 90) u114 114),(R u101 Z1985 101),(R u57 Z2923 57),(R Z3964 u90 90)⟩⟩,⟨⟨⟨Z305,Z4061,Z305,Z305⟩,(R u57 Z1242 57),(R u124 Z2259 124),Z3456⟩,⟨⟨Z562,(R (R Z4146 u114 114) u126 126),Z562,Z562⟩,Z1580,Z2440,Z3733⟩,⟨Z780,Z1821,Z2764,Z3905⟩,⟨Z1012,Z2029,(R u57 Z3111 57),(R Z3984 u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
