import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 123709890928845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 17044376608787) (lf 139104127590573) (lf 17044376608787) (lf 17044376608787)) (node (lf 12685107357) (lf 3227907) (lf 12685107357) (lf 12685107357)) (node (lf 53331750363153) (lf 14227767350) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 13221798021) (lf 140202833862871) (lf 13221798021) (lf 13221798021)) (node (lf 10805813393) (lf 1085497268139327664) (lf 10805813393) (lf 10805813393)) (node (lf 117111747322053) (lf 3506485) (lf 117111747322053) (lf 117111747322053)) (node (lf 14698586323) (lf 16913031292) (lf 14698586323) (lf 14698586323))) (node (node (lf 95118293082253) (lf 15504023779) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920940888539839889416) (lf 991287) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 99135754527527676485861384) (lf 9664659472) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 999917878962077846) (lf 138552827412566) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 46732801187861) (lf 66528037642281) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695639569) (lf 1139544861982818492) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832738501) (lf 983075) (lf 14832738501) (lf 14832738501)) (node (lf 14967087323) (lf 139654083887216) (lf 14967087323) (lf 14967087323)))) (node (node (node (lf 1597573) (lf 139103322218653) (lf 1597573) (lf 1597573)) (node (lf 981871590655615122) (lf 132507192058031) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16980091037) (lf 3547567) (lf 16980091037) (lf 16980091037)) (node (lf 123709085573265) (lf 1925174) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 13356032135) (lf 140202699579599) (lf 13356032135) (lf 13356032135)) (node (lf 1843361) (lf 2007219) (lf 1843361) (lf 1843361)) (node (lf 125908377247941) (lf 3391829) (lf 125908377247941) (lf 125908377247941)) (node (lf 1531274456747122756) (lf 138551887888456) (lf 1531274456747122756) (lf 1531274456747122756))) (node (node (lf 927837191354310790) (lf 9003074085041039229124) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1433773) (lf 712759) (lf 1433773) (lf 1433773)) (node (lf 8560262142083443769480) (lf 139648446742556) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66526963769429) (lf 126459138850916) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 10537312389) (lf 132506789388489) (lf 10537312389) (lf 10537312389)) (node (lf 16174686381) (lf 140203706269886) (lf 16174686381) (lf 16174686381)) (node (lf 14832738445) (lf 442408) (lf 14832738445) (lf 14832738445)) (lf 16846151899))) (node (node (node (lf 1335443) (lf 139103053652125) (lf 1335443) (lf 1335443)) (node (lf 85837127663781805736230924) (lf 140203773452463) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564861) (lf 3408169) (lf 1564861) (lf 1564861)) (node (lf 132506252353741) (lf 17046683702) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 9731907717) (lf 106389051217826615441096736) (lf 9731907717) (lf 9731907717)) (node (lf 1351717) (lf 1859795) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 3514795) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8117540287063797563540) (lf 126458065109076) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 7674638256168252833928) (lf 1071984270166999238) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 15906218125) (lf 17114816731) (lf 15906218125) (lf 15906218125)) (node (lf 1794253) (lf 1335350) (lf 1794253) (lf 1794253)) (node (lf 14564384981) (lf 138553901154406) (lf 14564384981) (lf 14564384981))) (node (node (lf 14429708439) (lf 2056427) (lf 14429708439) (lf 14429708439)) (node (lf 169328347742228) (lf 8523849825) (lf 169328347742228) (lf 169328347742228)) (node (lf 14966989007) (lf 1597492) (lf 14966989007) (lf 14966989007)) (lf 53332555767837))) (node (node (node (lf 10000343173) (lf 1826911) (lf 10000343173) (lf 10000343173)) (node (lf 18144022470673) (lf 1085498367919587536) (lf 18144022470673) (lf 18144022470673)) (node (lf 1630403) (lf 3309867) (lf 1630403) (lf 1630403)) (node (lf 132505178546321) (lf 15436636262) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 15944059559941) (lf 8302034753247350751392) (lf 15944059559941) (lf 15944059559941)) (node (lf 1368103) (lf 16443547861) (lf 1368103) (lf 1368103)) (node (lf 127007083520135) (lf 3449251) (lf 127007083520135) (lf 127007083520135)) (node (lf 1761367) (lf 138552693194836) (lf 1761367) (lf 1761367))) (node (node (lf 10403111059) (lf 1908841) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 1139548161054703804) (lf 12819243183) (lf 12819243183)) (node (lf 1053962173398220994) (lf 15033720928) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 123709622493385) (lf 1925240) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 1220745) (lf 139104396091597) (lf 1220745) (lf 1220745)) (node (lf 1548349) (lf 8389599345) (lf 1548349) (lf 1548349)) (node (lf 16040714439) (lf 17046683700) (lf 16040714439) (lf 16040714439)) (lf 139103322218715)))) (node (node (node (node (lf 1106053) (lf 139103322218709) (lf 1106053) (lf 1106053)) (node (lf 32437673631771) (lf 8855504637150434525356) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091067) (lf 3252619) (lf 16980091067) (lf 16980091067)) (node (lf 123709085573321) (lf 14362001462) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 10134560903) (lf 140202833862863) (lf 10134560903) (lf 10134560903)) (node (lf 1319069) (lf 2056437) (lf 1319069) (lf 1319069)) (node (lf 125907840344261) (lf 3522869) (lf 125907840344261) (lf 125907840344261)) (node (lf 14698602707) (lf 17047249022) (lf 14698602707) (lf 14698602707))) (node (node (lf 112710479126669) (lf 1876069) (lf 112710479126669) (lf 112710479126669)) (node (lf 10920940892388331929608) (lf 1040471) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8560262142083443769540) (lf 10469425180) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 999917328870719638) (lf 139652339056726) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 46732801122309) (lf 62129453998121) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702673) (lf 140204511707358) (lf 11879702673) (lf 11879702673)) (node (lf 15906480325) (lf 1335416) (lf 15906480325) (lf 15906480325)) (node (lf 16846135515) (lf 16912449656) (lf 16846135515) (lf 16846135515)))) (node (node (node (lf 1204359) (lf 139103053717709) (lf 1204359) (lf 1204359)) (node (lf 981886983952621714) (lf 140203907735759) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325179) (lf 3490065) (lf 17114325179) (lf 17114325179)) (node (lf 132505178595473) (lf 16107044918) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 1122313) (lf 122609976598687) (lf 1122313) (lf 1122313)) (node (lf 1351843) (lf 2056419) (lf 1351843) (lf 1351843)) (node (lf 125908377182341) (lf 3490133) (lf 125908377182341) (lf 125908377182341)) (node (lf 1531274456747122708) (lf 139651399532616) (lf 1531274456747122708) (lf 1531274456747122708))) (node (node (lf 82209907429036952849055752) (lf 9003074085041039229092) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1532077) (lf 17114833147) (lf 1532077) (lf 1532077)) (node (lf 12175328519692063703106) (lf 10604183582) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 66526426865737) (lf 15301804132) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 14295474325) (lf 131957033582820) (lf 14295474325) (lf 14295474325)) (node (lf 16174686353) (lf 1148555359906676926) (lf 16174686353) (lf 16174686353)) (node (lf 15906480269) (lf 14227767336) (lf 15906480269) (lf 15906480269)) (lf 9224371956933029675162))) (node (node (node (lf 1597587) (lf 9298167940976811344076) (lf 1597587) (lf 1597587)) (node (lf 6936696433977169445004) (lf 8855513644349823500462) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685025441) (lf 3457321) (lf 12685025441) (lf 12685025441)) (node (lf 123709085556881) (lf 14228676692) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 13490004101) (lf 123710025212113) (lf 13490004101) (lf 13490004101)) (node (lf 55528894308389) (lf 1126034062429536434) (lf 55528894308389) (lf 55528894308389)) (node (lf 118211393167559) (lf 3457381) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003002018649834406036) (lf 15772319828) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 10134659219) (lf 1044962122311188646) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488437388) (lf 17114816699) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695939) (lf 1597603) (lf 1695939) (lf 1695939)) (node (lf 123709622509769) (lf 139653412798566) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 14429642887) (lf 68727060930661) (lf 14429642887) (lf 14429642887)) (node (lf 1387141674136010772) (lf 8523817073) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 16040730831) (lf 14227767348) (lf 16040730831) (lf 16040730831)) (lf 68725987057693))) (node (node (node (lf 13221568645) (lf 123710025195735) (lf 13221568645) (lf 13221568645)) (node (lf 53328528793629) (lf 1085498367919587504) (lf 53328528793629) (lf 53328528793629)) (node (lf 1728707) (lf 3391797) (lf 1728707) (lf 1728707)) (node (lf 132506252353681) (lf 16107724912) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 24740957921293) (lf 1013431976714764448) (lf 24740957921293) (lf 24740957921293)) (node (lf 30239724216359) (lf 1040505) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023109831) (lf 3416479) (lf 127008023109831) (lf 127008023109831)) (node (lf 999917878962176198) (lf 139652204838996) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 12013723795) (lf 57731273498665) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 1139548161054572732) (lf 12819226791) (lf 12819226791)) (node (lf 14027432133) (lf 15436374118) (lf 14027432133) (lf 14027432133)) (node (lf 15101272277) (lf 17047576702) (lf 15101272277) (lf 15101272277))) (node (node (lf 1777813) (lf 139104396091565) (lf 1777813) (lf 1777813)) (node (lf 68723570860085) (lf 8389599329) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040845519) (lf 548918) (lf 16040845519) (lf 16040845519)) (lf 123709890977949)))) (node (node (node (node (lf 1204357) (lf 139103322218701) (lf 1204357) (lf 1204357)) (node (lf 50029859676187) (lf 140203907735783) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 3416479) (lf 12684992669) (lf 12684992669)) (node (lf 132505178595529) (lf 15033172022) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 11208417415) (lf 140202699612375) (lf 11208417415) (lf 11208417415)) (node (lf 15100813469) (lf 2007267) (lf 15100813469) (lf 15100813469)) (node (lf 125908377215173) (lf 3408201) (lf 125908377215173) (lf 125908377215173)) (node (lf 14430134419) (lf 116561655005256) (lf 14430134419) (lf 14430134419))) (node (node (lf 918820095555379332) (lf 1603338648727093284) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10920940892388331913224) (lf 1040439) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7969930299079227113608) (lf 126454307012636) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1777753) (lf 15772418144) (lf 1777753) (lf 1777753))) (node (node (lf 10537312403) (lf 132506789404901) (lf 10537312403) (lf 10537312403)) (node (lf 16174686383) (lf 140204511707326) (lf 16174686383) (lf 16174686383)) (node (lf 13758931085) (lf 16912769148) (lf 13758931085) (lf 13758931085)) (node (lf 14832853147) (lf 17046683768) (lf 14832853147) (lf 14832853147)))) (node (node (node (lf 1335431) (lf 121510330736797) (lf 1335431) (lf 1335431)) (node (lf 33537050976269) (lf 140203907735727) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325167) (lf 3440925) (lf 17114325167) (lf 17114325167)) (node (lf 123709085556937) (lf 983094) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 40134926016521) (lf 140202699579551) (lf 40134926016521) (lf 40134926016521)) (node (lf 1368227) (lf 2056403) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 3318163) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1531272257522401300) (lf 123159530176596) (lf 1531272257522401300) (lf 1531272257522401300))) (node (node (lf 6493974569610265067656) (lf 9003074083391570215076) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1053944579064430754) (lf 16980599003) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 1695949) (lf 1335348) (lf 1695949) (lf 1695949)) (node (lf 123709622509781) (lf 131956831289446) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 14295408773) (lf 1941739) (lf 14295408773) (lf 14295408773)) (node (lf 169328817643556) (lf 8523849849) (lf 169328817643556) (lf 169328817643556)) (node (lf 1695823) (lf 983080) (lf 1695823) (lf 1695823)) (lf 1810525))) (node (node (node (lf 873787397950718084) (lf 8265136760400524181660) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8117414157133615939732) (lf 1974385) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 104466222547104) (lf 3506473) (lf 104466222547104) (lf 104466222547104)) (node (lf 132505178579089) (lf 14362894422) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 13490069641) (lf 123709890961617) (lf 13490069641) (lf 13490069641)) (node (lf 94569074278532) (lf 16980549861) (lf 94569074278532) (lf 94569074278532)) (node (lf 127008023060679) (lf 3539301) (lf 127008023060679) (lf 127008023060679)) (node (lf 9002984002601856041108) (lf 131955623329876) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 10403094675) (lf 1071984270166769830) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 2072701) (lf 1433647) (lf 1433647)) (node (lf 1794255) (lf 14228414548) (lf 1794255) (lf 1794255)) (node (lf 15101272279) (lf 16108052592) (lf 15101272279) (lf 15101272279))) (node (node (lf 10134659209) (lf 139104396091621) (lf 10134659209) (lf 10134659209)) (node (lf 12819341499) (lf 8523817057) (lf 12819341499) (lf 12819341499)) (node (lf 14027448463) (lf 16107044916) (lf 14027448463) (lf 14027448463)) (lf 68725718556701))) (node (node (node (lf 13221601413) (lf 140202833862875) (lf 13221601413) (lf 13221601413)) (node (lf 53328528777233) (lf 1085498367919390896) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 3424565) (lf 1613893) (lf 1613893)) (node (lf 8855378520966094717072) (lf 983107) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 42333143965709) (lf 1013431976446263456) (lf 42333143965709) (lf 42333143965709)) (node (lf 30239321546759) (lf 991335) (lf 30239321546759) (lf 30239321546759)) (node (lf 127008023044231) (lf 9664118800) (lf 127008023044231) (lf 127008023044231)) (node (lf 999917878962176150) (lf 15772336214) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 1220629) (lf 62129454227497) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 1139548160517701820) (lf 16040452263) (lf 16040452263)) (node (lf 14832771277) (lf 1925283) (lf 14832771277) (lf 14832771277)) (node (lf 14564368585) (lf 16107110512) (lf 14564368585) (lf 14564368585))) (node (node (lf 1777801) (lf 132507057627309) (lf 1777801) (lf 1777801)) (node (lf 68723570810925) (lf 8389533793) (lf 68723570810925) (lf 68723570810925)) (node (lf 8781650092566125265038) (lf 1597494) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139103053766869)))) (node (node (node (node (lf 1335429) (lf 123709890863261) (lf 1335429) (lf 1335429)) (node (lf 120407194837147) (lf 132507192058063) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091053) (lf 3514795) (lf 16980091053) (lf 16980091053)) (node (lf 132506252353743) (lf 15301640246) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 13355901063) (lf 122610245099679) (lf 13355901063) (lf 13355901063)) (node (lf 1319057) (lf 2007251) (lf 1319057) (lf 1319057)) (node (lf 117111478853765) (lf 3293515) (lf 117111478853765) (lf 117111478853765)) (node (lf 1744981) (lf 13422755912) (lf 1744981) (lf 1744981))) (node (node (lf 113810124972175) (lf 13134568226422339960868) (lf 113810124972175) (lf 113810124972175)) (node (lf 10994736881380318609442) (lf 843831) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 8560262138234951729288) (lf 10469965852) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 53332287332425) (lf 15033368672) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 14295408787) (lf 132506789404873) (lf 14295408787) (lf 14295408787)) (node (lf 11879686289) (lf 140204511576254) (lf 11879686289) (lf 11879686289)) (node (lf 15906611405) (lf 17046986878) (lf 15906611405) (lf 15906611405)) (node (lf 14967070931) (lf 139654889193596) (lf 14967070931) (lf 14967070931)))) (node (node (node (lf 1597575) (lf 139103053717661) (lf 1597575) (lf 1597575)) (node (lf 85837127663781805736280084) (lf 140203773452495) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325151) (lf 3490077) (lf 17114325151) (lf 17114325151)) (node (lf 132505178579145) (lf 16912449590) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 13490004103) (lf 9371954918371161129118) (lf 13490004103) (lf 13490004103)) (node (lf 1859747) (lf 2056371) (lf 1859747) (lf 1859747)) (node (lf 8412634141899923931268) (lf 3408225) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003002018649834406084) (lf 125358553464916) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 7674638256168252850312) (lf 1892455) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 15906349229) (lf 16980598971) (lf 15906349229) (lf 15906349229)) (node (lf 1679555) (lf 442403) (lf 1679555) (lf 1679555)) (node (lf 119311441764553) (lf 15436021862) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 14429642899) (lf 1958123) (lf 14429642899) (lf 14429642899)) (node (lf 169328817643540) (lf 8523849841) (lf 169328817643540) (lf 169328817643540)) (node (lf 14027448519) (lf 442420) (lf 14027448519) (lf 14027448519)) (lf 68725987057749))) (node (node (node (lf 9463472261) (lf 9298167940976811278492) (lf 9463472261) (lf 9463472261)) (node (lf 8117414157133615890572) (lf 132507192107217) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1614019) (lf 3244331) (lf 1614019) (lf 1614019)) (node (lf 132506252353737) (lf 15033983072) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 1155085) (lf 1013431976714764496) (lf 1155085) (lf 1155085)) (node (lf 125355399856260) (lf 16980549845) (lf 125355399856260) (lf 125355399856260)) (node (lf 118210990497927) (lf 3482023) (lf 118210990497927) (lf 118210990497927)) (node (lf 9003002018649834291348) (lf 14228062292) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 12013707411) (lf 1071983720075411622) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 1139548161054703836) (lf 11879702695) (lf 11879702695)) (node (lf 1794243) (lf 14362632278) (lf 1794243) (lf 1794243)) (node (lf 14564384969) (lf 983147) (lf 14564384969) (lf 14564384969))) (node (node (lf 1237141) (lf 132507057823949) (lf 1237141) (lf 1237141)) (node (lf 9224227824150620029082) (lf 8523751521) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14966972615) (lf 983092) (lf 14966972615) (lf 14966972615)) (lf 123709890978005))) (node (node (node (lf 13221666949) (lf 123710025162959) (lf 13221666949) (lf 13221666949)) (node (lf 10805829789) (lf 1085498367650955440) (lf 10805829789) (lf 10805829789)) (node (lf 55531042054213) (lf 3473717) (lf 55531042054213) (lf 55531042054213)) (node (lf 14430150867) (lf 1597560) (lf 14430150867) (lf 14430150867))) (node (node (lf 95117487743109) (lf 1013430876934635680) (lf 95117487743109) (lf 95117487743109)) (node (lf 95668720124038) (lf 991319) (lf 95668720124038) (lf 95668720124038)) (node (lf 8486430125394151096454) (lf 116557896908816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 972895731106496662) (lf 14362280022) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 46732801122323) (lf 57731139051561) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 9335178535360133824700) (lf 16040583343) (lf 16040583343)) (node (lf 15906513101) (lf 16107462768) (lf 15906513101) (lf 15906513101)) (node (lf 15101272265) (lf 138554572243056) (lf 15101272265) (lf 15101272265))) (node (node (lf 972865490509791368) (lf 139104127590605) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 68723570810909) (lf 8121098337) (lf 68723570810909) (lf 68723570810909)) (node (lf 62128917192777) (lf 13422362678) (lf 62128917192777) (lf 62128917192777)) (lf 139103053766813)))))
set_option maxRecDepth 65536 in
private def p2570404 : Prog := (q (q (q (q (q (q (q (q (w 0x42e085810d0199 0xb7617082a305b9 0xb8a170c2290375 0x7c09743e9855a) (w 0xb5c0d781b304ea 0x6860d082b7059a 0x6c60db82a70361 0x6de15b82cb05ad)) (q (w 0x7021f5c0710379 0xb6a1f6c21f0266 0xce418643ef8596 0xcec194430d863a) (w 0xce609a81be863b 0xb621f8c121035d 0x42c1dd43f38596 0x6c21fac3550766))) (q (q (w 0x65c11f43f78242 0xfee13a82dc87f3 0xaa615482af05b1 0xeda157c307061d) (w 0xcb41934307856e 0x52e063814b0632 0xfaa161c2c307c9 0xcec18d430f845a)) (q (w 0xd8c1cf80148633 0xcb615382da864f 0xe7e108827905b9 0xcae19583310641) (w 0x6b60d683eb81e2 0xff61d381d7077d 0xc421ffc1f30121 0xb8a18dc31b0676)))) (q (q (q (w 0x7fc0f5433b8596 0xca40d44087810e 0x1840d541a9860a 0x97c122430583e2) (w 0xb4c06643298166 0xc0c180800085a7 0x36c06b81148003 0xc06184832281af)) (q (w 0xc4a063c317018d 0x9c41694303866e 0xb4e16582e484e3 0x306059825f0181) (w 0x6d2184c20f0365 0x57c14d4313833e 0x7d40d5429f853e 0x20c042814a862f))) (q (q (w 0x51c0cb826a810b 0x6ea0a3c1d3028a 0x3320a5c1a30436 0x3ca080c101020a) (w 0x8fa079c06101fe 0x8f2135c205031a 0x8ea0c3c187043e 0x3ca191c21b03f6)) (q (w 0xcdc19940f3863e 0x36c01280be8667 0xcde13a82d881b7 0xea2200c2ed0771) (w 0xbb41e843a985da 0xbbe17783e48807 0x212202c15f047d 0x26404780910076))))) (q (q (q (q (w 0x5060168140810b 0xb92203c2f307cd 0x3841da440984e2 0x99c0a4440b867e) (w 0x40c066440d832e 0x18418b4103820e 0x103e1208250862f 0x1032161c2bf0585)) (q (w 0xa3413841398272 0x932206c2e905ce 0x101a126c2d70556 0x2b406d440785f2) (w 0x9be137829281b7 0x4c209fc119027d 0x45c0964131822e 0x4be08b812e825b))) (q (q (w 0x2fa149c1d307d9 0x9b414140bf815a 0x2d605580b484db 0x93205bc0ab016d) (w 0x55c0d0424d856a 0xa0e198830a8343 0x520a9c1530029 0x45c00a411b8236)) (q (w 0x46608c8014822f 0x520a7c14f0029 0xe4c00a415782ae 0xcc61d080148617) (w 0x521c9c3a30029 0xe5400a439b8736 0xdf61be8014872b 0x521ccc3990029)))) (q (q (q (w 0xdc400a4397872e 0x4e0098158802b 0x5621a9c35302b1 0x3c0ac40098012) (w 0x5661ae8352801f 0xcc2185c3550615 0xd9c1c9433186ca 0xd761af839a86a7)) (q (w 0xdf21abc3570729 0xd6c1cc436586a2 0xdc61ac839686cf 0x68200ac34d0029) (w 0x2cc07841a182a2 0x4e6017813886fb 0x240078013064d 0x64414c439387b2))) (q (q (w 0x33c16d429984ee 0x6bc0b182d704da 0xe5e17883e4872b 0x3321ccc2cb05cd) (w 0x6fa071c0e701c6 0x68c043439b855a 0xf2a043c2cd044e 0xe4a12ec26104ba)) (q (w 0x43c1cc4261844a 0x59c16d43a1845a 0xfb609982e08747 0xe4a208c20b07e1) (w 0xd4a113c22b044e 0x104e1ed8009001e 0x760b2801d025d 0xba2097c27b07e5)))))) (q (q (q (q (q (w 0x4d41284165850a 0x1056010811685d3 0x105e0cf81cf0671 0x85a20ac0ab0829) (w 0x5f210bc1b502c2 0x11c0c582870276 0x4c08c40478456 0x1034074811482fb)) (q (w 0xd5a04fc10f013e 0xef40098009001e 0x8440ff83928317 0xef6085840c8457) (w 0x3a4072810b0811 0x6140c783928813 0x106616782d8831f 0x104a20ac00f0829))) (q (q (w 0x3321edc3db0026 0x5f2209c0e901ca 0xd720bec133026e 0x106e1ea8013001e) (w 0x94c12880dd017d 0x52400d814281bb 0x52609881428037 0xfca129c0df04dd)) (q (w 0x8c0a243a38746 0x10760d2811a87e7 0xb9220fc043012d 0x82c0db4421851a) (w 0x8940dd442384f2 0xa141338250884b 0x22e02c808a884f 0xb5a214c1830479)))) (q (q (q (w 0xa14204442b84ea 0x10b6017811a8813 0x6fa217c2410495 0x67c0d74431833e) (w 0x10d60cb82a08867 0x10de0e981970479 0x10e60d7801f0365 0x3ba21dc0a90475)) (q (w 0xa14171432b8656 0x67c0e8830e887b 0x87c0c18238861f 0x10a610f84288473) (w 0xb721bdc2c106f5 0x6c0a4443f8212 0x65c0e982790293 0x41c16c4435886a))) (q (q (w 0xa0614082b50596 0x1a404b801700fd 0xb660c4823c802f 0x6fa180c3010669) (w 0xe7219ac1bd02ee 0x5840da437b86f6 0x85c0d944418366 0x110e09d82e0842f)) (q (w 0x9e0dd80270379 0xb9a222c025037d 0x1042129c2e304a6 0x10460cf81cf056e) (w 0x74415b806b0611 0xab41964309833e 0x10ae15a842a865b 0x1062202c40505b9))))) (q (q (q (q (w 0x36414e441984ea 0xcde15a833681b3 0x57c0d782ad05ad 0x8e2223c2b702b6) (w 0xcc0a242398152 0x112e0d180268893 0x1420d2c1a50671 0x512021c1950086)) (q (w 0x1cc0e0802f02e2 0x4960928432889b 0x6ba219c1a30379 0x8ba227c203056e) (w 0x58c098445182a2 0xc2a229c1430036 0xecc00780090026 0x6f409e841c8617))) (q (q (w 0xa1412a43b38382 0x2d601080b484ab 0x10760c1818d001d 0xb5c06780f50199) (w 0x2420d40cf85b6 0xae409240f587aa 0xf560d18424824b 0x9121f8c20107e1)) (q (w 0xa14169441b823e 0xfe60ef83f8884b 0x3460b580d104d9 0x8fa0b5c28d0205) (w 0xd3a0b8c43b02e2 0x692136c3610582 0x8409641a580de 0x4b60eb83388043)))) (q (q (q (w 0xe7a19cc2050809 0xae400e434f8212 0x760d980970362 0x692092c1cf0249) (w 0x77c09c41a583ae 0x73e0ae84468273 0x6820efc2b50831 0xb2c1d141a183fa)) (q (w 0xe7e009841486c3 0xb74068c0d1012d 0x10160b182dc8747 0x912010c1610041) (w 0xf82078c0f10602 0x91620383df05da 0x8de0cb81d9046d 0x70a180c2ff07c1))) (q (q (w 0xbb41ed43df8346 0x101e17783e287c3 0x105615d82c10721 0xe0a20cc2fd07c5) (w 0xefa1c1c2bf0582 0xe0c164c38d0592 0x115611081c2888f 0x52a22bc1cd089d)) (q (w 0x6240044459826a 0x9b4042445b8326 0x61368000810b 0xefa063c26d018d) (w 0x1a4193426d83a2 0x3c1b8406580ca 0xdc61e280130012 0xb4a0b0c1610809))))))) (q (q (q (q (q (q (w 0xaf41e9416b82d6 0x75411f43bf8576 0xfc02643c58152 0x6c2026c03101c6) (w 0x38e093806d03ba 0x49c0d880190289 0x77605f82568033 0xdc2202c0b30189)) (q (w 0xc6c076445d85fe 0x117e059831b818a 0x2d612580b50491 0x46205fc025017d) (w 0x115a00fc01f00aa 0xa42224055833e 0x31605880c48053 0x2222c0b301d9))) (q (q (w 0x13a000c0c7017a 0xb041ec4035806a 0xad4125404f8712 0x27c082840c817b) (w 0x99c0cb8142813f 0x9d413482a0818f 0xdd617983748713 0xb9212ac26704a9)) (q (w 0xaac12443d9850a 0x9041328248881b 0x42e027810a88af 0x402066c04f0199) (w 0x13c0814101809e 0x2602780088207 0x4a007c04f001d 0x13c1de4013809e)))) (q (q (q (w 0x104e0278412877b 0x5f2204c04f0811 0x13c067417d809e 0x1076027841c819f) (w 0xe7a22dc04f08b5 0x13c026439f809e 0x13e027816a809b 0xd9200ac0090029)) (q (w 0xcc20b5c0090026 0x3c1b344618026 0x521b3c0090026 0xcc200ac013001e) (w 0x44003800d05f2 0x1c00683648663 0x3c23044638022 0x9cc12344618012))) (q (q (w 0x5ae007816a848f 0xe4a139c2f30715 0x64c1c941fb83f6 0x66c11f44658312) (w 0x119e147833a8337 0xe4a0fdc20703f5 0x64411f4469831a 0x7e4102839288d7)) (q (w 0x11be17b83dc88db 0x9fc091840d05ad 0xfac0d5440d856a 0x6040a043eb8166) (w 0xa06140810a8283 0x4241f7447185ce 0xb940bd839888e7 0x6e4223417b8596))))) (q (q (q (q (w 0xe7c0c282a0888f 0x92416684130246 0xcdc0ef82ab0496 0xb4a091c275056a) (w 0xf404241858522 0x42c0c2403d8122 0x48a042c103020e 0x65c1c4409184d2)) (q (w 0xa6c14481028247 0x65e0ef8412830b 0x77e16681ff05bd 0x1162124c265085d) (w 0x8941ef424b83a6 0x136003804c8513 0x27a091c1230869 0x29c026409f821e))) (q (q (w 0x6340c18008809b 0xdbc03083428523 0xaac15282da8537 0xa9604283ee8543) (w 0xb4e0fc82050615 0xb6e0fe820b0725 0x5640078013022d 0x113a094c12b0252)) (q (w 0x4c0ac811b022e 0x6840c8800f0012 0x80c1fc823f02e2 0xad412441a183b6) (w 0xf7417b83e483b7 0x92417a83008493 0x13e085804e8493 0x13a180c2c106dd)))) (q (q (q (w 0x58c0d8404f820e 0xe2610e843c86df 0xe8a111c22308cd 0x41c05a439f80ba) (w 0x9d421583fb0556 0x8d40f28212816b 0x14404b809302ba 0x8840e981ba8127)) (q (w 0x97c08f80f0812f 0xa1c20741e58166 0x8d600d81168427 0xc5a000c0bb0001) (w 0x10ea05dc0610656 0x41c16e428783f2 0x4cc0dd410784f6 0xcae0bc829c862f))) (q (q (w 0xc5a1efc2bb0785 0xf218bc21f03a6 0xf607c810301aa 0x114c091811305b9) (w 0x63c09a81d3047e 0x97c1ee83cf074e 0x9641e5825d04b6 0x103411c839281ab)) (q (w 0xf7413183a703a6 0xdb406a82b5016a 0xc740d540b584b2 0x74c21440d58622) (w 0x45c0be80c68227 0x4c00480f506ce 0x62a091c1d3001e 0xac412b417d888e)))))) (q (q (q (q (q (w 0x3c09f418b8376 0xefc23641ab82de 0xb1c1df83ce8473 0xe34139839084bb) (w 0xaec1bb425d84ba 0x61c12e436786f2 0x9760ea80a90472 0x5cc153812f04dd)) (q (w 0x6ec085810d0222 0x6ac12e83990676 0x8140ea80a9047a 0x88411c411183f2) (w 0x5aa088c111043e 0x814236812f8582 0xc3401e41ab83f2 0xd2c030809901de))) (q (q (w 0xb041eb83470682 0x354061403d81f2 0xa6c0e5802d01c2 0xdfc1b4833d0716) (w 0xf41b34099871a 0xe0201ec37b0132 0x35c01e83b70582 0x37405c80bf04b2)) (q (w 0xac403880730316 0x8f40dd81c102e6 0x61c10f813b0446 0x82408881ab02da) (w 0xf60ea80a903da 0xebc12680b10635 0xed4205826308be 0x57c0ad802d01f2)))) (q (q (q (w 0xcfc1b983390322 0xf141d2830b06d6 0x75411d821b02e2 0x86c05a40998152) (w 0x2c605481d50476 0xc7c12683030189 0x18422f80ef0796 0x4241ee834701c2)) (q (w 0x57c0ad802d01f2 0xd041d383390322 0xb04058836d0726 0x8ec10d8171078a) (w 0x2c604c80a903aa 0xe341c8819104e5 0xf140b880b102d6 0x75411d82210436))) (q (q (w 0x6441ba40b18152 0x2c41bc8377002a 0x8ec0b8821b0442 0x754054803d078a) (w 0xd3400a8193007b 0x8ec10d8171078a 0xf6a00ac0a903aa 0x11940c980f505e6)) (q (w 0x88400a80b10336 0xf1411d81710436 0x560d381d50152 0x56408c811b0375) (w 0x8cc22d800f0026 0x7e410281d50312 0x88420a846c8163 0x754054823d043e))))) (q (q (q (q (w 0xcec0c5825c816b 0x2b40ac816f02e6 0x75411980b1007a 0x540fc8205034e) (w 0xf200ac015016a 0xb4c1aa821f05b2 0x540ea80a90406 0x56408b8054807b)) (q (w 0x116c185800f0026 0x73c0ce40558326 0x86c02a80990342 0xf41e2823b02e2) (w 0x560ea80a9002a 0xe4a01ec21b050d 0x9ac0898055825e 0x2a40ea803d002a))) (q (q (w 0xf617883e2802b 0x7040df81e7045d 0xa3c09d82508133 0x50c01482348163) (w 0xa609a81a503ae 0x8f205ac27503b5 0xb2c19b40b983aa 0x5417f8358817f)) (q (w 0xb1c23140c38662 0x2e611080b8818b 0x35610d81f70475 0x35e10081f702b1) (w 0x111c1ab80c3064d 0x30e0068011000e 0x117206ec2f3064d 0x54c06e83530442)))) (q (q (q (w 0xc9c0618157029e 0xbfc0ea837081bb 0x55c19380dd0376 0x46c0a781530232) (w 0x53c0a9817d0186 0x9a06ec0c302ae 0x86c01340ef843e 0x3d400480dc804f)) (q (w 0x63420e801301eb 0x2ee07f80ba8223 0x4a208dc13b0425 0xecc0df81e102ee) (w 0x804235412f833e 0x3ee07d80008287 0x3c20a9c2bf0785 0x4d406340f18166))) (q (q (w 0x55e034807e818f 0x27a0b5c28102f5 0xc041bb409f845a 0x394081819682db) (w 0x6f40f482b281cb 0xaca02bc05300ae 0x6d40f1812f00b6 0xae40cf80570366)) (q (w 0x9dc22b40578482 0x1402b405b8252 0xf54225813e800b 0x5bc1f482e080af) (w 0xbc0a2410382e6 0x5c6019842c825f 0xcea0b9c14d08a1 0x5ee14581778452)))))))) (q (q (q (q (q (q (q (w 0x6fa08dc2650235 0x7c0f5413d827a 0xb44129401f835e 0x33c06f833a82fb) (w 0x33e15b82cb05ce 0x37e197831d0609 0xf7a0c4c26d0365 0x3741ae41938586)) (q (w 0x65e061835e81bb 0x9d422b80210169 0x42c16083508043 0x9d413480bc816b) (w 0x30c1af80af0156 0x7dc10083928157 0x136065804c815f 0x2e205ec1d907e1))) (q (q (w 0x68c01340b98152 0x30e0e980c6804f 0x48a063c2290205 0x2b401440cb82b2) (w 0x2b608f81a88053 0xd22078c25b01e1 0xb441c440bb8176 0x75415f83c08207)) (q (w 0x56612f84048247 0x6c2019c03302ad 0x5540be415782b6 0x9c077800e82b7) (w 0x3560e680d4804f 0x982077c2d105cd 0x1cc09e417d8452 0x66e112815a827b)))) (q (q (q (w 0x37206fc0df0461 0x75c0d28135025e 0x1fc01780dc825f 0xb041ee402f8066) (w 0x68610083f68067 0x33405a827101ed 0xce019838a819b 0x3ba07bc1d90341)) (q (w 0xccc20d41a1843a 0xccc19441a3863e 0x372079c0b301e6 0x3ea0d4c3b300e6) (w 0xeca07dc37b01fa 0xc9207ec1a900de 0x3ea0a0c141015a 0x6a02fc05f00c6))) (q (q (w 0x3c07a401b8522 0xa3c0bb40638026 0x7fc108806281eb 0x7f4105806281f7) (w 0xadc00f81b282ef 0x94a00fc2cd03fa 0xa9c15183ed0442 0xb840bc833a8353)) (q (w 0xb041b641798452 0x4cc22641ab86d2 0xa3406c82e48267 0x554112805681b3) (w 0x16e15c805a80af 0x15a063c0c70171 0x60c088405783aa 0x444125815a8223))))) (q (q (q (q (w 0x556110823d086e 0x7ec1918469047d 0x4ba089c11303a6 0xb72097c1350892) (w 0x56e1b183e3010a 0xa3c0c580db05d5 0x4d40dd82ad0382 0x60e110823681b7)) (q (w 0x74c00c814b0221 0x32c14a80628033 0x44610d82368197 0xf4408882f90799) (w 0x74c013814b003e 0x86c1ad83cf033e 0x67c18b401f8496 0x52e20884028223))) (q (q (w 0x52c1e981830351 0x2f60cf81d3017a 0x7e088801f0195 0x2f600f80bd079d) (w 0x14c0a2802301b9 0x30c20b81350032 0x63409080f7017a 0x10c200cc1d3003e)) (q (w 0x46200fc13707e6 0x8e0718067018a 0x38c03380c5029d 0x63409080f7003e) (w 0x51a00fc01903a6 0x8c08b843100ea 0x4940cf81d3004e 0x19c071801f049e)))) (q (q (q (w 0x45a011c019018a 0x6c40938019018a 0x7c0cf8023004e 0x1640f5401983a6) (w 0x64009821b0866 0x8c0d982a3062e 0x660cf81d3003e 0x7dc009806f0525)) (q (w 0xf8200fc0190402 0x242308119012e 0x444057800f01ae 0x80c0fb8201003e) (w 0xec200cc19f0032 0xee4212801f858e 0x8841d682fb076a 0xed41aa83bd07ea))) (q (q (w 0x89417140238776 0x57421d402785a2 0xe0a029c2210172 0x9fc0314059802a) (w 0xd6053803480eb 0x51204bc1310265 0xc9a057c16302be 0x502039c06f00e6)) (q (w 0x2f612f81c7023e 0x25e04c8173012d 0x12204cc2ed02a5 0x39c026805102ea) (w 0xc601880a70192 0x13610381910789 0xa72061c39505ad 0x5740ab40c582ba)))))) (q (q (q (q (q (w 0x10f2064c27d053a 0x2c611480b10556 0x34a065c2c10709 0x42c08a40d381d2) (w 0x31e0ea80c681af 0x3761b282c1064d 0x2ac04840118022 0x16e0a6805a8123)) (q (w 0x552055c22901b5 0x75402940db83a6 0x39e086842080a7 0x11c2010c2b50041) (w 0x65c07e40f78596 0x4460eb812e81fb 0x3ba018c0030061 0xadc06140ef8216))) (q (q (w 0xa1415581dc8187 0x2340254115887a 0x83c20c404b813a 0x2360f680bd076e) (w 0x23417e83a307c5 0xdf402e804b068e 0xc5407c83190506 0x3840ac845f0622)) (q (w 0x90c0c0802d052a 0x47c079404b84be 0x2760958312811b 0xcaa018c03f0061) (w 0x13c05f403f82de 0x1c0068010817f 0x4fc0378288800f 0x1840f883ea801b)))) (q (q (q (w 0xaf41a240118392 0x2dc06980b5084a 0x9e416e8169069e 0x4415e83c880df) (w 0x34c05a842500de 0xb740b4816d016e 0x8c1c0406f84f2 0x6ac05b80d300de)) (q (w 0x108c13c82dd02d2 0x8e003804f017e 0x34c02281990069 0x7fc00680e9016e) (w 0x10f41de810704f6 0x1240118013044a 0x3741d080e7009e 0x1c05f817b0596))) (q (q (w 0xe040088342801b 0x108c1a780138356 0x7fc0fe80128047 0x2411283bd020e) (w 0x5ec16083870046 0xe0c0068007017e 0x5b406582f505fe 0x102406282dc8013)) (q (w 0x9c0078279009e 0x34a006c17b050a 0x2240b480cd016e 0x9e41a782dd0552) (w 0x39c1d080bf02a2 0xe1a009c04f0596 0xb041a140238582 0x7c1c040118022))))) (q (q (q (q (w 0x7f40d580230022 0xef40b6810703fe 0x5ec009800f044a 0x2400680030016) (w 0x32c0038383017e 0xbec160838e8007 0x82001c0cb0006 0x9d40c283fb0122)) (q (w 0xe00184148013 0x2607282650011 0x32c17f80030065 0x89403a81b68007) (w 0x2e0b580f702ee 0xa62006c0590005 0x14c031400f84ca 0x9141c180030336))) (q (q (w 0x9141c180c7001a 0xc2008c003001a 0x6740d080ef021e 0x2e402980fd00c6) (w 0x8840cb80c703aa 0xc1c180110027 0x152008c00d048a 0xc00fc0c700ae)) (q (w 0x7a010c00300a6 0x841c1401f80a6 0x59411083828043 0x8e00180110042) (w 0x45412b802508a9 0x10f4155828507d2 0x9f414e40258442 0x9409d80550322)))) (q (q (q (w 0x2d408680e90706 0xa1400181030046 0x48a010c0110042 0x3400181d50132) (w 0x3420083ba8047 0x341d483aa804b 0x50c02a40338042 0xd60e6818701aa)) (q (w 0x8400682bb07cd 0x11601a8382801b 0x61c191804d00a9 0x72c05d80498152) (w 0x440c980250046 0xbb400180210066 0xc0548045001a 0xe0a006c16d0022))) (q (q (w 0x1054001800d01b6 0x152001c0030152 0x5ac15a819b06c2 0x3ec10a400d832e) (w 0x3dc1528361044a 0x3d40038085056a 0x9c05880548023 0x107a010c29f050a)) (q (w 0x36c00940238142 0x4400640138152 0x960208092801b 0xa14081800f00a9) (w 0xce15c809c801f 0x402020c0a10085 0x740b182a301b2 0x1ac05181b10882))))))) (q (q (q (q (q (q (w 0x8340358157000e 0x11615382de8087 0x1c067842302f9 0x19c09e80dc809b) (w 0x16c1c9404f833e 0xfc0e140538236 0xd3c0be83bc807f 0x92202bc007020e)) (q (w 0xf9202cc2b508e6 0x3c41e582f70016 0x174027811d079e 0x9b40c48439035e) (w 0x6e41db8307033e 0x1c1ee83e303da 0xf8c0f6805880b7 0x6ac02d81f1068e))) (q (q (w 0xb1c1c64059878e 0x47c1cf81ac80c7 0x7b40dc81c507fa 0xd1c05183e30212) (w 0x1641e580b303e2 0x19e1e381ab00b6 0x7941a0805d0045 0x112011c0a30096)) (q (w 0x4b40b880af0736 0x8c1d381a5026a 0x1c400b80fd044e 0x28c08483dd03da) (w 0x5e00381f1068e 0x7b4011c39f03c9 0x7c41a380a30212 0x3f2022c3c70796)))) (q (q (q (w 0x1a40328077012e 0xb3c045404b826a 0x34401782df03be 0x424239804b012a) (w 0xe8a017c1a50146 0xbc153813d00ca 0x19c00b8045074e 0x1641e58063079e)) (q (w 0x7c41a381090146 0x7b40d5805b034e 0xcd200bc3e3078e 0x10e40d7812900e6) (w 0xd1c0f883b704da 0x10ac08482ad059a 0x7b40dc82b507f6 0x47407883ce805f))) (q (q (w 0x10e40d7805d009e 0xc1c0cf826d0312 0x1160f681b9076e 0x12e1f282c50719) (w 0x1140f8834700ae 0x5c0d5802f0796 0x5e1e381ed07c6 0x105a017c3c705fa)) (q (w 0xe5a022c0e300e6 0x11400e810101ce 0xbc1ee82c7079e 0x28c0c4838d0546) (w 0xd1c0cf826d00d6 0x5c0f781f3076e 0x1c0f681b9078e 0x7603183ce802f))))) (q (q (q (q (w 0xedc0ea806d009e 0x5c00a83e303ea 0x91c01a83dc805f 0x97c059831f0666) (w 0xae408e83cb088a 0xe9c01781890362 0x3fc1db819f0032 0x7540f681b903ea)) (q (w 0xdb400a83e30152 0x7540244019802e 0xf8c00f82ee805f 0xbc1ee801f802a) (w 0x11600b8019068e 0x112024c01305dd 0x641a380a90226 0xbc1ee8049002e))) (q (q (w 0x541f18019068e 0xb6c0264017802e 0x1c085401982f6 0x13600383bc808b) (w 0x212027c0070811 0x1c0024059800e 0x16e00380f6800b 0x35a031c00701c9)) (q (w 0x1c0054067800e 0x1a6003809e8017 0xf1a003c0070011 0x1406e400988de) (w 0x30c0bc8176800b 0x6e40cf826d0016 0x86406f400b8596 0x71c0f283cb00b6)))) (q (q (q (w 0x26c00583b700c2 0x241f283a10696 0x5fc1a3801706da 0x2e1e383dd074e) (w 0x1062019c06d0065 0x2e1e383dd0016 0x4440af815d02b5 0x1641ea839302c2)) (q (w 0x4d400483e50156 0x2c0eb82d5003a 0x261e383dd0832 0x541f18049003d) (w 0xbba005c00907ba 0x5405483e301b6 0x26004800b07ba 0x64005c2c507c9))) (q (q (w 0xf2a00cc009076e 0x69c030800703ca 0xe9c00483470032 0x14c01980048033) (w 0x67c0dc826d027a 0xec01c8000800b 0x1e40b3836e8003 0x29c0ca8051053a)) (q (w 0xb400080c0803f 0x400f83408003 0x23c01b80810106 0xc0c1ce83d707fe) (w 0x111419082af063e 0x112000c09b01fe 0x85c15183d90192 0xd2c02a800100ba)))))) (q (q (q (q (q (w 0x13c1878443004e 0xf2c17883e5050a 0x6e40cf826d000a 0xf1c0048347002e) (w 0x13c010400187c6 0xf941328005850a 0xedc04682f10796 0xdb400c83e30002)) (q (w 0x241a3838d003a 0x2a000c3c7074e 0xdb404683cb001e 0xd41db838d003a) (w 0x5405483e3030e 0x241a3800103aa 0x63c0144001874e 0x109c12a83d50562))) (q (q (w 0x99c09a804b0017 0x40eb8009003a 0x2612483c68003 0x89c1c982ad007d) (w 0x21c0318275066e 0x15a007c109069e 0x9200cc17b0456 0x1040be804d020a)) (q (w 0x74400c80a301d6 0x44a00fc07d00f6 0x3ec0114021814a 0x16400880f50796) (w 0xedc00080a3003a 0x1062008c0090832 0x41e383dd0612 0xf7400883c68047)))) (q (q (q (w 0x461b683a70046 0xf2c02380bd0681 0xd3c043800f0726 0x1c400e8001002e) (w 0xf40008309076e 0xe9c000806907ca 0x3e008836d078e 0x6600080190095)) (q (w 0x110c02180270725 0xe5c0cf81d1050a 0xf8c000801d0047 0x961e380110032) (w 0xc4015807300fd 0x17c00f80670182 0xc4402e834101f2 0x79405e81a301da))) (q (q (w 0x9941e580b3015a 0xf94027800504b2 0x941db838d05e2 0x28c00e83d7002e) (w 0x3c00c83e30002 0xe9c1e3836d0022 0x71c01183b6800b 0x400c83e3000a)) (q (w 0x441e383a7003a 0x540098406800b 0xbc1ee8005003a 0x192002c001000a) (w 0x3ec1d1832d027a 0x42400480ab001a 0x140eb801d0612 0xf7420c80010146))))) (q (q (w 0x840004009878e 0xba2004c0050012 0x7fc21f82a1052e 0xd3c0038149031e) (w 0x4d40eb83090212 0xf9417883e304ce 0x1400e80090002 0x75c0054001878e)) (q (w 0xc9a003c267026a 0x412581390036 0x4d40048267000e 0x7400281d7034a) (w 0xb680030592 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2570404 : (runProg 5 (evenMask 217) (s2570404,get4 s2570404 0) p2570404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h59 h64 h76 h92 h96
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2366,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z619,Z2797,Z619,Z619⟩,⟨(R u96 Z1529 96),Z3321,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2029,(R Z4054 u91 91),Z2029,Z2029⟩⟩,⟨⟨(R u65 Z71 65),Z2414,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u76 Z814 76),(R Z2911 u128 128),(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1749,Z3569,Z1749,Z1749⟩,⟨(R u121 Z2096 121),Z4100,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨Z287,(R u121 Z2516 121),Z287,Z287⟩,⟨(R Z1013 u28 28),(R u59 (R u57 Z3003 57) 59),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1844,(R Z3915 u124 124),Z1844,Z1844⟩,⟨(R Z2221 u123 123),Z4131,(R Z2221 u123 123),(R Z2221 u123 123)⟩⟩,⟨⟨Z478,Z2665,Z478,Z478⟩,⟨Z1201,(R Z3210 u128 128),Z1201,Z1201⟩,⟨(R u101 Z1936 101),(R Z4011 u124 124),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 Z2304 101),Z4164,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2371,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z666 u69 69),Z2839,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1542 96),Z3339,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2046,(R Z4060 u91 91),Z2046,Z2046⟩⟩,⟨⟨(R u65 Z130 65),Z2425,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 (R u76 Z822 76) 96),(R u121 Z2934 121),(R u96 (R u76 Z822 76) 96),(R u96 (R u76 Z822 76) 96)⟩,⟨Z1755,Z3708,Z1755,Z1755⟩,⟨(R (R Z2138 u41 41) u58 58),Z4112,(R (R Z2138 u41 41) u58 58),(R (R Z2138 u41 41) u58 58)⟩⟩,⟨⟨(R Z352 u69 69),Z2588,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1060 85),(R u59 (R u57 Z3015 57) 59),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1869,Z3960,Z1869,Z1869⟩,⟨Z2235,Z4141,Z2235,Z2235⟩⟩,⟨⟨(R u76 Z496 76),Z2685,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u96 Z1223 96),(R (R Z3262 u123 123) u128 128),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u101 Z1940 101),(R (R Z4018 u84 84) u91 91),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u101 Z2316 101)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z697,Z2850,Z697,Z697⟩,⟨(R u96 (R u92 Z1633 92) 96),Z3509,(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨Z2051,(R Z4064 u91 91),Z2051,Z2051⟩⟩,⟨⟨(R u76 Z178 76),Z2457,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z883,(R u121 Z2942 121),Z883,Z883⟩,⟨Z1763,Z3763,Z1763,Z1763⟩,⟨Z2165,Z4117,Z2165,Z2165⟩⟩,⟨⟨Z405,(R Z2641 u123 123),Z405,Z405⟩,⟨(R u85 Z1112 85),(R u121 Z3143 121),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u101 Z1891 101),(R Z3986 u91 91),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u76 Z2253 76),Z4152,(R u76 Z2253 76),(R u76 Z2253 76)⟩⟩,⟨⟨(R u76 Z545 76),(R u101 (R u85 Z2746 85) 101),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u64 Z3267 64),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u101 Z1986 101),(R Z4037 u90 90),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2342⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2382,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z779,(R Z2906 u128 128),Z779,Z779⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3524,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2056,Z4090,Z2056,Z2056⟩⟩,⟨⟨Z258,Z2483,Z258,Z258⟩,⟨Z936,(R u121 Z2980 121),Z936,Z936⟩,⟨Z1801,Z3861,Z1801,Z1801⟩,⟨Z2170,Z4122,Z2170,Z2170⟩⟩,⟨⟨(R u65 Z443 65),Z2647,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1157 85),(R Z3206 u128 128),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z4000,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2260,(R Z4157 u124 124),Z2260,Z2260⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z2793,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1500,(R u64 Z3275 64),Z1500,Z1500⟩,⟨(R u101 Z1996 101),(R Z4049 u90 90),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2367,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z621,Z2802,Z621,Z621⟩,⟨(R u96 Z1530 96),Z3322,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2042,(R Z4055 u91 91),Z2042,Z2042⟩⟩,⟨⟨(R u65 Z116 65),Z2416,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 (R u76 Z815 76) 96),(R u121 Z2931 121),(R u96 (R u76 Z815 76) 96),(R u96 (R u76 Z815 76) 96)⟩,⟨Z1750,Z3570,Z1750,Z1750⟩,⟨(R u121 Z2102 121),Z4102,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨Z288,Z2541,Z288,Z288⟩,⟨(R Z1014 u28 28),(R u59 (R u57 Z3011 57) 59),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1865,(R Z3945 u91 91),Z1865,Z1865⟩,⟨(R Z2222 u123 123),Z4132,(R Z2222 u123 123),(R Z2222 u123 123)⟩⟩,⟨⟨Z479,Z2666,Z479,Z479⟩,⟨(R u96 Z1216 96),(R (R Z3258 u123 123) u128 128),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u101 Z1937 101),(R Z4012 u124 124),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 Z2310 101),(R Z4165 u124 124),(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2372,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z670 u69 69),Z2840,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1583 96),Z3397,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2047,(R Z4061 u91 91),Z2047,Z2047⟩⟩,⟨⟨Z141,Z2426,Z141,Z141⟩,⟨(R u85 (R u65 Z862 65) 85),(R u121 Z2939 121),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1758,Z3713,Z1758,Z1758⟩,⟨(R (R Z2140 u41 41) u58 58),Z4113,(R (R Z2140 u41 41) u58 58),(R (R Z2140 u41 41) u58 58)⟩⟩,⟨⟨Z379,Z2589,Z379,Z379⟩,⟨(R u85 Z1062 85),(R u121 Z3132 121),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z3978 u124 124),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2237,(R Z4145 u124 124),Z2237,Z2237⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z2695 u84 84) u124 124),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u96 Z1228 96),(R Z3263 u123 123),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u101 Z1941 101),(R Z4023 u84 84),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2325⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2376,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z718,Z2855,Z718,Z718⟩,⟨(R u96 Z1646 96),Z3512,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2052,Z4082,Z2052,Z2052⟩⟩,⟨⟨(R u76 Z182 76),Z2463,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z898,(R (R u121 Z2945 121) u123 123),Z898,Z898⟩,⟨Z1796,Z3780,Z1796,Z1796⟩,⟨Z2166,Z4119,Z2166,Z2166⟩⟩,⟨⟨(R u65 Z434 65),(R Z2644 u123 123),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1128,(R u121 Z3144 121),Z1128,Z1128⟩,⟨(R u101 Z1894 101),Z3992,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2254,Z4153,Z2254,Z2254⟩⟩,⟨⟨(R u76 Z547 76),Z2764,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R Z1313 u25 25) u58 58),(R u64 Z3269 64),(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩,⟨(R u101 Z1987 101),(R Z4039 u90 90),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2345⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2409,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z781,(R Z2907 u128 128),Z781,Z781⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3564,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2057,Z4096,Z2057,Z2057⟩⟩,⟨⟨Z261,(R Z2484 u128 128),Z261,Z261⟩,⟨Z941,(R u59 (R u57 Z3000 57) 59),Z941,Z941⟩,⟨Z1808,Z3875,Z1808,Z1808⟩,⟨(R Z2217 u123 123),Z4123,(R Z2217 u123 123),(R Z2217 u123 123)⟩⟩,⟨⟨(R u65 Z446 65),Z2651,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u85 Z1166 85),(R Z3207 u128 128),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u101 Z1932 101),Z4004,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u76 Z2262 76),Z4161,(R u76 Z2262 76),(R u76 Z2262 76)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z2794,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1507,(R u64 Z3276 64),Z1507,Z1507⟩,⟨(R u101 Z1998 101),(R Z4051 u91 91),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2369,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z622,Z2837,Z622,Z622⟩,⟨(R u96 Z1540 96),Z3331,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨Z2043,(R Z4056 u91 91),Z2043,Z2043⟩⟩,⟨⟨(R u65 Z128 65),Z2420,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u76 Z816 76),(R u121 Z2932 121),(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1752,Z3653,Z1752,Z1752⟩,⟨(R u121 Z2106 121),Z4103,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z2565 u49 49) u58 58),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1015 u28 28),(R u59 (R u57 Z3012 57) 59),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1866,Z3954,Z1866,Z1866⟩,⟨Z2223,Z4136,Z2223,Z2223⟩⟩,⟨⟨(R u76 Z486 76),Z2674,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u96 Z1217 96),(R (R Z3259 u123 123) u128 128),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u101 Z1938 101),Z4014,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u101 Z2311 101),(R Z4166 u124 124),(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2373,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z688,Z2841,Z688,Z688⟩,⟨(R u96 Z1588 96),Z3454,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2048,(R (R Z4062 u91 91) u124 124),Z2048,Z2048⟩⟩,⟨⟨Z160,Z2427,Z160,Z160⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 Z2940 121),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1760,Z3756,Z1760,Z1760⟩,⟨(R (R Z2141 u41 41) u58 58),Z4115,(R (R Z2141 u41 41) u58 58),(R (R Z2141 u41 41) u58 58)⟩⟩,⟨⟨Z400,Z2592,Z400,Z400⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z3137 121),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u101 Z1889 101),(R Z3984 u90 90),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2250,Z4150,Z2250,Z2250⟩⟩,⟨⟨(R u76 Z500 76),(R u101 (R u85 Z2736 85) 101),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R u64 Z3265 64),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨Z1958,(R (R Z4031 u84 84) u124 124),Z1958,Z1958⟩,Z2329⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2377,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z720,Z2859,Z720,Z720⟩,⟨(R (R u96 Z1656 96) u128 128),Z3514,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2053,Z4084,Z2053,Z2053⟩⟩,⟨⟨(R u76 Z185 76),Z2472,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z930 u84 84) u90 90),(R u121 Z2977 121),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1799,Z3783,Z1799,Z1799⟩,⟨Z2167,Z4120,Z2167,Z2167⟩⟩,⟨⟨(R u65 Z437 65),(R Z2645 u123 123),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1129,Z3158,Z1129,Z1129⟩,⟨(R u101 Z1895 101),Z3996,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u76 Z2256 76),Z4155,(R u76 Z2256 76),(R u76 Z2256 76)⟩⟩,⟨⟨(R u76 Z593 76),Z2790,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u85 Z1475 85),(R u64 Z3270 64),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z1988 101),(R Z4046 u90 90),(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z2348⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2411,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z792,(R Z2909 u128 128),Z792,Z792⟩,⟨Z1712,Z3566,Z1712,Z1712⟩,⟨Z2060,(R Z4097 u124 124),Z2060,Z2060⟩⟩,⟨⟨Z262,(R Z2486 u128 128),Z262,Z262⟩,⟨Z944,(R u59 (R u57 Z3001 57) 59),Z944,Z944⟩,⟨Z1811,(R Z3902 u91 91),Z1811,Z1811⟩,⟨(R Z2219 u123 123),Z4128,(R Z2219 u123 123),(R Z2219 u123 123)⟩⟩,⟨⟨Z459,Z2660,Z459,Z459⟩,⟨(R u85 Z1168 85),(R Z3208 u128 128),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u101 Z1933 101),Z4008,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u76 Z2264 76),(R Z4162 u124 124),(R u76 Z2264 76),(R u76 Z2264 76)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z2795,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1518,(R u64 Z3278 64),Z1518,Z1518⟩,⟨Z2009,(R Z4052 u91 91),Z2009,Z2009⟩,Z2361⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2370,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z648,Z2838,Z648,Z648⟩,⟨(R u96 Z1541 96),Z3337,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2045,(R Z4057 u91 91),Z2045,Z2045⟩⟩,⟨⟨(R u65 Z129 65),Z2421,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 (R u76 Z820 76) 96),(R u121 Z2933 121),(R u96 (R u76 Z820 76) 96),(R u96 (R u76 Z820 76) 96)⟩,⟨Z1753,Z3668,Z1753,Z1753⟩,⟨Z2117,(R Z4111 u124 124),Z2117,Z2117⟩⟩,⟨⟨Z335,(R Z2567 u58 58),Z335,Z335⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u59 (R u57 Z3014 57) 59),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1868,(R Z3958 u124 124),Z1868,Z1868⟩,⟨Z2234,(R Z4138 u124 124),Z2234,Z2234⟩⟩,⟨⟨(R u76 Z489 76),Z2679,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u96 Z1222 96),(R (R Z3260 u123 123) u128 128),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u101 Z1939 101),Z4016,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2313 101),Z4167,(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2374,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z694,Z2849,Z694,Z694⟩,⟨(R u96 Z1589 96),Z3456,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2049,(R Z4063 u91 91),Z2049,Z2049⟩⟩,⟨⟨(R u76 Z176 76),Z2432,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2941 121),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1761,Z3759,Z1761,Z1761⟩,⟨Z2164,Z4116,Z2164,Z2164⟩⟩,⟨⟨Z404,Z2594,Z404,Z404⟩,⟨(R u85 Z1111 85),(R u121 Z3138 121),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u101 Z1890 101),(R Z3985 u91 91),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2251,(R Z4151 u124 124),Z2251,Z2251⟩⟩,⟨⟨(R u76 Z542 76),(R u101 (R u85 Z2742 85) 101),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R u64 Z3266 64),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨(R u101 Z1985 101),(R (R Z4034 u90 90) u91 91),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2341⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2379,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z723,Z2888,Z723,Z723⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3521,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2054,Z4086,Z2054,Z2054⟩⟩,⟨⟨Z247,(R Z2482 u128 128),Z247,Z247⟩,⟨(R (R Z933 u84 84) u90 90),(R u121 Z2978 121),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1800,Z3830,Z1800,Z1800⟩,⟨Z2169,(R Z4121 u124 124),Z2169,Z2169⟩⟩,⟨⟨(R u65 Z440 65),(R Z2646 u123 123),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u85 Z1156 85),(R Z3205 u128 128),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u101 Z1898 101),Z3998,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u76 Z2258 76),(R Z4156 u124 124),(R u76 Z2258 76),(R u76 Z2258 76)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z2791,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1496,(R u64 Z3272 64),Z1496,Z1496⟩,⟨(R u101 Z1995 101),(R (R Z4047 u90 90) u124 124),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2356⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2413,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z806 96),(R Z2910 u128 128),(R u96 Z806 96),(R u96 Z806 96)⟩,⟨Z1726,Z3568,Z1726,Z1726⟩,⟨(R u121 Z2093 121),(R Z4098 u124 124),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z285,(R Z2487 u128 128),Z285,Z285⟩,⟨(R (R Z983 u84 84) u91 91),(R u59 (R u57 Z3002 57) 59),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1814,Z3907,Z1814,Z1814⟩,⟨(R Z2220 u123 123),(R Z4130 u124 124),(R Z2220 u123 123),(R Z2220 u123 123)⟩⟩,⟨⟨Z469,Z2663,Z469,Z469⟩,⟨(R u85 Z1170 85),Z3209,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u101 Z1934 101),Z4010,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u76 Z2267 76),Z4163,(R u76 Z2267 76),(R u76 Z2267 76)⟩⟩,⟨⟨(R u76 Z613 76),Z2796,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1519,(R u64 Z3281 64),Z1519,Z1519⟩,⟨Z2028,(R Z4053 u91 91),Z2028,Z2028⟩,Z2365⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2570404 ok2570404)
