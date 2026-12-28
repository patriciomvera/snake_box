import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s2755177 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 15906349229) (lf 16846119067) (lf 3391829)) (node (lf 113810124955783) (lf 68723570810909) (lf 1603340847951945764) (lf 131951596797976)) (node (lf 101715094462613) (lf 127007486189767) (lf 2007219) (lf 15436513332)) (node (lf 53328528777241) (lf 62128917192781) (lf 17249018097) (lf 16913318012))) (node (node (lf 13221568645) (lf 1450033) (lf 1135030266232520908) (lf 3408241)) (node (lf 7748434236364146507923) (lf 1564735) (lf 136905372803303) (lf 16644276252)) (node (lf 50031738740763) (lf 99135754527527676485877768) (lf 1153058410180837560) (lf 1884355)) (node (lf 10805780625) (lf 132506252353737) (lf 3490065) (lf 10805780625))) (node (node (lf 13356032135) (lf 1482805) (lf 140202699612375) (lf 3383707)) (node (lf 99516339658901) (lf 12819243169) (lf 139104396091597) (lf 17046945822)) (node (lf 85837127663781805736230924) (lf 1925327) (lf 9445872513900345131196) (lf 15772221512)) (node (lf 1368103) (lf 122610110881991) (lf 3506473) (lf 1368103))) (node (node (lf 110511187435657) (lf 466969) (lf 106390194929471084095471648) (lf 16644177936)) (node (lf 118207768879239) (lf 581699) (lf 1974385) (lf 1335403)) (node (lf 105014166282391) (lf 5436465223) (lf 141304359002353) (lf 15033262176)) (node (lf 1532079) (lf 136903762043081) (lf 3473719) (lf 1532079)))) (node (node (node (lf 1597573) (lf 4228259887) (lf 8389402717) (lf 3539285)) (node (lf 44531361898505) (lf 139100906021045) (lf 128108608413863) (lf 86871887822876)) (node (lf 119307280490633) (lf 127008023109831) (lf 1859795) (lf 16644472884)) (node (lf 10805829789) (lf 62128917192721) (lf 3187075) (lf 2031851))) (node (node (lf 13221666949) (lf 11216124826914795126800) (lf 1135030266232406172) (lf 3506545)) (node (lf 3556941843) (lf 17114325179) (lf 131957033582792) (lf 98966650126366)) (node (lf 102814874558611) (lf 8560262142083443769540) (lf 16980599003) (lf 16107724912)) (node (lf 319523) (lf 8855378520966094717072) (lf 3473689) (lf 319523))) (node (node (lf 4899020807) (lf 1387139475112755220) (lf 140202699579551) (lf 9663963152)) (node (lf 810733704834072708) (lf 12685025441) (lf 1135039063399415980) (lf 1597603)) (node (lf 6936696433977169445004) (lf 7315496973) (lf 9445872510601273245884) (lf 17047289928)) (node (lf 126455515504802) (lf 999917878962176150) (lf 3309867) (lf 126455515504802))) (node (node (lf 42333143965709) (lf 136901614280857) (lf 123710025212113) (lf 10200834072)) (node (lf 963857191810515078) (lf 1859779) (lf 111225898279994892218925104) (lf 2031651)) (node (lf 8191075032088930599054) (lf 14027448463) (lf 141304358969569) (lf 138553498501216)) (node (lf 3288703013) (lf 123709622395033) (lf 3211591) (lf 3288703013)))) (node (node (node (lf 1335443) (lf 11879702671) (lf 8389369885) (lf 3473761)) (node (lf 7674638256168252850316) (lf 16980091061) (lf 1044962122311188646) (lf 13087506460)) (node (lf 7969714099905612644488) (lf 8486430125394151096454) (lf 16712114357) (lf 13423370312)) (node (lf 123705863954577) (lf 123709085573265) (lf 3326211) (lf 16644964464))) (node (node (lf 4764917767) (lf 11879686289) (lf 123710025195735) (lf 3187075)) (node (lf 1677893637) (lf 140200551866527) (lf 1941739) (lf 14362591262)) (node (lf 837756402579759250) (lf 8560262142083443753096) (lf 2072701) (lf 16913031292)) (node (lf 1859747) (lf 14698602707) (lf 3490077) (lf 1859747))) (node (node (lf 4899086345) (lf 9002857885867424759956) (lf 9371954918371161129118) (lf 13087408144)) (node (lf 17044108140551) (lf 17248493729) (lf 132507192058063) (lf 1753251)) (node (lf 1302559) (lf 14027432077) (lf 1153061709118554302) (lf 1753195)) (node (lf 10920940896786177097736) (lf 1777753) (lf 3391797) (lf 10920940896786177097736))) (node (node (lf 95118293082253) (lf 12685107355) (lf 141302345474257) (lf 13087473688)) (node (lf 31338296188937) (lf 6778593349) (lf 132507057856721) (lf 2080803)) (node (lf 1318945) (lf 16040845519) (lf 17249067233) (lf 1925220)) (node (lf 7315234829) (lf 1117012018962432152) (lf 3424585) (lf 7315234829)))) (node (node (node (lf 1409359877) (lf 12819226767) (lf 139103322218701) (lf 3391845)) (node (lf 10403094675) (lf 139100905971885) (lf 62129454227529) (lf 10469802012)) (node (lf 7969822190145161560200) (lf 99135754527527676485877828) (lf 141303956185273) (lf 15033983072)) (node (lf 123705863938201) (lf 114912724066449) (lf 3482023) (lf 2081016))) (node (node (lf 11208302727) (lf 1080961229026328720) (lf 123710025162911) (lf 3441021)) (node (lf 86321931657363) (lf 12819341489) (lf 1941613) (lf 15771877406)) (node (lf 981886983952621714) (lf 1794253) (lf 1711436585126035516) (lf 123158724870216)) (node (lf 6778298373) (lf 186923151458324) (lf 3522847) (lf 6778298373))) (node (node (lf 110511187370119) (lf 1396149973103722518) (lf 70925010329681) (lf 9664495632)) (node (lf 2080563207) (lf 1153025970560958624) (lf 140203773452463) (lf 1335396)) (node (lf 86441664369572614550798358) (lf 14832738445) (lf 1148555359906676926) (lf 16913186940)) (node (lf 1433773) (lf 53332287234073) (lf 3522869) (lf 1433773))) (node (node (lf 1171471) (lf 9224227824150620029082) (lf 9445746397716005126304) (lf 10201366552)) (node (lf 84628054252196339615170568) (lf 1630279) (lf 9445818463007429755056) (lf 109963242962996)) (node (lf 18144022437905) (lf 53331750412361) (lf 141304224686305) (lf 2080868)) (node (lf 12684992677) (lf 14832853147) (lf 3195211) (lf 12684992677))))) (node (node (node (node (lf 1106053) (lf 15906218125) (lf 9224371956933029675162) (lf 3424597)) (node (lf 927837190414786694) (lf 12685107381) (lf 1603338648727093284) (lf 16644243480)) (node (lf 88520954929289) (lf 127008023060679) (lf 2056419) (lf 12080472116)) (node (lf 53328528777233) (lf 62128917192777) (lf 17249018081) (lf 2080998))) (node (node (lf 11074117765) (lf 7583703087) (lf 1008927827197264028) (lf 3441009)) (node (lf 1220629) (lf 4228341791) (lf 132506789404873) (lf 138548935098396)) (node (lf 87421711769747) (lf 99135754527527676485861384) (lf 1121530463204868280) (lf 1925187)) (node (lf 15100813465) (lf 123709085524113) (lf 3375385) (lf 15100813465))) (node (node (lf 7305658333200028598407) (lf 33538661720085) (lf 122610245099679) (lf 83572547584016)) (node (lf 99516071190661) (lf 17248542897) (lf 139104396091565) (lf 12080021539)) (node (lf 103914654638235) (lf 1794243) (lf 9445872513900345000124) (lf 131954818023496)) (node (lf 385063) (lf 122610110881943) (lf 3522857) (lf 385063))) (node (node (lf 900799099506311300) (lf 3825639449) (lf 106390194929471083827036192) (lf 138548129792016)) (node (lf 118208171532435) (lf 1614019) (lf 111225898279995991999184976) (lf 1925283)) (node (lf 105014032031895) (lf 14027448519) (lf 141304359002337) (lf 15772418144)) (node (lf 1925295) (lf 119311441666201) (lf 3506487) (lf 1925295)))) (node (node (node (lf 1204359) (lf 3288719375) (lf 6510321693) (lf 3318163)) (node (lf 82209907429036952849055752) (lf 139100906021021) (lf 131407143297191) (lf 10940022812)) (node (lf 119309428007061) (lf 118211393151111) (lf 1728691) (lf 138550545711156)) (node (lf 88521357598865) (lf 123709085573321) (lf 3195139) (lf 16913358972))) (node (node (lf 13221798021) (lf 11879702673) (lf 1826911) (lf 3539313)) (node (lf 29139004497941) (lf 12819226783) (lf 136355080093896) (lf 10603749406)) (node (lf 120407060603027) (lf 7969930299079227113608) (lf 16980598971) (lf 2031683)) (node (lf 1351843) (lf 8855446076609906966672) (lf 3490073) (lf 1351843))) (node (node (lf 1677795333) (lf 1387141674136010772) (lf 140202699514015) (lf 10939924496)) (node (lf 1237015) (lf 17248526513) (lf 1080994218401956012) (lf 13422362659)) (node (lf 8117414157133615939732) (lf 14027432133) (lf 141304358887647) (lf 15034138720)) (node (lf 3825606693) (lf 972895731106496662) (lf 3178801) (lf 3825606693))) (node (node (lf 9887797121270329483268) (lf 16711622809) (lf 141302345490653) (lf 10939990040)) (node (lf 1253401) (lf 1613893) (lf 132507192107185) (lf 2031779)) (node (lf 8191210140627843104918) (lf 14966972615) (lf 17249067257) (lf 17047486560)) (node (lf 4094042157) (lf 136904298930329) (lf 3227975) (lf 4094042157)))) (node (node (node (lf 1597587) (lf 16040468655) (lf 139103322218715) (lf 3490145)) (node (lf 7674638256168252850312) (lf 12684992669) (lf 1071984270166769830) (lf 109961632350236)) (node (lf 7969822190145161576596) (lf 8486466157489704943750) (lf 16980549813) (lf 1753155)) (node (lf 15100813471) (lf 132505178595473) (lf 3350935) (lf 138554572243056))) (node (node (lf 4765048839) (lf 16174686381) (lf 140202833862875) (lf 3219847)) (node (lf 3556974613) (lf 140200551768223) (lf 1958123) (lf 123155906297886)) (node (lf 981871590655615122) (lf 12175328519692063703106) (lf 1711438235534458972) (lf 2080835)) (node (lf 1351717) (lf 14430134419) (lf 3359007) (lf 1351717))) (node (node (lf 4899151881) (lf 9002839869819446395028) (lf 9371954918370892693662) (lf 109960827043856)) (node (lf 2080579607) (lf 1153025970829459632) (lf 140203907735759) (lf 15033172003)) (node (lf 52229017165847) (lf 14832738501) (lf 1153061709118423230) (lf 1925334)) (node (lf 10920940896786848202760) (lf 6510288969) (lf 3424565) (lf 10920940896786848202760))) (node (node (lf 112710479126669) (lf 12819325083) (lf 123709622460577) (lf 109961363914776)) (node (lf 84626873552489231146975240) (lf 4899512325) (lf 9445818464107210014896) (lf 2080931)) (node (lf 18144022470681) (lf 16040714383) (lf 141304224751857) (lf 16107044964)) (node (lf 11879686309) (lf 1117015867454455960) (lf 3457353) (lf 11879686309)))) (node (node (node (lf 9463472261) (lf 16040583343) (lf 123709890863261) (lf 3424613)) (node (lf 10403111059) (lf 139100905971869) (lf 7584161893) (lf 15436316700)) (node (lf 1269787) (lf 99135164195684672269221896) (lf 136904835801273) (lf 819267)) (node (lf 10805813393) (lf 132506252353741) (lf 3514795) (lf 17047715964))) (node (node (lf 13355786375) (lf 12550840499) (lf 140202833862863) (lf 3473789)) (node (lf 99516071190675) (lf 12819341473) (lf 68727060930661) (lf 131951999451166)) (node (lf 1286173) (lf 1925325) (lf 14020102025498287898684) (lf 13422592072)) (node (lf 99517413499013) (lf 186922882859028) (lf 3408169) (lf 99517413499013))) (node (node (lf 84122371432581) (lf 1515577) (lf 106390194929471084095537232) (lf 15436218384)) (node (lf 118207768879251) (lf 1153024871049330848) (lf 131407143362735) (lf 1884195)) (node (lf 86441664369572614550765582) (lf 15906480269) (lf 2105473) (lf 2080982)) (node (lf 1417379) (lf 123709622509769) (lf 3359031) (lf 1417379))) (node (node (lf 87420906365063) (lf 1548349) (lf 9445746397715736690848) (lf 15436283928)) (node (lf 84628054252200188107210760) (lf 43435608825863) (lf 2056437) (lf 14362771508)) (node (lf 53328528793625) (lf 62127843434569) (lf 17249050865) (lf 1925350)) (node (lf 11611185293) (lf 14967070931) (lf 3244363) (lf 11611185293))))) (node (node (node (node (lf 1204357) (lf 1433647) (lf 1810525) (lf 3473749)) (node (lf 927837191354318991) (lf 12685107357) (lf 13134568226422339960868) (lf 138548666662936)) (node (lf 88520954912905) (lf 118210990497927) (lf 2056403) (lf 15772057652)) (node (lf 53328528744465) (lf 53331750363153) (lf 17248952545) (lf 16108052592))) (node (node (lf 13221601413) (lf 7583703085) (lf 1135030266232520860) (lf 3457393)) (node (lf 29138736029715) (lf 4228243487) (lf 136904835915977) (lf 17046929436)) (node (lf 102815008792731) (lf 128107132035271) (lf 1153058409375531192) (lf 1925315)) (node (lf 15100813457) (lf 132506252353681) (lf 3408153) (lf 15100813457))) (node (node (lf 1122313) (lf 1387141674337476644) (lf 140202699579599) (lf 85771570872336)) (node (lf 99516339626117) (lf 12685090977) (lf 132507057627309) (lf 12080930868)) (node (lf 121506840682651) (lf 1925339) (lf 9445872513899808129212) (lf 16644636744)) (node (lf 319495) (lf 122609976533143) (lf 3162411) (lf 319495))) (node (node (lf 900803497552822404) (lf 12416622745) (lf 106390194929469984315408416) (lf 17046831120)) (node (lf 118208171532423) (lf 1630403) (lf 111225898279995991999184944) (lf 16107044899)) (node (lf 122606218076303) (lf 14966989007) (lf 17249067261) (lf 131956428636256)) (node (lf 1532067) (lf 136903762043033) (lf 3350935) (lf 1532067)))) (node (node (node (lf 1335431) (lf 11879702695) (lf 68725987057693) (lf 3408225)) (node (lf 6493974569610265067656) (lf 12685058221) (lf 1071984270166999238) (lf 98966515908636)) (node (lf 119309428007049) (lf 127008023044231) (lf 1126034062429536434) (lf 17047126068)) (node (lf 10805829785) (lf 132505178595529) (lf 3227907) (lf 2080875))) (node (node (lf 7231862348606289805445) (lf 16174686383) (lf 53332690034719) (lf 3252619)) (node (lf 1946361877) (lf 17114325167) (lf 136355549880520) (lf 13087522846)) (node (lf 102815008776339) (lf 8560262138234951729288) (lf 17114816731) (lf 2031811)) (node (lf 1368227) (lf 8855446076609906933904) (lf 3522841) (lf 1368227))) (node (node (lf 1677860873) (lf 6936804533563976614036) (lf 8265145767599913156766) (lf 98965710602256)) (node (lf 17044108140563) (lf 17248526497) (lf 1957999) (lf 13423108168)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 140203773386943) (lf 1753188)) (node (lf 3288637449) (lf 999917878962077846) (lf 3211569) (lf 3288637449))) (node (node (lf 86321394720901) (lf 136351858458776) (lf 123709890961617) (lf 98966247473176)) (node (lf 13745439023113) (lf 5167980613) (lf 132507192074449) (lf 16912449571)) (node (lf 8191210140627843104910) (lf 16040714439) (lf 141304358904033) (lf 1884260)) (node (lf 7315267629) (lf 136903761928345) (lf 3342663) (lf 7315267629)))) (node (node (node (lf 873787397950718084) (lf 12819226791) (lf 123709890977949) (lf 3514795)) (node (lf 7674638256168252833928) (lf 16980091053) (lf 1071983720075411622) (lf 14362574876)) (node (lf 7969822186296669536392) (lf 1646665) (lf 136905641238745) (lf 1753283)) (node (lf 88521223381137) (lf 123709085556937) (lf 3416479) (lf 17047617648))) (node (node (lf 9597689991) (lf 132503030833297) (lf 123710025162959) (lf 3391869)) (node (lf 3557007381) (lf 1144019321196232862) (lf 1925347) (lf 10604019742)) (node (lf 981886983952629915) (lf 1695949) (lf 1711438235534458940) (lf 2080963)) (node (lf 3557138469) (lf 14698569875) (lf 3408159) (lf 3557138469))) (node (node (lf 84122371432583) (lf 9002857884217955877012) (lf 1843297) (lf 14362476560)) (node (lf 1677910023) (lf 1153025970829459616) (lf 140203907735727) (lf 15033720928)) (node (lf 52231030448159) (lf 15906480325) (lf 9445881521099197104318) (lf 16107880560)) (node (lf 10920940896786848186376) (lf 6510288921) (lf 3473717) (lf 10920940896786848186376))) (node (node (lf 112710479093893) (lf 12550824091) (lf 9445746397716005191888) (lf 14362542104)) (node (lf 84628054144109948558278664) (lf 112713432342661) (lf 9445818464107209818288) (lf 12080144436)) (node (lf 18144022470673) (lf 8781650092566125265038) (lf 141304224751841) (lf 2031716)) (node (lf 12685025453) (lf 14967087323) (lf 3490121) (lf 12685025453)))) (node (node (node (lf 10000343173) (lf 16040452239) (lf 139103322218653) (lf 3457381)) (node (lf 12013756563) (lf 139100905906333) (lf 7047258185) (lf 15771861020)) (node (lf 32437673631771) (lf 99135754491495030974873608) (lf 1153058410180968664) (lf 1597540)) (node (lf 123705863938193) (lf 123709085556881) (lf 3547567) (lf 123705863938193))) (node (node (lf 11208417415) (lf 12148170899) (lf 123710025097375) (lf 3506557)) (node (lf 99516339626131) (lf 12819308721) (lf 68727060930637) (lf 16644292638)) (node (lf 33537050976269) (lf 1695939) (lf 139105067180253) (lf 15436677192)) (node (lf 98967590576290) (lf 186923151294484) (lf 3424553) (lf 98967590576290))) (node (node (lf 110510650499205) (lf 466997) (lf 106389051217826615441096736) (lf 15771762704)) (node (lf 87421443301511) (lf 1597507) (lf 8855513644349823500462) (lf 1884323)) (node (lf 88521357615255) (lf 8707854109071898083468) (lf 70926889525345) (lf 15033204832)) (node (lf 1532077) (lf 136904298930391) (lf 3408183) (lf 1532077))) (node (node (lf 96217938927759) (lf 68723570860085) (lf 9445746396616225063072) (lf 10201423896)) (node (lf 84628054252200188107194376) (lf 1468216364241534982) (lf 2007267) (lf 123157382692916)) (node (lf 53328528793617) (lf 62128917192783) (lf 17249050849) (lf 16108011632)) (node (lf 15906218149) (lf 14967070875) (lf 3293515) (lf 15906218149))))) (node (node (node (node (lf 1335429) (lf 3288719399) (lf 6510321755) (lf 3490133)) (node (lf 927837191354310790) (lf 16980091067) (lf 131407277777095) (lf 17046896664)) (node (lf 119307817394325) (lf 127007083520135) (lf 2056371) (lf 131953475846196)) (node (lf 88521357631641) (lf 62127843385361) (lf 3162371) (lf 2031723))) (node (node (lf 11074183301) (lf 7583703057) (lf 1135028616763637916) (lf 3482023)) (node (lf 1677893651) (lf 12819325087) (lf 136905372803273) (lf 10940039198)) (node (lf 120407194837147) (lf 128106595147913) (lf 17114833147) (lf 16107044931)) (node (lf 303139) (lf 8855446076609906966728) (lf 3424537) (lf 303139))) (node (node (lf 1677795335) (lf 1387141674337476628) (lf 122609976598687) (lf 86871082516496)) (node (lf 702645114753925252) (lf 17248526521) (lf 139104127393965) (lf 1335363)) (node (lf 121506840682645) (lf 1053962173398220994) (lf 9335178535360133824700) (lf 138551887888456)) (node (lf 95668720124038) (lf 999917878962176198) (lf 3244331) (lf 95668720124038))) (node (node (lf 24740957921293) (lf 16711622837) (lf 123710025212121) (lf 85772107743256)) (node (lf 711652314142883974) (lf 1728707) (lf 111225898279995991730552880) (lf 16107462768)) (node (lf 105014031999119) (lf 16040730831) (lf 141304358969585) (lf 16644833376)) (node (lf 1053944579064430754) (lf 136904298930377) (lf 3547567) (lf 1053944579064430754)))) (node (node (node (lf 1597575) (lf 12819243183) (lf 8389369933) (lf 3440993)) (node (lf 7674566190327676371080) (lf 12685058205) (lf 1071984270166999206) (lf 10469531676)) (node (lf 6789122479188201341064) (lf 7896134315035445444742) (lf 16980582645) (lf 13422362691)) (node (lf 10805829777) (lf 132506252353743) (lf 3252619) (lf 2081003))) (node (node (lf 4764803079) (lf 132503030849681) (lf 53332689936415) (lf 3449251)) (node (lf 29138736029701) (lf 17114325151) (lf 893035) (lf 109961766567966)) (node (lf 120407194820755) (lf 8560262142083443769480) (lf 17114816699) (lf 16912449603)) (node (lf 1466531) (lf 8855446076609772716176) (lf 3440925) (lf 1466531))) (node (node (lf 40133852274697) (lf 9002857885867424759972) (lf 9371954918371161194654) (lf 9664225296)) (node (lf 1677910035) (lf 12416589985) (lf 140203907735783) (lf 1753123)) (node (lf 8117414157133615890572) (lf 15906513101) (lf 1153061709118554334) (lf 1884374)) (node (lf 10920940896786848202788) (lf 999917328870719638) (lf 3326257) (lf 10920940896786848202788))) (node (node (lf 95117487743109) (lf 12819341499) (lf 123709890961569) (lf 10201096216)) (node (lf 31337759285257) (lf 55530505183301) (lf 132507192074417) (lf 16912769148)) (node (lf 8191210140627843072142) (lf 13893165199) (lf 17249067249) (lf 876644)) (node (lf 7315234853) (lf 1008925627905540248) (lf 3408201) (lf 7315234853)))) (node (node (node (lf 872488965) (lf 16040452263) (lf 139103053766813) (lf 3539297)) (node (lf 10134659219) (lf 16980091037) (lf 1908841) (lf 123155772080156)) (node (lf 7969822190145161576584) (lf 40136939708425) (lf 141303956185305) (lf 15033172035)) (node (lf 10805813401) (lf 132505178579145) (lf 3449251) (lf 16913465468))) (node (node (lf 10134560903) (lf 16174686353) (lf 140202833862871) (lf 3416479)) (node (lf 3556941829) (lf 12819341497) (lf 2056427) (lf 15436333086)) (node (lf 981886983818403986) (lf 1679555) (lf 1711438235534327868) (lf 14362935368)) (node (lf 6778429477) (lf 186923151458372) (lf 3440927) (lf 6778429477))) (node (node (lf 110510650499207) (lf 9002857885867424645268) (lf 53332690051153) (lf 123154966773776)) (node (lf 2080563219) (lf 1153025970829394080) (lf 140203773452495) (lf 819235)) (node (lf 86441664234464075638292494) (lf 15906611405) (lf 1153061708313116862) (lf 2031830)) (node (lf 10994736881380318609442) (lf 5973286937) (lf 3506485) (lf 10994736881380318609442))) (node (node (lf 918828892453707908) (lf 16845856923) (lf 9445746397716005191840) (lf 123155503644696)) (node (lf 84628054252200188107210772) (lf 112163408068740) (lf 9445818464106941382832) (lf 13087703092)) (node (lf 53328528793629) (lf 1712209) (lf 17249050873) (lf 16912449636)) (node (lf 15906250925) (lf 16846135515) (lf 3539273) (lf 15906250925)))) (node (node (node (lf 11074084997) (lf 8781505959783715618958) (lf 139103053652125) (lf 3539301)) (node (lf 14161240211) (lf 9298010295745849426076) (lf 7584161865) (lf 131951865233436)) (node (lf 50029859676187) (lf 99135754527523827993837576) (lf 1153058410180968632) (lf 1884227)) (node (lf 15100813469) (lf 132505178579089) (lf 3178765) (lf 15100813469))) (node (node (lf 13355901063) (lf 837768498751226002) (lf 140202833862815) (lf 3539325)) (node (lf 86321931657349) (lf 12819308705) (lf 68727060930605) (lf 138549069316126)) (node (lf 85837127663781805736280084) (lf 1794255) (lf 9445872513900345131228) (lf 13422649416)) (node (lf 94569074278532) (lf 1531274456746983444) (lf 3457321) (lf 94569074278532))) (node (node (lf 110511187370117) (lf 3825639449) (lf 106390194929471084095537184) (lf 131951059927056)) (node (lf 118208171548823) (lf 565315) (lf 9372026984762365821102) (lf 1925155)) (node (lf 122606352326811) (lf 1695823) (lf 141304359002361) (lf 15436873824)) (node (lf 1433763) (lf 123709622509721) (lf 3424567) (lf 1433763))) (node (node (lf 113810124972175) (lf 68723570810925) (lf 1603340847951945796) (lf 15771828248)) (node (lf 84122774184073) (lf 118211393167559) (lf 2007251) (lf 12080414772)) (node (lf 18143888220177) (lf 53331750395977) (lf 141303956250849) (lf 2031846)) (node (lf 12684992653) (lf 14698569883) (lf 3342667) (lf 12684992653))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e762d3862f0c1d 0x2cc20480f708be 0x140412b479f87aa 0x18e4299424d849a) (w 0x1264242861b0b2e 0x79a280c4bb05e2 0x18623d0c2a9055a 0x13ec2a246198c6e)) (q (w 0x2cc12345458a92 0xa3c13282508a93 0x1e9622283c68f47 0x168c2edc6410bb5) (w 0x1ea631b86348f4f 0x1eb629987ab8c1a 0x153a3d7c21d0105 0x37c1e447b18a0a))) (q (q (w 0x2ec06180148f67 0x10d417f83cc8f6b 0x1ee63d486208f6f 0x91a3ddc4e30a66) (w 0x144c3cb47bd8156 0x160c3b447bf8a22 0xaac0f347c18aee 0xfac39c42a7854e)) (q (w 0xfa43a247c387da 0x19da1f4c7c30ece 0xfa4341867307ce 0x149c2b2854287d3) (w 0x174c31785ae8f87 0x15ac2bb879a8b5f 0x1f1e29385428f8b 0x1f2614885130f85)))) (q (q (q (w 0x11da3e5c50f0a39 0xacc0f347cd8ae2 0x1f462af851c8f9f 0x1ce43b48767094a) (w 0x174a3e9c75f0ed6 0xabc2a945d38c5e 0x1e623ebc4490fab 0x1f143cb87d98aca)) (q (w 0x1f7631b86008fb7 0x185430947df8c1a 0x1f8618183ca8c27 0x180a3f1c50f0a41) (w 0x10e41e446038c5e 0x1f9e29385408fcb 0x11243f4c3050799 0x1fb625385248fd7))) (q (q (w 0x1fbe288850f0e15 0x18822d8c59b0b61 0x182c2fe47f18c6e 0x17260eb83330b92) (w 0x17f6289850f0e11 0x150a305c3050029 0x1fd628987f38522 0x1fde14d85130a85)) (q (w 0x1eca3fcc52b03cd 0xd2c19747b38892 0x7cc0f3434b865a 0x1ff631b85d08ff7) (w 0x1ffe375872d0029 0x1512400c4ff0a85 0x175a401c41f0982 0x924402c6070c2a))))) (q (q (q (q (w 0xfb43ab48078776 0xf9439b480987c6 0x1192404c8090e8a 0x181a405c3bf0fbe) (w 0x157c28f480d8c2a 0x20460d186fc901f 0x79a305c2e50c15 0x14a4201481383ee)) (q (w 0x205e20c8474902b 0xd1a40cc417068d 0x11f41b583f506a6 0x4ac201481b88f6) (w 0x36c00a412b876a 0x30408c43b581c2 0x1ab400a481d832e 0x10340a046ad8d4e))) (q (q (w 0x65c14b82da903f 0x174e2e986389043 0xa04411c537048e 0x14da412c0ab081a) (w 0x15dc3ac45d38ba6 0x20a60c18460904f 0x1d6a030c061022d 0x9ac292882b8ad6)) (q (w 0xf4424483030cea 0xf4c3a3482d87aa 0x20c61e98672905f 0x20b41e9856b0e91) (w 0x149413588309067 0x12241ea882d1066 0x18dc2dd482d87a2 0x2fc08c48338ba2)))) (q (q (q (w 0x20de31785f0906b 0x20ee19088398c1e 0x149c2a7483d88c6 0x177e31785de907f) (w 0x79a420c0510c85 0x18bc2de48438532 0xa2442145bd8c46 0x188e3d585368513)) (q (w 0x18dc2f7484388ca 0xa740f348458c02 0x107c40c428b8516 0x20660db8482853b) (w 0xeda2c8c5930b21 0x1a1a2c9c5950c02 0x6dc0e748478ad6 0x1402425c49b1093))) (q (q (w 0x2d41dc484d836e 0x131c0f3484f8816 0x150c294852b068e 0xa7614e828b0a8a) (w 0x131e28882670a3d 0x120a3d5c7ab08c9 0x71a428c1b7093a 0x8540e34853841a)) (q (w 0x13ec42bc55110ab 0x216e02081ad10b3 0xf0442ec8550aad 0x19d242dc85b0a3a) (w 0x71c10a85570782 0x122c3438041035a 0x217e42384890a3a 0x104430c1ad038d)))))) (q (q (q (q (q (w 0x217a432c21510c7 0x122c02081ad10b2 0x215a423c687108e 0x62434a48578a4e) (w 0x6b40e3820d05ae 0x175c123827b0502 0x96c1dc86070b36 0x1bea42cc4090166)) (q (w 0xf04226885904ce 0x13ec296851d0a3e 0x11541b588650aa2 0x20b424584890082) (w 0xe0c2324859908e 0x6b442c885c90bf 0x117a42cc48b0082 0xf042a746238c46))) (q (q (w 0xf0427d851c90bb 0x79a1e0c5570aa2 0x1ea42d248658a5e 0x21a630a85f490cf) (w 0x16742d6486b8b82 0xa9a436c0fd0b5b 0x62416d82d90526 0x21c617883b690df)) (q (w 0x18e2439c0ad0d19 0x163400048758c06 0x6dc3bc458d8b1e 0x1d2417887788b1f) (w 0x166c30383b890ef 0x163c12486078bae 0xc6a2c7c2630166 0x163a43cc3bf108a)))) (q (q (q (w 0x211c42c8409105a 0x21ee0db874c8b1f 0xb5a43ec19b0d25 0x1c3243fc215041a) (w 0x127418f4881898e 0xc7c2c985ee9107 0xbc4029849d110b 0x147c288870c910f)) (q (w 0x222e13d85369113 0x223639d84bb0e85 0x2202447c2670e19 0x163e24488590b1e) (w 0x220a42cc04d01f5 0xbc437f488380a6 0x14c34948918df2 0x170e2ce85c29127))) (q (q (w 0x22561c1849f0641 0x225e059825f0491 0x11922cec59d0bb1 0xe0c18c48999072) (w 0x171e2e381d69137 0x227629988750771 0xcca44fc49d0ee5 0xa0c0f345fb8bf6)) (q (w 0x189631386249143 0x119427486118c22 0x119441c83189147 0x22961c182f10932) (w 0x15ac3a488870ef1 0x1024181882d05f2 0xc62443c8470b1e 0x1472453c2f10932))))) (q (q (q (q (w 0x2176287852710ba 0x216a454c7490e8e 0x13da455c041035a 0xc62429c1ad10a6) (w 0x183c2cb85f1093a 0x21fa2cbc2f108ca 0x604352829d052e 0xa763c781ad02e2)) (q (w 0x165c3ca837710a5 0x1de4287829d114a 0x1f1445488ab0f36 0x165e02082f905ca) (w 0x1fdc2f8c50704a9 0x2cc0d9870d0536 0x170407e81d10146 0x17d42cc859b0b52))) (q (q (w 0x14c24e831f0be6 0xbc428f829d04b6 0x1e6c3bc86a50a1e 0x12240e082f905ca) (w 0x216c2058405105a 0x122402081ad1152 0xa7618483030916 0x122c24485970f8a)) (q (w 0x165e1848303105a 0x18041df80b3111d 0x127418f85ef0b2a 0x147c3bc82f100a6) (w 0x122417c850f10ba 0x16562ad882d0916 0xa742ca885b0f35 0x6b42cb855b1152)))) (q (q (q (w 0xc0c24584890082 0x174431b85a4853b 0x165e30c85ee8b2b 0x9422ccc6190b75) (w 0x2cc12441f983f2 0x174631385f28b37 0x2cc43945f38b52 0x180604e823e8beb)) (q (w 0x18de1c183890ca5 0xa72416c06d029d 0x169214ec847110e 0x161c00048478fba) (w 0xa3c35145878b12 0x16fe31385be8b13 0xa743ac48538b52 0x217625b886490b7))) (q (q (w 0x21961dc884701ed 0x166a439c8470771 0x20ac2c74887834e 0x3ea2c7c29d10b6) (w 0x15dc2c7485b81aa 0x169e31785a6911f 0x1d6a452c5270aa1 0x163c44781ad10ae)) (q (w 0xa762458041053a 0x163e0db849d03a1 0x1aba42bc5f301f5 0x21ac2c7488f80a6) (w 0x185a454c0531106 0x9ac14e486d90da 0x148c1f288269157 0x209e14e84891156))))))) (q (q (q (q (q (q (w 0x13da455c26b0a3d 0x15dc45548ad8ae6 0x1d62455c29d0912 0x22ac413851d07ca) (w 0x1d62413c29d0912 0x1492413c8270a1e 0x209c1f288ab84d6 0x209e3e2829d0912)) (q (w 0x22be14080b51045 0x1e52458c09902d1 0x1de43a48581109a 0x1d6c18184090ab6) (w 0x12ec299484d904e 0x22d61f6830e9167 0x148a426c56b1099 0x1c3245bc2690a22))) (q (q (w 0x12241f288b70ad6 0x2282426c84d053a 0x21343ad48a1851a 0x1574280484d8ad6) (w 0x1d243bc8795036e 0x22e61f684090e1a 0x13ec1b588b50a39 0xb941e085510aae)) (q (w 0x147c28888b8916b 0xc3c1b184f704d6 0x22ac17283e507da 0x8340208215116a) (w 0x122c14e884d10c6 0x22aa14ec8270912 0x22d2413c76b07d6 0x1040d6882710aa)))) (q (q (q (w 0x21361f3874a904f 0x13ec1b5851d061e 0x8541e085510aae 0x10417281ad038e) (w 0xf0614e848b0912 0x22a242ac3030eb5 0xbe43bc82f107ae 0x1a1c44088550e92)) (q (w 0xa7441383c10382 0x222242ac4890916 0x1a1c42a825b04be 0x122c14e88270782) (w 0x160c3b543c18912 0x22ba244c3c1053a 0x15ac244448b8822 0x176412443c18782))) (q (q (w 0x13ca244c63f0bce 0x6fa2ecc4f7069e 0x8ac450482783e6 0x1e8242ac2d905aa) (w 0x218e16a82db0462 0xf742904881851e 0x22a60f9824e9113 0x22ae0fb85410a0e)) (q (w 0x1722457c4110771 0x53a08ec11d023e 0x7d411c411f80e2 0x8e616c82d50426) (w 0x2222422c8450645 0x22e628888b58b06 0xf1a45dc435078d 0x93245ec3b10862))))) (q (q (q (q (w 0x194a45fc2db03e6 0x2282460c053009a 0x79a461c2910f16 0x154a142c2850526) (w 0x6fc12748c5887e 0x3d2463c1dd0476 0x165c18f40f58be6 0x232e25285229193)) (q (w 0x94a466c039022d 0x233e0618119003e 0x92a468c22d05b1 0x19b2125c0b50502) (w 0xe5423e48d384ba 0x18bc30d48d58832 0x18be25c85408c37 0xb5416d8233054d))) (q (q (w 0x236621c847a91af 0x236e1c7843508f5 0x2376218841508ed 0x1c3241ac05f1069) (w 0x97437f48df84ba 0x144412e870091c3 0x160c12d83eb0a42 0x1bea471c2610cf6)) (q (w 0x23962a78487078e 0x2394473c4370df5 0x13ec292825d11be 0x160c290851109fe) (w 0x92a46fc25b07d6 0x20141de424b8baa 0x1876313861c91cb 0x189e08b801d0225)))) (q (q (q (w 0x15fc474c4a10a49 0x237e46f88e291d7 0x2284153820d05b1 0x8c4153420d851a) (w 0x87a471c2d505b6 0x834153822b00fa 0x836471828d1142 0x6cc283862f0909)) (q (w 0xb6a317c25704a2 0xd5c23784cb03ee 0x19d2476c5410a86 0x234c2c185111112) (w 0x23be130825b11be 0x932478c12504f1 0x1a0a479c01d003e 0x1dd247ac8ef04c2))) (q (q (w 0xf40e348f785e2 0x83c3fd41c7842a 0x30445786a0842b 0xec24847fb8146) (w 0xb6c0f9825691f3 0x8ec10a41f3851a 0x95e16d825104ae 0x13a247dc3df0ead)) (q (w 0x1a823dcc5330f72 0x23bc3cc48fd8822 0x126c3ba48ff8ae2 0x240e28185509203) (w 0xed43ab4905892a 0x46408b80c30e5a 0x209c12643b58346 0x241e1c38322904f)))))) (q (q (q (q (q (w 0x23bc12d88fb0769 0x155c10982d8876b 0x68c3cc84370f42 0x4da484c8a1051a) (w 0x11dc0b6855507ee 0x84c1088799087e 0x242407482a705b2 0xa3c01b81a3000a)) (q (w 0x3a6450828d0506 0x1e8416c82130aa1 0x8f412984fb0f32 0x22840748015037e) (w 0x3fc39681a3051a 0x23cc41340e9806e 0x3fc0d180e905b6 0x3fe1a7847c81d3))) (q (q (w 0x4720b6c5910001 0x5d409f814100ce 0x1e2412d80e880cf 0x3a61da88ef11fe) (w 0x1d5c08ec4370799 0x44c3da803b0f32 0x1cb40d1825b01d2 0x23bc47d83b511de)) (q (w 0x846028832281d3 0x5ba1dac5710f31 0x1ec049455580fa 0x7e60fc82528b23) (w 0x1392396c4370791 0x1a0231ac6350fe2 0x15423dac643044e 0x89c3c947f190ba)))) (q (q (q (w 0x89c32948278cc6 0xa9c16c48ef8e86 0x3a447a48fb8326 0x2c00180c681d3) (w 0x3a446f86ea91eb 0x23fc130866a91ff 0x84c42e40e981d2 0xa5414381e691ff)) (q (w 0x22be05a88ae850f 0xa7e0ec81e1053d 0x16e2484c4cd0929 0x97438445b98bce) (w 0x242e243854e8bcf 0x179e07488df0bcd 0x1fb246fc2630d05 0x98433647ed87ce))) (q (q (w 0x3a612e80e90bce 0x155c2a984d510b9 0xb6a3e7c7cf0bcf 0x154a486c28d0466) (w 0xac642e81e70562 0x95c28384b10a81 0x95e14882d504a2 0x243e3a382f10eed)) (q (w 0x244601181fb037d 0x244e27d82ad0aa5 0x71a3d7c3730f5d 0x6ac48841c7835a) (w 0x7260d681c89223 0xc4a11fc1af047d 0x12cc26e431385ca 0xc46172831089bb))))) (q (q (q (q (w 0xbda187c2e5061d 0xf6c3db42f785c6 0x137e25984de8f6f 0x1322265c4b10995) (w 0x6ac0df44c98962 0x6f60d581bc837f 0x852300c2750c01 0x15fc3f642158356)) (q (w 0x1e8e06087a28fdb 0x152217ec2e105f9 0x3943f5454984be 0x2076132881c8fd7) (w 0x206a455c2991155 0x794463481b85c6 0x231e0c788e283cb 0x23b2106c18f0419))) (q (q (w 0x144c31748e38afa 0x62c580008c5f 0xcca0ebc5c503ad 0x17fc199458b8bf2) (w 0x16ce32085b28667 0x16aa2d0c6150b41 0x18c40eb45ab8c2a 0x6319800083af)) (q (w 0x17aa2c5c6330b15 0x17942e745c58c5a 0x179639280148b9f 0x5219ec33d0029) (w 0xb8c00a42e785ce 0xb7616e801485c7 0x52172c2e50029 0xcdc00a42e985d2)))) (q (q (q (w 0xd0e1a18014866f 0x522f5c71d0029 0x1cc400a45f98e22 0x185639a80148bff) (w 0x52316c7290029 0x1c8400a46318e2a 0x190633880148c67 0x52338c7190029)) (q (w 0x194400a46f78dee 0x5634880148ca3 0xd1a009c013068d 0x241a346918d92) (w 0x3e00783468013 0x17921a3c6e30d21 0x6bc30045e58dc6 0xb7636382dc8c03))) (q (q (w 0x17aa174c1b105d1 0x1b342fc45eb8db2 0x17fe37785fe8bf3 0x18b230ac6f30c29) (w 0x1b44318462d8dce 0x18ce36e86328c63 0x19c2320c66b0c81 0x1b1437b46718daa)) (q (w 0x192e32586508d23 0x22aa00ac68b0029 0x6dc12446518a26 0x1b660db84848d93) (w 0x2400780130ffd 0x167412246e38f12 0x6dc25d85350c7e 0x132c10085428a6b)))))))) (q (q (q (q (q (q (q (w 0x16f427446f78a7e 0x16f6026838903aa 0x154c2ab81f511fd 0x112415782d905aa) (w 0x16f611385bc8e23 0x1c562ea861d0901 0x217a38cc2ad05b1 0x864046471d87b2)) (q (w 0x9c1274721841e 0x7960f2823b0e4b 0xb54328820f03ce 0x53a12bc25705b6) (w 0x18d429946519222 0x120231ac557099a 0x2b41df47298c32 0x1cd61c183228e63))) (q (q (w 0x217e487874700a6 0x22ae20580ad1015 0xefa476c2f10e69 0x23fe07e8847908e) (w 0xc8a48ac40b015a 0x7f426548999132 0x7dc3fc491786ae 0x154a3fcc5450a86)) (q (w 0x144c12b49198a4e 0x7f40df42578522 0x141c1278251004e 0x942013c5450a86) (w 0x79a0f2c23b03ca 0xcca48dc2310456 0xf2a48ec37d0702 0x10b422f491f8a0a)))) (q (q (q (w 0x23c611d88f09243 0x73a491c3570845 0x282492c1a9034e 0x48c11e83b301c6) (w 0x246c33040bd817a 0xee2493c6eb0f12 0x24a61ea840b015a 0x2c405380d502d9)) (q (w 0x3da495c0fd01f6 0x5b2496c0cf014e 0x24b4495804b008e 0x101e20389209257) (w 0x33605380cd01ed 0x1af2490c3570995 0x5c40bd82d7055e 0x24be22086e2925b))) (q (q (w 0x24c6452891906e2 0x8f420b81390291 0x93412a86a1057e 0x24ce28980a3015a) (w 0x219249ac7dd0771 0x1af4499893781a6 0x7dc4968931055e 0x132c0ee81fd0406)) (q (w 0x1f9c2a18357080a 0x1f643ab87990a4e 0x1f661ea851309c2 0x159422482af1231) (w 0x24ce06980fa925b 0x24c449cc3570a85 0x1e92498c5270fce 0x110c371493b85fe))))) (q (q (q (q (w 0xa443ec4443888e 0x14c17883228fb3 0x240078614927b 0x17404a493f8f1e) (w 0x15c2c8494180da 0x250e15782d68b23 0x3ea476c05311d9 0x1b5a068c04701a2)) (q (w 0x3ea4a2c1a70902 0x12ec23f494780a6 0x252616f871b0e5e 0x1ca24a5c40908c9) (w 0x6cc240494d8976 0x1dd448080a304aa 0xabc2ac85070772 0x138c21584cd0f32))) (q (q (w 0x1af41ea890108b6 0x180c350828f02f6 0x18ec31286390c36 0x604299863d0c26) (w 0x15743ba84090976 0x1ffa30dc7d90f2e 0x15622c8c9410b22 0x133427d8799055e)) (q (w 0xe64271861b0886 0x884480859106ee 0x2f40b882270cc2 0x1d5c350817b0d7a) (w 0x604299863b0c4a 0x15743ba84090976 0x1d12271c7d90f2e 0x18e441b84e311da)))) (q (q (q (w 0x1dd425d89010a66 0x1e5c20483d50aba 0x2f42c844e38fb2 0x24ac48e84070d7a) (w 0x1d1449486a10336 0xddc1c185ad0c06 0x14cc232863f0c72 0x157439587870dd2)) (q (w 0xf5411386610442 0x138c3d687970812 0x1dd425d87570812 0x138e3ec87970aba) (w 0xddc1c185910e89 0x1eb62ae88b28c37 0x1e6429782a911e1 0x13a430d88b3924e))) (q (q (w 0x2f43d6863b0c4a 0x1a8435e8661051e 0x5c40c0817b030a 0x1e5a30dc55d0976) (w 0x22cc2c846258f5a 0x66c14786bd017a 0x24ac48e40bd8cc2 0x2f42d683d5080e)) (q (w 0x180c30989290d42 0x189431f86390c7a 0xddc1c183890e8a 0x1ba41ea861b1146) (w 0x12ec3ab872b0f0e 0x1ffa05ec7970aba 0x2f22c8c0e301ca 0x138c3ec87751202)))))) (q (q (q (q (q (w 0x2f63ec87970812 0x1f9a271c2df076d 0x6244a1461b8aca 0x1f662b789428c4b) (w 0x75e11481d70b95 0x20fa2e5c303078d 0xb7c44148a38ac2 0x173c19948b385c2)) (q (w 0x81c12c45cf8452 0x69c0e842078412 0x7ac29d48ed8352 0x1f660c787d883d7) (w 0x3f2478c4cf09e9 0x1622025c04b0162 0x112435f45898522 0x133c27b491d8f36))) (q (q (w 0x24a602981d0924f 0xa4412a85070a85 0x82c0ad492b8a26 0x12e429f42098412) (w 0x130c0df420b8a4e 0x11e023885a9283 0x24009800f0bd5 0x7ae0f681ea90b7)) (q (w 0x230e14886ef1185 0x1d224a1c4cf0925 0x1f524a7c7470f86 0x1f563cd86bf123a) (w 0x144c14c84c30fcd 0x134418483748533 0xdd6223807f0726 0x111e28985610f8d)))) (q (q (q (w 0xb5a3e3c01305c9 0xabc0c485e70466 0x17142fd49518ade 0x135414445c585fa) (w 0xa262238561107e 0x4c004800f0c61 0x20e419144478ea6 0x1424246483988c6)) (q (w 0x128c18184cf079e 0x71c281855892a7 0x133c4a18953091a 0x20ec23249538606) (w 0xf3417c88849077 0xfce3a283f305e2 0x221620f84170dc5 0x215a4aac52b0a8d))) (q (q (w 0xdfc2e7485781a6 0x7ac1038465070a 0x169c3d485db0c1e 0x10bc07d85a50b46) (w 0x7ae1ec80d3085a 0x155c103c4cf0efd 0x7ac35e85cf855e 0x1d14029872b0f0e)) (q (w 0x7ae21587910ade 0x116407d85f31279 0x10241f981eb0196 0x12741ec845501d6) (w 0x1e643a280530eea 0x1e842f341eb8856 0x23c43bf43f38ade 0x119429983770972))))) (q (q (q (q (w 0x16942d387a90c1e 0xbbc2e245db81f6 0x74c1918321038a 0x3ec2d485bf0ba2) (w 0xf64069842d085e 0x176a177c053093a 0x34c177845908ae 0x81c2ab82af0d7a)) (q (w 0xf64395878703d6 0x15bc3a280530eea 0x1d5c21583f30466 0x1e4437587890f32) (w 0xa643cb41eb817a 0x1bac21583f303d6 0x1e443cc856f0f12 0x174419141eb817a))) (q (q (w 0x7a424042ef8b52 0x162a0f4c61903da 0xa8c2e681590242 0xdfc0f481d70452) (w 0x82422e838506f2 0x168c2d385b30c1e 0xf6406980fb0b4a 0x1af422485ce8243)) (q (w 0x1e1c37484090242 0x14c3ba849d0e56 0x4863c8856f0e8a 0x8cc11687a10fe1) (w 0xc2424a41d78ade 0x1314281852d0dc6 0x1e2437583f30a9e 0xbc418f41e98ade)))) (q (q (q (w 0x13143d0890505f2 0x7a422084450dc6 0x7041bb877f09ea 0x174430781d308ba) (w 0x15bc2d485a70b7e 0x1e2424e820703ae 0xabc2ab41e98dd6 0x3ec06986bd0892)) (q (w 0x484103840903d2 0x1d14029877507b2 0x24c2090c7910ade 0x1efc14882990f42) (w 0x15bc0f581210f2e 0x1d5c3c486eb0f32 0x254a090c0bd0f22 0xb5a0f4c77f0946))) (q (q (w 0x1e420f5c237031e 0x133c2ec41e983d2 0x15bc26781d70946 0x110422286e30efe) (w 0x1e24375879903d2 0x48405e87910eae 0x7a620487968243 0x1b8a0f6c40908bd)) (q (w 0x1e62103c38d072e 0x198411b828f0fb2 0x5ec0c286a10d7a 0x2f43c881210302) (w 0x20fc10d82b0817b 0x39a090c2991232 0x1632104c3c7007e 0x12e06880cd0096))))))) (q (q (q (q (q (q (w 0x133c2a78503091d 0x1232066c4a10ace 0x133c14e854f0a06 0x3362b384a1019a) (w 0x34607d87a704b1 0x1dec36e81210d6d 0x120a090c0cd0f02 0x8a60d388ed0b32)) (q (w 0x10141bfc5930b49 0x1b74069828901f6 0x33409087810ef6 0x4c49f41218ace) (w 0x112435742898f1e 0x112435544578e92 0x16ac07944598e66 0x162e2af87e681e7))) (q (q (w 0x3ea2d1c49f113d 0x24622d9c1d310a6 0x10142c945cd8abe 0x13a22e7c5270a86) (w 0x2b449b45db8976 0x215410d88a08be7 0x8360c788c7041a 0x147c3d3c4a10e79)) (q (w 0x1f9e28882670b02 0x8b40f347f1817a 0x624352422d8466 0x153c3c74853855e) (w 0x6ac127489f896e 0x102409048c7835e 0x34c07d85a50b26 0x128429083d10d6e)))) (q (q (q (w 0x144413385810a3e 0xb4c16d88530f06 0x147c2508915045a 0x231c2c0852107a2) (w 0x227a090c51104ce 0x794090489f8966 0x160444f82670a22 0x1a2c1f986a48243)) (q (w 0x2454090828f051a 0x14841e8805305e2 0x160444f82670a22 0x160428f84a10eda) (w 0x2f43f8851104ce 0x1fc620487808243 0x34c07d85a50b26 0xa643d048ed8d6e))) (q (q (w 0x214c47687830533 0x245411682d305b6 0x150422488ec90a7 0x214c25b84b10f1e) (w 0x94a429c1e5118e 0xa3c34d48ed8a0e 0x14c178891510a6 0x14841e887a70eda)) (q (w 0x99c2c0851f0942 0x48609080bd0a22 0x2262429c147018d 0xf64029840910ee) (w 0x1e543a4849f0706 0x23c62ad87c50ad6 0x22843d084d90aad 0x102c2f94905851a))))) (q (q (q (q (w 0x223c431819b1126 0x18d22f9c8c1041a 0x8842ae888d0812 0x1d0c2e682d30e8e) (w 0x1014204894e8c6b 0x23bc056887c911f 0x9340f981b303aa 0x16fc44789370146)) (q (w 0x1abc06980fb0b52 0x17cc31a87a1055e 0x125c3668749120a 0x227c29083d10952) (w 0x144413388f10a3e 0x141c45481e683e7 0x155c2a982d309b2 0x10bc2e24635920a))) (q (q (w 0x215c42f45c5885a 0x10243e486bf0f26 0xbe41e74857880a 0x3ec18f850b0196) (w 0x28c2d285ef04a2 0x217e17888ff0b26 0xc8422e82ed0b89 0x7142e8860f0646)) (q (w 0x3ec06885a90b4e 0x1dcc35a838301a6 0x215c42f876f0e36 0x231c31a82a1055e) (w 0x7cc029849703ca 0x12a444f852107a2 0x23c413385110a3e 0x94a068c0bd0242)))) (q (q (q (w 0x6bc00381ab018e 0x34414789050022 0x147c254889f01d6 0x2f4288826711e2) (w 0x18bc3cd40d18242 0x164c07e84090146 0x17bc14785ad0c32 0x245419186a50bee)) (q (w 0x1e543bc88770706 0x125c0f9805301a2 0x23c4290851f07a2 0x48405e82670a22) (w 0x7ce3ce846281a3 0xf6402982f11071 0x1d243bc849f0706 0x17162ad856b0f2a))) (q (q (w 0x218c0cd89230c35 0x15743298747129e 0x183c22e845f0712 0x17cc44780fb0b4e) (w 0x1d243a086cd08aa 0x157420486228b4f 0x169c13d82910e8e 0x1d2422b844101a6)) (q (w 0x3ea2d3c42b0e86 0x1aec069885706fe 0x1dcc3ca82f10892 0x24cc35a437f80a6) (w 0x21dc30b84490b5a 0x10ac41c846305e2 0x9c069891c88c7 0x16b42c980fb080a)))))) (q (q (q (q (q (w 0xbc449e85f70bde 0xd5c42d45f380a6 0x1104222861b0f92 0x17cc3b887790eee) (w 0xa4448789148be7 0x118c2ae85f30b12 0x169c029837f0706 0x148428f83d1092e)) (q (w 0x10ac13385110b8a 0x34605e812101a2 0x932090c4090b25 0x17bc49e437f851e) (w 0xe0c1ec88770b26 0x1d243bc8409093e 0x15ac2c087c50f2a 0x22043234463817a))) (q (q (w 0x1ae435386c10d12 0x19943c7820c8b13 0xa3c46345a78e22 0x169c2c445c58d16) (w 0x61423182670b8a 0x3440b8818102f6 0x1f1a068c0bd0a22 0x18b2182c2ff060a)) (q (w 0x118e3c28013001e 0x1626274861108c1 0x169e1cc82f50661 0xf322e2c1270291) (w 0xbdc19645f38606 0x85c43046238696 0x169a317c491091a 0x1f7c1df45a780ba)))) (q (q (q (w 0xcbc01083288c6b 0x1a9e17b83288ccb 0x137235dc72504a1 0x246441f821b8436) (w 0x1c9649c858a8d83 0xcaa104c2090791 0xe6602e82f50732 0xcaa3b7c3b305cd)) (q (w 0xddc23047c785ee 0x15ac252878288c3 0x144413385210a46 0x34605e80d107c2) (w 0x2423efc073029d 0x1472117c22f00fa 0x3ac1f748398ace 0x2f242bc0d108aa))) (q (q (w 0x12843a7485f898e 0x2f4068858110be 0x1406204850090ef 0x21f6068882b0179) (w 0x2f442b84a50e9d 0x148443e885f01a2 0x2f4133851110fa 0x215e49b86b0817b)) (q (w 0xf1a42fc5ed05f9 0x128c246487d8882 0xf042474881899e 0xdb418843c1891a) (w 0xc3a449c487111f 0xc3e01f836b078a 0xb5a454c09b0271 0x1e840f385570426))))) (q (q (q (q (w 0x1482477c52f096e 0xce421248f187ca 0x6c03b44258852 0x11ea214c0910126) (w 0x15d43f149058716 0x24762b485208fc7 0x462189c36b0625 0x22fa491c05f0186)) (q (w 0x22fe2b887a1051a 0x45c064800b00c5 0x75a49cc6270226 0x224c2a7493f899e) (w 0x254e01d8310929f 0x148247cc03911f1 0x13ac30d49578ad6 0x229426a828705a6))) (q (q (w 0x256e2b288a492b3 0x14824aec05b0231 0x13724afc50f0aee 0x153c4b0c36d090e) (w 0x13fc27d83c71226 0x258e02c82e69227 0xf2c1e4836b0621 0x184423249658766)) (q (w 0x1e8416a44e789ce 0x38408b4611921a 0xdc08c496780aa 0xb3412649698226) (w 0x25ae010802b0232 0x5ba3d5c7ab0a75 0xa7424740838106 0x16c087429d891a)))) (q (q (q (w 0xf540f6496d817e 0x256614c895883db 0xb6a398c2f10e61 0xa124b7c19b1236) (w 0xabc16a85570426 0x232a4b8c86f0312 0x3bc40548cb87c2 0x15ac2a940ef9132)) (q (w 0x226602789069017 0x1cc227cc3a109f1 0xe8423d473187ae 0x8524bac3db12e7) (w 0x25de16d82d504e6 0x1c3c38b80531229 0x5cc1e883e107ba 0x26c34786ab0792))) (q (q (w 0x100416f812b025e 0x4ae1fc83fd07fe 0x18142e888b30e35 0x1c3c05983bb025f) (w 0x22ce16f83d107c2 0xa0438b87c108ed 0x167407b85490302 0xb7c1dd86090b5a)) (q (w 0x160c23b49798156 0x1c5c1ea897892f7 0x574093868f12f6 0x22cc1e480cb01ce) (w 0xffc135866f0256 0x4ae12d83f907fa 0x4ac4bcc2670de9 0x1744441871a8257))))))))) (q (q (q (q (q (q (q (q (w 0x34c0bd80fb0b52 0xb7c17081270d56 0x14c1ee871707a2 0xf9433783e10e1e) (w 0x24560c089148b53 0x19bc02985a90d1e 0xf741f2870f0e2e 0x16a616f83d107c2)) (q (w 0xf54423c84701ed 0x25f605681810816 0x224a4bfc1a312f5 0x14942a78913094e) (w 0xf1c399856b12ae 0xff41ff84010b52 0x255c39943ff8256 0x1bd4337851107ca))) (q (q (w 0x4ac1ff825d04c2 0xffe2d680f68257 0x1bd2200c40909c5 0x1526133827b0a92) (w 0x1cca2d4c0b30775 0xfac4bf49138ad6 0x4ae095871292ff 0x5ba402c805048d)) (q (w 0x11d24c0c557043a 0x1caa4c1c3a107b6 0xe9423c412b8256 0x261e267854e930b) (w 0x2626009800905b9 0x6dc38d498b871e 0x1c4c3db870e931b 0x263e0c681128f6f)))) (q (q (q (w 0x9324c5c39b1315 0x1994353497792ee 0xe841ed84c10d4f 0xb7c40c44f989f2) (w 0x181430e871b1033 0x264624b82df076e 0x4424c9c5270e65 0x265605f814f0036)) (q (w 0x99c062814512ed 0x143c28386010fe6 0x1aea300c2970aee 0xf444c846bb84ce) (w 0x143c202895f0a3e 0x83c3fc47f38aee 0x4e40c4886f05aa 0x1b1c3f985430a56))) (q (q (w 0xa5c2bb850f0e46 0x143c4c985428fe7 0x166a437c2970aee 0xeec304859d131a) (w 0x107438b80b307aa 0x96c135866f10de 0x180435d86f50fe6 0x4ac16f8723052e)) (q (w 0x166e39582dd0a1e 0x922300c39108f5 0xb542ce825b131a 0x108c1de81930c12) (w 0x1a3c2bb82df016a 0x187a3f9c357080a 0x25de124886f8b3a 0x150c2a087f30de9))))) (q (q (q (q (w 0x9c413b82730d76 0x166c09b813304ea 0x143c09582dd0aee 0xdac1e5459b8e56) (w 0xf5c3db436b8792 0x1bd23dbc2df108e 0x1edc12d825f04a2 0x1ede05680d302e6)) (q (w 0x19bc13581a305a9 0x1aac34784230f6e 0x143c139812d0252 0x15dc04e809b0132) (w 0x1c8c1ab8013080a 0xb6c1078812813b 0x4a639186c705aa 0x4a40cb818d0269))) (q (q (w 0x64c211412d84d6 0xd5c0948145026a 0x1c4c459836a8253 0x19bc09482670dea) (w 0xd5c009809d025a 0x1c8c2bb85430a82 0x27604d809f0a1e 0x942094c2690de9)) (q (w 0x99c128412d84d2 0x1ede1ee87e4828b 0x2723f2c26b11e1 0x246c031409d9326) (w 0x44c16c810f07da 0x9ac09a82a7031a 0x1b1c2bb8297052a 0x14723f9c2710e46)))) (q (q (q (w 0x23941234813894a 0x1fca423c2df016a 0x27404d8099000a 0x1c5c20588468fe7) (w 0x1bd412f87130f6e 0xa5c148868f026a 0x9ec13887f30cde 0x166c04f809b013a)) (q (w 0x1c7a04ec72b0256 0x1ccc22283cf0612 0xf8449d87328b37 0x1e9439947b78e56) (w 0x1aee28886ba8fe7 0x15ac2ab84d70e3d 0xf0c07381630e66 0x1cac2cd809b07ca))) (q (q (w 0x15ac0b185568787 0x1562104c09b0412 0x1ecc09c827704e6 0x26c395812b0412) (w 0x1fcc187836d0e66 0x8262cd87b70786 0x4e2187c2731015 0x15ac2a98273055e)) (q (w 0x1ccc1d98505088a 0x1c4c395812b0412 0xf0e2ae871c8413 0x3340c0859b8e4e) (w 0xf84188866f0e1e 0xf241e7868f07ca 0xc3a3dbc09f0246 0x1fce09b830f84ee)))))) (q (q (q (q (q (w 0xf842d384971291 0xe0c1c4870f0c9e 0x1c7c1f085f28b4f 0xb8438d88a70e1e) (w 0x181430e85d10b4e 0x1f3a2f9c72f0802 0x1c7a3e7c7230d8e 0x17cc39388b3819a)) (q (w 0x1edc16e80090e2e 0x1f7430684090e46 0x17ce39787170802 0x15ac149891b05ad) (w 0x169c23281850c9e 0x1b1c45987270aba 0x23ba2d3c72f0e46 0x15742b5880b1116))) (q (q (w 0x1f3a3dbc72f0d8e 0x169c3db87270ace 0x4943f945a7826e 0xb7433780090b4e) (w 0x26c06f815d02c6 0x102439187330be6 0x1834302861d0e26 0x1004406863d0fba)) (q (w 0x166a092c72f0e2e 0x1c3c188817b019a 0xf3c1f283e10cde 0x4e4454809f0792) (w 0x4943558733061e 0x1f7430687130812 0x49639787170802 0x19bc1f2826b0225)))) (q (q (q (w 0xc3e04c817102f6 0x166e13581970225 0x152616c854905ad 0x193c12d808901f5) (w 0x15240a1819b05a6 0x34c0ac81570542 0xf942cd40898236 0x1c9c11680890cde)) (q (w 0x117c22e855b0aba 0x4d44548099061e 0x102439186c70272 0x18242ce85b90b5a) (w 0x1aac20087dd0c1a 0x13bc4a487268113 0x154429282d3092e 0x50e1f2856b04d6))) (q (q (w 0x157439384cf0e3d 0x1544337817b08be 0x9dc139856b0286 0x1aac228808904e2) (w 0x1834302861d0812 0x1cbc38b84010fba 0x54422c40898856 0x1c4c092808902af)) (q (w 0x4960ab87128113 0x4941e683030e3d 0x166a092c71301be 0x55e0028133017e) (w 0xb7404f87e10e3d 0x12941a5415782ae 0x9cc0a141598606 0x55c454827104ee))))) (q (q (q (q (w 0x50e302861d0e66 0xb40de85110259 0x2402f807505ea 0x4cc0ee827504e2) (w 0x1c8c04d88a905ba 0x1d61358114805b 0x1bd405a859b0d1d 0x27c1e58327116e)) (q (w 0xb403a805f05ba 0x4940a183bd0146 0xf541e9866f0e1e 0x1c4c104808907a2) (w 0x1024395812b05be 0xb604e872f0e2e 0x262a03ac49b1291 0x9cc2a940898e46))) (q (q (w 0x2642cd409f84ee 0xfac09c81351152 0x49621b87128133 0xfac13585830a49) (w 0x27c1578098825b 0x247427d81251016 0x1ccc2c1826b07d6 0x266016872b0256)) (q (w 0x1c6a092c4a10a39 0x39a095c7270936 0x10dc04d855302c6 0x13ec27f87130e5a) (w 0x1ccc2b480990a3a 0x1c4a0a1c72b005a 0x6dc4bb415787ba 0x2cc38d81639032)))) (q (q (q (w 0x97c0ab8143092e 0xb404c866f0dea 0xf5c46441438e56 0x1c9c387894900a6) (w 0xb7c17084a1094a 0x82638f81bd892e 0x15a410481570a39 0x19bc39981430a22)) (q (w 0x1cac04e802d0132 0x2661d88138805b 0x2761e3803f0791 0x19bc068c26101a1) (w 0x50e1ee83e50e2e 0x58a104c1dd037d 0x19bc37a82610166 0x50e38d83e50286))) (q (q (w 0xb7c17083d31135 0x9d6135866e84e3 0x1c6a13bc26b12bd 0xec400742dd893a) (w 0xd2c1e583cd06ca 0xe401e83e1065e 0xbd607283ce8073 0x1142187c5810a39)) (q (w 0xff4249854b06e2 0xf2c04e80e5007a 0x13f418681430a3a 0x15a439943bd8a12) (w 0x13f41de83dd0a3a 0xf42a583cc877b 0x4ac1de8491091a 0x1006186851d1072))))))) (q (q (q (q (q (q (w 0x124422cc03d0795 0xc3420084fd09fe 0x133c09581428803 0x4ae200830d091a) (w 0x1c3c09582dd0779 0x82a095c40107c2 0x11fc20287ef0abe 0x48443888191292)) (q (w 0x9c42f787dd0c32 0x1c9c38d870f07a6 0x4ac24b84a1094a 0x262095c73305be) (w 0x15a4072809d013e 0x1c5c1ee811d086e 0x1c7c399830d0256 0x188a016c02d0016))) (q (q (w 0xc1c28e84fd11f2 0x16a204cc003094a 0x165c428412b85be 0x1284393871b04e2) (w 0x2522105c2df092e 0x13c07d42718b2e 0x153c10d855285bb 0x5162888144860f)) (q (w 0x2002016c02d0e25 0x13ac16b43bd8a0a 0x117e282809c8803 0x11da07fc0ff0a89) (w 0x1caa249c57d0346 0xa3c0a5402d805a 0x2b437a868f033e 0xeec09584050146)))) (q (q (q (w 0x222271c2df09c6 0x68c23e4089801e 0x8f41d980a089d7 0x2622050c0db0176) (w 0x1c8c0444549801e 0x1c8c2a44089871e 0x165e21888148a93 0x169e21884350a91)) (q (w 0x16a6219852d0805 0x16e61b283670aad 0x1a3c2f9c281108d 0x106420d872f0c47) (w 0x17c19546ab880a 0x160c0d1847a8f6f 0x1cbc07485f28f9f 0x144413485208be7))) (q (q (w 0x1a3c2f986f50fe7 0x101420c841b08d6 0x160c275446b8f9e 0x10dc399446b88d6) (w 0x160c35584750e26 0x1cac235866f04be 0x1c4c133888888d7 0x11ac37a85830a22)) (q (w 0x169c389446b8e56 0x67c2d3c47b09d7 0x2ac13a46ab88d6 0x1bd40b186ab0d1e) (w 0x125c395871b04ce 0x9d6395852104b6 0x19bc34781990b4d 0x3a40b181bd016a))))) (q (q (q (q (w 0x143c37a871b0e3e 0x11ac39582750a22 0x10543114163892e 0x15242d48199880a) (w 0x1c7c39983c109ae 0x144428786f50e5e 0x96c28e84fd09fe 0x1cac01681630a4a)) (q (w 0x58e395858308d6 0x17bc3ee802d09c5 0xb7c0b183770636 0x6f61eb805305c2) (w 0x4a213ac3b10139 0x11c434785210be6 0x1caa094c405082a 0x6f4337812912fe))) (q (q (w 0x14c40b1872b0e1e 0x1c4c1d885ca8637 0xc6e18d846b8e3e 0x74c0e084950e3d) (w 0x14418e85f70b86 0x1c3c327849f044e 0xe441b383630e4e 0xc6c2a480890716)) (q (w 0x58c1bb82df05c2 0x9c418e431b81d2 0x1c3c327849f00a2 0x2241c583910e4e) (w 0xddc16f82e10a92 0x11ac38742718a62 0x100c094866f037a 0xb418d85030a12)))) (q (q (q (w 0x1cac0b182710a62 0x100c0cc86f48253 0x4a427d84ff0a22 0x58c395802d04e2) (w 0xf1c389402d81d2 0x70438f84950a12 0xc742fb85c303a6 0x1c3c327822700a2)) (q (w 0xe441b383630e4e 0x104c2a480890716 0x3a41bb82df05c2 0x15d4287851d092e) (w 0x125428186f68253 0x170c0e981c10e3e 0x89c028831d0bee 0xd8c393870f0c9e))) (q (q (w 0x2241c5839106ce 0xddc16f82e10a92 0x2262ba850f01d2 0x22429482c50a85) (w 0x147424b812908ee 0x15d428781630fc6 0x13ac395802d0e5e 0x1c6c4288978805b)) (q (w 0x18644a487e305be 0x127c028831d0bde 0xddc39582df05c2 0xe6c39383950e1e) (w 0x58c016839d0c9e 0x1c7a016c72b02ae 0x2f43374089894a 0xb438b825b04d2)))))) (q (q (q (q (q (w 0x55e1f085208253 0x4a429081430e25 0x82c38f4129892e 0x22438781290dea) (w 0x50a044c02d0e2e 0x14741f0870f093e 0x1d2044c0890e26 0x224287871b0c3a)) (q (w 0x1d431d853280eb 0x102438d84bb0aba 0xb438b850f0e5e 0x1f8203ac9130112) (w 0xe424840898766 0xe625283030c5e 0x4a603a830f0e4d 0x4a427e80390e3d))) (q (q (w 0x1d439384a70e46 0x1c7a094c71307c2 0x160413585250942 0x1c4a0a1c0750e4e) (w 0x2520a1c14307ca 0x4aa0b1c39f00e6 0x21dc37a412b825e 0x98403a87270256)) (q (w 0x19bc016871707b2 0xb6094870f0286 0xf3402c83650655 0xb4395407581c2) (w 0x4a61d883c8805b 0x45a095c3a10661 0x157c290412f80b2 0x15cc28f41438a1e)))) (q (q (q (w 0xce422841998a1e 0x6662508198837b 0xbda105c4370a9d 0x9c6194866506aa) (w 0xf341e4830d0edd 0xfb4287852285c3 0xc6e2888156861f 0xc762b881930e21)) (q (w 0xa2e0f3828b12a9 0xcc605480b702d9 0x2400780130c81 0x25c458446b8cfe) (w 0x104c1d8859688e3 0x4de139813689c7 0x9ce1c58395001d 0x14fc100826f03cd))) (q (q (w 0x51c16d44eb8a86 0x242314147849a 0xec443e44638f0a 0x165e09b81688a93) (w 0x13720f7c1ef0a75 0x9122d3c21d06e6 0x1ea43fe827f03de 0x172e1f3891c83df)) (q (w 0x24722f9c3831075 0xbc4241462387d6 0x2492327c1a70c77 0x13407e466f844e) (w 0x1aae28582528d1f 0x229238bc2610179 0x9a4478471b899e 0x34433442698a22))))) (q (q (q (q (w 0x14141e740d184d2 0xf7448e471f8ab2 0x1bc42b580d08e47 0x34445a86d281a3) (w 0x346367851104ce 0x131a280c55d0a01 0x12ec4a246d38ad6 0x1e8446847278dae)) (q (w 0x1846308890d1142 0x24a2068c0d10dd1 0xf02397c1a70352 0xf9c28e4733899e) (w 0xd6c10184ca8edf 0x20062a287cf829e 0x11f226ac4d5050d 0x7dc265481586ca))) (q (q (w 0x147c27e83c09033 0xf062b384a1099e 0x193a399c4a10e65 0x14c114464f893a) (w 0x1b2c178849d04c6 0xf941f086d70cd2 0x1b0c2c086cf0a4a 0x193c36b422981a2)) (q (w 0x187436783e10d96 0x69c44b88398baa 0x344361826b0cd2 0x1b2c01c86da9077) (w 0x147427e86d70c9e 0x225c2ea861d1076 0x1b7c114826b0cd2 0x1b0c2c086cf034e)))) (q (q (q (w 0x98c443422981a2 0x1b7e06886c30c9f 0x8a611484a10db5 0x1b942ea861d0e4d) (w 0x1bc241dc4970452 0x126c39346f18ad6 0x1b9428786d70dda 0x1b5e2ea861d0452)) (q (w 0x1b5c41c86f10a39 0x1b2c25286da908f 0x1484334825b0e5e 0x17542df86cf0fca) (w 0x211c24b86d71072 0x15dc41d86ec8d97 0xb6a365c8470d96 0x9ec11086490342))) (q (q (w 0x97412281cf0cde 0x1bb4393861f0b86 0x6a41f2826b04ee 0x8a437286cf034e) (w 0x125c36580d10d86 0x1b7c33441a78de2 0x193a0d3c6cb034e 0x34606886c30d96)) (q (w 0xf9413586f10a49 0x69c36780d10cd2 0x22606d808881a3 0x12320d3c3a511b1) (w 0x1f820d4c30909b6 0x106407f422987c6 0x136e14b880281ff 0x162a068c0d10dd1)))))))) (q (q (q (q (q (q (q (w 0x158438d458b8a1e 0x2261f180888ac3 0x1f6226dc57b09b5 0xf840ac4649846e) (w 0xc3e252830e82b3 0x11a327c3d51229 0x2c4b2404784c2 0x19be29387248cd3)) (q (w 0x9a361c49d1279 0xa44b540278a26 0x18462b786108053 0x51a14cc56f0531) (w 0x6044554147851e 0x1b3e2b789588d97 0x173a27cc57909f1 0xcd41d645cf8abe))) (q (q (w 0xcfc22943ad875e 0x157c33743af889e 0x114e1eb86c2889f 0x1b2a014c2650051) (w 0x144c367466f87aa 0x173e28785ce8d87 0x1b2e001800b10a5 0x1b3e46088410ce5)) (q (w 0x20fa36bc845076d 0x15b44c246db8ac6 0x14a420b87f68dbf 0x1ba61aa85448dcb) (w 0x120e124886f0905 0x2002376c77110b5 0x322378c297083a 0xf3a38dc00b0006)))) (q (q (q (w 0x30c4ae47258762 0x36c05d81128e4f 0x1f6626c85588e5f 0x191e32381830d11) (w 0x191c0bb817d0c89 0x1a2640a84768c8f 0x151a401c55f107d 0x10dc1e74815883a)) (q (w 0xe6c20d84789073 0x210615788c49077 0x211601b803b0799 0x5a2423c3031179) (w 0xe4400441698322 0x15cc3e54853873a 0x19e06880668f97 0x22c3c0d10b0d))) (q (q (w 0x3440b6400181a2 0x1636068858c82db 0x17222e3c0d10b8d 0x34402545c981a2) (w 0x34606883308097 0xcc605c80bf0ffd 0x19c242dc3dd0fc5 0x1d8c0098009001e)) (q (w 0x21f60b6833290ef 0x221e20f841708d5 0x226e1fa837108d5 0x19fc14c85610cf5) (w 0x226c48c42998cd6 0x1f241ab856512b6 0x158614885130c36 0x20fc1fa844508d5))))) (q (q (q (q (w 0x1f241ab85650cea 0x226e14885130c36 0x14840a388e30845 0x51e148851304ce) (w 0x1b2c07388930e49 0xb6c127824d047a 0x1b4c13381470636 0x1f241ab85270aca)) (q (w 0x1a0c14885130c36 0x7f444d854d0cea 0x15843d082af03ee 0x144c148861b0532) (w 0x53a0a3c66b0cfe 0x1ba20a6c14d02be 0x96c364415f86a6 0xa6626a895a83ef))) (q (q (w 0x13560d183df08f9 0x80e1018201029d 0x158617083110799 0x16c48d806f0119) (w 0xbb6176887c8d97 0x21da374c1b70a01 0xf941ee846b0e2e 0x1d4c1a283410676)) (q (w 0xb0c15e85110a42 0x1504374878a8e4b 0x129428a87850e82 0x12dc14e86ed0942) (w 0xd141a0833b0966 0x1d4a28ac4b50962 0x145443ec76307ba 0x1c9438282b90586)))) (q (q (q (w 0x2e401f85e48573 0x19fc08c8117017e 0x7040228053092a 0x92c42581d50d3a) (w 0x187c30e80e90b86 0x6dc37486d90ec6 0x1e143a084bb05e2 0x125c25084a50f16)) (q (w 0xae4292895f0dda 0x12cc11087250e0a 0x12d41a283410676 0xfe16182c1057a) (w 0x75215cc8610929 0x10424642c1836e 0x145625a84b3091e 0x1e2217ac30d05e9))) (q (q (w 0xabc226403f807e 0xd141a0878f113e 0x45c04b81188683 0x17962878540889b) (w 0x1b22392c0d304b1 0x12dc2f2484b8ffa 0xfc3bd45e58962 0x226e05980f8807f)) (q (w 0x154225fc4bf0b91 0x36c08948ab8ad6 0x22c62bb85e48227 0x1e3a459c7fd112d) (w 0x12dc259803f1156 0x7544198244807f 0xfc3c448c1836e 0x123c28a8860807f)))))) (q (q (q (q (q (w 0x1dec25984b503c6 0x123e01e886083c7 0x43a25ac03d1199 0x12dc105451581be) (w 0x9a433f420b8966 0x37c1e648618e0a 0x1060208458918b 0x1d8c105c20b0ea5)) (q (w 0x23262b5878e88b3 0xd1419d84550845 0x179414b852110fa 0x143c25b84b10a7e) (w 0x1f943a9433b8aee 0x12c605e867e868b 0x197416d819b0d39 0x14d42de827b0502))) (q (q (w 0x19fc2588705036e 0x12ec24b803f068a 0x78c25087850aba 0x1dec464833b0f16) (w 0x1d043748784868b 0x1dec0f184a50942 0x1e2c1a285110e0a 0x22243a943458676)) (q (w 0x12c61a287630b06 0x67c16d827b0489 0x18742ce824b0d3a 0xbc425d84850c3e) (w 0x12843a08785036e 0x78c24b803f094a 0x1d8c2c1833b0f16 0x12c42888705068a)))) (q (q (q (w 0x218201fc7710ef6 0x15ac1a0826104ba 0x12cc25b878f1156 0x45a01fc03f01d2) (w 0x5ec3cf433b80aa 0x227c215825b0ec6 0x1ae406982670e0a 0x1e2c135867f055e)) (q (w 0x1e3c2a882b71162 0x12dc0f1803f0a32 0x14643c7820b0966 0x912105c1e3007e) (w 0x12843bd4341836e 0x11621a2c1e30f0a 0xadc458878b0aba 0x12cc25b878f0aa2))) (q (q (w 0xd1410581e30a32 0x163201fc789007e 0x164a0f1c5c7038a 0x2dc2c6420b85e2) (w 0x11662b18918868b 0x179a258c04d03a9 0x1a1a259c9510526 0x51e3368685028e)) (q (w 0x171a25bc4a31285 0x912112c2250446 0x994126459384fa 0x179601f87a08b7b) (w 0x206a0f3c03f03cd 0xfc15345e7807e 0x197601f88a0854f 0x235a142c03f0509))))) (q (q (q (q (w 0xfc10a467f807e 0x1a7601f88fa842b 0xac2143c03f050d 0xfc42a42b1807e) (w 0x2601f80088d73 0x218a12bc03f04ad 0xfc3fc4705807e 0x1d4e01f891a8e83)) (q (w 0x4a007c03f001d 0xfc0eb4013807e 0xfce01f83f283af 0x1b0a3b1c03f117d) (w 0xfc10646c3807e 0x8b601f822c841b 0x24fa308c03f0c21 0xfc1824771807e))) (q (q (w 0x1dee01f8970860b 0x13aa3c2c03f12dd 0xfc01c44eb807e 0x9ce01f82728073) (w 0x214a145c03f0515 0xfc3654789807e 0xfe01f82988d97 0x1a5a14cc221039d)) (q (w 0x1a423c5c1970346 0x231c12b478f8012 0x17fa3d0c2910a26 0x62432247f98026) (w 0xa342f24645831e 0x1e3e007878e9037 0x165c0b748538026 0x1fe2040c0dd0102)))) (q (q (q (w 0x26023fcc009001e 0x2d433648558566 0x1f62430c5f50cce 0x215415842b38566) (w 0x218e25d84848fb3 0x5243ec36d0a9d 0x227e0048013001e 0xbb2450c4b90901)) (q (w 0x2c40b642ed85e6 0x2b434140a7814e 0x2b433b40b18d42 0x5dc35e42f38d2e) (w 0x22fe20a86e29163 0x231e1c8839d0dc5 0x162a464c34f08f1 0x2192466c44f0996))) (q (q (w 0x12f425f48658812 0x105420d8012897f 0x235e157880a91a3 0x3ea407c50f101d) (w 0x15a428e42ef85de 0x239626b86da91c7 0x1e3a45fc41b117d 0x214a3c7c41511a2)) (q (w 0x3e2477c4130832 0x23ee2d588f9808a 0x229a489c3950dc5 0x165407b49158bde) (w 0x6141c484649233 0x24960bc86609237 0x16e4371852d1081 0x64c23b847b069a))))))) (q (q (q (q (q (q (w 0x1b8a21fc2af087e 0x106c23545b98866 0x24a61f389729083 0x24f60cb828505b5) (w 0x24fe20984190dc5 0x1d9c3a283e911a9 0x25161f5847a9287 0x241a4a4c20f0e81)) (q (w 0xe14108495180a2 0x256614b87c292ab 0x22520ebc4ef03ad 0x11bc01344ef80a2) (w 0x2162013c29104ae 0x6143474257830a 0x1a3e252876e88df 0x1b2216fc2df05d9))) (q (q (w 0x17c2176c6090b3a 0xfac13b45f19222 0x21660c984768edf 0x124244ac49f0f21) (w 0x3442f6495d807a 0x256e26c895a92cb 0x19a4b5c60d08b5 0x9b2033c14100d2)) (q (w 0x17944ad40698482 0x19420a0c287052a 0x17e2136c92b033e 0x19460098009001e) (w 0x24ae25084a30e89 0x256e29484170a8d 0x11da435c86b0e69 0x6d412245b98b72)))) (q (q (q (w 0x20b605f882c836b 0x211a227c50f089d 0x15fc494484787b6 0x233628788cc9253) (w 0x1b2a4a8c49f12a1 0x2c04046cb800e 0x12be25784be8103 0x12ca21fc571087d)) (q (w 0x15f401344b3855e 0x12fe1ea8864804f 0x202365c1a10d95 0x15bc2594081867e) (w 0x143c2ba868e8967 0xeee17883ba90cb 0xb6a1f6c3ed0a49 0x74a40cc5411032))) (q (q (w 0x49c0b541d3862e 0xc5e34485b8824f 0xc5c49f843b1209 0x1d9c2b187451286) (w 0x75643581d4862f 0x9b22dcc05b0221 0x2052136c29b083a 0x144c3e7814f0be2)) (q (w 0x9b42bc829b083a 0x68c13287a084db 0x48e09181488537 0x1f422b9c5730249) (w 0x5043e145f18a1e 0xb5c11587408f43 0x1f46029886c8e83 0x10f621e807f02dd))))) (q (q (q (q (w 0x205616a894905b5 0x1cea107c20f03cd 0x168e2d187430936 0x1d12435c26b0d0d) (w 0xfa436c661009e 0x162a01fc2950bca 0x250e01f85e50986 0x2ac0c089190d91)) (q (w 0x6c439986dc9233 0x25be13385209293 0xb724b8c433130d 0xfc37b42dd82fe) (w 0x23923e1c5270f86 0x28c400443b8876 0x2440ff842891cb 0x43e02a810e8853))) (q (q (w 0x11aa4b9c19108f1 0xe5c00449778736 0x89c258438d871a 0xd6e1ad8090872f) (w 0x482258c26111a5 0xfe4210412185e2 0x53c0a4834d08da 0xf6c1e348d3812a)) (q (w 0xbc42414979886e 0x238a4bfc1b7093a 0xf940a1498187ba 0x262627f83c6930b) (w 0xb8a4c5c19f12f5 0x2cc07b42e38cca 0x1294246498d87aa 0xb4c13c822c9323)))) (q (q (q (w 0x78e0e181e284f3 0x1392035c34900d5 0x8b2169c4bb0936 0x243433f869d0506) (w 0x2d440288ae8693 0x121624d848489cb 0x216233fc5630d81 0x274188469d8826)) (q (w 0x27404d80e6900b 0x1a741d884e30252 0x13c4162852489c7 0x104c287853f0a86) (w 0x14fc10084cb0a52 0x138c3ab850f0a86 0x11d423b85290672 0x80620984930826))) (q (q (w 0xb1626182950a89 0x13d2249c3d70e89 0x81403344c386da 0x1512033c27b050e) (w 0x11f413884f90592 0x1d14103830307b6 0x240424e87910efe 0x81624b857d0eea)) (q (w 0x9c61ed84351209 0x18e06480630231 0x3261e385090929 0x1e62143c509078d) (w 0x10d423d83670db6 0x38406d80630012 0x68c2be885b1272 0x104c20e841907be)))))) (q (q (q (q (q (w 0xd8c007831080c7 0x132e135877e8593 0x10d449f44e380c6 0x18c135893e89e3) (w 0x91c2d7806689f3 0x198435e80b502ea 0x1c3413d87870d42 0x324247887f005a)) (q (w 0x11ec1e6836701be 0xd7c21a83090876 0x18c13584e309f2 0x3a42be8405083a) (w 0x812033c3df0346 0x11dc2188497025a 0x4b62be81a307be 0x1dd2102c50f0fc9))) (q (q (w 0x9ec3c882271182 0x1d1407f839b00a2 0x3a409686e30cc2 0x10c434484d5040a) (w 0x15f40d183df08ee 0x11dc21b870d025b 0x15f41ef81a300ce 0x1b14429839d00cf)) (q (w 0x11dc218868909aa 0x10ee2be81a307be 0x10c421d88c70259 0xf7c0d184d508ee) (w 0xf1a096c57d040a 0xd1c21dc2e505ce 0x11a43c4800f0026 0x104c20c83df0722)))) (q (q (q (w 0x68c278847a891f 0x138e2be820507be 0xd8c1b380c90995 0x19c03181ad068e) (w 0x10641ef8469091e 0x4b4271812d0826 0x19e21a860080c7 0x18e2be829b00c5)) (q (w 0x1b8a096c4310401 0x4b403188d504e2 0x15f40d183df040a 0xa6e21c80e680c7) (w 0x39a234c8450f8d 0xfec228448f8006 0x12321fdc3cd0796 0x1162265c4d70612))) (q (q (w 0x9ac3844459886e 0x6d613f81b489c7 0x23aa27cc50b078d 0x1104429453f87d6) (w 0x10417145af888a 0xc0c04483e30652 0xb8e42d86d08083 0x11ea1f6c4a707d9)) (q (w 0x10dc36d460187be 0xdbc1b9871e8d3b 0x2a41a2436f82de 0x134c18883ce868b) (w 0xdce2a985570a0a 0x9ac1f6c58107d9 0x10be217845a8db7 0x18062b884370c01))))) (q (q (q (q (w 0x14d238fc1210bd5 0x4844b547898502 0x97c4be47c78812 0x1f1e1c187c690b3) (w 0x25fa31ac63508b5 0x734191485b8166 0x12ec2f7862109d2 0xe0c2ae81210a02)) (q (w 0x21620e6c2f10932 0x814356864101a6 0x340038011125a 0x1a4400a86d10ad6) (w 0x1bbc46688c3052e 0x76c27086f3039a 0x442f582f103be 0x443ff800d000e))) (q (q (w 0x14ca0edc00d000e 0xf4c0ed41df897a 0x4400387fe83b7 0xe431844bd801a) (w 0x12f40d8c1b10dba 0x3400381db0d9a 0x129431941db8022 0x1c00881b0897b)) (q (w 0xf7436841b1801a 0xa62379c1db0daa 0x2dc05482db03c6 0x9240da827b04fa) (w 0x92c345819f048a 0x187c30e85c30b3a 0x144434881b70db2 0x3a417886f30a42)))) (q (w 0x12642c186e10d8e 0x1bbc25d81b10bf2 0x17ac0ed86d505c6 0x76e00680070022) (w 0x9ac348885b0c81 0x17e40ed825b04ce 0x1c00885eb0362 0x1b1801a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(19,9335065930522552606882),(20,9482599339720264851589),(22,67),(28,1121523315976626377),(31,1148557009375174818),(32,4706091021332848757699276466045081),(35,1261056276323049479),(37,983009019246889187648894918681),(48,65289410679057909309161617),(49,139103322169497),(51,77379554463065167384281233),(52,136351858229301),(53,9887945740058032709636),(58,534855084371945943980223701127),(64,67103020661321796974485639),(65,4503205020737253030085446568378502),(68,1040449724912705683),(76,9445854489054595850375),(78,999917878962176135),(79,1153061707239088283),(80,968373436022988947),(83,1842008533156143110),(88,136349912072213),(94,99512312332313),(100,71939609662750368669941926),(102,9408961006405741690977),(104,1842008535035191302),(116,1843257),(119,174241853795087236320355928964109172998169),(121,129659360333134167904780296),(122,99437395434389155948429320),(127,77380587521266241387331744),(135,55616491349509745386070151),(137,65289927187891973176590483),(142,9408852906269715513494),(143,66497856833787026402869393),(144,15385147562959034843209),(145,56825417196149820615712908),(146,9445854496203099398360),(147,67103463518288104782012566),(148,999919528296767638),(149,72846340934460285912645768),(150,9445872500154771898583),(151,65289410679057909309161607),(155,981889732597473426),(160,1148557008704086178),(161,1148557009912266936),(162,1121499673456427156),(163,83571205636120),(166,67405731857672160349945996),(171,9445854496201354322104),(172,9187518998432538239112),(175,1153060606586691772),(177,72845344589573134576918664),(180,68010268423848631332905102),(182,1842008532686258180),(204,1139547611097522360),(211,633898146196754211053176610961),(212,8560329705974398574767),(216,16711442545),(218,1387177408465379373),(222,9371954918370355814558),(223,11544076420),(227,12819161239),(228,15436464295),(230,4612194980717128253513),(233,732891938021799531370871390246),(234,18777455051247683161416570738670075912),(235,1148550411768438946),(239,14020102025498623443021),(241,32038969451238373051219972),(242,1098981675722277045),(243,102266259734690),(244,138555108892765),(245,9445818437715709124753),(246,106390195055573523063111705),(247,126035239624308495823052845),(249,84931761631311415976001568),(251,1387210396834111508),(252,9002839869819446468756),(256,9445872500154973249752),(257,8744747577974843482260),(258,1153060609539629209),(259,1117025213370474697),(260,12550709380),(261,1878056576125435977),(262,9445561727587401851025),(263,860289795288826018),(264,99135754527527676485861393),(266,105015844151461),(269,1080995317645164735),(274,1783487581959700529),(276,8523364151435908554902),(278,132503634845858),(279,72845455265533977341075596),(284,77380107968956424661500048),(287,102266662445202),(293,1909594965038891037),(294,846777897163456660),(299,84628386437721897094529041),(308,1153058408234393753),(310,9335065910729732497556),(312,9445746393866841956512),(313,1013429776953188487),(314,999919528296767623),(315,139104932790425),(316,5192915901399261559975260259106970),(322,103915527094429),(323,1022439175701061830),(324,139652608147660),(325,626471413061253001856599474333),(333,68010305569537258440245382),(334,9187550532977523703905),(335,1135011022027219100),(339,105014904504479),(344,77380661294708645384437919),(345,9408965504507206557855),(348,8781690634857772073094),(352,89464348029144242762153992),(354,1153060609002799277),(356,8486484173537817460935),(361,111225898334040836929265712),(366,693273021061321328070676889617),(367,32039854985041848588976134),(368,69823657410009289765077124),(370,896305396087570564),(371,950348591616016516),(372,124804368744580),(374,1535783002029072404),(375,17281748995341499385625023305551626248),(377,1008892088639291413),(378,8523395679382683246727),(379,13691822212),(382,179225630400518),(386,65894390187793823386845316),(387,77380661420845722727334094),(391,9335174024611331768473),(392,1035941177416278150),(393,1035950524204638342),(395,631425893744192491540676411416),(397,9445854480257496055989),(398,9408852905717879029919),(408,1116979029519540358),(409,15053020595190753755202),(411,923326993851793540),(413,65288783381669163635449991),(414,932334193106534532),(416,1387164214594306101),(417,986377388634980484),(418,1787965339506745350),(419,119860593524899),(420,633898146196610077173537308831),(421,8560262140434176327816),(429,71636529581036133147615374),(437,972895731106570390),(439,631416523351564853400065794198),(441,42540468476322859470383818767812706438),(442,8892371093253319286929),(447,828761848245624980),(454,1085487370991116421),(459,89464680084048367275155473),(460,7969916788280344584325),(470,1080987069898621072),(471,1144037465621446814),(474,17249009889),(477,1531279404549349396),(478,1153060607593439420),(480,1148554810352263352),(481,871547570758171731095340711961),(500,119303454654488),(502,1121528811856789657),(505,1148550411030200482),(509,628941247772833425907936116886),(511,130869466852459754039722004),(512,77380144862470411006738592),(515,106390194929469434559201311),(530,138553499295900),(532,515044718533180521813973803150),(535,871548476862218111511826128927),(541,67103352950414751847989380),(542,68009715161141307633746065),(543,1148554259522584735),(545,1117015317564457119),(547,119861130412236),(550,7969822190145161552008),(551,1148557009912176828),(553,1477236208484032537),(555,1004420927825969182),(556,1148557008301646014),(559,1130525566757953671),(560,106393183441624262893076512),(561,1080983771162443888),(564,4503229787095079687060865711923332),(565,981897982155882520),(567,84628386437721897094512657),(568,8191075032088595030158),(577,31435797858558812415623188),(578,13134590746619500068900),(580,1715902247910801428),(581,576529475538690077),(583,711652314142883973),(585,136352864346137),(599,309519165997544756919495245870),(600,12080840761),(601,9408924967158731235485),(602,7969822193993922060423),(603,9408924972109151125670),(606,9187527997931251613828),(607,37782510783526634359275540),(609,77380144848943670346965168),(611,140754200363189),(612,138554573168812),(613,9408884439714182652111),(618,9445746396616157954201),(621,139104395829405),(622,1080995317645164718),(623,1144046262788145326),(625,101716906418228),(626,4612082368183703871517),(627,21269940117222110898395189689482346528),(629,633901773896676362166604251298),(631,99136086609457797950652433),(632,9335169517714646212823),(636,999917878962077875),(640,4612194980717128130596),(650,64986551926768805078007944),(666,38690238422648848235561013),(671,9187564043226247004313),(674,1153060608667254972),(676,1148538315999994054),(682,67102393539577835217404049),(688,4503229787095005882048728666259588),(697,9335174031760842088664),(707,1751936540138848260),(708,21269940112270350741262677988163846176),(709,1148557009912430780),(710,1787965337157812228),(711,89464237222579010938388488),(712,1117010915759415428),(713,11363757331797856657444),(714,2531609),(715,4503234731599910820776388678795406),(716,2924841),(717,9187451412548800397460),(718,3547445),(720,3514641),(721,16107765865),(723,131957436235919),(724,9408852908469007302810),(725,3514649),(726,3547417),(727,9408843898519966613556),(728,3514653),(729,2109588493153420484209160646475784),(732,65287897906426778783719557),(734,846776246755074196),(735,3481897),(737,3547433),(738,66195625320336024197562508),(739,1783483730447679532),(740,262470492037476332793191841836),(741,9408961008054606307512),(742,1148557009912316094),(743,126039925673850290874024004),(744,3481929),(745,1391682661991022652),(748,9445818464106941358256),(749,911162559152462532826010091568),(751,3449143),(754,140200551743650),(755,77379554463061318557016224),(757,80273342496868),(760,1148557009912398040),(761,21269940102364714622300837407023693832),(762,98966515687445),(764,900800198816596040),(765,14610298737421724516418),(766,16980549684),(767,1134987379439861884),(768,9408852905719489626265),(769,3449173),(771,169880721227796),(773,7933005284632488460420),(776,9408924946269285400736),(777,3514721),(778,139647775719556),(780,3416421),(781,1148557009576886460),(782,3481957),(785,9408961008054606168217),(786,9445881487010175377565),(787,7969822190145161576581),(790,1080944183911415920),(791,1044962122311188614),(792,117657543164036),(793,126453636186244),(794,316941969976585270538657103892),(795,900799097895395409),(797,1603338648727134244),(800,684627416702812184),(802,88521356574736),(803,711654512695975969),(804,1148550408748392593),(805,657604719426961424),(807,3578974625862586146824),(808,981897982156275784),(814,103915996954786),(818,8560262142083443769477),(820,8486475169636828758163),(823,4722803376018528903193),(824,1008886589873487968),(831,77078356133924276428062926),(836,9445746396616225054880),(839,9445854496202428260553),(840,810728206269186100),(846,1148557009174143191),(851,8560262142083645120710),(853,9002961468658854166676),(854,711649014467035166),(860,77378263046846124922241169),(861,1121499673456427141),(864,77380661434356521609445582),(865,9408979020801096720546),(868,1387164214325846036),(869,6862968002277859770501),(871,109961364504585),(873,140204444549301),(875,31435465907250673673076744),(876,13134568226422339960885),(877,136905372541081),(879,77077913344508114605703313),(881,136354073264332),(882,1153060607526084765),(884,4612194980717128130613),(886,119860593524836),(888,77380587588825180580061332),(891,77380587633871627583455436),(898,77380661141591754940874897),(904,77380661263188944879878303),(906,1391671665465532452),(907,12147499033),(908,9445881484811152253088),(909,98966516703367),(910,871548477452536442067221741593),(911,1032486123500745038861706133577),(912,7047444454062500708488),(913,9408961008054606422200),(914,11437260579665694941209),(915,65288783476248604302254213),(916,1878060425221546020),(918,9408852906269715611798),(919,65289927187903518518485139),(920,12544240884267293581337),(921,1148554810352263394),(922,812122821762973238486863740936),(928,5192923329947298450621701312217233),(937,102266460979345),(945,631417429160382261094790725780),(951,139104932864153),(952,1148550411634221218),(957,77380661294714142271463581),(962,77378189268878678606192785),(964,38690238422648847967100957),(965,88520954478620),(967,68010231742057156204273716),(974,2892057),(975,2596457943597154525105306166566934),(976,9408979022453518598306),(977,1098977826827378841),(978,9408812373322977894598),(979,1121528814004404296),(980,3416445),(981,2596457946921811371658809914654752),(982,14020088508101866299484),(983,131401304367238),(984,1153061708313116883),(985,9408812373322977501337),(986,1080947483116707864),(987,65289669010057028514816133),(988,316950433158370914134779363376),(989,316950433158379923533862764624),(990,11363464596172608610329),(991,16443154556),(992,141303955292256),(993,77380661434358719961464994),(994,17249017980),(995,316950433158339385089231355977),(996,140204712886453),(997,1139547611097530584),(998,9408852909568586088608),(999,72544293924463971663061140),(1000,106690950536741558820216852),(1001,9003020033042370265160),(1002,9445868010298770685982),(1003,1153061709118365855),(1004,633902377326244210292368334998),(1005,2105468),(1006,3416405),(1007,66498484090639526938181777),(1008,8523368657784919367830),(1009,1139547610023657656),(1010,1153058410180829337),(1011,1121528811789656136),(1012,8191327264457543041159),(1013,9408812373322373521543),(1014,1121528813467541688),(1015,136905640345652),(1016,138553900933213),(1017,1153058408301502617),(1018,1153060609606779061),(1019,9445872513898734067869),(1020,1135026966690889852),(1021,102767845067539694981455960),(1022,3416373),(1023,136349240836228),(1024,633901773527633376707089768596),(1025,1148557009912447198),(1026,569519521424225367597751271623),(1027,3246933232537424920596),(1028,14563876936),(1029,1148555360644874430),(1030,3514709),(1031,1148557009912398008),(1032,810736453881167924),(1033,9445854496202428186825),(1034,633901773675207329298376835232),(1035,77380587521269540660576461),(1036,5192923331761572848947962339328160),(1037,1148522921024987298),(1038,972877035851686024),(1039,703187724824897537175839735820),(1040,9445872477611897364633),(1041,38690238328050715803951124),(1042,38690238350566514716024857),(1043,1135039057157390385),(1044,871548476862227120910103715857),(1045,17249018070),(1046,66497856775238581711151237),(1047,1135017065582436441),(1048,900803494868099096),(1049,2531625),(1050,65289410679057909577621637),(1051,3449161),(1052,9408852905719624155286),(1053,77380144799411770892746909),(1054,21269757543346214365297005674597974024),(1055,1153061709319880926),(1056,68010231796101449700802584),(1057,316950432568003037385137291296),(1058,999917878961578119),(1059,1040455223679312073),(1060,89464348029144242762154022),(1061,1878056573709230100),(1062,1121515618589810784),(1063,1531277205525930013),(1064,1603336997580603445),(1065,981897982156111924),(1066,77380661294709194334920854),(1067,529886092778614792627465429012),(1069,454903698297364505),(1070,1148555905367113890),(1071,224305607139334),(1072,98966516727829),(1073,107599010140684363212816420),(1074,1139547610426384585),(1075,3121433),(1076,3514697),(1077,139654688350232),(1078,1117002668414541833),(1079,2924853),(1080,1531279404817907785),(1081,154487558438932),(1082,3121493),(1083,1008926177124515936),(1084,227807566548349345477079236616),(1085,14361731109),(1086,9445881521098123239623),(1088,9408924972110828871878),(1089,99135643847059385736527897),(1090,1139547059999326365),(1091,9335047910074916995096),(1092,9445854496202025525432),(1093,1711471770840571996),(1094,1080973870121197640),(1095,1076486768202145926),(1096,109963242938420),(1097,1076488417469587590),(1098,136355548831817),(1099,169328347742233),(1100,812122821762932697843544301585),(1101,84628054252211732979302408),(1102,4722929492202869162004),(1103,981897982155915292),(1104,1603411766451937316),(1105,1148557009375576286),(1106,1153061709319880894),(1107,99136086627472196929921094),(1108,981886983952621719),(1109,1148555360645005502),(1110,76473745654672370307825840),(1112,1116979575516307485),(1113,229251731456025),(1114,1121530462735098040),(1115,1121523865061073049),(1116,1121520016703291573),(1117,8302007728900404797638),(1118,1013430327178879174),(1119,1117016417478754461),(1120,31435797822530015396757512),(1122,8191327264457341788313),(1123,1117016417277452433),(1124,77379997225459182223335584),(1125,9187577554024458166456),(1127,604180027954741832651149353093),(1128,1013431426018943123),(1129,41875083615627495819983196100263772296),(1131,1148555360644874399),(1132,77379554463065167451390111),(1133,77380144799408473029337248),(1134,77379554476576516559077533),(1135,136349642858549),(1136,12080414777),(1137,9408961008055076266200),(1138,633901773527633376707089768469),(1139,1148541615004352564),(1140,9445854494553160745144),(1141,9187564043226247266488),(1142,9261364504478491115668),(1143,9335065932723052249140),(1144,9445854496201354182809),(1145,846777897163235461),(1146,85772108734599),(1147,16643596357),(1148,84629862177247793858658324),(1149,129662348957892730616463380),(1150,136349911851101),(1151,227807566105550905620778090504),(1152,16643924073),(1153,1153061708313157822),(1155,812122821762932697843544236040),(1156,1040455772025438319),(1157,77380661420841874503745735),(1159,138551887888453),(1160,1351821),(1161,9150598490336890831049),(1162,125732454658994038773456966),(1163,131957301944485),(1164,250093207633651657978128048150),(1165,871548477452536442068228317201),(1166,9408961008054606430392),(1167,1130522268155822230),(1168,131957301944492),(1169,65289410679069454651039877),(1170,1116971874639929369),(1171,77380661380308928101482672),(1172,9187564039927510933664),(1173,132506789404744),(1174,140204712845471),(1175,9408956492909435797708),(1176,633902378470284661517708673212),(1177,84628054252200188509888520),(1178,229254349127700),(1179,27808540730312617298698260),(1181,9408812373322977894601),(1182,77378041649884595097936025),(1183,1139547060267884750),(1184,1139543212782035076),(1185,9408979025202968518818),(1186,77380439947316950446899353),(1187,84628054328774576381829142),(1188,140204444623011),(1189,106390195055573522660851744),(1190,15385147569556574478372),(1191,633902378359536630985406341254),(1192,12101573067494769852433),(1193,1035941177416278153),(1194,99135754568064471178706961),(1195,1148554810553467064),(1196,1148557009576755357),(1197,9335151509363181977757),(1198,8560329705973257265287),(1199,139104932790456),(1200,1080995317846433966),(1201,63778253305456582278062212),(1202,1472713365590810630),(1203,65289927187891973176565895),(1204,7969822190145161560199),(1206,55616491367525793297211525),(1207,1153058410180837557),(1208,77380661420846272550281435),(1209,77379554490089513994674321),(1210,77380144799411771564171424),(1211,72846082648514208631816216),(1212,9408852905719624179910),(1213,9187491980684071469216),(1215,454903698297364500),(1216,9408961008055076266199),(1217,77380144799411771899830473),(1218,9408979025201223631001),(1219,9445881521099398504670),(1220,1103503968993730758),(1221,9187491980684071469213),(1222,84628386293605060221018134),(1223,7969822189595405762708),(1224,9187550532427432140998),(1226,544758906216522944908151144581)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755177,get4 s2755177 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755177 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11da0edc19311b1 0x3041bf4249869a 0xa660d5866b04ca 0x4400381b10ffd) (w 0xf741e341b1801a 0x1a2e1e987c685c7 0x226a0efc40f03bd 0xf842fc840f80a6)) (q (w 0xf3c21d80cb07a2 0x227a363c2e705ca 0x28c0568251051e 0x1b860bd898c8dab) (w 0x1a42377c40908b5 0x1b8c2b5826904ba 0x6c419b8343067a 0x3c423246f38c2a))) (q (q (w 0x4842f7860d0e6a 0x12641ec83830812 0xf6407740f185e2 0x150c28787fe81df) (w 0x1ab40bd80ef080a 0x149c2b2892d052e 0x3c433785ff113e 0xcdc1a1833d05e2)) (q (w 0x1bcc32086150362 0x3be2f584990706 0x15ac18d82630d21 0x96c07786510dc6) (w 0xcf430a86f30c82 0x3be0d883370686 0x17bc0cd88990c95 0x3c614b85cf1032)))) (q (q (q (w 0x125c2fc842305e2 0x143c40783e10dee 0x1b8c2ff852712be 0x3bc1ea855b0aba) (w 0x19042f580e910ee 0xcf4270825b0de6 0x18540d883370686 0x1f0c078842281df)) (q (w 0xbc428f849709c2 0x18542b581570bf2 0x3c60d883370686 0x227c1e7877b01cd) (w 0x1574345866f0856 0xb9417880f10bfe 0xf5422a80eb05ce 0x15ac0ab85f90706))) (q (q (w 0xcdc1a1833d0c2a 0xd0c19e86ed0362 0xf2a078c1b1066e 0x1374073862f0a36) (w 0xaa42a988ab0892 0x15ac133823f03c2 0xba4270850d01e2 0x6c419e82e705ca)) (q (w 0x1e7a078c0eb0c2a 0x1124356817b01a6 0x1c7c2fc41e18856 0xf1c36383e10b4a) (w 0xb94133869103c2 0x6c41ea80ef05ce 0x3c429385ff0aba 0x16b416e423f8c2a))))) (q (q (q (q (w 0x5438e864b0c2e 0x1c443bd8171031e 0xb941e780cb01ce 0x3bc30a81b105ce) (w 0x1b541ff401581d6 0x1a4430b817b01a6 0x11240f0845b0d5a 0xd0c19e80150856)) (q (w 0x3bc30a81b1066e 0xe0c204855d07aa 0x17fc11f81570bf2 0x15ac07885070a4e) (w 0xabc07340158c2a 0x15740f083cf1016 0x144428786910bfe 0xb9c172801509f6))) (q (q (w 0x6c430a80eb01de 0x3be21b82e2802b 0x10ac34584bd0ca1 0x10ec292855d0bd6) (w 0x9ac4c283e50bfe 0x3bc43b801508d6 0xcf417382e50ad6 0x18540d883370686)) (q (w 0xcdc19e84470ffe 0x13a200ac1b10686 0x2452078c389044e 0x103a090c3830242) (w 0x10d404e415784c6 0x8fe218809c83c3 0x80216ec1a30f99 0x34c12b42018ac6)))) (q (q (q (w 0x16c02a863085cf 0x118c004801485d3 0xe5413980130687 0x1a2423e843304e7) (w 0xffe1f3856908ee 0x232207c28109c9 0x111e0cd809506d2 0xf32231c22105b5)) (q (w 0x18ba1b8c36d06e2 0xc2445d44bd92ba 0x4e61fc813889bb 0x4a21fcc27d03c5) (w 0x15fc23a44e58862 0xf9445b450d871e 0x173e1ec89468a37 0x17ae1f084a70f95))) (q (q (w 0x249a2fcc50f0ee9 0xf544a546158ada 0xeae1b283aa8c63 0xc1618282ff0011) (w 0x214a320c34d10a5 0x442325c39d0722 0x262437d4651817e 0x14fe29f87008cdf)) (q (w 0x2042348c4a50e01 0x239c23b46ad88aa 0xfac356870d0ad2 0x8e611c85508d8f) (w 0xea236ac8e70e19 0x202c1b3821b094a 0x149431184fb0a9e 0x25141a6870d07d6)))))) (q (q (q (q (q (w 0x86e36386d50d5a 0xc1c2a784870cdd 0xe441f585250c46 0x251410d864b07ee) (w 0x1c3436a86c70d5a 0x160c135853f04d6 0xe4625d87ba8437 0x214a1fbc16108f5)) (q (w 0x1c0443084d7082e 0x200c2028261126e 0x814336817b07aa 0xab4275892d0d52) (w 0x1bec22785af0a4e 0x157c36285e5052a 0x11ea29fc7ef0e16 0x1f8c47782bf06ce))) (q (q (w 0x200c29f86fd07ba 0xa54275844f0b5e 0x1fbc36285e5055a 0x1c2c37d855f0a4e) (w 0x1b140a08700852b 0xa542e685af089e 0xa56386870b0df6 0xb8407280e30875)) (q (w 0x13ae39886fe81cb 0x229c39a804905f9 0x214a29fc383093e 0x192a2e6c38f0736) (w 0x188e23b847d0862 0x19c337c41b10a5 0x188e0ce8623082a 0x236c41d878f08ed)))) (q (q (q (w 0x11f421885cc8d5b 0x104414a46c788ee 0xf5c07d46d58d1a 0x1aa40b980d30de7) (w 0x19b427285cd03b6 0x1bcc33644e58436 0x69c32645cd8436 0x5c40b9817f0d52)) (q (w 0x19b427280cb0b9a 0x10c433741a78436 0x67c46d86ad0d8e 0x16943ee84ea89cb) (w 0x14c272868d034e 0x139436a821b0cda 0x262c21b870c834f 0x1b5a272c4050daa))) (q (q (w 0x19341c383d71122 0x19b402983150c46 0x13ae27287070436 0xe1c23d81a50c99) (w 0xd8c320438786ee 0x148415f847b12f6 0x1ec427d852d05c6 0x160c21b85570a9e)) (q (w 0x49427e87328b9b 0xe1c43088788c47 0xb8c17c84eb09ca 0x13fc02986fb086e) (w 0xf5c31187070932 0x1bfc178821b0cda 0x224c077421b8ad2 0x10dc1ee850508be))))) (q (q (q (q (w 0x192c1a683a885c7 0x121c4bd847b0a92 0x154c25482bf09ae 0x2474171825b034e) (w 0x173421b858311c6 0x223a0d3c6f907ba 0x13fc10d8989013a 0x173421b86f9034e)) (q (w 0xe4380409d87ba 0x86e04e81a789fa 0x27410d868f0e01 0x13341c8409d8b06) (w 0x96c1e087008437 0x1bfc215868a85c7 0xa542ae84fb0a9e 0x14040e587b8870f))) (q (q (w 0x15741c1849f0812 0x1c1c14a86ff0976 0x1c3407486fd05c6 0x1a4429241cb8e12) (w 0x15ac12d82e387c2 0x72c38686fb0df2 0xe240f941cb8e12 0xa720f9c18504ae)) (q (w 0x112425942579206 0x12842ec85ae853b 0x1b1426780cd0ee2 0x1c0404e86fd0ad6) (w 0x139638486fb0723 0x13ae0cb87191279 0x1d4c32683890f71 0x1bf4204855d0552)))) (q (q (q (w 0xf942928497013a 0x1c1c37d86ff0976 0x13ac110829509ca 0x1b14384856b09c6) (w 0xb5410982848b5f 0x13ec27585af0aa2 0x1b14271819711e2 0x138e37d87090ad6)) (q (w 0x7ce06983d503e5 0x11243a986a90c9a 0x15442ab852f0856 0x15742b581cb0d8a) (w 0x27437e84e50e0e 0x138c33682950df6 0x102427345af8e12 0x15741f086f9093e))) (q (q (w 0x25841e345cd852a 0xf442e646418a3a 0x13ec28286408b9b 0x7cc35446418aa6) (w 0x1734320842b0892 0x1c1c2ae81850712 0x7b20c2c4cd052a 0x7b614a86290c26)) (q (w 0x5ec0f682d30dfd 0x154c21584490d52 0x61432687530a5e 0x1b142d784cd0426) (w 0x1c1c2ae856b0396 0x1bec04e86fd09ca 0x138c3368709052a 0x1e7417341858442))))))) (q (q (q (q (q (q (w 0x7b620483d51236 0xabc3a986a90c9a 0x72c36281850552 0x1bf427287070aba) (w 0x1c2414a86fb013a 0x7b20c2c4e30cda 0x1394383855d0396 0x1bec04e86fd052a)) (q (w 0x7b6271866d0e12 0x5ec2e786910df1 0x69c28e41f381a6 0x1be41f0856b03e6) (w 0x27437e817b0b9e 0x138c33680d30396 0x1e920d3c7090df6 0xc0c01c80870a12))) (q (q (w 0x24437c805707c2 0x18c41bb8383012a 0x69c2d686170e02 0x7b4326819b00e2) (w 0x157436285e5055a 0x61414a84e50e0e 0x27437e817b02a2 0x138c33687090df6)) (q (w 0x16b430b863080af 0x19b40bd82950aba 0x1bf4272870709c6 0x69c38486fb013a) (w 0x18f4309840682a3 0xf54025888b0bf6 0x12e0bd855d0812 0x102402588671115)))) (q (q (q (w 0xe24326819b05ae 0x15c0a8837d0702 0x15ac0e587030dea 0x1bf427287070aba) (w 0x1c2414a86fb013a 0x12e0c284e30cda 0xb5c14284d90e01 0xabc22481890aae)) (q (w 0x15ac362804b0d52 0x12e0c287090df6 0x1bfa02bc3910e11 0xa542ae83870436) (w 0x1f441e141518706 0x23c433688610302 0x15c383849f02a2 0x10342b581cb07a6))) (q (q (w 0x12c346809d0dfa 0x1be202bc709052a 0x1c242b5805705c6 0xf841e186f880af) (w 0x32c3ee83c90c1a 0x154c28284bf0772 0x72c35482af0892 0x1a340c0840d0ad6)) (q (w 0xf540258861052a 0x1bf402b826b0cda 0xf5449b8709013a 0x60420681cb10c2) (w 0x1a3402b826b0cda 0xa5404e86fd0096 0xe44383404b8e12 0x1c3437d87090096))))) (q (q (q (q (w 0x15e2c088e88097 0x5461f384a50a49 0x1e920c2c56f130d 0xd9c1b1819b8f62) (w 0x72e1c48828834f 0x8ac0c7807d0851 0x7ce02c832a83db 0x258a109c4370cfd)) (q (w 0xcd40de421b80be 0x134c22288a2837b 0xab62a684f48553 0xc64191802f05f9) (w 0xb8e18683ca85a7 0xdf60d082370129 0x21a1c0c52d060d 0x1f7442743878432))) (q (q (w 0x1f741dd43918c1a 0x9bc0fa820e8787 0x4741d980e6841f 0x254a08ec437078e) (w 0xc9e1b583cb064e 0x18b2203c6cf01f1 0x6c43734015802a 0x10a644a87448363)) (q (w 0x43a25fc1a500cd 0x67436f40dd81ba 0x13364a481b0821f 0x15ca271c50f0ead) (w 0x15dc10244e58a1e 0x1ae0f8806a840b 0x22e20f8c5670c45 0x10cc100454d84ce)))) (q (q (q (w 0x15ce0ee86ca8403 0x10f22d7c1951059 0x68c30041918322 0x8fe1d8823e887b) (w 0x25ba0d3c445034d 0x98442d45cd8a1e 0x17ee2ae868a8b9f 0x4821b7c44b06dd)) (q (w 0xf5c0ab412187a6 0x66e222819a82af 0xc5a225c1b10fb1 0x974460431787d2) (w 0xd262c2834887d3 0xb9a020c1ad0081 0x98c48c41ad84c2 0x101e075840685cf))) (q (q (w 0x18062b6852d12e1 0x131a30ac7710c29 0x60c32946238b02 0x5bc08d807b027e) (w 0xa043de411b82d6 0x5ae06185bc827f 0x99c147858305a9 0x10e412488d88c53)) (q (w 0xf1c1ca83108493 0x141419a847508be 0x49e0c38126872b 0x224a316c26b0d09) (w 0x153c3168525064a 0x1fe445e82750a5a 0x11dc4a2834d034e 0x1a141ee84370ad2)))))) (q (q (q (q (q (w 0x175a316c6850346 0x1b24026863181e6 0x97c06986630eee 0x24da31ec1730166) (w 0x10141d1874707ae 0x18f40d2847708f6 0x15a41ee86a302e6 0xe8e059825f086e)) (q (w 0x67c3fc81a708f5 0xf744c584150836 0xe8c31ec4370ad2 0x14c48788fe8747) (w 0xa52320c74707ae 0x262c09842958a9a 0x16a40ae809f0136 0x69c3fc81290762))) (q (q (w 0x15a41ee843708ea 0x27e15f85528137 0x262407787230a0a 0x57621b856907ba) (w 0x106c32080ad0d45 0xc1c2768475080a 0x2604391848704b6 0x10dc2a7833507ba)) (q (w 0xe8c35f425b8ad2 0x13fc3f7872d02c2 0x5740b883dd04b6 0x96e2b484370aa6) (w 0xc0c18382bf0fd9 0x10dc2b4855304b6 0x96e19a815d0c5a 0xa5631683a30529)))) (q (q (q (w 0x121e0ae83030f01 0x155c0b082950d7d 0x260439684871126 0x96c27d850508be) (w 0x10dc2b483dd02ba 0x58631e842682bb 0x15343ea83a30139 0x584296862d0ad2)) (q (w 0x27404d8476813b 0x26e21b856907ba 0x57423b834d08f5 0xf742b484370136) (w 0x27607a88988137 0xb0207ac8051311 0x26c3ac415d893a 0x17c328409b8f36))) (q (q (w 0xca41a986a682c3 0xa562e7877684b7 0xb6c0f282150499 0x12743bb42158c52) (w 0x159c26782568583 0xd4e1ac809084af 0xd6602d80550bfd 0x3721d1c56f124d)) (q (w 0x13ec47640dd8316 0x11de27f86aa884f 0x4be07083e3025d 0x1d643cb87db04d1) (w 0xf0c2f78906890f 0x1e1411686550eaa 0x67c14781e505b6 0xf442c182f10da2))))) (q (q (q (q (w 0x1bec2888053093a 0xfc41f780e910b6 0x9a276c31501d6 0x3a442d86fb0da2) (w 0x99c18a80eb07de 0x3a442d86fb0eb2 0xc5407583f107de 0x195410686b08acf)) (q (w 0x104447f817f02e6 0x99c2c184ed0d2a 0xbc41e886d10ace 0x216c37d83f100a6) (w 0xc5407583ef01d2 0x99c2c1821487df 0x1d5c0cf828f0a22 0x1bec05180bd0e96))) (q (q (w 0x98405686950166 0x8561e185a4815b 0x17343ab43f181fa 0x1bec38b874b0afa) (w 0x1d6405683ef0b9e 0xeee1eb83ba87df 0x1d5c35882670691 0x21a4c6d101a6)) (q (w 0x6e417e85e9019e 0xd243aa84bb090a 0x220c0b883610062 0x187407e80f908a6) (w 0x182430285ad0ba2 0xf5c17887130776 0x2f43a583ef00a6 0x2b413085cf0df6)))) (q (q (q (w 0xc60d080608003 0x253a030c4ff01e9 0xbe44c440ad8a32 0x3d62fd81210856) (w 0xc8c2f6836105f9 0x29e07680a7063e 0xdba076c0bf0b71 0xe02090c0df055e)) (q (w 0xd9404041b9867e 0x24c0468351074e 0x512040c07b00aa 0x1da17ec23d0176) (w 0x864390809306a2 0x1de32e828d041e 0x99441587050eb5 0x68405d82e900ee))) (q (q (w 0x1de06080c30da2 0x68403b882b0d71 0x8b203bc2650da2 0x24e148851303ca) (w 0x83e02582650c21 0x1852116c65d0095 0x1cda174c3a10946 0x12a1a4c74d0002)) (q (w 0x78400743518522 0x8c416b41e1847e 0x14b42a94361851a 0xdbe2bc881686cb) (w 0x24ba155c2ab0509 0x3841714381888a 0x10241c88464874f 0x1e541f687488723)))))))) (q (q (q (q (q (q (q (w 0x15c39e43bb84d6 0xfb6404826b0e86 0x15ac29284a50ef9 0xfb436d880904d6) (w 0x1c5c39c43bb8776 0x129c31143ed8ce6 0xf843aa43ef8fce 0x114c4ab879488a7)) (q (w 0x1d0c025851104ce 0x18ba1f7c04b07de 0x1a3c276c30309fa 0xf9c2c184a50132) (w 0x146622081b88a27 0x13b604c84ed1025 0x114c3aa877d094a 0x159e2b5879488a7))) (q (q (w 0x114a2bcc4090771 0x225a229c7430ace 0x2cc204860710f6 0x2294200858a8acf) (w 0x1d6c01fc943007e 0x159c3ac86d10b02 0xfe2c0803e8803 0x10061f7840108a5)) (q (w 0x15e22b3c4890a65 0x2cc36485d7101a 0x17ac131876d0f02 0xf8428e84fd0072) (w 0x235a2c5c4a70b02 0x162c20045a98892 0x1cf2200c45307de 0x10ac0ad458b899e)))) (q (q (q (w 0x34c04680cd00f2 0x1abc038873d02f6 0x1b3415082af0bca 0x1ccc39e4079846e) (w 0x1e4046c8ab0a06 0x24ca03cc58b008a 0x23415786af02f6 0x1e612f858b00f2)) (q (w 0x1abc39b84570965 0x2363a486cd035a 0x192415087250d5d 0x29405781e305ae) (w 0x1b240da859304f6 0x16dc3fe85df0682 0x194c11b80790b6a 0x1cfc3878581011a))) (q (q (w 0x1e60db874904be 0x6dc03c88b30b49 0x46c066837280f3 0x1cdc3578457055e) (w 0x175c06580d30b62 0xa04206813f05ce 0x1cec03c86930156 0x114c12f85810e92)) (q (w 0x1d2203cc3ef0802 0x1b3403c8747007e 0xfe1ea84530802 0x1e634381f10cf5) (w 0x19cc03c83e10ce9 0x114c1dd803f00f3 0xc4c01d812a807f 0x1d6a046c3a10bce))))) (q (q (q (q (w 0x96c494808d03e2 0x23625383a108fa 0x23418184370f05 0xe84494847d04b6) (w 0x7c43af408d894e 0x2362c0808d0ed6 0x2341f383e10e95 0x2961ee8736811b)) (q (w 0x1d2405281f10e79 0x114c01f808d0e72 0x1d241e0873c807f 0xe8c2398738811b) (w 0x1cf43a481f104ae 0x23416782bf0f4e 0x212c2d2408d807e 0x22aa052c0b3131a))) (q (q (w 0x1ccc26782bf0a06 0xfc3a7875b0782 0x196c0c786b6815f 0x16ac4c6846f01a6) (w 0x2cc1ea86c90bae 0xe413181710eda 0x129c2c0851d09fa 0x134079411b87c2)) (q (w 0x1adc32d85d701a6 0x2cc0c981a50d92 0x98c0b8876d0ebe 0x147427e80390236) (w 0x2bc1f084a70b02 0xe2046c03f011a 0x23403c40af89fa 0x129c26340798776)))) (q (q (q (w 0xfb2046c5810ce6 0x1d2a079c7370a9a 0x3cc18d87ed0e2e 0x1e40258267011a) (w 0x204a046c3bb0b02 0xe427e852305a2 0x1d543be83e1094a 0xfe01f808d0e86)) (q (w 0x22418181f30029 0x16400a408d87c6 0x4a2079c1610222 0x4bc00a411b8882) (w 0x52094c9230e5e 0xf8c094412b92d2 0x245c126412984ca 0x56e148861b0f92))) (q (q (w 0x11f20b0c03f0f21 0x260a0d6c47b07ea 0x6ec0b541f18862 0x16042b584de8377) (w 0x95e1ec883083e7 0xd9212dc09b0ed1 0x21d429942918866 0xb461ce847c8543)) (q (w 0x542173c05103a9 0x2bc46541518b06 0x1b6430e824a815f 0xa843984313836e) (w 0x1cda150c4bb0822 0xdce3a686750b9e 0xe762ea861d0c75 0xe8e34985cf0d31)))))) (q (q (q (q (q (w 0xf2417c842b1079 0x10242b343d98796 0x1aba1f6c0b30976 0x2962e780a502f6) (w 0x14408c81950cc5 0x104429c43ef808a 0x4e40a444018502 0x10c628487e08273)) (q (w 0x143c39c83e10fa5 0x187442844538ed2 0x1a1a125c1b70496 0x11ce3bc87490b9e) (w 0x129e39984cf1205 0x1aba259c3730095 0x210423e44c78b9e 0x128431141ad835a))) (q (q (w 0x218c2cc858e89bf 0x65c08c8795008a 0x2dc0f1886b00ae 0x6d42c980a30152) (w 0xf94352839d0d92 0x6dc42d84730496 0x1e34016849d05e2 0x1de412e87490eb6)) (q (w 0x1e6c10284728a47 0x1472239c75b0a46 0x1d6a291c50f0aea 0x14ce239804b0a9a) (w 0x1de43ca81cd0f89 0x1d6c134851b0942 0x1dac1e984730096 0x12a2bac7490a66)))) (q (q (q (w 0x1dac239858b8e2e 0x14ce2ba86870a66 0x14ca03cc4e100f1 0x1c522bac75b0a26) (w 0x225c3ed84bb0936 0x12c0db807902c2 0x1dac43587790e2e 0xe427e88130aea)) (q (w 0x14cc1f08315015e 0x6dc24140798eb6 0xdfe133837e8907 0x218a092c5810249) (w 0x14ce0db86c910de 0x1202014c0290095 0x112407244818976 0x148e1ee85228aeb))) (q (q (w 0x1494025856b08e5 0x11ce13580af0a36 0x163a2ccc56b00f1 0x6d42c9804503c6) (w 0x2dc2e1859d0232 0x187c3c580a30152 0x6dc36c83130a66 0x1664134804b04ba)) (q (w 0x1ce43b282f10976 0x2bc016875d0ec2 0x572189c26b00ae 0xd04022827b08c6) (w 0x28c2e1859d0232 0x6dc43185330c3e 0x118e07080148683 0x1e421b890b01dd))))) (q (q (q (q (w 0x160c45a84fb09fe 0x9ac23984970626 0xc4e21b807881df 0x212402483450449) (w 0x6d42c981e30b1e 0x2dc30f85c30b3a 0x12ec29984850152 0x12740db82f1005a)) (q (w 0x236c4bb81ac836b 0x67c46e81b50d02 0x19e4178824b0cce 0x1534289804b0ce6) (w 0x19f433b80e90b06 0xf7433b40ef81de 0x1d2c077c0ef07ca 0x1cdc1788340835b))) (q (q (w 0x149424b815101d2 0x160c29085110096 0x6d433943418346 0x144402583410cfa) (w 0x160c07781510a42 0x19d20a8c1ad01d2 0x3bc0a8834184d6 0xd04475875482a3)) (q (w 0x5460d680ef02a2 0x3bc0a883eb0ce9 0x17944554151835a 0x3bc3a641ad89b2) (w 0x8143a540ef82a2 0x20cc0fb41518ede 0x1b3c3da886102ba 0x19cc07481a5033e)))) (q (q (q (w 0x3a424141f78096 0x21821a0c67305e2 0x7dc1a080a30de2 0x12c09284970cf2) (w 0x22242a683dd0a46 0x19dc432850f0cea 0x3bc12d87c102a2 0x4964b3801481df)) (q (w 0xfe20a8c46305c1 0x7320fbc02d04fe 0x36c170427f87a6 0x82c2f7415182a2) (w 0x23cc095434192aa 0x2074060828f0e5e 0x1c1432f40c1832e 0x17bc34f8955032e))) (q (q (w 0x914105824b04f6 0x10241e982f1073a 0x9ac01f8773036e 0x2422095c56b0362) (w 0xf6427382f9038e 0x1964028817d0be6 0xb561c1870505aa 0xb540fa81ad0509)) (q (w 0x1a640cb84eb0442 0x9fc1e986b50916 0x16a427f84fd0362 0x974095855d09f6) (w 0x1fcc0258525092e 0x15c03c89570ad6 0x6b6077826b07ca 0x1c14110863709d1))))))) (q (q (q (q (q (q (w 0x1884349819709d6 0x14d4394827b0502 0x6c439d888d036e 0x4ac05781ad0aba) (w 0x12c292849704ba 0x15c03c856b0fe6 0x1024077826b07ca 0xd64413412b81de)) (q (w 0x65c06d81d50232 0x28c351859b07de 0x20bc4bf890f0816 0x15c3c987470582) (w 0x9ac1f28777036e 0x6b610284870096 0x2d439a83ef0d45 0x82c4bf85ef0146))) (q (q (w 0x1ddc3a383d3121e 0x1e4c025825d035a 0x4ac3a384870582 0x8141f280af00ae) (w 0xb9a095c26b01de 0x12c32a825d036e 0x141c29587a30f0a 0x88440a841f1032)) (q (w 0x1b440cb8821052e 0x25fa0d6c7550e9a 0x19520eac25d016a 0x1e44a8815b00ee) (w 0x12c205820b0bde 0xbc40d6869503aa 0x20243a687550b46 0x9dc0cc830f07a2)))) (q (q (q (w 0x3bc3ac850f0aee 0x1d3203bc12b04d6 0x137c0adc755039a 0x666077812b07a2) (w 0x6d43aa83c100f1 0x664025825d0e9a 0x666095826b0ea2 0x6b6382881b0d71)) (q (w 0x666404819900ed 0x14920dac12b0e6d 0x9ac0da84a50b32 0x3bc1e9815a836b) (w 0x6d413580570256 0x3ba02bc0770332 0x1de02b868104fe 0x143c33587a100f1))) (q (q (w 0x4ae02b80770d0a 0xd7c02489650a7d 0x21842f788870e6a 0x90412e897f0416) (w 0x1014178849f005a 0x1a1412b812b028e 0x1a0418a80ef00ee 0x8c43d7407780ae)) (q (w 0x6240b782b105ae 0x19e2095c285055e 0x13ca03bc05700ee 0x1dc415f85e50406) (w 0x1e425383c1099e 0x19e44bf80a310c2 0x188c258804b0cd6 0x15c03b84a10b02))))) (q (q (q (q (w 0x17642208420828f 0x11542678771019a 0x7da066c4a10b02 0x1e20adc0a9016e) (w 0x19d4077866b019a 0x3360a3805700ee 0x190c11b83931159 0x17bc443895509a2)) (q (w 0x25fc178820b10c2 0x10140668679093a 0x12c2588257028e 0xc5403b84a10c46) (w 0x13b203bc05701de 0x19d4066c4a507c2 0x166402b80770ce6 0xf84218803880af))) (q (q (w 0x110413a80ac8073 0x3c1a140778a92 0x106c4688415015b 0x6000874c81df) (w 0xb42056c0130159 0x19c0564147833a 0x19e0ce814711ba 0x3ec02380a701f9)) (q (w 0xf5c01685a50bde 0x12f41e6404780a6 0x99c4ab8078814f 0x29a0a3c04b0a22) (w 0x111441f40a7850e 0x1b4c03c419989ae 0x28c1e141b58096 0x170c1cb81b306fe)))) (q (q (q (w 0x195c4a885f70bde 0x145c0f2878504c2 0x99c1e8851100ae 0x1ce424c82f10362) (w 0x1d940a3874b07c2 0x6d4025828f09be 0x156c15087c0836b 0x1e40d68656839b)) (q (w 0x17bc023889902e2 0x6c413383d10786 0x3ac179849905e2 0x6d434b81cd04c2) (w 0x51c3a583e10e72 0x15c02584df0eca 0xf9c1a440478eba 0x12c02b80470a9a))) (q (q (w 0x1c5c02b4047828e 0x1d1a023c04b008e 0x186a0a3c75907c2 0x175415b861d1142) (w 0x1294364849b101e 0x97c259874d10f6 0x3ac02382410a1e 0x6d62af88a500ae)) (q (w 0x1cec052c0d30149 0x6d41f0844908ae 0x1e4059825f1006 0x131a0dac057008e) (w 0x1cec496825f014a 0x73622780ac814b 0x15c02383e10149 0x235c0c08856814b)))))) (q (q (q (q (q (w 0x2b420b83f50d2a 0x1e840a08405089e 0x97c0da84d7014a 0x15c05983d10a1e) (w 0x1e429384cd008e 0x1cda052c03f09c2 0xf7422941b5909a 0x29629880a5036a)) (q (w 0x3ac052831506e5 0x2b20dac04700ae 0x1d720eac417083e 0xf74052825f10b6) (w 0x7960238057036a 0x11c02b85cf0149 0x24dc49686b4814b 0x1bb420b86990302))) (q (q (w 0x1e842028141089e 0x97c05981e5014a 0xf442878057008e 0x1e42af8199099a) (w 0x204c1b940a5836a 0x3ac023850f0aee 0x7320dac0a500ae 0x66425280770282)) (q (w 0x17c40a1855f0a4e 0x13940d881b500f2 0x216c39c4077814a 0x21cc20340a58eba) (w 0x7cc04c862e8287 0x26442528491042e 0x12944c886a706ce 0x157443d8566836b)))) (q (q (q (w 0x2cc204803f0976 0xc0c3ac874b0e9a 0x15c023825f036a 0x204a0dac31500ee) (w 0xcb20e6c4fd0b32 0x185c17585ad11f2 0x7961ea845b0c6a 0x23ea0dac1cd0369)) (q (w 0xe40ac85d70196 0x1d6405983d5112e 0x96c02b804704be 0x1ddc02381b700ee) (w 0x225a0e6c1b500ee 0xfc25d849b0e2a 0xc5402b875d036e 0xfb20f9c047039a))) (q (q (w 0x15c12f874d10f6 0xc5401f855d008e 0x7920fac1cd03e6 0xd340a685f50812) (w 0x199400e801b06ee 0x10ac22880e3066e 0x15ac16380cb006e 0xe40578159014e)) (q (w 0x6c40fa8303019a 0x90401f84e10aba 0xc5402b804704be 0x6d419c8335094a) (w 0xffa00ec1f3039a 0xfc270819f01de 0x18fc2004037862a 0x11c12f813f0b3a))))) (q (q (q (q (w 0x7404d84bb00ae 0x1d3418a803f00ee 0xdc34a801d0a26 0x13f4317830100f2) (w 0x160c28988130132 0x1d2a00ec4a5003a 0x225c2eb880d0af2 0xf9c1e880570166)) (q (w 0x1dc00e814707c2 0x1d3402381b7062a 0xfa00ec01d07c2 0x14e42ae806b009e) (w 0x5c2c3859f104a 0x3dc40f80cf01aa 0x16ac2d8863f01fa 0xa0420685d70b3a))) (q (q (w 0x2ac12f802d027e 0x5e02b8181008e 0x743a3805300ad 0x243c327402d80ee) (w 0x97c1ea8017005a 0x11c02b801d00ee 0x5c207825a802f 0x15c023825f00ee)) (q (w 0x168c0db8480805b 0xf5c01f84e10e76 0x4fc2ea861d003a 0x97c03b801704b6) (w 0x5e0168057008e 0x15c00e82950e8d 0x159a016c04700ee 0x2cc2048037836e)))) (q (q (q (w 0x24da01cc4bb0aba 0x1024059825f02f6 0x16943ee8578809f 0xfa035c0b302ae) (w 0x1e7448d40398072 0xe439d407788de 0x7402b804704be 0xf3c186812a8073)) (q (w 0x624282855710aa 0x32c2d482af0892 0x11c027806b0d6a 0x1cec2b584cd00ae) (w 0xf540168699003a 0xe2027c07900ae 0x11c12f804f10b6 0xb600b8057005a))) (q (q (w 0x194c25f80ef00cd 0x6dc42585bb072e 0x160c27085a30e76 0x1ce4349803f07ba) (w 0x7402b804704be 0xf341b186ec8073 0x1ad421c824911b2 0x50a027c0cb01a6)) (q (w 0x19e25f8689080a 0x1bb420d83131315 0x97c42d804f00ce 0xf5c02380b3003a) (w 0xf742c188dd00ae 0x97c05283a3033e 0x15c0598039003a 0x6242e24039808e))))))))) (q (q (q (q (q (q (q (q (w 0x5c0168038808f 0x1cdc0008056802f 0xdc2000c01d002e 0x84c34e81a707ee) (w 0x21f40304017886e 0x10dc00ec4fb1312 0xecc07183c8805b 0xa042e9813e8073)) (q (w 0x12a4292404f8822 0xa3c02540578002 0x19e133804a80c3 0x1ae00084330371) (w 0x1d203cc0df131d 0x62c2dc407585fe 0x26e11e804a8133 0x12a052c57b0589))) (q (q (w 0x15c40d340a784ca 0x93c02540af887a 0x33e129804a819b 0x12a06ac2510095) (w 0xa3402540e38506 0x3de12a804a81df 0x12a07ec24d0095 0x2ec02540c5818a)) (q (w 0x30e061804a8177 0x12a095c5110095 0x1efc025413f8476 0x51e3fb804a8287) (w 0x12a0a6c24111c1 0x7e4025415791e6 0x5ee3fd804a82b3 0xa7a0c0c8cf0095)))) (q (q (q (w 0x1f2402541898482 0x2f605e804a8317 0x12a0dac7630095 0x83402541cd8d86) (w 0x5160a2804a83cb 0x12a0f9c6bb0095 0x28402541f58fea 0x7de134804a8143)) (q (w 0x12a0fcc31b0095 0x1cbc02542038dca 0x886393804a841b 0x12a11dc2410e35) (w 0x9b40254027804e 0x9062de804a847b 0x12a124c51b0095 0x1534025424d8532))) (q (q (w 0x946243804a849f 0x12a129c4270095 0x5ac025425588ee 0x4a6094804a82d7) (w 0x12a12bc3610095 0x24c02541bb8376 0x99617e804a8127 0x12a060c0c10095)) (q (w 0x59c1c3404b835a 0x6b611d896882cf 0x2440fd809b01ed 0x5a415e82a7026e) (w 0x1d3a09bc19100fe 0x1a2405641698002 0x11a207fc57d01fe 0x5c21b811d0006))))) (q (q (q (q (w 0x84c1b6838b066a 0x116434e856307b6 0x7ee1c58272802f 0x25d40fd88470371) (w 0x11f20dcc43708f6 0xf6c45f88dd1226 0x7b4116421384e2 0x24ac103832883db)) (q (w 0x1edc046423b8e8a 0xd3c2a2408d8606 0x69c0a086e3069a 0x156c2ae87990f2e) (w 0x1512133c7910dd6 0x1bac3cb87db0282 0x89c2c484bb04d3 0x1124462417d82fa))) (q (q (w 0x10ac0b5815084db 0x1a0c13686bd02fa 0x6cc0db827b0b16 0x18843d487290a76) (w 0x1bac13484bb09d2 0xc0c113849b09c2 0x3240e3855884db 0xf1c28283cd09ae)) (q (w 0xf5c07c41c78606 0x105408742718146 0x684107410f8866 0x14b4220854e84e7) (w 0xa4c09c814e84eb 0xd3416e413983ba 0x4420eec437087a 0x9de02c83e301c2)))) (q (q (q (w 0x2e605f80b9066d 0x3520b4c1690ead 0x1f41a942838136 0x63c11681ed0456) (w 0xbe017816c80fb 0x25ca0b6c1fb08e9 0xe0c377418f874a 0x22f411f831083db)) (q (w 0xe54164422b87ba 0x8fe28283c708ea 0xa1e192835d0609 0x8ae000833f0455) (w 0x66e18284d30335 0x10dc2b1820102d9 0x135c056416d87b6 0x5b434e80170832))) (q (q (w 0x8062f5879882db 0xd1c00780090875 0x10dc154836f0026 0xf6c09683a10402) (w 0x43cc42018afa 0x4b4100816d0f06 0x5a4075857d07b6 0xaa41b7846a8403)) (q (w 0x10dc096816d0742 0x5b62be806307b6 0x68c18b826b0b95 0x11540b684e30cea) (w 0x18c3ad416d862a 0x5b6100816d0d0e 0x5a2100c005091d 0x433d428d80c6)))))) (q (q (q (q (q (w 0xa3414ac683051f 0x1dd4000876c8533 0x5b43a2885b053f 0x1cf2150c29904be) (w 0xa7c15085cf0002 0x1dd214cc29902da 0xa7e3a2825f10b6 0xa8620c88c90a89)) (q (w 0x64409b84710b2d 0x10d426e823e826f 0xfc43a241918a0a 0x1a0a158c7750d06) (w 0x225404e42bf8926 0x21b405882f101a6 0x1af43a287910cc2 0x27615f87750d06))) (q (q (w 0x5c40cf81a50326 0xd440b6828d01fe 0xa6c48f40ff8532 0x4c1a382e50876) (w 0x3fc26081e10012 0x7d42a285050322 0x93c146835102da 0x3fe2be812d0532)) (q (w 0x3fc14c824f09e1 0xd1c07385608323 0x39e00780090026 0x31c0d781ab01ed) (w 0x12ac27b41ab867a 0x7864a08540835f 0x78429e84c3078d 0xd4406a80f7059e)))) (q (q (q (w 0x26e04d83b30bfa 0xecc04d80970791 0x39c46d838f0532 0x4b407f84190322) (w 0x25e2be816d051a 0xc2c27c81e101ed 0x25c06381ab08be 0x107414c85fd06a2)) (q (w 0x3fc20c819101ce 0x5b4146857d025a 0x6bc1678092812f 0x8041e683710612) (w 0xe3c46d8097000e 0xa340b6819101ce 0x15f40968299049e 0xa22049c0ff0832))) (q (q (w 0x24c0c9892d11b6 0x3fc20c857d025a 0x704064877e8127 0x19840bf82270b66) (w 0x32c34186a10f22 0xd8c21483cd0d9e 0xafc0ed80e906ce 0x5b41468299049e)) (q (w 0x2b425f8435083a 0x3fc20c812d0126 0x69c3cc40978afa 0x11ec0b8809c8137) (w 0x93c146816d0136 0x12fc21a841d0532 0x10640968093015a 0x24e04b857d01fe))))) (q (q (q (q (w 0x5c40cf80b10561 0x8f40584097857e 0x16441e7409b8146 0x141406286e306c6) (w 0x8f410182a108f2 0x1a8421c841d028e 0xac40bc817f0d7a 0xd442be80970136)) (q (w 0x1a0c02980e9057e 0x5b4146824f0e8a 0x25e14c824f0cc2 0xad4371821906b5) (w 0x231c23c8439086a 0x1d04294852b057a 0x15f40c581f50a8a 0x93c37585fd06a2))) (q (q (w 0x32c09b409d834a 0x16b435e80f900fe 0xefc350860902e6 0x104c233846d127e) (w 0xac404e8405083a 0x1dd4013809b05e2 0x1d140298097034a 0x17f41a886eb0d06)) (q (w 0xa3414c824f057e 0x9e074809302da 0xa3401383490ce9 0x20243f4402782da) (w 0x150a03fc0e10e8a 0xba049c5411242 0x6619183190032 0x108a017c30312f1)))) (q (q (q (w 0xc7a04bc335067e 0xe3419540338066 0x2762b581f68137 0x3160b4876b0ece) (w 0x10dc2b881b50aa5 0x3261278798818f 0x1c00f8253018e 0x3140d183df0232)) (q (w 0x3160b480a70186 0xf7c063c20d0ffd 0x39e053824f0346 0x7dc13282cd0419) (w 0x39c338876707ca 0x3160b480a7018a 0x1d2073c0010ebd 0xd5c30d407585ee))) (q (q (w 0xcaa07bc3510316 0x10a07fc355069e 0xaec2a88217043a 0x334082822d059a) (w 0x13fc00680a704aa 0x17f407b40cd8a16 0x4b6073876681ef 0x45c42284370191)) (q (w 0x29c0d183df01c2 0x3160b480c5025a 0x32627f850b01a9 0x9340cb820f0181) (w 0x6ea06ac0a701d6 0xb0c0b7412d81de 0x145203dc07b0102 0x68403d4081831a))))))) (q (q (q (q (q (q (w 0x31a03dc0a703ca 0xa0a063c3e3025e 0xe1442141378176 0x16c1e886610306) (w 0x206206808100f2 0x1d14404860b0795 0x51e3ff80e10dd6 0x5b606d80e10ffd)) (q (w 0x12741e982f10681 0x5e630183b682df 0x68410682210249 0x7dc2c083e5014e) (w 0x4a609484a8824b 0x51408a850b064d 0x9241f28001014e 0xfec0de8074828b))) (q (q (w 0x12a430583cd00eb 0xb34132801501c2 0xf9422a8129031a 0x160400086dd0492) (w 0xeac195419183ee 0xa1a0c9c3c5037a 0x4c40c984f90806 0x4fc25484c91222)) (q (w 0x55c0a285070a16 0x1b7412481f302d6 0x4b400281250002 0xa421280c300f2) (w 0x7dc2c080c1040a 0x4a2014c0a707ca 0x16040c88029059a 0x1e6400081f70492)))) (q (q (q (w 0xa6062845502d2 0x45c25a8035043d 0xd616582cd0a96 0x5f203cc09d0efd) (w 0xcac3c8837704ce 0x5bc3a2823b01fe 0x109401584970eea 0x15442818253091a)) (q (w 0x4640d082cd0cc2 0x3bc2f28455014e 0x94403086a1081a 0x8b403c84d906a2) (w 0xe04220842b0dd6 0x30c04e84490d7a 0x1eac25c835c8183 0xf4c1c283ad0ab6))) (q (q (w 0x10943a2820f0472 0x6c08182530cc2 0x7c02d805f0042 0x115405383c50182) (w 0x1bac07785e504f6 0xe041a88251081a 0x1a8422486bd02ee 0x6e061809d00c2)) (q (w 0xb3400f82530aa1 0x30c00d8627022a 0x136407785e5014e 0x274375822d00f2) (w 0xd428285508037 0x6c0b6833705c6 0x11041c081350142 0x38c03080a70892))))) (q (q (q (q (w 0x1e426c80ef0bca 0x6e04e86eb045a 0x13ec28382cd0301 0xfcc0a885590aae) (w 0x29c03c84d90036 0x1bac07785e5045a 0x204458401b813a 0xe0c2ae840d1086)) (q (w 0x1e4435080a70186 0x1554330401f813a 0x5c40bb81830d7a 0xe0c00f816d1086) (w 0x9ec1f987910aba 0x1bac07785e5045a 0x1841e886a1081a 0xd44128809d0036))) (q (q (w 0x862fd8774803f 0x198401ac16f0ee9 0x843c8827300f3 0x6c404801f0856) (w 0x18412886a1081a 0x27437580c506a2 0x4d200dc1690052 0x86050801f8412)) (q (w 0x94433084090069 0x1bac05381cd04e6 0x7f40494081813a 0x50c3ed85270c36) (w 0x24e0d9850104a2 0x1f6c29380f71031 0x1eb405382510286 0x18e404980fd020e)))) (q (q (q (w 0x29c3ba82f102f2 0x1982049c79107a2 0x5dc0c186bd00f6 0x11540f684650856) (w 0x1e442ae83830dd6 0x274049407b8d42 0xa400d88090102 0x942040c169018a)) (q (w 0x24e20284090316 0x1794360812d02a1 0x73449880970702 0x50c3ed818b01ee) (w 0x27437580a704a2 0x9fc3ba409781aa 0x1dd2071c7910183 0xe2402181c904da))) (q (q (w 0x182c07f8661010a 0x38c3a280590062 0x1fa021c4450702 0x4dc09687ff01c6) (w 0x11240214085814e 0x4b40b687ff010a 0x14c421286eb03b2 0x25c3c8855d01aa)) (q (w 0xa404e80930102 0x4dc062816908aa 0x1dd2021c0a70036 0x6cc0e5860d129a) (w 0x14140668661092e 0x164018860b0696 0x1bac3a28147018e 0x115404b855d0d42)))))) (q (q (q (q (q (w 0x35405381370856 0x31400d80930102 0xc014809d0702 0xcea018c16901c2) (w 0x30401840598342 0x20422a80970f22 0x274062801b0126 0x1182018c1690052)) (q (w 0x126c4a6835d0c1a 0xac3ba84c90366 0xc419b816b0046 0x11241c086bd02ee) (w 0x109435086eb0856 0x1e442ae80d50a62 0x2740498081012e 0x3140b484550052))) (q (q (w 0x10c053801b026e 0x188407886608047 0x126c25d894d0342 0x55c3ba81b30232) (w 0x157405380c302d6 0x18343ee817a8063 0xf4c03d81150087 0xf3403f88450c16)) (q (w 0x29c09b80230ffe 0xc40b680d50dd6 0x20422a80970f22 0x274062801b0126) (w 0x902011c1690052 0x51c05d80a1003e 0x13fc3d9877501ea 0xc40b6811b0046)))) (q (q (q (w 0x20404b80d50f22 0xa400d809d0126 0x7e0b480c508aa 0x5b43ff811b0041) (w 0x1bac107818d01aa 0xf1404d4021813a 0xfcc08a87450882 0x4b40ab802b006a)) (q (w 0x24c05382410042 0x27437582730cc2 0x30c05d87fe8043 0xab2010c09d0042) (w 0xcbc13c80ff03ae 0x182c10385050702 0x1bac3a2814700fe 0x46c001800b0ade))) (q (q (w 0x10c22e402381c2 0x21e2015c3cd0856 0xac17c805111ee 0x28c07083d3070a) (w 0x51c28580228057 0x25c05381050056 0x9cc330817108aa 0x38408d81330006)) (q (w 0x204010800b01aa 0x634062801b0126 0x274375801f041e 0xf2a011c1690052) (w 0x8c08a803b0192 0x20400f802101c2 0x314014801b0126 0x195a00dc0a702d2))))) (q (q (q (q (w 0x191c359869702ea 0x8612e801a803f 0x4bc00a80b90225 0x1b741358197106a) (w 0x1db2011c3e50002 0x1d7a014c69b0f12 0x2b401180290aba 0x255c28c84ff1276)) (q (w 0x400d87830ad6 0x13840b483e504d6 0xa62b580568047 0xf9413580230e92) (w 0x841dd84e102d2 0x36c193844c8043 0x15c0dc87828047 0x401081a30b06))) (q (q (w 0x13840b483e504d6 0x5bc3bc40218776 0x103a015c4090042 0x8441788699029a) (w 0x7c22e860f106e 0x1b7400d81d709d6 0xe1420483d308aa 0x13ec2d48525092e)) (q (w 0x9ac4ab801d0856 0x5a41f280010ad6 0x15ac02b8021062a 0x5a41f2826b0056) (w 0x432d8021062a 0x8dc275869a803b 0x9ac2b580010dba 0xf94135856b00ae)))) (q (q (q (w 0x1e0c010831502d2 0x16400a401f8002 0x9ac00086690c4e 0x7200ac1a107ca) (w 0x5dc35a401f803e 0x9fc2ae83830722 0x1e52015c0df07a6 0xc5400a802b0052)) (q (w 0xf9400e801f0042 0x56135801b02d2 0x15cc1be836902cd 0x7fc319862700b6) (w 0x624137802303ce 0x149416d82d909fe 0x542c082370fca 0x68400f813b035a))) (q (q (w 0x1b74135801b003a 0x5a41f285310002 0x2541b48086802b 0x6840ec82310ae6) (w 0x15ac3b5401d80b6 0x9ac02b401f8b06 0x7c010831507ca 0x1a5a011c169002a)) (q (w 0x1d7427582f10496 0x6c36e802d03ae 0x8c2928021062a 0x5400f87e50002) (w 0x1e0c0b483e504d6 0xe6c26a40158002 0x8143c0401f8836 0x56000801502d2)))))))) (q (q (q (q (q (q (w 0x111426585030309 0x15bc2f282d68043 0xa61ef80ae8047 0x540cb812f0661) (w 0xb61d081fa8057 0x482018c56900d5 0x654076403b831a 0x15e0ca896c8087)) (q (w 0x6e202cc445038d 0xf7c0ee405b87b6 0x1ee000830680d7 0x23203fc1b102a1) (w 0xc00e408187c6 0x1f6030807c803b 0xd92042c3d303d9 0x64c1d740878bca))) (q (q (w 0x18cc00087fe811b 0x133c28182b88127 0xbb41dc4095930e 0x400a867a812f) (w 0x12401981d08137 0x22a019c5ef0b76 0x5ba045c183027a 0x15742ed409d880a)) (q (w 0x29e3ed88008143 0x1a8404e80a10f2e 0x18ac36480a30116 0x170c13d87fd0b42) (w 0x5741f485bb0b82 0x14412e84e1044e 0x24a028c49d070a 0x26009800f0012)))) (q (q (q (w 0x12a007c06f0039 0xabc0074013834a 0x2b41d48291010e 0xf7c21e806b00fe) (w 0x7621b81b10052 0x6ba014c1a504ad 0x20e2025c38f09a6 0x1ec404a8495007a)) (q (w 0x10dc4c38503099e 0xe6c26284f4807b 0xf601e83090012 0x236c46e801f0011) (w 0xde4217401f8346 0x1c006809280d7 0x3618e80078022 0x106c20a819b0011))) (q (q (w 0x15b44c183db000e 0x34c3704011886e 0x21e1cd800880df 0x15bc13a80210011) (w 0x1f7a010c5d9099e 0xbec190408b832a 0x7204ac37b0092 0x762b881a300b6)) (q (w 0x16a041c2b30105 0x12416f409d8ae2 0x2b600383f28143 0xf2057c27d0a6d) (w 0x7642b684cf0c02 0xf6003843707e6 0x52205cc07111a5 0x12c00440bb82ca))))) (q (q (q (q (w 0x440ce810f1076 0x58a008c2350ada 0x284190404b832a 0x13fc2a340a18632) (w 0x13fc49d83068183 0xf84000851d09f6 0x15fc0f8822a8187 0x8fc03d4087810e)) (q (w 0x10dc23a802d034e 0xf7400085690062 0x11d42868086805b 0xf742b48437005a) (w 0xc6254851e805b 0x102c3c189590d35 0x1ee2878001080a 0x39c03d80010fe1))) (q (q (w 0x136c1c083f280f7 0x1ba043c007014a 0x237c42580a58b4a 0x256449685f90d7a) (w 0x102c05986a10f32 0x1ec3418767080a 0x1ee03d876703d2 0x1ec01388fd0f2d)) (q (w 0x36034800c818b 0x3140cf805b053d 0x1ec34187990ae2 0x316000878280d3) (w 0x1ec2028069005a 0x140c0d48008805b 0x1c2a3895b0516 0x201c05180a68013)))) (q (q (q (w 0xf4440482f104ba 0x65c3cb8297080a 0x6dc016840b0d42 0x22a034c7670eea) (w 0x1444bf86610146 0x247c060407b832e 0xc0c114821b01fe 0x110c03d87450112)) (q (w 0x101406f899500fe 0x9740cb82970f22 0x1c016840b0d42 0x2427f836a8117) (w 0x1c42b283fd08a2 0x20043e7816d00fe 0x28c2d7814b029e 0x1ec256897f0cc2))) (q (q (w 0xa5c202831500a2 0x102c350825d032e 0x1e443bf808b005a 0x1fa004c7670eea) (w 0x2fc198810100ea 0x22a2015c3030056 0x3cc2a3895b0a56 0x2564015814b0f9e)) (q (w 0xae0448197052e 0x200401285650119 0xcc42d7805f029e 0x26241e583a702da) (w 0x1d14181802b09fe 0x1dfc034808b0012 0x1a8414b81970eea 0x1d9c01684050816)))))) (q (q (q (q (w 0x21c3cc40098f2e 0x1e5c004840b0d42 0x1d9c2048767080a 0x18c20887968013) (w 0x7a012c009005a 0x1e6200fc3df0b0a 0xae3bf801d803a 0x2401286a1003e)) (q (w 0x260168015005a 0x24d2012c0970ee9 0x2cc012402d8166 0x1d9c341800907aa) (w 0x18c4123405191be 0x17e14080ab04be 0x2cc3a283d70049 0x9646f80090d06))) (q (q (w 0xa9a031c0070bc9 0x1c42e4069800e 0x1ee003828480eb 0x1dc203fc0070ea5) (w 0x1c170408b800e 0x25e0038140811b 0x392053c00709d5 0x1c2ba40ab800e)) (q (w 0x31e00382e88183 0x1f2064c0070555 0x1c011407d800e 0x336003829c8047) (w 0x1a0a003c0070025 0x1440138797009e 0xed4109401391be 0x14400986a1033e)))) (q (q (q (w 0x134069805e8027 0x67c0d286a10cc2 0x3402d86bd02e2 0x94009855b0f32) (w 0x14401387970d06 0x4e0cf8212801b 0x2d43ba825d12fd 0x9a2012c7450d42)) (q (w 0x57c040834f069a 0x16404b85490dc6 0x1dfc18187990fb6 0x3401283e30a62) (w 0x1dd412e8788809b 0x1e5c3c8855d0d42 0x32026c767009a 0x102026c04d0056))) (q (q (w 0x12dc2a48509040e 0xc0c3cc80419102 0xf8c026877f0946 0x1b8a012c00d004a) (w 0x21a026c443024e 0x2e2027c2a9110a 0x12c1c080ad0526 0x42c0278197046e)) (w 0x15c3ff4051821a 0x35c2c6405781ba 0x5b81b2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(3,9445881507351677247540),(4,14429167669),(6,136353871495221),(7,779209607222534277),(8,42374172999982519535289873139363979409),(9,9445849982156366487709),(10,2039961),(11,631425893449107672498221686936),(12,67963434172371949241304661630266810386),(13,1253428),(14,9150666051479200784537),(15,1085491219684106393),(16,633902378027517761156409909424),(17,9408924948467973193888),(18,136353871527989),(19,2072801),(20,9445746380120664449076),(21,1117024664084471961),(22,1878051628054388761),(23,9408879932815282159817),(24,77380440032895240448311480),(25,1029997548003702126207446581255),(26,1116946040076443665),(27,316950432973871941600806346772),(28,999917878961758355),(29,1148536116372299929),(30,9408924972110761877680),(31,16711024712),(32,42374172999983124219533587742581112985),(33,7969700589106730508421),(35,8080520668436440973452),(37,72845344589571485041041544),(38,5030569958189713816163951848923286),(39,9408979024653212901533),(40,5172628540036448993807932012568721),(43,5030493191700665581533951983501457),(44,9408879927867479810249),(45,1787965338030366724),(48,12684861492),(49,17114325164),(51,16711622708),(52,12819202207),(53,871548476862218111511758970911),(55,10330613561231086444569),(58,140204578291884),(59,2596428233036138033119250622873617),(60,1116971878935396425),(61,12685000861),(62,8154397733216635199540),(63,12483698833),(65,347129557320011837441339113889681342857350),(66,106390195055582319357968457),(68,1040449724912705683),(69,140203907670193),(70,8523395679932774531204),(73,9798992004),(74,99136086640982995744923655),(75,140204712976573),(76,65287861012938631364616325),(77,2039832),(78,1148541614467653792),(79,9445881521098123059361),(80,54500498020118270115408742044502900754),(82,15348127949280084484121),(83,9445881484811152105625),(85,8523395679932774604932),(86,140203907596460),(87,14020102025497213886517),(88,136349912072213),(93,552178082938475752425625084044),(94,53330072469529),(96,9408879927867479416964),(97,633902378322674673534413496521),(98,2081017),(99,1148550411634614473),(100,105016045330589),(102,1148550410560331933),(103,9002839868169239298100),(104,1842008535035191302),(115,16711942240),(116,1843257),(142,631417430082859085714297127046),(143,66497856833787026402869393),(145,56825417196149820615712908),(149,16712114228),(156,52291945368091361583186060),(172,9002839868169843277876),(173,4612163433526550913045),(176,16107044936),(180,214),(182,1117010915356762244),(183,454916894852980753),(199,77380144799411771899371665),(204,9445881522747994726607),(223,11544076420),(233,732891938021799531370871390246),(234,1139542661952815261),(239,1711438235534499917),(241,32038969451238373051219972),(245,9445818437715709124753),(247,126035239624308495823052845),(252,9445854480257496055860),(261,1878056576125435977),(266,1265567026534490132),(274,1783487581959700529),(279,72845455265533977341075596),(295,136904298913844),(301,138555176222816),(312,84630304831551568477339656),(315,7933005263191407755399),(327,16711352344),(330,1245208),(351,136352864862297),(361,812187197062827180696059584580),(375,17281748995341499385625023305551626248),(378,8523395679382683246727),(408,1116979029519540358),(409,15053020595190753755202),(418,1787965339506745350),(442,8892371093253319286929),(446,8892267476372868399240),(460,7969916788280344584325),(462,1391669466240720932),(467,8523368657784918974599),(478,1153060607593439420),(512,1711436585125715997),(543,1148554259522584735),(545,1117015317564457119),(547,7637744766371566289032),(549,633902377990552182424838856854),(580,1715902247910801428),(581,576529475538690077),(599,309519165997544756919495245870),(631,99136086609457797950652433),(636,999917878962077875),(666,38690238422648848235561013),(676,1148538315999994054),(709,6509985817),(711,89464237222579010938388488),(714,2531609),(723,131957436235919),(724,1148555360644817055),(726,3547417),(735,3481897),(739,1783483730447679532),(740,262470492037476332793191841836),(741,9408961008054606307512),(743,55530236583961),(744,3481929),(777,3514721),(780,3416421),(786,9445881487010175377565),(802,88521356574736),(881,136354073264332),(884,4612194980717128130613),(980,3416445),(985,9408812373322977501337),(1003,1153061709118365855),(1006,3416405),(1013,9408812373322373521543),(1023,136349240836228),(1024,633901773527633376707089768596),(1041,38690238328050715803951124),(1060,89464348029144242762154022),(1071,224305607139334),(1076,3514697),(1080,1531279404817907785),(1099,169328347742233),(1100,812122821762932697843544301585),(1102,4722929492202869162004),(1119,1117016417478754461),(1138,633901773527633376707089768469),(1146,85772108734599),(1151,227807566105550905620778090504),(1152,16643924073),(1170,1116971874639929369),(1174,140204712845471),(1178,229254349127700),(1190,15385147569556574478372),(1215,454903698297364500),(1220,1103503968993730758),(1226,544758906216522944908151144581)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755177 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x172202fc0a30771 0x2063d480af03be 0x24b43cb86e90ee9 0x1d143cc87910ece) (w 0x754472897e810f 0x25c2b281990eea 0x3401281970efe 0x88c0e98018812f)) (q (w 0x10b42e483330142 0x1744309808500d6 0xe0c2f085e30b7e 0x54c2324019893e) (w 0x73c2e08613010a 0x16c29b82250486 0x2a40f1801904b2 0x2bc0ef8935016e))) (q (q (w 0x127c1c187a903de 0x9f4257401984ba 0x28202dc823113a 0x16c05480d110be) (w 0x54c12c81c3038a 0x2140358465085a 0xe0c2ee85ef0c1a 0x2400c825d093e)) (q (w 0x1d9c3a287870e56 0x10b404040198f2e 0x21a43098095010a 0x14dc12181d10b82) (w 0x2a41a281e30092 0x7bc2e383b9016e 0x97424f87dd0f52 0x2140aa84648093)))) (q (q (q (w 0xa8c15280490c1a 0x1e1c39580090032 0x1e5c3a287670706 0x25c3cb855d0033) (w 0x1e6404386bd04ba 0x1e443b3874507a2 0x2410587748093 0x265418481d480b7)) (q (w 0x116c21580ab079a 0x2414b805b0c1a 0x65c3c883830efe 0x16e00680df004a) (w 0x141400180990105 0x304224803b055e 0x1f7402f87990f66 0x37c01281970012))) (q (q (w 0x198201dc77f001a 0x2fc04c82f909de 0x21421580ab079a 0x1e5c01d85ef0c1a) (w 0x1e443bf802500b6 0x1e5a01dc00d01be 0x1d9c3cc855d012e 0x25c3cc405b8f22)) (q (w 0x16c01d86bd0032 0x9743c887670e8a 0x1d9c3a283d30092 0xee06f804c8033) (w 0x243b380350e89 0x1c41988046806b 0xec4064806905ea 0xee22186e30076))))) (q (q (q (q (w 0x8bc02b807b0245 0xe7c0398109021a 0xdd411b803b0096 0x2403c80df030e) (w 0x1d9c3a2877f001a 0x2ea023c019004a 0x8bc048833100f6 0x12c1cf807300aa)) (q (w 0x8dc021803b011a 0xee06f818706ea 0x11c01d80350cc1 0x3400c877f004a) (w 0x940278798806b 0x15bc26780208077 0xddc1be40218116 0x163c1698071008a))) (q (q (w 0x56c03585ed0046 0xcc068866104f6 0x9142dd85ef0c1a 0x82c4bf816f073a) (w 0x125c3ba81b705e2 0x243cc808b0042 0x65c3bf87870e56 0x97401d8797004a)) (q (w 0x5b40884033801a 0x8c2c7800f008a 0x198413d815b00a2 0xe7412285bb0146) (w 0x6dc105897f02de 0x8405384970eea 0xcc2ad87990116 0x1dfc3c3800904ba)))) (q (q (q (w 0x1e5c0068025032e 0x6401a86bd0076 0x1d141e987450ece 0x34015800f8ece) (w 0x94006800f003e 0xef41d38330801f 0x1642b281d51002 0xf8c3bf82970f32)) (q (w 0x340128197001e 0x89c1cc86608033 0x56c13b88490ffe 0x25342dd80370146) (w 0x24040db84bb0a6a 0x1642a486e30eea 0x643cb855d0f32 0x1e1c004819704ba))) (q (q (w 0x3404483e3004a 0x1e443bf800f0606 0x343bf801d0ece 0xc0c1f180408033) (w 0x3c00c87990946 0x1db2006c00d0efe 0x19ec000800f8b9e 0x14bc03f40198002)) (q (w 0x29200ec7d70c4a 0x6439e401f805a 0x3200cc00d0002 0x5400c4021818a) (w 0x16540374019801a 0x1db435b81b7112e 0x149c2d4800104c6 0x174192808e8047)))))) (q (q (q (q (q (w 0x1a6432c864500da 0x1dc04983c70b4e 0xe428285570916 0xabc05983d50186) (w 0x1ad422487eb0b52 0x157413183e10002 0x962b5831502c2 0x12ec13180b3006d)) (q (w 0xf5400f402b8aba 0x43c0802b004a 0x8c131831502c2 0x400b80e6803f) (w 0x1224200869a802f 0x1d7c04e80b3033e 0x1db425d81b704c6 0x584000801704b6))) (q (q (w 0xa3c00f828f062a 0x3400c80090042 0x26a004c00d002a 0x138401f8001001e) (w 0x1d5c004c00d0012 0x18c15b811e801b 0x560138796801f 0x3400080090e9d)) (q (w 0x242b880068013 0x2400d8674800f 0x5e00480ce801b 0x4aa00cc00900cd) (w 0x240ac401f8012 0x8e00480bc8043 0x93a012c00903f1 0x242c540278012)))) (q (q (q (w 0xb600480608057 0x6a019c00900f9 0x24014401b8012 0x7ac019818e8013) (w 0x1d2014c585074a 0x18c2ab855309b2 0x8601081be8067 0x1f7423c840510e1)) (q (w 0x3ec17785a506ee 0x23fa01ac2f100a6 0xf5c058841105e2 0x5a01bc6a101d6) (w 0xac3b340178042 0x401280308043 0xfc3cc4001803e 0x82012c31509c2))) (q (q (w 0x1a0c012877f018e 0x6c18a84e1007e 0x6c0108682804b 0x23d404f80168043) (w 0x262427c85050006 0x4c181843f023a 0xf6c21b802f013a 0x843ab801b0ae2)) (q (w 0x32001c7990efe 0x172c000874b0056 0x7c01280c50ad6 0xa52000c0030032) (w 0x8c07340038036 0x3600182610042 0xf401a80111249 0x2b435e823301a6))))) (q (q (q (w 0xafc00180e9019a 0x43a2849d0ae2 0x67c3cc84370eea 0x11fa008c01b001a) (w 0xc44c85ef0c32 0x1d14178849d057e 0x543c884bb0002 0x4e00d8775001a)) (q (w 0x3a4051821504e1 0x14c3ba800d057e 0x6c00180010e8a 0x2c0328446802f) (w 0x3c09c88bf000a 0x241188071002e 0x1af4069877f0066 0x4c3308007003a))) (q (q (w 0x40cf802d0022 0x1e6421b85710006 0x112a002c01b001a 0xa400480f90196) (w 0x1af430482af0b5a 0x5cc1df81710cc2 0x2c401b841102fe 0x3a421b80050d42)) (q (w 0x3400a8571057e 0x1d14178800300a6 0x6c3ba80010f32 0x9c0b440018eae) (w 0xd0002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h32 h42 h58 h59 h96 h106 h114
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u59 (R u57 (R u27 Z3003 27) 57) 59)
  have u63 := (R u59 (R u57 (R u27 Z3012 27) 57) 59)
  have u51 := (R u59 (R u57 (R u27 Z3014 27) 57) 59)
  have u43 := (R u59 (R u57 (R u27 Z3015 27) 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755177 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1111 85),(R u101 Z2322 101),Z3708⟩,⟨Z344,Z1519,(R (R Z2563 u49 49) u58 58),Z3936⟩,⟨Z594,Z1797,(R u121 Z2934 121),(R Z4043 u51 51)⟩,⟨Z790,Z2025,(R u96 Z3308 96),(R Z4152 u51 51)⟩⟩,⟨⟨(R u65 Z65 65),Z1182,(R Z2376 u106 106),Z3827⟩,⟨Z455,Z1553,Z2678,(R Z3958 u60 60)⟩,⟨Z634,Z1843,(R Z3101 u123 123),(R Z4090 u51 51)⟩,⟨(R u96 Z820 96),Z2054,Z3397,(R u96 Z820 96)⟩⟩,⟨⟨(R u65 Z130 65),Z1288,Z2420,Z3881⟩,⟨Z497,(R u96 Z1640 96),Z2793,(R Z3980 u63 63)⟩,⟨Z697,(R u101 Z1896 101),Z3206,Z4109⟩,⟨Z936,Z2201,Z3514,Z936⟩⟩,⟨⟨Z185,(R u27 (R u20 Z1402 20) 27),Z2459,(R Z3915 u60 60)⟩,⟨Z547,(R u37 (R u1 Z1672 1) 37),Z2859,Z4007⟩,⟨Z756,(R u37 Z1959 37),Z3292,Z4135⟩,⟨(R u85 Z1066 85),Z2257,Z3577,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1131 21),(R u42 Z2341 42),Z3715⟩,⟨Z360,Z1533,Z2630,Z3940⟩,⟨Z606,Z1808,(R u121 Z2942 121),(R Z4047 u60 60)⟩,⟨(R u96 Z806 96),Z2031,Z3318,(R Z4157 u60 60)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1206 u32 32),(R Z2381 u106 106),Z3831⟩,⟨(R u42 Z469 42),(R u96 Z1583 96),(R (R Z2696 u84 84) u114 114),Z3964⟩,⟨Z650,Z1865,(R u121 Z3137 121),Z4096⟩,⟨(R u21 (R u1 Z842 1) 21),Z2060,Z3436,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u20 Z151 20),(R (R Z1312 u25 25) u58 58),Z2427,Z3898⟩,⟨(R Z510 u106 106),(R u96 Z1646 96),(R Z2801 u114 114),Z3992⟩,⟨Z718,(R u37 Z1915 37),Z3210,(R Z4113 u63 63)⟩,⟨(R (R Z984 u84 84) u91 91),(R Z2219 u123 123),Z3524,(R (R Z984 u84 84) u91 91)⟩⟩,⟨⟨Z262,Z1436,Z2463,Z3920⟩,⟨(R Z564 u91 91),(R u101 (R u65 Z1704 65) 101),Z2885,(R Z4011 u60 60)⟩,⟨Z772,(R u101 Z1988 101),Z3296,Z4139⟩,⟨(R u21 Z1077 21),Z2267,Z3644,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1158 85),(R u42 Z2348 42),Z3761⟩,⟨Z403,(R u96 Z1539 96),(R Z2644 u123 123),Z3948⟩,⟨Z613,Z1814,(R u121 Z2976 121),Z4080⟩,⟨Z812,Z2046,Z3327,(R Z4162 u60 60)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1222 96),Z2409,Z3866⟩,⟨(R u42 Z474 42),Z1595,(R u101 (R u85 Z2736 85) 101),(R Z3971 u43 43)⟩,⟨(R Z665 u69 69),Z1870,Z3158,Z4100⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2102 121),Z3456,(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨(R u20 Z160 20),Z1337,Z2432,Z3905⟩,⟨Z517,(R u96 Z1651 96),Z2838,(R Z3998 u43 43)⟩,⟨Z724,(R u101 Z1935 101),(R Z3259 u123 123),(R Z4127 u43 43)⟩,⟨(R u20 Z1013 20),Z2223,Z3564,(R u20 Z1013 20)⟩⟩,⟨⟨Z287,(R u85 Z1481 85),Z2475,Z3927⟩,⟨Z582,(R u42 Z1726 42),Z2897,(R Z4015 u63 63)⟩,⟨Z777,(R u101 Z1998 101),(R u96 Z3300 96),(R Z4143 u114 114)⟩,⟨(R u21 Z1086 21),(R Z2273 u106 106),Z3654,(R u21 Z1086 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1169 85),Z2369,Z3776⟩,⟨(R u65 Z437 65),Z1544,Z2659,(R Z3953 u114 114)⟩,⟨Z617,Z1839,Z3096,Z4086⟩,⟨Z816,Z2050,Z3335,(R (R Z4166 u60 60) u63 63)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1231 u84 84),Z2415,Z3876⟩,⟨Z486,(R u96 Z1634 96),Z2753,Z3976⟩,⟨(R Z670 u69 69),(R u101 Z1891 101),(R (R Z3183 u58 58) u61 61),Z4105⟩,⟨(R u20 Z899 20),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3467,(R u20 Z899 20)⟩⟩,⟨⟨Z176,(R u27 (R Z1362 u25 25) 27),Z2443,(R Z3910 u114 114)⟩,⟨(R u27 Z529 27),(R u96 Z1657 96),Z2850,(R Z4002 u114 114)⟩,⟨Z747,(R u101 Z1940 101),(R Z3263 u123 123),(R Z4131 u43 43)⟩,⟨(R u85 Z1060 85),Z2241,Z3570,(R u85 Z1060 85)⟩⟩,⟨⟨Z300,Z1496,Z2485,(R Z3932 u114 114)⟩,⟨Z589,Z1765,Z2911,Z4038⟩,⟨Z782,Z2016,Z3304,(R (R Z4147 u63 63) u114 114)⟩,⟨(R u85 Z1107 85),(R u101 Z2311 101),Z3663,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1112 85),Z2325,Z3710⟩,⟨(R Z349 u69 69),(R u96 Z1527 96),(R (R Z2565 u49 49) u58 58),(R Z3937 u60 60)⟩,⟨Z596,Z1799,(R u121 Z2939 121),Z4044⟩,⟨Z792,Z2028,(R u96 Z3309 96),(R (R Z4153 u51 51) u63 63)⟩⟩,⟨⟨(R u65 Z67 65),(R u20 Z1189 20),(R Z2377 u106 106),Z3828⟩,⟨Z459,(R u27 Z1565 27),Z2679,Z3959⟩,⟨Z645,Z1844,(R Z3102 u123 123),Z4092⟩,⟨(R u96 Z822 96),Z2055,Z3432,(R u96 Z822 96)⟩⟩,⟨⟨Z139,Z1305,Z2421,Z3895⟩,⟨Z499,(R u96 Z1641 96),Z2794,Z3983⟩,⟨Z700,(R u101 Z1898 101),Z3207,Z4110⟩,⟨(R u27 (R u20 Z941 20) 27),Z2203,Z3515,(R u27 (R u20 Z941 20) 27)⟩⟩,⟨⟨(R Z190 u84 84),(R u20 Z1408 20),Z2460,Z3916⟩,⟨Z551,(R u101 (R u65 Z1692 65) 101),Z2880,Z4008⟩,⟨Z762,(R u101 Z1985 101),Z3293,Z4136⟩,⟨(R u85 Z1068 85),Z2258,Z3578,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1132 21),(R u42 Z2342 42),Z3756⟩,⟨Z379,Z1536,Z2639,Z3942⟩,⟨Z607,Z1809,(R u121 Z2944 121),Z4048⟩,⟨Z808,Z2042,Z3319,Z4159⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1216 96),Z2382,Z3832⟩,⟨Z471,(R u96 Z1587 96),(R (R Z2697 u84 84) u114 114),Z3967⟩,⟨Z651,Z1866,(R u121 Z3138 121),(R Z4097 u60 60)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2061,Z3437,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u20 Z155 20),(R (R Z1313 u25 25) u58 58),Z2428,Z3899⟩,⟨Z512,(R u96 Z1647 96),(R Z2802 u114 114),Z3993⟩,⟨Z720,(R u101 Z1932 101),Z3245,(R Z4124 u43 43)⟩,⟨(R u20 Z1000 20),(R Z2220 u123 123),Z3545,(R u20 Z1000 20)⟩⟩,⟨⟨(R Z270 u5 5),(R u96 Z1439 96),Z2464,Z3921⟩,⟨Z565,Z1712,Z2889,(R Z4012 u60 60)⟩,⟨Z773,(R u101 Z1995 101),(R u96 Z3297 96),(R Z4140 u63 63)⟩,⟨(R u21 Z1078 21),Z2268,Z3645,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1159 85),Z2358,Z3762⟩,⟨Z404,(R u96 Z1540 96),(R Z2645 u123 123),Z3949⟩,⟨Z614,Z1817,(R u121 Z2979 121),(R Z4083 u43 43)⟩,⟨(R u96 Z813 96),Z2047,Z3328,Z4163⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1223 96),Z2411,Z3868⟩,⟨(R u42 Z475 42),Z1599,(R u101 (R u85 Z2742 85) 101),Z3972⟩,⟨(R Z666 u69 69),(R u37 (R Z1888 u5 5) 37),(R (R Z3179 u58 58) u61 61),(R Z4101 u63 63)⟩,⟨Z883,(R u121 Z2106 121),Z3460,Z883⟩⟩,⟨⟨(R u20 Z161 20),Z1338,Z2433,Z3906⟩,⟨(R u27 Z518 27),(R u96 Z1654 96),Z2840,Z3999⟩,⟨Z731,(R u101 Z1936 101),(R Z3260 u123 123),(R Z4128 u43 43)⟩,⟨(R u20 Z1014 20),(R u42 Z2234 42),Z3566,(R u20 Z1014 20)⟩⟩,⟨⟨Z288,(R u85 Z1487 85),Z2479,Z3928⟩,⟨Z586,(R u42 Z1727 42),Z2907,(R Z4016 u63 63)⟩,⟨Z778,(R u101 Z2000 101),Z3301,(R Z4144 u114 114)⟩,⟨(R u85 Z1103 85),(R Z2275 u106 106),Z3656,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1170 85),Z2370,Z3778⟩,⟨(R u65 Z443 65),Z1545,(R u20 Z2660 20),(R Z3954 u51 51)⟩,⟨Z618,Z1840,Z3098,(R Z4087 u114 114)⟩,⟨(R u96 Z817 96),Z2051,Z3337,(R Z4167 u63 63)⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1268 121),Z2416,Z3877⟩,⟨Z488,(R u96 Z1635 96),Z2764,Z3977⟩,⟨Z671,(R u101 Z1892 101),(R Z3184 u58 58),(R Z4106 u114 114)⟩,⟨Z926,(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3509,Z926⟩⟩,⟨⟨Z178,Z1394,Z2456,(R Z3911 u51 51)⟩,⟨Z542,(R u96 Z1658 96),Z2851,(R Z4003 u51 51)⟩,⟨Z749,(R u101 Z1941 101),Z3264,(R (R Z4132 u43 43) u63 63)⟩,⟨(R u85 Z1061 85),Z2254,Z3572,(R u85 Z1061 85)⟩⟩,⟨⟨Z331,Z1500,Z2486,(R Z3933 u51 51)⟩,⟨Z590,Z1772,(R u121 Z2931 121),(R Z4040 u43 43)⟩,⟨Z784,Z2017,(R u96 Z3305 96),(R Z4149 u51 51)⟩,⟨(R u85 Z1108 85),(R u101 Z2313 101),Z3665,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1129,Z2329,Z3712⟩,⟨(R Z350 u69 69),(R u96 Z1529 96),(R Z2567 u58 58),Z3938⟩,⟨Z602,Z1800,(R u121 Z2940 121),Z4045⟩,⟨Z795,Z2029,(R u96 Z3310 96),Z4155⟩⟩,⟨⟨(R u65 Z68 65),(R u20 Z1195 20),(R Z2378 u106 106),Z3829⟩,⟨Z462,(R u27 Z1570 27),Z2681,(R Z3960 u63 63)⟩,⟨Z647,Z1850,(R Z3103 u123 123),Z4094⟩,⟨(R u96 Z823 96),Z2057,Z3433,(R u96 Z823 96)⟩⟩,⟨⟨Z141,(R (R Z1310 u25 25) u58 58),Z2425,Z3896⟩,⟨Z502,(R u96 Z1644 96),Z2795,Z3984⟩,⟨Z701,(R u101 Z1901 101),Z3208,(R Z4111 u60 60)⟩,⟨(R u27 (R u20 Z944 20) 27),Z2214,Z3517,(R u27 (R u20 Z944 20) 27)⟩⟩,⟨⟨(R Z191 u84 84),(R u96 Z1432 96),Z2461,(R Z3917 u63 63)⟩,⟨Z556,(R u101 (R u65 Z1698 65) 101),Z2881,Z4009⟩,⟨Z765,(R u101 Z1986 101),(R u96 Z3294 96),Z4137⟩,⟨(R u85 Z1069 85),Z2259,Z3613,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1156 85),Z2345,Z3759⟩,⟨Z400,(R u96 Z1537 96),(R Z2641 u123 123),Z3944⟩,⟨Z611,Z1811,(R (R u121 Z2945 121) u123 123),(R Z4049 u63 63)⟩,⟨(R u96 Z809 96),Z2043,Z3321,(R Z4160 u63 63)⟩⟩,⟨⟨Z87,(R u96 Z1217 96),Z2386,Z3854⟩,⟨(R u42 Z472 42),(R u96 Z1588 96),(R (R Z2699 u84 84) u114 114),Z3968⟩,⟨Z656,Z1868,(R u121 Z3143 121),(R Z4098 u60 60)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2062,Z3439,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u20 Z158 20),Z1335,Z2430,Z3901⟩,⟨Z513,(R u96 Z1648 96),Z2806,Z3994⟩,⟨Z722,(R u101 Z1933 101),Z3257,(R (R Z4125 u43 43) u114 114)⟩,⟨(R u20 Z1001 20),(R Z2221 u123 123),Z3546,(R u20 Z1001 20)⟩⟩,⟨⟨Z284,(R (R Z1444 u84 84) u91 91),Z2472,Z3923⟩,⟨Z567,(R u42 Z1723 42),Z2891,Z4013⟩,⟨Z774,(R u101 Z1996 101),Z3298,(R (R Z4141 u51 51) u114 114)⟩,⟨(R u21 Z1080 21),Z2269,Z3651,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1166 85),Z2359,Z3763⟩,⟨Z405,(R u96 Z1541 96),(R Z2646 u123 123),(R Z3951 u43 43)⟩,⟨Z615,Z1818,Z3092,(R Z4084 u43 43)⟩,⟨Z814,Z2048,Z3331,(R Z4164 u63 63)⟩⟩,⟨⟨(R u65 Z115 65),Z1224,Z2413,Z3874⟩,⟨(R u42 Z478 42),(R Z1605 u91 91),(R u101 (R u85 Z2745 85) 101),(R Z3973 u114 114)⟩,⟨(R Z668 u69 69),(R u101 Z1889 101),(R (R Z3180 u58 58) u61 61),(R Z4102 u63 63)⟩,⟨(R u20 Z894 20),(R u121 Z2109 121),Z3462,(R u20 Z894 20)⟩⟩,⟨⟨Z172,Z1339,Z2435,(R Z3908 u43 43)⟩,⟨(R u27 Z520 27),(R u96 Z1655 96),Z2841,Z4000⟩,⟨Z734,(R u101 Z1937 101),Z3261,(R Z4129 u43 43)⟩,⟨(R u20 Z1015 20),(R u42 Z2236 42),Z3568,(R u20 Z1015 20)⟩⟩,⟨⟨Z291,(R u85 Z1490 85),Z2482,(R Z3930 u43 43)⟩,⟨Z587,Z1751,Z2909,Z4036⟩,⟨Z779,Z2009,Z3302,(R (R Z4145 u60 60) u114 114)⟩,⟨(R u85 Z1104 85),(R u101 Z2304 101),Z3658,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1171 85),Z2371,Z3780⟩,⟨(R u65 Z449 65),Z1546,(R u20 Z2663 20),Z3956⟩,⟨Z621,Z1841,(R Z3099 u123 123),(R Z4088 u114 114)⟩,⟨Z818,Z2052,Z3339,Z818⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1271 121),Z2417,Z3878⟩,⟨Z491,(R u96 Z1637 96),Z2767,(R Z3978 u60 60)⟩,⟨Z688,(R u101 Z1894 101),Z3192,(R Z4107 u51 51)⟩,⟨(R (R Z931 u84 84) u114 114),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3510,(R (R Z931 u84 84) u114 114)⟩⟩,⟨⟨Z180,(R u27 (R u20 Z1396 20) 27),Z2457,Z3913⟩,⟨Z543,Z1659,Z2855,(R Z4004 u51 51)⟩,⟨Z751,Z1957,Z3278,(R Z4133 u114 114)⟩,⟨(R u85 Z1062 85),Z2255,Z3574,(R u85 Z1062 85)⟩⟩,⟨⟨Z334,Z1507,Z2487,Z3934⟩,⟨Z591,(R (R Z1791 u43 43) u51 51),(R u121 Z2932 121),Z4041⟩,⟨Z786,Z2019,(R u96 Z3306 96),(R Z4150 u51 51)⟩,⟨(R u85 Z1109 85),(R u101 Z2317 101),Z3668,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u21 Z1130 21),(R u42 Z2330 42),Z3713⟩,⟨(R Z352 u69 69),(R u96 Z1530 96),Z2626,(R Z3939 u63 63)⟩,⟨Z604,Z1801,(R u121 Z2941 121),Z4046⟩,⟨Z804,Z2030,Z3317,(R Z4156 u60 60)⟩⟩,⟨⟨(R u65 Z69 65),(R u20 Z1201 20),(R Z2380 u106 106),Z3830⟩,⟨(R u42 Z463 42),(R u96 Z1582 96),Z2690,Z3962⟩,⟨Z648,Z1854,(R u121 Z3132 121),Z4095⟩,⟨(R u21 (R u1 Z836 1) 21),Z2058,Z3434,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u20 Z149 20),(R (R Z1311 u25 25) u58 58),Z2426,Z3897⟩,⟨(R Z507 u106 106),(R u96 Z1645 96),Z2799,Z3991⟩,⟨Z710,(R u101 (R Z1904 u69 69) 101),Z3209,Z4112⟩,⟨(R (R Z983 u84 84) u91 91),(R Z2217 u123 123),Z3521,(R (R Z983 u84 84) u91 91)⟩⟩,⟨⟨Z261,(R u96 Z1433 96),Z2462,Z3918⟩,⟨(R Z559 u91 91),(R u101 (R u65 Z1703 65) 101),Z2884,Z4010⟩,⟨Z767,(R u101 Z1987 101),Z3295,(R Z4138 u60 60)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2266,Z3620,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1157 85),(R u42 Z2346 42),Z3760⟩,⟨Z401,(R u96 Z1538 96),(R Z2642 u123 123),Z3947⟩,⟨Z612,Z1813,(R u121 Z2973 121),Z4079⟩,⟨(R u96 Z811 96),Z2045,Z3322,(R Z4161 u63 63)⟩⟩,⟨⟨(R u1 Z92 1),Z1218,Z2391,Z3861⟩,⟨Z473,(R u96 Z1589 96),(R u37 (R u21 Z2710 21) 37),Z3969⟩,⟨Z657,Z1869,(R u121 Z3144 121),Z4099⟩,⟨(R u85 (R u65 Z873 65) 85),Z2063,Z3454,(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨Z159,Z1336,Z2431,Z3904⟩,⟨(R u27 Z515 27),(R u96 Z1649 96),Z2837,(R Z3997 u43 43)⟩,⟨Z723,(R u101 Z1934 101),(R Z3258 u123 123),(R (R Z4126 u43 43) u51 51)⟩,⟨(R u20 Z1011 20),(R Z2222 u123 123),Z3551,(R u20 Z1011 20)⟩⟩,⟨⟨Z285,(R u85 Z1475 85),Z2474,Z3926⟩,⟨Z579,Z1724,Z2892,Z4014⟩,⟨Z775,(R u101 Z1997 101),(R u96 Z3299 96),(R Z4142 u114 114)⟩,⟨(R u21 Z1083 21),(R Z2271 u106 106),Z3653,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1168 85),Z2365,Z3764⟩,⟨(R u65 Z434 65),(R u96 Z1542 96),Z2647,Z3952⟩,⟨Z616,Z1822,Z3095,Z4085⟩,⟨(R u96 Z815 96),Z2049,Z3333,(R Z4165 u60 60)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1228 96),Z2414,Z3875⟩,⟨(R u42 Z479 42),(R u96 Z1633 96),(R u101 (R u85 Z2746 85) 101),(R Z3974 u51 51)⟩,⟨(R Z669 u69 69),(R u101 Z1890 101),(R (R Z3181 u58 58) u61 61),(R Z4104 u43 43)⟩,⟨(R u20 Z898 20),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3463,(R u20 Z898 20)⟩⟩,⟨⟨Z174,Z1340,Z2437,Z3909⟩,⟨(R u27 Z524 27),(R u96 Z1656 96),Z2849,(R Z4001 u114 114)⟩,⟨Z746,(R u101 Z1939 101),(R Z3262 u123 123),(R (R Z4130 u43 43) u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u42 Z2238 42),Z3569,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1493 85),Z2484,Z3931⟩,⟨Z588,(R (R Z1763 u106 106) u114 114),Z2910,Z4037⟩,⟨Z781,Z2011,(R u96 Z3303 96),(R Z4146 u114 114)⟩,⟨(R u85 Z1106 85),(R u101 Z2310 101),Z3660,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1180,Z2375,Z3783⟩,⟨(R u65 Z450 65),Z1551,(R u20 Z2666 20),Z3957⟩,⟨Z622,Z1842,(R Z3100 u123 123),(R Z4089 u51 51)⟩,⟨(R u96 Z819 96),Z2053,Z3372,(R u96 Z819 96)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1282 u91 91),Z2418,Z3879⟩,⟨Z496,(R u96 Z1638 96),Z2768,Z3979⟩,⟨Z694,(R u101 Z1895 101),Z3205,Z4108⟩,⟨(R (R Z932 u84 84) u114 114),(R (R u42 Z2143 42) u58 58),Z3512,(R (R Z932 u84 84) u114 114)⟩⟩,⟨⟨Z182,(R u27 Z1397 27),Z2458,Z3914⟩,⟨Z545,(R u37 (R u1 Z1666 1) 37),Z2856,Z4006⟩,⟨Z754,Z1958,Z3291,(R Z4134 u51 51)⟩,⟨(R u85 Z1065 85),Z2256,Z3575,(R u85 Z1065 85)⟩⟩,⟨⟨Z335,Z1518,(R (R Z2562 u49 49) u58 58),Z3935⟩,⟨Z593,Z1796,(R u121 Z2933 121),(R Z4042 u114 114)⟩,⟨Z788,Z2022,Z3307,(R (R Z4151 u51 51) u60 60)⟩,⟨(R u85 Z1110 85),(R u101 Z2320 101),Z3670,(R u85 Z1110 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
