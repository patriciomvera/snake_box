import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s2081034 : Store4 := (node (node (node (node (node (lf 57349) (lf 3837174995301750325256) (lf 1044949476249747652) (lf 2007219)) (node (lf 86321394720901) (lf 106114751766697) (lf 14430134419) (lf 2105473)) (node (lf 118209782145171) (lf 3825639465) (lf 1843297) (lf 98966247473176)) (node (lf 106113677893785) (lf 35738356146207) (lf 893035) (lf 117660629778496))) (node (node (lf 2483200005) (lf 1532079) (lf 5436448837) (lf 8389566549)) (node (lf 7674638256168252850316) (lf 12282405043) (lf 712729) (lf 141304224686273)) (node (lf 720660063086346376) (lf 1531963) (lf 9003074085041039229124) (lf 13087522846)) (node (lf 1466531) (lf 12819226783) (lf 139104396091565) (lf 123158724870216))) (node (node (lf 4764917767) (lf 12684992653) (lf 7449731143) (lf 2023607)) (node (lf 29139004497941) (lf 9002857885867424759956) (lf 68725987057749) (lf 3309861)) (node (lf 8117414157133615939724) (lf 68723839311925) (lf 9076870068535266394310) (lf 15033720928)) (node (lf 99517413499013) (lf 9445602264933327044768) (lf 16175194287) (lf 14362173526))) (node (node (lf 40134926082057) (lf 12819226767) (lf 132506252353743) (lf 4722929499901061333052)) (node (lf 30238650327059) (lf 9076653869361651925158) (lf 1135030266232520860) (lf 3285391)) (node (lf 53328528793617) (lf 106115557073053) (lf 7584161865) (lf 117659824472116)) (node (lf 100616656707719) (lf 918844288368394372) (lf 9445818464107209818288) (lf 100616656707719)))) (node (node (node (lf 1204357) (lf 128105521160359) (lf 1044949476249731208) (lf 2056419)) (node (lf 918828892453732493) (lf 132504104607917) (lf 51132995510293) (lf 70926889525313)) (node (lf 7896026205551422750854) (lf 3825541145) (lf 15101206689) (lf 123155503644696)) (node (lf 123708011454621) (lf 106115691405471) (lf 1958123) (lf 138551351017536))) (node (node (lf 11074084997) (lf 3288703013) (lf 14832771277) (lf 7852433461)) (node (lf 1543675923) (lf 12282388627) (lf 696345) (lf 3227907)) (node (lf 828750302635262088) (lf 12685107355) (lf 9003074083391570215076) (lf 123155906297886)) (node (lf 55528357437477) (lf 2398355985748246003744) (lf 139104127393965) (lf 138551887888456))) (node (node (lf 11208302727) (lf 1433647) (lf 16040714439) (lf 2056315)) (node (lf 83418980732527781374738436) (lf 1499191) (lf 68725718556749) (lf 3309867)) (node (lf 34636831121431) (lf 68723570810925) (lf 9076870067985174806694) (lf 13087604776)) (node (lf 8412490009117514285188) (lf 1614019) (lf 16040714415) (lf 125359358771296))) (node (node (lf 92919001325703) (lf 35737416622121) (lf 114912724066449) (lf 139105067180221)) (node (lf 47832446984199) (lf 9076653868811560468630) (lf 1843419) (lf 83572547584016)) (node (lf 53328528777233) (lf 139100905971885) (lf 128108608659657) (lf 13087719478)) (node (lf 127005875364007) (lf 98530627489893313900199942) (lf 958515) (lf 127005875364007)))) (node (node (node (lf 1335431) (lf 6789194545579406164104) (lf 1794253) (lf 1859763)) (node (lf 87420906365063) (lf 132504104607889) (lf 14430134471) (lf 70926084087873)) (node (lf 101715094462613) (lf 106115288719529) (lf 15504023779) (lf 13087506460)) (node (lf 123708011454609) (lf 106115691307167) (lf 68727060930637) (lf 14362001475))) (node (node (lf 11074183301) (lf 7315234853) (lf 15906480325) (lf 974951)) (node (lf 14161191059) (lf 4279914871868140961828) (lf 1810651) (lf 3326211)) (node (lf 102815008792731) (lf 9224227824150620029082) (lf 61029808136231) (lf 12886237248)) (node (lf 55528894275589) (lf 4722659249834531618848) (lf 1957999) (lf 15435874388))) (node (node (lf 11208417415) (lf 7449600047) (lf 1712209) (lf 16980599003)) (node (lf 86321931657349) (lf 4353683833214512447510) (lf 123709890977949) (lf 3293511)) (node (lf 12819095695) (lf 106115557187741) (lf 57731273498665) (lf 123156577386536)) (node (lf 30239321546759) (lf 1613893) (lf 4722875450107657584688) (lf 131956428636256))) (node (node (lf 110510650499205) (lf 62126769446953) (lf 132506252353737) (lf 9445872513899808129212)) (node (lf 118207768879251) (lf 31339772813337) (lf 1843407) (lf 105562780467216)) (node (lf 53330676293649) (lf 9298023808194401697964) (lf 128108608430249) (lf 123157516910646)) (node (lf 8486285992611741450374) (lf 127008023060679) (lf 1007667) (lf 8486285992611741450374)))) (node (node (node (lf 873787397950718084) (lf 8560118009301034107016) (lf 1925327) (lf 958565)) (node (lf 114909770817679) (lf 3691421747) (lf 5839167561) (lf 17248952545)) (node (lf 88520954912905) (lf 106115288703129) (lf 4280113054993776934948) (lf 123155772080156)) (node (lf 303139) (lf 12819325087) (lf 139104396091621) (lf 15436636262))) (node (node (lf 1105927) (lf 15906250925) (lf 15906480269) (lf 7986798647)) (node (lf 7748434236364146507923) (lf 101716973740197) (lf 1810525) (lf 3277079)) (node (lf 981886983952621714) (lf 33539064504349) (lf 4353927054535982366758) (lf 1335380)) (node (lf 95119098552453) (lf 141300197728417) (lf 16175194343) (lf 16912449620))) (node (node (lf 1122313) (lf 16040468655) (lf 101553310987325458780586000) (lf 16846119099)) (node (lf 810733704834072708) (lf 101717107859607) (lf 139103322218653) (lf 3293515)) (node (lf 53328528793629) (lf 139100906021021) (lf 7047274537) (lf 100067638165556)) (node (lf 88859811120685952352403462) (lf 125907840344261) (lf 132507057856721) (lf 138554572243056))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 8855446076609906966672) (lf 2105535)) (node (lf 100615582834823) (lf 4362543159) (lf 1761487) (lf 117657408552976)) (node (lf 106113677910169) (lf 35738356244535) (lf 132506789159081) (lf 138550679928886)) (node (lf 26940786663461) (lf 127008023044231) (lf 2023669) (lf 26940786663461))))) (node (node (node (node (lf 155655) (lf 3837174995301750308872) (lf 936859236700815496) (lf 2056439)) (node (lf 95118293082253) (lf 97318390276241) (lf 14698569875) (lf 8658067569)) (node (lf 100615985488007) (lf 3825639449) (lf 6510321745) (lf 109961363914776)) (node (lf 123705863938201) (lf 34638576148511) (lf 909419) (lf 123158187999296))) (node (node (lf 4630683653) (lf 1532067) (lf 6241787981) (lf 8389566517)) (node (lf 7674638256168252850312) (lf 12550840499) (lf 794709) (lf 141304224555201)) (node (lf 828750302635278484) (lf 4228358203) (lf 9003074085041039229092) (lf 109961766567966)) (node (lf 1859747) (lf 7084410014100092207262) (lf 132507057627309) (lf 125357748158536))) (node (node (lf 4765048839) (lf 15906349229) (lf 14027448519) (lf 16577781975)) (node (lf 29139004465157) (lf 9002839869819446395028) (lf 53332555767837) (lf 3227943)) (node (lf 8117414155484147122316) (lf 68723839311917) (lf 9076870068535266394278) (lf 15436374118)) (node (lf 125906229502117) (lf 9445602263833815416992) (lf 16040911055) (lf 15772336214))) (node (node (lf 79791760533807327459983364) (lf 16040583343) (lf 123709085573265) (lf 4722929499901061201980)) (node (lf 47832446984211) (lf 9076653869361651925142) (lf 1135028616763637916) (lf 3342703)) (node (lf 53330676293663) (lf 139101174472877) (lf 7584161833) (lf 123157382692916)) (node (lf 127005875314855) (lf 1026932878448541828) (lf 9445818464106941382832) (lf 127005875314855)))) (node (node (node (lf 1335429) (lf 128105521160357) (lf 12175328519692063703106) (lf 2056403)) (node (lf 918828892453707908) (lf 132503030833297) (lf 4280059003001081724948) (lf 8657969249)) (node (lf 1253401) (lf 106115288719541) (lf 17248821409) (lf 86871887822876)) (node (lf 106113677861009) (lf 12953575611) (lf 2056427) (lf 13423370312))) (node (node (lf 13221568645) (lf 4094042157) (lf 15906513101) (lf 16980549861)) (node (lf 3422740499) (lf 12550824083) (lf 794697) (lf 3252619)) (node (lf 32437673631771) (lf 16845873339) (lf 9003074085041038983332) (lf 11275624488)) (node (lf 29139809902597) (lf 4722659250934311747632) (lf 8855504637150434525356) (lf 14362001492))) (node (node (lf 13355786375) (lf 4228259887) (lf 1958095) (lf 8389615707)) (node (lf 86321931657363) (lf 2287648496959042666518) (lf 68725718556701) (lf 3326251)) (node (lf 279240771163602966) (lf 68723570810909) (lf 1908841) (lf 109962437656616)) (node (lf 8412526037914533249156) (lf 1630403) (lf 8855513644349823500462) (lf 126458870415456))) (node (node (lf 110511187370119) (lf 35737416605737) (lf 132506252353741) (lf 9445872513900345131228)) (node (lf 84023517438318590189256710) (lf 1515577) (lf 15101255887) (lf 85771570872336)) (node (lf 53330676293661) (lf 139100905971869) (lf 128108608659625) (lf 109963377180726)) (node (lf 127005875298439) (lf 98531217785703672605851654) (lf 1007735) (lf 127005875298439)))) (node (node (node (lf 1597575) (lf 8560118009301034123428) (lf 1925325) (lf 1728691)) (node (lf 927837191354318991) (lf 7084346957107568115856) (lf 14430134423) (lf 17249050865)) (node (lf 88520954929289) (lf 106115288719513) (lf 1876069) (lf 109961632350236)) (node (lf 7084274890716363292816) (lf 12953575599) (lf 68727060930605) (lf 14362894422))) (node (node (lf 13221666949) (lf 7315365933) (lf 13758931085) (lf 974935)) (node (lf 10403111059) (lf 4279914871868140961812) (lf 1794259) (lf 3350935)) (node (lf 102814874558611) (lf 1548349) (lf 4353927054535982596166) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 106115691421873) (lf 62129856897103) (lf 876628))) (node (node (lf 13355901063) (lf 11879702695) (lf 62128917192783) (lf 16980598971)) (node (lf 99516339658901) (lf 4353710855362368028694) (lf 139103053766813) (lf 3342663)) (node (lf 1318945) (lf 139101174472891) (lf 7584161895) (lf 125355600674856)) (node (lf 56628540153895) (lf 55531042054213) (lf 4722875449008145956912) (lf 138553498501216))) (node (node (lf 92919001325701) (lf 62125695639569) (lf 123709085524113) (lf 9335178535360133824700)) (node (lf 87421443301511) (lf 3825655861) (lf 1843359) (lf 13087408144)) (node (lf 87046200935750735069642768) (lf 9298023808194401632412) (lf 132506789388489) (lf 125356540198966)) (node (lf 8486322021408760414342) (lf 118210990497927) (lf 811059) (lf 8486322021408760414342)))) (node (node (node (lf 1089541) (lf 10994736881380318609442) (lf 1794243) (lf 958549)) (node (lf 6493974569610265067656) (lf 3959857203) (lf 712789) (lf 17248952513)) (node (lf 101715631349909) (lf 101716973658265) (lf 4280131071041755185188) (lf 138548935098396)) (node (lf 319523) (lf 105015642808479) (lf 132507057823949) (lf 1925315))) (node (node (lf 1543577607) (lf 12684992677) (lf 8707854109071898083468) (lf 7986667575)) (node (lf 1220629) (lf 103916265447589) (lf 53332555816989) (lf 3293473)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 131407277777063) (lf 14362001443)) (node (lf 99517145063557) (lf 9445602264933595545776) (lf 132507192058063) (lf 123159664394326))) (node (node (lf 22541129293831) (lf 12819226791) (lf 123709085573321) (lf 2072701)) (node (lf 1237015) (lf 105015642742935) (lf 139103053652125) (lf 3178833)) (node (lf 18144022437905) (lf 106115557138605) (lf 7584161893) (lf 105565196386356)) (node (lf 100617059377319) (lf 112713432342661) (lf 9445818464107210014928) (lf 100617059377319))) (node (node (lf 110511187435657) (lf 132503030849705) (lf 1728595) (lf 16846282943)) (node (lf 118207768879239) (lf 3825655849) (lf 1761439) (lf 123154966773776)) (node (lf 123705863954585) (lf 35738356244511) (lf 1080992019110461608) (lf 13087801408)) (node (lf 22542605918217) (lf 7896134315035445444742) (lf 2056437) (lf 22542605918217))))) (node (node (node (node (lf 9518817198302440767492) (lf 128104447402149) (lf 1044945627757707400) (lf 2023635)) (node (lf 112710479126669) (lf 132503030833321) (lf 981902380672499858) (lf 8658067553)) (node (lf 118209782210711) (lf 4362543145) (lf 576514084792041504) (lf 10201235480)) (node (lf 106113677893777) (lf 34638307647519) (lf 876643) (lf 126456722931776))) (node (node (lf 9463472261) (lf 1053944579064430754) (lf 6241755205) (lf 7852564565)) (node (lf 7674638256168252833928) (lf 12148170899) (lf 696393) (lf 141303419248833)) (node (lf 828746454143238280) (lf 12819341499) (lf 8707908163813707907236) (lf 10603888670)) (node (lf 1351717) (lf 1581121) (lf 139104127590605) (lf 126457259802696))) (node (node (lf 9597689991) (lf 15906218125) (lf 1712335) (lf 16577781943)) (node (lf 46732801187861) (lf 9002857884217955877012) (lf 53332555702301) (lf 3162411)) (node (lf 8117414157133615890572) (lf 68723839311901) (lf 9076843046387410583718) (lf 1925283)) (node (lf 125906229436549) (lf 565315) (lf 16040911023) (lf 131955757547606))) (node (node (lf 84122371432583) (lf 16040452239) (lf 123709085556937) (lf 4722929499900524331068)) (node (lf 30238650327047) (lf 9076626847213796245654) (lf 1135030266232406172) (lf 3252619)) (node (lf 35736342732825) (lf 139101174472861) (lf 7047028777) (lf 126455917625396)) (node (lf 127004935774343) (lf 1630279) (lf 9445818463007429755056) (lf 127004935774343)))) (node (node (node (lf 1597573) (lf 128105521225897) (lf 1695949) (lf 2056371)) (node (lf 25840603766799) (lf 132504104607913) (lf 1761367) (lf 8657969217)) (node (lf 88520954929301) (lf 101717107974313) (lf 1153045214430625952) (lf 10940022812)) (node (lf 123705863905425) (lf 106115691372719) (lf 1941613) (lf 688195))) (node (node (lf 10000375941) (lf 7315267629) (lf 14027432077) (lf 16980549813)) (node (lf 10134659219) (lf 1482805) (lf 794649) (lf 3260675)) (node (lf 50029859676187) (lf 12819325083) (lf 1892455) (lf 12080930868)) (node (lf 55528894308389) (lf 4722659250934311747616) (lf 9298240007368015970476) (lf 15033172052))) (node (node (lf 10134610055) (lf 7449485359) (lf 1695887) (lf 8389615675)) (node (lf 99516071190675) (lf 4353710855362368127014) (lf 68725718491165) (lf 3178821)) (node (lf 279240771163570190) (lf 68723570745373) (lf 62129454243941) (lf 11274977320)) (node (lf 1368103) (lf 1728707) (lf 1974385) (lf 15033262176))) (node (node (lf 110512261111943) (lf 62126769446957) (lf 123709085556881) (lf 9445872513900345131196)) (node (lf 87421443301523) (lf 35737953558581) (lf 1843415) (lf 86871082516496)) (node (lf 35736342700049) (lf 139100905906333) (lf 132506789404873) (lf 12214501430)) (node (lf 6715398561535624495238) (lf 118211393167559) (lf 974899) (lf 6715398561535624495238)))) (node (node (node (lf 1335443) (lf 8560118005452542083208) (lf 1695939) (lf 9224480056518695862450)) (node (lf 927837191354310790) (lf 8855234388183685070992) (lf 14430036119) (lf 17249050849)) (node (lf 101715631349911) (lf 101717107875993) (lf 4280131071041755430980) (lf 10469670940)) (node (lf 8264866511433774596240) (lf 12953575583) (lf 68726792429645) (lf 15033172035))) (node (node (lf 13221798021) (lf 11879686309) (lf 15906611405) (lf 974903)) (node (lf 14161207443) (lf 4279896855820162596884) (lf 1794203) (lf 3178761)) (node (lf 981871590655615122) (lf 35738222026805) (lf 4353927054535982596134) (lf 13423108168)) (node (lf 88255274414894044026257412) (lf 106115691421857) (lf 62129856897071) (lf 1925204))) (node (node (lf 13356032135) (lf 12819243183) (lf 62128917192777) (lf 2056411)) (node (lf 99516071190661) (lf 105015777091751) (lf 139103322218701) (lf 3162443)) (node (lf 18144022470673) (lf 103916399665309) (lf 62129454243881) (lf 126455112319016)) (node (lf 56628540203047) (lf 55531042086981) (lf 132507192107185) (lf 126459138850916))) (node (node (lf 110511187370117) (lf 62126769446929) (lf 132505178546321) (lf 9445872510601273245884)) (node (lf 100615985504407) (lf 35737953558569) (lf 1794263) (lf 109960827043856)) (node (lf 88521357631641) (lf 9298010295745849426076) (lf 132506789388457) (lf 15772074038)) (node (lf 8486322024707295297670) (lf 127007083520135) (lf 679987) (lf 8486322024707295297670)))) (node (node (node (lf 1409359877) (lf 1433773) (lf 1053962173398220994) (lf 958517)) (node (lf 7674566190327676371080) (lf 3557187603) (lf 794711) (lf 17248821441)) (node (lf 101715631349897) (lf 106115288604825) (lf 130307766132901) (lf 10940039198)) (node (lf 1351843) (lf 12819292335) (lf 132507057823917) (lf 13422461000))) (node (node (lf 4764803079) (lf 11611185293) (lf 5436465223) (lf 2023655)) (node (lf 29139004465171) (lf 6936804533563976614036) (lf 68725718605909) (lf 3178789)) (node (lf 8117288054694580748428) (lf 35738221977645) (lf 128108608413863) (lf 14362632278)) (node (lf 125906229469349) (lf 9445602264933595545760) (lf 132507192058031) (lf 125358687682646))) (node (node (lf 22541129293829) (lf 11745419407) (lf 132505178595529) (lf 68726792364093)) (node (lf 30238650343447) (lf 135801968320663) (lf 1135030266232520908) (lf 3318163)) (node (lf 35736342749209) (lf 106115557138589) (lf 62129454227497) (lf 13087703092)) (node (lf 96218610196615) (lf 125907571875973) (lf 9445818464107210014896) (lf 96218610196615))) (node (node (lf 110512261243017) (lf 106114751783057) (lf 5839151123) (lf 1958079)) (node (lf 118209782161559) (lf 35737953542185) (lf 1695903) (lf 85772107743256)) (node (lf 123708011454623) (lf 35738356211759) (lf 1049465172316979368) (lf 109964048269376)) (node (lf 3837174995301750325284) (lf 8486466157489704943750) (lf 2007267) (lf 3837174995301750325284))))) (node (node (node (node (lf 1106053) (lf 101716705222823) (lf 1044949476249747592) (lf 2023603)) (node (lf 112710479093893) (lf 106114751766673) (lf 5704818709) (lf 8658067521)) (node (lf 118209782145159) (lf 4362543129) (lf 15101304993) (lf 117657945423896)) (node (lf 123705863938193) (lf 106115691405495) (lf 1941739) (lf 131954281152576))) (node (node (lf 10000343173) (lf 1417261) (lf 14027432133) (lf 7852564533)) (node (lf 1204243) (lf 12550856883) (lf 5704851481) (lf 1157563658807279808)) (node (lf 828750302635278472) (lf 12685107379) (lf 9003056068993060733092) (lf 117658348077086)) (node (lf 29140078370853) (lf 35738356260897) (lf 139104127590573) (lf 131954818023496))) (node (node (lf 10134560903) (lf 8707709976289488437388) (lf 1695943) (lf 16577650871)) (node (lf 46732801122309) (lf 9002857885867424645268) (lf 68725987057693) (lf 3244331)) (node (lf 1302559) (lf 33538661785629) (lf 9076870068535266164902) (lf 16107462768)) (node (lf 6641602578041397330052) (lf 581699) (lf 131407143362735) (lf 138552827412566))) (node (node (lf 110510650499207) (lf 1450033) (lf 132505178579145) (lf 4722929496601989447740)) (node (lf 47832447049751) (lf 9076653869361651826838) (lf 15101288663) (lf 3187075)) (node (lf 35736342732817) (lf 103915996946589) (lf 132506789404901) (lf 15772057652)) (node (lf 100617059360903) (lf 56630687948871) (lf 1007733) (lf 100617059360903)))) (node (node (node (lf 1204359) (lf 128105521160329) (lf 1679555) (lf 1859795)) (node (lf 43432789811215) (lf 132503030800529) (lf 531472590289027094) (lf 8657838145)) (node (lf 84122774184073) (lf 101717107974297) (lf 6913040483) (lf 100066027552796)) (node (lf 123708011454617) (lf 12953575607) (lf 68727060930661) (lf 1597524))) (node (node (lf 11074117765) (lf 4094009381) (lf 14832738501) (lf 16443547829)) (node (lf 12013707411) (lf 2213861519564692815892) (lf 598041) (lf 3293443)) (node (lf 87421711769747) (lf 16845889723) (lf 56631493189671) (lf 12215148598)) (node (lf 55528894341157) (lf 4722659250934043246624) (lf 9298226494919463764140) (lf 15301640276))) (node (node (lf 11208351879) (lf 4228243495) (lf 16040714383) (lf 2072827)) (node (lf 99516339626131) (lf 4353710855362368126998) (lf 139103322218715) (lf 3293509)) (node (lf 10805829783) (lf 106115557187765) (lf 7047274597) (lf 117659019165736)) (node (lf 30239724216359) (lf 1859779) (lf 4722875450107926216752) (lf 15772418144))) (node (node (lf 84122371432581) (lf 35737416572945) (lf 132505178579089) (lf 9445872513900345000124)) (node (lf 100615582834835) (lf 31339772813353) (lf 15101255839) (lf 10939924496)) (node (lf 53330676293657) (lf 7084401006900703232156) (lf 132506789404841) (lf 117659958689846)) (node (lf 8486322024707362447522) (lf 127007486189767) (lf 1007715) (lf 8486322024707362447522)))) (node (node (node (lf 1597587) (lf 8560118009301034123400) (lf 1794255) (lf 1024117)) (node (lf 44532435656713) (lf 1466419) (lf 1108003719927611542) (lf 17249050817)) (node (lf 101715094462601) (lf 106115288703145) (lf 4280131071041755430948) (lf 117658213859356)) (node (lf 8265006124671624773776) (lf 12819325111) (lf 110016824881924623630434348) (lf 15033983072))) (node (node (lf 7231862348606289805445) (lf 12685025453) (lf 14832738445) (lf 7986798679)) (node (lf 14161240211) (lf 4279914871868140847124) (lf 14698569883) (lf 3178773)) (node (lf 981886983952629915) (lf 68723839311931) (lf 4353900032388126785574) (lf 688163)) (node (lf 99517413531813) (lf 106115557105825) (lf 13503521126143666798638) (lf 16107044948))) (node (node (lf 7305658333200028598407) (lf 11879702671) (lf 62128917192721) (lf 2056379)) (node (lf 99516339626117) (lf 105015777091735) (lf 123709890863261) (lf 3244363)) (node (lf 35736342749213) (lf 139100906021045) (lf 7047274569) (lf 131952670539816)) (node (lf 56628540137479) (lf 97926090784102505085681668) (lf 132507192074417) (lf 131956831289446))) (node (node (lf 110512261111941) (lf 106114751783081) (lf 132506252353681) (lf 2105583)) (node (lf 118208171548823) (lf 35737953558553) (lf 1794207) (lf 9664364560)) (node (lf 88521357598865) (lf 1564735) (lf 128108474212521) (lf 131953610063926)) (node (lf 1384489) (lf 127008023109831) (lf 4501537042519412064306) (lf 1384489)))) (node (node (node (lf 2483101701) (lf 1532077) (lf 1679437) (lf 8389566565)) (node (lf 7674638247921714299016) (lf 3691405331) (lf 712777) (lf 141304224686305)) (node (lf 6789122479188201341064) (lf 864792845495992488) (lf 130307497435301) (lf 105563719991326)) (node (lf 1368227) (lf 12819292319) (lf 139104396091597) (lf 117661166649416))) (node (node (lf 2617434119) (lf 15906218149) (lf 7449747535) (lf 2023639)) (node (lf 46732801122323) (lf 9002857885867424759972) (lf 68725718605853) (lf 3227941)) (node (lf 8117414157133615939732) (lf 35738221977629) (lf 131407143297191) (lf 15033172003)) (node (lf 125905424130181) (lf 9445602264933595480224) (lf 16175194319) (lf 126458199326806))) (node (node (lf 40134926016521) (lf 16040452263) (lf 114912858284177) (lf 4722929499901061333084)) (node (lf 47832447000599) (lf 7010591510958326464662) (lf 1008927827197264028) (lf 3342701)) (node (lf 35736342749201) (lf 139101174472885) (lf 7047258153) (lf 12080283700)) (node (lf 127005338443943) (lf 125907840311429) (lf 8892402629997261095088) (lf 127005338443943))) (node (node (lf 7379454313395251101828) (lf 132504104607919) (lf 14698602707) (lf 1153058960071049406)) (node (lf 100615985488019) (lf 4362543157) (lf 1008926177661403294) (lf 86871619387416)) (node (lf 88521223381137) (lf 35738356211743) (lf 1080992019110232232) (lf 12885590080)) (node (lf 3837174991453258285064) (lf 1646665) (lf 2007251) (lf 3837174991453258285064))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x55c3edc37f0759 0x12ac251879c8fbb 0x1f8624e87ac8fbf 0x126c3dd47e38f56) (w 0x623f1c7e30946 0xb9a3f2c06500de 0x13fa16fc2df0c0e 0x184c25982e90926)) (q (w 0xaf430082c685cf 0x1f9e15082e2857b 0xe2e1c583930449 0x1fa603580750031) (w 0x19c23f5c69d0a19 0xb02338c6750bf6 0xb4233ac35d0632 0x14aa3f6c5370be6))) (q (q (w 0x150a292c5250bfa 0x4e2295c6070c22 0x1fbe09e81450652 0x39c3f8c299059d) (w 0x33406a80188fe7 0x4bc067813a8feb 0x3b407980188277 0x1fe606082b28fef)) (q (w 0x1edc3dc85990f5d 0x1ff6301866a8ff7 0x8923ffc17b024d 0x49a1c4c3890722) (w 0x143c299439182f2 0x193c34b866e9003 0x2016327866e9007 0x201e1af862d1005)))) (q (q (q (w 0x15a404c5530ba1 0xe7c171480b87e6 0x1664290480d8c82 0x204617982b4901f) (w 0x125a409c3f10a89 0x193c336481587e2 0x201634a8804902f 0x1f2240cc6530661)) (q (w 0x186c245481b8a9e 0x207614082248917 0x207e39c87b50715 0x2042410c4710a19) (w 0x17a415748118532 0x183433642af856e 0x18b43af42b78c02 0x1d8440a87649047))) (q (q (w 0x1b2436e86d88ecb 0x6236cc21b0816 0x6dc15e482587e6 0x5e41ca83c0904f) (w 0x86c35986ca872b 0x20a632082e28d97 0xef2415c1e105bd 0x17cc28c482d871e)) (q (w 0xdac316866e905f 0x20ce1bb83ae9063 0x1d7a408c61d1021 0x101a41ac71501a6) (w 0x89241bc405084e 0x167c3384839846a 0xb0241ec4db1077 0xe5c112483f86d6))))) (q (q (q (q (w 0x1d8c0c7875a9083 0x20961e588249087 0x21163d6818f0efd 0x211e0c181810f05) (w 0x1ca2424c50b0cdd 0x19c2425c18302ea 0x184c172484d8b1a 0xcfc1d4484f8c0a)) (q (w 0x214e32082e490a3 0x86a428c2ff10a1 0x136441846c98d92 0x215621885da9063) (w 0x111c258842f0839 0x180433548578a1a 0x168414285e490b3 0x3ec078801890b7))) (q (q (w 0x604069812890bb 0x1c74390801890bf 0x3dc07d80f10e43 0x1e4c3fb872690c3) (w 0x1c92430c8610e7a 0x1fde3c787390fee 0x1cbc431c64705c9 0x1cba432c19f0342)) (q (w 0x20fa42ec85d01fa 0xf0a41fc2a10c5a 0xaba433c18106ca 0x1ec0904869835a) (w 0x21b60b4850490d7 0x492437c07b024d 0x4a2438c0db0176 0x196430a487381a2)))) (q (q (q (w 0x21d62fa82b28cb3 0x7f243bc1630dfd 0x1b943544879834a 0x16b243dc0050d8e) (w 0x21f62908527047e 0x21fe1ab83690449 0x1482440c2990561 0xa6416648838b4a)) (q (w 0x892443c2ed110b 0x1ac21acc35906da 0xa9405c46b18d66 0x222632a86148d67) (w 0x7f2445c2a70c29 0x15762ae888d835a 0x1852447c2a70449 0x163c3bb46518ca2))) (q (q (w 0x8e42ed47738ee6 0x18ec3f948918bc6 0x176c44885ae8fe7 0x225632b82249127) (w 0x1244bc5930cc1 0xeea354c6ab0d52 0x16ba355c25b04a6 0x22662ee85e30856)) (q (w 0xb8a44dc47f0cb1 0x22760cf81e9111e 0x6244fc2a1057d 0x21ec10d48a1854a) (w 0x1b1e363821a90f7 0x1452451c5f30599 0x1b5c20548a58bde 0x229e1a782248daf)))))) (q (q (q (q (q (w 0x22a61b383550449 0xb022aec2710ab9 0x2040a248ab8476 0x22be2d38522915b) (w 0xcc22c5c58b1129 0xdfc1694895854e 0x193c33f48b18c76 0xb4c2f682ca9167)) (q (w 0xb4e2f886628597 0x4bc05c45ed8566 0x22de037809c916b 0x197a443c37f110d) (w 0xd2433048b98b1e 0x97404d48bb8b26 0xdc619483708137 0xec245ec07d0251))) (q (q (w 0xd6c45348bf84de 0x149c2188522914f 0xd140b283b09183 0xad42f985169187) (w 0x178c21585dc8be7 0x231e12e8094918b 0x229a464c2350391 0x232e1e083bd04fa)) (q (w 0xef41e182870715 0x183411a82be919b 0x1b62467c2390cda 0x892095c12b025a) (w 0x8dc14a412d8b8a 0x23461e083bd04b2 0x191c0808481092d 0xf0c11a82bc91a7)))) (q (q (q (w 0xd441b0822491ab 0xa8c0e482be91af 0x15417248d9843e 0x69415e48db80a6) (w 0x237e288854291bb 0x49a470c25b03e1 0x236c47048e38092 0x3f424b82e505c6)) (q (w 0x4a401482c291c3 0x17d424748e581aa 0x23a613f83c091cf 0xf041e1838d11ad) (w 0x1354232850c91d7 0xf0c144838891db 0x3f443248ef877a 0x21ca470c8e110cb))) (q (q (w 0x23409548f180ea 0x4ae2c78660811b 0x23ce09380270245 0x49c09180cd0fc9) (w 0x94c1e047e5831a 0x23de0f482e091eb 0x23e6383849b0e09 0xe1c11248fb89da)) (q (w 0x4c6098833091fb 0x23fe320838f05c1 0x9e01380290579 0x23ea480c6410fcd) (w 0x1a741de49038612 0x1dd2482c18f05d6 0x94c45382fb1202 0x63c175869d0782))))) (q (q (q (q (w 0x94c34e83c0920f 0x1fd43cd8909914e 0x63c175890700a2 0x15643d2479b920a) (w 0x63c09147a58aca 0x162c2c4867e920f 0x1a741e08253114e 0x241c1ad818f05ba)) (q (w 0xb743ba890885bb 0x1e6c0c782eb05f6 0x1440f642dd920a 0x19b23cdc25b05b6) (w 0x238c0f649058b32 0x7dc3cd825b031e 0xb7617582dd071e 0xbac16e82a111fd))) (q (q (w 0x1dd617d877485bb 0x20e23cdc6a31061 0x12c2a2483984aa 0xf0c11a82c6920f) (w 0xa8c41c490986b6 0xb1e1e182c1058e 0x166414a84630139 0x72420e808b009a)) (q (w 0x95411c810f0fea 0xb1c15f84d5099e 0x19bc33683c3077a 0x63c351835f0f36) (w 0x217424d876e8117 0x16643f28294821f 0xcbc46c808b0cda 0x95446782250546)))) (q (q (q (w 0xef416383c301aa 0x63c3b4877906be 0x1dd417581f705f6 0xb1e17d87788117) (w 0x2282045c08b0d46 0x217c02382c1004e 0xaf2197c35d01a6 0x184416144639192)) (q (w 0x96433f45fd8bfa 0x118a308c38b0782 0x138a231c3c3004e 0x166c2ec850d0962) (w 0x10d4215850c8bb3 0x14a429385d90b5a 0x18bc014802b0bfa 0x15cc23885e28bb3))) (q (q (w 0x1ac635880048ef3 0x354087c10f0ed9 0x1da40c781270252 0x1dcc34186668f37) (w 0xe2c1e0827f0eee 0xd6c453870f0996 0x118c30b833306ba 0x12943b54463831e)) (q (w 0x1da423180cd0fd2 0x118e3cd81f70eda 0x1dce3b7849b0ed9 0x242419785d9021d) (w 0x1da432d818f0246 0x43e231862f0f36 0x1dac27684990edd 0x43c066876d0fd2))))))) (q (q (q (q (q (q (w 0x1a7417d87690f36 0xb1a087c77505d6 0x22e087808b0c5a 0x43e1c688f505c1) (w 0xb92045c2dd0115 0xe7442042c783d6 0x18bc0e282c285bb 0x118e12f82e0865f)) (q (w 0x1904327839d0cfe 0x1f9c12d82e48933 0x126c3bf45d98542 0x1dde28785348eeb) (w 0x1e023cdc64511ed 0x19143f347758eea 0x1fa645582c28fcb 0x1dfc276849b0f01))) (q (q (w 0x422045c08b060a 0x23723fac009000e 0xcac30a48418666 0x217616e87e68657) (w 0x2172450c50f0a6d 0xe3c480485d8c82 0x22e04589029157 0x2326150849910fd)) (q (w 0x1eda467c58b0cfd 0x101a46ec6f704e6 0xf0247ac4710ada 0x21921c4c17d0712) (w 0x68447f48658592 0xbec39748f7833e 0x22c39882eb11ee 0x1904459408b860a)))) (q (q (q (w 0x22c24d875e91ef 0xd4c11249018602 0x12c00c490386c6 0x191c30982a9092e) (w 0x1fc23680a09213 0x7c4120852d0eca 0xe340248767044a 0x107446380190162)) (q (w 0x13ac1c383b30092 0xb8c17284ef09ce 0x48c09388f31212 0x24043b0864701fa) (w 0x210c3ad82eb03ee 0x1d9c3ae83050a02 0x20b2120c08b0602 0x1404421875b05d6))) (q (q (w 0x9040458301060a 0xc04182875b0d3a 0x8841ba42418116 0x183433f43b3843a) (w 0xc0417d875889cf 0x1c02120c08b0482 0x22c12083010612 0x904180872c8483)) (q (w 0xfd447a408b8116 0x1a1c34687d88483 0xa8407a880c89d7 0xd6c14483c281eb) (w 0x1c06304852889df 0x8f6017823d0391 0x8f2027c04f118d 0x67c0f9423d833a))))) (q (q (q (q (w 0x7be0cf81ee83e7 0x172a1fec3cb07f9 0xf2c1fd45cb8b12 0x12161e6848487f7) (w 0xf821f1c3c907c5 0x67c0f643e18792 0x7d60cf81f483db 0x16aa0f8c19f03e1)) (q (w 0x161c2d645ab8b0e 0x161e2c385ae8b5b 0x71a0e4c19d0391 0x6740e541c7833a) (w 0x16be18588aa8397 0x20e207ac30f01e9 0x34c33a4759833a 0x165e2c085968ceb))) (q (q (w 0xfa20cdc19b03b1 0xf1c1f541d9878e 0xfa62c185b6878f 0x6ca1ebc3c507ad) (w 0x6640da41b38332 0x6d618c885e8333 0x15721f5c62b115d 0x39c458455d85fa)) (q (w 0xb9e30282e68b6f 0x22723adc3c910ad 0x88c46c475d8c8a 0x1d9617e88688447) (w 0x123b3c2c911c1 0x1ab400246af8d5e 0x86e362821a800b 0x86a205c6d50815)))) (q (q (q (w 0x1b9c205421b8dce 0x1ab637286be8817 0x1235fc6e50d85 0x1b7435d40058dc2) (w 0x1b0e36e86ce8d77 0x1aba362c6dd0da1 0x105400c46af8dba 0xf361e68018882b)) (q (w 0x621e4c3c90031 0xf3c00c43cb8796 0x103e2078018879f 0x6220dc41b0031) (w 0x1e2c00c46cf8e92 0x1b563c780188da3 0x6236ec77b0031 0x1da400c46e18f26))) (q (q (w 0x1b9e3cc80188dcb 0x623a4c7970031 0x1c4400c46f38de6 0x5e00b841c8033) (w 0x1072388c7330839 0x4c20e400d801a 0x10763a287108027 0x1b3a1e7c1a3079d)) (q (w 0x1cd436846cf8e56 0x1b5639c86d48da3 0x1b8236ec7310db9 0x1cbc37246e18e7a) (w 0x1b9e3a186e68dcb 0x1bca388c7410e91 0x1c3400c46ef8dde 0x1bce3ae82de8033)))))) (q (q (q (q (q (w 0x17ca386c6470ecd 0xdfc3f945f3835a 0x1cbe0d6851a8e57 0x1cce0d6882f0561) (w 0x1e8a120c06b0481 0x21ea39ac5650abe 0x6ac14dc29d0536 0x7223a2c2af0566)) (q (w 0x1d2616187e90052 0x1022399c6270e65 0x1d762b9847107ba 0xb3a3b3c6230255) (w 0x4aa3b4c37f01ce 0x19142a2412b8c3e 0x166c23585da8ef7 0x1fa41b982c08f17))) (q (q (w 0xaca1b9c60d0cae 0x20a232bc2f30532 0xcfc1d8478f85ba 0x15e4203479385fe) (w 0x127c3ce479788e2 0x18643d747998936 0x9d41d747a38c36 0xbe43ee47d98d1a)) (q (w 0xa840dd82c2901b 0x17ec1b9482d8c5a 0x1ebc2ad87b686e7 0xb841cb8758905f) (w 0x15bc2958217042a 0x20e60f186410b72 0x23c0a5808d0299 0xbb4395408d829a)))) (q (q (q (w 0x16e40f18542811f 0x6b431382b08297 0x210e1c983c0829b 0xef413e828711f9) (w 0x17c40a642878786 0xc415f47678ece 0x88e11182a310af 0x512366c6cd07ad)) (q (w 0x197a11ec2bd047a 0x217e30f85170bde 0x21a621a823f0b55 0x181c336866f057e) (w 0x88c160489d8c06 0x182c24b42238546 0x22be0e987769157 0x22c6019842f07c5))) (q (q (w 0xec2098c2a30261 0xa7c16748c784e2 0x2386185889e91b3 0x19ba47ac4350b55) (w 0x74c29b48fd8ca6 0x242621a866e9203 0xb8a485c1d105a1 0x163c28a490d8616)) (q (w 0xcec3268662921f 0x244634b88168677 0x165a489c40b0db5 0xc2c1604597845a) (w 0x161428b49158542 0x245e12582cc8b0b 0x165421088a50cbd 0x10602085368843))))) (q (q (q (q (w 0x18642cac50f0a2d 0x18b41af89149233 0x24761c783ba9237 0x1ee201fc03f0081) (w 0x16e42f140418d0a 0x14562878514923f 0x2486316835f102d 0xc2c316835f113d)) (q (w 0x165c36586de9247 0xfc42a045978b02 0x24962dc856d0dbf 0x249e318850f007d) (w 0xeb2450c6311141 0x16042c249298666 0x24ae45286608b0b 0x1c92486c2a11219))) (q (q (w 0xd41e4492d89f6 0xcdc1bd83ac925f 0x24ce01081fe9263 0x1ee249ac6310eed) (w 0x191c48649378c5a 0x24be0ce892e921b 0x24e634786850f11 0x205a49dc4b109bd)) (q (w 0x24f631683690b42 0x198a49fc0170795 0x9ac36449418c96 0x18d4457426b84d2) (w 0x2516349893c9287 0x5c00680130dc1 0x41c24b49478f86 0x233a4a4c64707e6)))) (q (q (q (w 0x1a6c144827f0716 0x22bc2208536919f 0x74c31c850f0aa2 0x15b42dc88c48a6f) (w 0x22be34d85b9119e 0x24ba329c6530cd9 0x9fc112494b8026 0x67415f494d8512)) (q (w 0x24f41c5494f8342 0x254630682c2927b 0x24fe1f683f3127d 0x101a480c6391201) (w 0xf8c202406780ce 0x97c0f64953906e 0x11e24aac5450a82 0x100223cc407106e))) (q (q (w 0xb024abc4070056 0x11a4201485790ae 0x14124acc07107b6 0x16fc449495b88a2) (w 0x257e042814492bb 0x7624b0c5c10cfd 0x75c16849638086 0x259e1ce82e092cb)) (q (w 0x9605180250141 0x1c524b4c3450e29 0x2492260c4c1098e 0x15bc0a549258c7e) (w 0x3741bf82ca8297 0x25ae059813881bb 0x1386272841109c1 0x4a2223c44707f9)))))))) (q (q (q (q (q (q (q (w 0x1d3a272c07501aa 0xd6c46a496d8936 0x25b246ac69d0716 0x21224b6c74d09da) (w 0x1a7c33548498a0e 0x25c62cc866a92df 0xb1a3a5c4a50e95 0x3f409142c78c8a)) (q (w 0x18f42dc88ce92e7 0x241e024890692eb 0x24424bbc59b0bc9 0x170448183bb0baa) (w 0x128c3a845d59166 0x22ca4b6c74d12da 0x1bc09449798d2e 0x3f4427849692f7))) (q (q (w 0x25f622b85d2909f 0x18461b0861111ad 0x49a4bfc06b0799 0x1940bb80f381e6) (w 0x260e06d81249303 0x2616277838b0779 0x261e09180470251 0xd409483b90579)) (q (w 0xe3c17149898056 0x16740e185229317 0x263e2888522931b 0x1752231c26308c5) (w 0x1440f845d5927a 0x243e30f890e927b 0x17924c8c25303e1 0x153428b499388e2)))) (q (q (q (w 0x18d416749958a1e 0xd043b349978532 0x1e54251878c8ecf 0x266e349866a9333) (w 0x20324cec6950cd5 0x126c3c6499f868a 0xfbc2a049a18f22 0x170e31e85c31347)) (q (w 0x269618d81bd0579 0x26664cc84ed1341 0x3144d0c33f0565 0x186c17c8299134f) (w 0x26ae03e81249353 0x19b240ac6431029 0x169c315864f06c6 0x26be26c8804935b))) (q (q (w 0x47a4d8c17710d5 0xeba4d9c17700f2 0x58c1d749b584de 0xf8429349b786fe) (w 0x26ee02884969373 0x188c4dec2ed0565 0x2143f749bf8532 0x27061fa84048fdf)) (q (w 0x100a4b8c62b12e1 0x120405c49c387b2 0x271607880cd054a 0x1782329c5990ca5) (w 0x1d43ae49c784aa 0x272612285ac8ebb 0x36c4e5c0590241 0x24163158904939b))))) (q (q (q (q (w 0x19ca4e7c07d080d 0xcfc32b49d18c9e 0x275603a840293a7 0x275e32183f10a8d) (w 0x231a44bc343112d 0x9c42e849d98d12 0x276e24088148ba3 0x1d224eec0db059d)) (q (w 0x214052474980fa 0x278622e85e293bf 0x15f24f1c1a50a49 0xfbc203457d83ee) (w 0x279e0b583ac93cb 0xb424f4c5bf0bc5 0x11c420449eb81b6 0x27be035812693db))) (q (q (w 0x191c17449f181f2 0x193c2cc899a93e7 0xe3c16f499b8c56 0x27de0f182e493eb) (w 0x191c024804b109d 0x1d9e344876693f3 0x27ee150862f0585 0x18bc0de80cd0585)) (q (w 0x27fe03e812693fb 0x47a3a4c7490249 0xe7c1744a018306 0x6f44fd4a038c82) (w 0xd041d64a05861a 0x255c21883e2940f 0x11844ae43e38802 0x1b524aec699081a)))) (q (q (q (w 0x1ed4009800d002e 0x4c61cc81309413 0x282e06680d50da9 0x283626b80850279) (w 0x283e0de82a3057d 0xb8240ec2771039 0x12c1fe4a118c8a 0x112620084090892)) (q (w 0x222a509c63d0a81 0x18f42a3488b8c8a 0x1bb250ac5b90a8f 0x21da50bc17102c6) (w 0xb7447b487782de 0xa6e14d82b291ef 0x6ca50cc0d50fd1 0x1abc35680e91216))) (q (q (w 0x172a50dc6c90d8e 0x43a227c265089e 0x235c3088a1d8c1a 0xc4c1c7869d077a) (w 0x10f41e346118c82 0x287e07e8496887b 0xd14510c1570759 0x28961bb88289447)) (q (w 0x20a2513c0fd0fc5 0x128c39b4a299066 0xc3406a882c9457 0x1cde24d8736905b) (w 0x237a516c58f10bd 0x7a44b348df83d2 0x144449249678c8a 0x1cfe515873e945f)))))) (q (q (q (q (q (w 0x28ae23b818d0145 0x49a518c58b0c29 0x184c16149f993f2 0xfae0e183ea9467) (w 0x28d62dc863d1165 0xf8236fc5110dbd 0xc6c4d94a378862 0x1cdc276873a9367)) (q (w 0xd3c50747378e7e 0x23a239dc3170c5e 0x261427788a70716 0x23a62df89e08e7f) (w 0x21324c2c2a705c1 0x9142d549e18666 0x170448145ab8872 0x28e603e8120941f))) (q (q (w 0x237a222c4450a19 0xe3c4bc48df8c8a 0x3c44ed4a3b8c82 0x28f611b829293b7) (w 0x28fe2cf846b0bc9 0x2722520c3651079 0x1a5c4d649c98872 0x28d63498a34935b)) (q (w 0x2282520c6a11481 0x153c49a48a18a9e 0x249e2a78926926b 0x52a06ec2f701b9) (w 0x18ac329414b8c7a 0x194e0c38a0c85ef 0x1da24fec31b13f9 0x189c39747698c76)))) (q (q (q (w 0xdce32783728e5f 0x213a48cc54f1231 0x1a2444b484f8c8e 0x106620c895c912f) (w 0x22ba44ec5f91139 0xcc4c448af8c7a 0x1cfe34d873e92bb 0x18424c4c2f9132d)) (q (w 0x156c48746118302 0x17ce31385f2921f 0x1082495c61f1255 0x1a6c2ea44218c3e) (w 0x265e182896c8bab 0x250a4fec2a513f9 0x187432b49438aa2 0x104e20988ae8caf))) (q (q (w 0x1082457c31912b9 0x18b42ea44218846 0x101401989528bab 0x15642af87d492bb) (w 0x28360d688108fab 0x5124a5c0171295 0x21ea2d5c6710b56 0x92c19180a9007e)) (q (w 0xb440fe82b50562 0x74c31c8299110a 0x8ac15840a98e6e 0x74c14c80a903fa) (w 0x2a400e82b48153 0xad2054c9990532 0x10c4338422b8362 0x21ee45185348647))))) (q (q (q (q (w 0x1852126c24d0496 0x19c2451c64f0c82 0x362521c5a106d2 0xb42522c00f000e) (w 0x25ea14fc0e3053e 0x334091497b81aa 0x18d43b74a4781e2 0x5a43854a498c66)) (q (w 0x58437541698dda 0x4b20b0c16902b2 0x1cdc3a2412d8b12 0x1639b800482d3) (w 0x1aa22c4c7370d61 0x1cdc35746a98e6e 0x1ac639b86c88d5f 0x1b2a046c7370119))) (q (q (w 0x1cdc36346c98e6e 0x86e39b821a8d8f 0x9aa365c7370db1 0x1cdc2cb426b8e6e) (w 0xa6e39b829a8b2f 0x13fa36cc7371435 0x15a436f46eb8962 0x1cde35786b08dbf)) (q (w 0x1d3a3a2c52b05c9 0x84250dc7bd035a 0x4e40a14a4b839a 0xbe0048031005e) (w 0x4e60d986af0d81 0x5c00680130e21 0x119c2ed41438f9e 0x128c38246c18b3e)))) (q (q (q (w 0xc8e2178322949b 0x25e215ac1ad0569 0x183442c4a0f941e 0x914121814490b3) (w 0x294618785d8949f 0x181407e831305c5 0x8409c46058c26 0x139209cc2b10566)) (q (w 0x8841b74a538632 0xc3444f4a55843a 0x1e3c0ed888e94af 0x3142f6488f85be) (w 0xc3c1974a598996 0x9140444a5b81aa 0x269e31489a694bb 0x1e2634686830f11))) (q (q (w 0x1e643cf84a50f55 0x27de32289f694bf 0x18ec17880df059d 0x128c0a142f18532) (w 0x298e2b3854294c3 0x802532c0fd05c9 0x74c1664a6783a6 0x29a618086310532)) (q (w 0x4a23f8c2f30fe1 0x1162535c127015a 0x164c36549139226 0x299e17d8a6694db) (w 0x24f6170893d05c5 0x19fa537c58f12f9 0x18f44bc4a718c7a 0x17de23e85f694e7))))))) (q (q (q (q (q (q (w 0x238a53ac08b12d9 0xc4c4b948e380a2 0x29de07e812692e7 0x48406880cb0795) (w 0xa841704a7982fe 0x29f630082e094f7 0x1b4a53fc07b080d 0x1b1a0ecc1d90b12)) (q (w 0x12f432f45898d5a 0x3f416f46ad8c96 0x18603082029503 0x128c3e184ed0f9d) (w 0x1544dd47c38936 0x1ed63e187b48f9f 0xfa61f486c90dc5 0x2652371c5b50d95))) (q (q (w 0xccc15947c38b1e 0x249e49386ae932b 0x1aa21d4c3330751 0xeaa4ddc6c703a2) (w 0xf4c4874a8384e2 0x9b41d5490f8a1e 0x17bc29a426d8686 0x2a1e03d80a2950b)) (q (w 0x94612782510a69 0xeac44281f90561 0xae01583e0910b 0x1fc2544c3e51141) (w 0x2a40ff4a8b8c6a 0x22d2054c1ad0a1e 0x5c44da48b58552 0x2a3e06386a8951b)))) (q (q (q (w 0x25024c4c37f1311 0x23fa4a0c61b097a 0x74c2db4a9180a2 0x2a5619f82ae9527) (w 0x208254bc64105d1 0x3d43944a998d3e 0x67c42e4a9b8ee2 0x1ed418782a110a6)) (q (w 0x7ac0668710953b 0x2a744298a190fd2 0x28663e5830f0542 0x20fe069830f107d) (w 0x27d2429c30f10a5 0xc4c4c549f58626 0x2a760f585449317 0xe1c1c6819f0449))) (q (q (w 0x2a7e3da82e305ca 0x80a499c01d1265 0x214a550c01d0042 0x15b450a4aa38542) (w 0x16e42888a12942b 0x19044c54a138ace 0x2a960c188209317 0x1ed41c7873105b9)) (q (w 0xe043634731952e 0x17c432f4aa786f6 0x2aa618c82bc8cbf 0x2aae34a86930fa1) (w 0xb82552c4d91549 0x1e0a556c1a1033e 0x802557c6970d2a 0x16e45384ab180b2))))) (q (q (q (q (w 0x14442dc8a629567 0x74c29c4a638c7a 0x2ad618988fe8a73 0x148254dca9b0e11) (w 0x38c46c4ab78ace 0x63c46a83bc81c7 0x14a246ac7b50632 0x144455b487990f2)) (q (w 0xe2e3da838a91b3 0x1d6a112c7b50449 0x1ed4379475b8f6a 0x22663da88988de7) (w 0x22a21acc7b506b1 0x1ed443e48a98f6a 0x229e3da88a690fb 0x224a46bc7b511ad))) (q (q (w 0x1ed447548938f6a 0x23be3da88ee91d7 0xb723acc7b50eb1 0x1ed41c442dd8f6a) (w 0x240e3da89028713 0x232243fc7b510fd 0x1ed442e48c98f6a 0x232e3da88ca90bb)) (q (w 0x20e23c7c7b50f1d 0x1ed400648398f6a 0xa1e3da8286801b 0x4a466c7b51199) (w 0x1ed400b40138f6a 0x233e3da88ce802f 0x25322eac7b50ba9 0x1ed439f494d8f6a)))) (q (q (q (w 0x25d63da89748e7f 0x184249fc7b5127d 0x1ed447b46118f6a 0x20763da881c91ef) (w 0x283a4a5c7b51295 0x1ed44474a0f8f6a 0x66611881988f6b 0x8c60d2826703f9)) (q (w 0x19041c7810f1279 0x63c38c410f8542 0x2a6c3b1488f8302 0x19d631786749537) (w 0x1c3e38780f50e15 0x1ac255bc2710ba5 0x21043334ab986fa 0x802420c58f10be))) (q (q (w 0x1a6c3e8403b8076 0x1a0c4204abb8d3a 0x2af61ad838a9083 0xef255fc3c10786) (w 0x9dc14088a70716 0xa041c54abf957e 0xf02560c3bd0786 0xd4c561c38b103a)) (q (w 0x63c34b8ac106c6 0xe861d0822486a7 0x199a562c081006d 0x17c41584ac78682) (w 0x4e411483aa9593 0xcf43584acb8562 0x2b243314335866a 0x1e5e03e87969593)))))) (q (q (q (q (q (w 0x2b360d0819d0585 0x264a28cc50f0a31 0x1a7455f49938af2 0xb744548826959f) (w 0x57c3744827873a 0x214e0f088528dd3 0x2b041a883611585 0x3e441543518d3a)) (q (w 0x32c068871086c3 0x9ec14282249057 0x6ce35e81b29583 0x1af631781bd14ad) (w 0x20023dac2dd0f69 0x96443f4a578b62 0x119c360866d0bca 0x1782561c62d0b3e))) (q (q (w 0xd5c43f8ac10b82 0x167c335866d0852 0x214a560c62d0c9e 0x99c41948538542) (w 0x11c42bc85e29067 0xcf40d782b095a3 0x2b4e15489f6867b 0x15bc2dc82850bb9)) (q (w 0x2b561c382248bbb 0x8924fbc2a113ed 0x207410c4ad78662 0x1cee0de873b0aee) (w 0x227a40ec38d15a9 0x25341df4ad590fe 0x14944e4803695b3 0x84411b82dc95b7)))) (q (q (q (w 0x100a56ec64105c2 0x150a56fc46507b6 0x162c09845bd8b7a 0x1a7c4b84131844a) (w 0x15c41fa895c92e3 0x229645288b895c3 0x2b8e06988a90579 0x149c2918033146d)) (q (w 0x16d40ea8534946f 0x29b62c88a6c95cb 0x2b9e26884d7002d 0x174c2e7843f1225) (w 0x174c21f85ce9227 0x166c1ec8524887f 0x2bae22885d295d3 0x1014204844307f9))) (q (q (w 0x236e46d83ca8887 0xb42576c25303e9 0x12f43654aef839a 0x1640934af18992) (w 0x1aee35d86b095e7 0x17921cdc39b05d1 0x6241a84af588ce 0x60446b83c286a3)) (q (w 0x1cde0eb87368787 0x2844153812d0a55 0xa0c13c8224825b 0x1a4413a897c8507) (w 0x25f61bc8ab88d23 0x145e28781ad0a2d 0x233a4d6c9ad0715 0x112c33f4ab98bae))))) (q (q (q (q (w 0x1aac49e444b8c9e 0x27842f946ab85c2 0x8e41c545f3855e 0x6044338817077a) (w 0x97c2e5423986ca 0xf740e2852690cf 0x2bde028854493c3 0x1d463a8855f0f91)) (q (w 0x1f22539c5c514e5 0x1f5a57cc7d10ab6 0x172a3ebc7550ac6 0xe2c5394afb84b2) (w 0x2532539c90306c6 0x16842ee42f785ee 0x220e1ec88828bbb 0x2bf6233859f0bc9))) (q (q (w 0x1d12570c06d15c1 0x16ec4d147458c8a 0xdb42e088f69347 0x15442ca436d86b2) (w 0x2bfe0b287188b2b 0x263a1ccc3990741 0x172c45943a18ace 0x169426d866a931f)) (q (w 0x2c0e0c380a29603 0x263a582c1830a19 0xc941b7498f8896 0xe6e0f4839a86df) (w 0x1b8a583c5c511bd 0x21421d46e38b66 0x16941ec84db08d2 0x2c2e0d382b09613)))) (q (q (q (w 0xe6a456c0d11159 0x12dc242439b8c8a 0x222c19880b7816e 0x10e452e44b7854e) (w 0x1b7e32186de9117 0xd8252dc2a114b5 0xc344fb4361862a 0x29762b98ae893ef)) (q (w 0xa7a51fc69f147d 0x1a7c552429f8c76 0x38e31d80e2954b 0x268a4f0c62f13c1) (w 0x18ac58049a38ada 0x165e116859695d3 0x299a115c6270455 0x18e429c4a678ab2))) (q (q (w 0x9b6344826c8a73 0xcf245dc6231175 0xc5c39d433d8c4e 0x4c645481308e77) (w 0x2afa567c317159d 0x188c5634abf862e 0x22e630f88b8958f 0x2b92560c6931581)) (q (w 0x1a4c1b64ae58c72 0x29663118a5886db 0x43a46ac69d11a9 0xc34413410f8616) (w 0x8e634b8238904f 0x1b8a536c58114d9 0x185c33145838b06 0x7560ea824c8dc7))))))))) (q (q (q (q (q (q (q (q (w 0x145a126c5511119 0x55404645178aa2 0x55630c8840811b 0x1d9a36cc63b0db1) (w 0xd2c52c476785fa 0x75631c81d49083 0x55228bc6270a2d 0x10bc33541558ab6)) (q (w 0xff402987b494b3 0x11c43cb883910b6 0x1ed6278869500fa 0x205a407c573101d) (w 0x15540fe48399212 0x4a445884028aab 0x24261338a4a90b7 0x1bf23dac5790f69))) (q (q (w 0x482525c16b02de 0x153c3aa4b0180de 0x1d5a3a9c7d50ea6 0xb723aac5530ab2) (w 0x17763498a350bba 0x52e2ee81a30295 0x8922eec81b0f95 0x1d5e316887f11fa)) (q (w 0x4c00b800d079d 0x1a3434787d09037 0x17ce0d685f291fb 0x200a586c38f0895) (w 0x4436a480394e6 0xb92587c0150016 0x892588c1a1033e 0x13545044b1383d2)))) (q (q (q (w 0x9541124b15899e 0x2c6626c8714962f 0xd1e19c83470d61 0x20f215ac6270569) (w 0x104427f462786da 0x128438244ff881a 0x2b4a58ec49b1637 0x1bea569c31501de)) (q (w 0x3a44854b1f8fb2 0x1bce40e86f281d3 0xd1c05e80c30d5d 0x2c8614c814c9217) (w 0x8aa586c6411619 0x74c16840c38186 0x2c8e179822b8532 0x2c96146831d0775))) (q (q (w 0xeea06fc0df1645 0x283a591c28d062e 0x1782507c3630716 0xe8a2d0c5a1046e) (w 0x195a1d1c21d043e 0x63c3f54b278182 0x2cae0e987ca9653 0x282220ec41d0799)) (q (w 0x25bc2cf8b2d89d2 0x25be2788b150c9e 0xd4a3abca430ead 0x74c0544353863a) (w 0x1f8624d87e08153 0xdb438a80c1055d 0x6b424d87390666 0x63c4768b2c86db))))) (q (q (q (q (w 0x1e6434084f11636 0x1c92521c49b0fc2 0x1dfc53a84f30e56 0x1cae3f0849b1486) (w 0x15b42788ac31659 0x1c92561c64f0e72 0x1ec45498b2f89e6 0x1edc395875f1586)) (q (w 0x1d343cc86810d1a 0x290c3bf87e114ea 0x45454b472b8936 0x19f4126893d039a) (w 0x19c452a8a3d0bc2 0x1bdc504826f0b3e 0x2a94410818d09d2 0x11c43bf8a750e9a))) (q (q (w 0x25bc411862d0c02 0x14b432084f1162a 0x24641b6884c822b 0x29d43cc81150e0a) (w 0x208c0d684f1162a 0x1dfc34687b712de 0x1f84395876d1486 0x126c3d7874d0d02)) (q (w 0xdb644882dc822b 0x1ec42b68a350b72 0x1a343db8471022a 0x1f843cc87390d02) (w 0x1cac3b68a430efe 0x16fc58a41158936 0x266c23885730bb6 0x196c34687b70ff6)))) (q (q (q (w 0x1dfc08a85130d02 0x1f843cc849b1486 0x28fc4748b2c822b 0x1c92289c579051a) (w 0x1dfc395c4f3011e 0x1e643f081150a26 0x1ed2289c49b0d02 0x1db42508705062a)) (q (w 0x126c39c848d0a26 0x144e08a87990fc2 0x1f84289882312dd 0xd4c58d45138936) (w 0x144c3db868d0efe 0x126c08a87e10e72 0x6b42c280a886a7 0x16540fc89348a27))) (q (q (w 0x99c2f041f98c32 0x1ed60f58a108b0b 0x20023f0c94f0e59 0x1b423fdc5b307ce) (w 0x2f432b482380de 0x117e22f89e4909b 0xad248cc33f0759 0x40c17449358176)) (q (w 0x24f619f8a208207 0x253e22e84670019 0x40a1c3c3871129 0x191453d410383d6) (w 0x53244ac1e3061a 0x8424b7c2b51216 0x6ec57182790136 0x1e40bf800b0102)))))) (q (q (q (q (q (w 0x3f440a409b8636 0xc3456e82bc84f3 0x266e15081e30376 0x27961f885710a89) (w 0x26ea510c9570791 0x3f417449bb839e 0x28fe17f8a94947b 0x23bc1c4834f1299)) (q (w 0x12bc382438989de 0x1c1a277c79d095f 0x290e24d88ef8952 0x29ee25484a50e05) (w 0x2a4e0b6815d0dd9 0x2a4c38f815b0de1 0x1bc61b1867082b7 0x1c7e3af849b0ec1))) (q (q (w 0x1b5253ec5f914f9 0x4439e8a938936 0x1eaa54ac0150016 0x2cb658e8ac389da) (w 0x2c4a598c3d30a29 0x2c4e2888549033e 0x282250fc647143d 0x1ff2599c9470936)) (q (w 0x180c45547fd8bf2 0x17a62f4865e8c07 0x179e33285e70ccd 0x4e232fc34b164d) (w 0x29209cc5930b1e 0x24a145c4750516 0x5460a88093889a 0x1bba0c8c1910145)))) (q (q (q (w 0x1ec03a86ed01da 0x1bd407688228ccb 0x48c4c386650e46 0x15453146658252) (w 0xd2458546f59426 0x208e153894c8693 0x192e326864b14d9 0x19360c488d70779)) (q (w 0x1512455c49b0f59 0xfc4536c19f0346 0x2882585c73d0c86 0x190c4ed84010f9e) (w 0x8b40fe4a2187e2 0x7620d4c1a90b2a 0xb2c166803d0156 0x18d40ea825114ce))) (q (q (w 0xeaa055c1d305f6 0x1b920eac3410d12 0x129439c41d990ca 0x54008800b0da2) (w 0xbac17c81d8845b 0x766008800b002a 0x1c72128c49b161d 0x1b941bf859589f6)) (q (w 0x67c0d08377147a 0x4400a800b0dc2 0x2c2ca86e08343 0x1d022cac011002a) (w 0x1b741d7816309da 0x540058a930dc2 0x1b840ec85950022 0x5436e8a930342))))) (q (q (q (q (w 0x9c434680110016 0x27942b686cf0e8e 0x2a4c3708b0b0c86 0x5436e81a3033e) (w 0x8b43a180110016 0x2c27686e08343 0x128c3a08011002a 0x14a20ecc251161e)) (q (w 0x1a4c482422d8b4a 0x28e418f45958c9e 0x2fc54746cf8246 0x1b7625186d48da3) (w 0x1cb41af862d0fc1 0x68c0ce88c08e3b 0x1d0e18988648347 0x14ce29a89630a65))) (q (q (w 0x1cb639683190e39 0x1a0c2c783d31255 0x10542768a6087a7 0x1b540ec841b081e) (w 0x1d1c54989468e8f 0x106c20784150fc3 0x17c4371441583b2 0x19861a686608837)) (q (w 0xa841858a910b5d 0x354039899a8dc7 0x27dc56980f90dc2 0x132c0aa48658e7a) (w 0x111c3cb41558f56 0x1e7c0aa87c50fc6 0x76c5718717094a 0x1eac15e87c715ba)))) (q (q (q (w 0x1c0dd8073105a 0x1ef415082eb0e7a 0xbfc3b08865140a 0xc1c38382f90ede) (w 0x3543704155932e 0x3e4429482d819a 0x1c1c06a815490a7 0x55617f8761060e)) (q (w 0x219607780f90dc1 0x1e7a460c0d31401 0x1eac06689ab094a 0x214c0aa86e110ca) (w 0xbfc383876f0ec2 0xbac183899705f2 0x1bc03286e082ab 0x1a403986e0860f))) (q (q (w 0x536169814c8ec3 0xec2169c171117d 0x235a45fc26f02be 0x9c42aa427d84fa) (w 0x75613881d48aab 0x1f0a095c5f10255 0xa9c11247c38c46 0x2bdc4aa4963953e)) (q (w 0xd342c985e69337 0x4f41b88144869b 0x7ec4f58120827b 0x59c1d841fb80b2) (w 0xc4c4fc4371868a 0xc405783ca93cb 0x2be0af89b48063 0x2bd24dac699123d))))))) (q (q (q (q (q (q (w 0x3c424b49f78b46 0x24fc1f6800c93f3 0x24fe068812087db 0x19fa500c6890bcd) (w 0xf9440048d191a2 0x19fc57d83ba9003 0x28e646b83be940b 0xf0a411c8230775)) (q (w 0xa1a1e1c1811086 0x1d8a13ec8eb04fa 0x119c4bb428789da 0x9fc48182f68ec7) (w 0x2e615580b885ef 0x1d7a421c59b11b1 0x1bd41fd475f8946 0x105c26e48d99426))) (q (q (w 0x115e22b886c89bb 0xbda01fc03f12c9 0x26b422542f78d42 0x1d7c143486d8c7e) (w 0x1a5c43642878e3e 0x1d7e03584028e3f 0x2962436c92f0809 0x17fc24884030862)) (q (w 0x240e03a897e91d7 0xb924b2c0fd1315 0x25de32382a90202 0x21b2117c22f0a35) (w 0xe4228dc9db07e2 0xfc09c439181ee 0x2f433186670bde 0x18d430b85530cae)))) (q (q (q (w 0x4e61a582f30532 0x17be07c80ef0da9 0x199e1928237162d 0x188c44b85f10691) (w 0xe041bd821a90db 0x19141fa8a9c912f 0x1966241865892ff 0xba252cc2dd096d)) (q (w 0x7a446f826384c6 0xc9452c4a618c8a 0xa84288864505d2 0x182c10f80150c5e) (w 0xb0252cc0b50902 0x2a3e150832505aa 0xf842d689a3002d 0xaec29385230862))) (q (q (w 0x191425b87e506ae 0x87c004862f0a22 0x120c05a84810c16 0x2d45478a58816b) (w 0xa84518862f0162 0x5431786450a22 0x1dfa05ac21f0442 0x195400b42bb92d2)) (q (w 0x2c451b86150b86 0x148c2188243058a 0x7a411281c30a4e 0x18bc15085110c8a) (w 0x1852241c0b5002a 0x2b405882e90cf6 0x120c2a1862f0542 0xb12058c6450a22))))) (q (q (q (q (w 0x18bc0e185230486 0x90c58382248487 0x144400a80b50162 0x121419540b18542) (w 0x167420b82c5044a 0x278429183fb146e 0x2d63178007038a 0xb142d683570449)) (q (w 0x148c51b83df0486 0x7144f080b50a4e 0x237c0cf81eb0796 0x144432285430a82) (w 0x2d6058862f0542 0xb7405b887f15ad 0xfac451864f0b8a 0x2d431782a10a22))) (q (q (w 0x24bc4bf83e08657 0x16b443e8523038a 0x162c30a84850822 0x18bc15085110c8a) (w 0x2d42dc832b0162 0x28dc4bf83c88657 0x70c12185270066 0x2c431782a10a22)) (q (w 0xfea195c32b0487 0x1dec02983cb13c2 0xcac0f485c714c2 0x2d405882a10a22) (w 0x18bc4c640b583b2 0x19141fc8a9c8657 0xd5c2dd85ac87c3 0xf7c1628523001a)))) (q (q (q (w 0x14441e48033125e 0x7143a343578c5e 0x89444d83570a4e 0x150453681e90486) (w 0x18bc15086450a8a 0x144405a83e10162 0x16f433485ac86af 0x11fc112861503d2)) (q (w 0xf7c162800d1136 0x7142938523146e 0xa8432282430796 0x14441f080b10c5e) (w 0x2d41ab83f707e2 0x6740d189b88163 0xd5c1f880b10016 0x2c63178511016a))) (q (q (w 0x159c2b484a50f4d 0x11fc32840b58162 0x341ef822c8347 0x159c05a87b6845b) (w 0x71411640b58162 0x11b4581422d8c5e 0x2c42b48a7a8487 0x7141ef852886af)) (q (w 0x25dc3a343c98c5e 0x13ba1f0ca5b061e 0x15a41fc83e106ae 0x297a1abc0b10a7a) (w 0xd5e1ab80b10ad2 0x1edc1f0c49b0f89 0x2c4c0f4826287d7 0x7641508645044a)))))) (q (q (q (q (q (w 0x118c589426386ae 0x1fa41a788a707ef 0xa84322830b122a 0xfe61ab81d90c5e) (w 0x2382081c6450205 0x18bc40e88a70386 0x120e0ae870a87f7 0x1e1a242c0f9058d)) (q (w 0xfea25bc78909d6 0xa8418587b508c6 0x19140f5854903b2 0x1e02231c3570a22) (w 0x1e0a275c7c50d1a 0x14f6346868b09da 0x14f43c384ed11f9 0x2b4379453d89d6))) (q (q (w 0x118c0e281c3082a 0x14f4185891b1246 0x159c0ec856b022a 0x17641fd41158162) (w 0xc2c0ec86450fca 0x229c1ad83f68a7b 0x2b420a8857069e 0xc2c1fc84630a7a)) (q (w 0x76431782a10c8a 0x45425b43f786ae 0x4561fb80b10ace 0x296c18784850829) (w 0xb7417443f98542 0x6940e181fd039a 0x7642a582a10c8a 0xd9c13144638162)))) (q (q (q (w 0x118c131c2c506aa 0x27621aac62f0542 0x7140ae82c50666 0x41c08284150e46) (w 0x1c0c461871306aa 0x45431782a107f2 0x1e7c138856b132e 0x234c058849b0ad2)) (q (w 0x15a4252879f0f52 0x2c424d80b506ae 0xa843f4878e86ab 0x15a41aa874a88c7) (w 0x12ba1aac0b10ad6 0x2c42b4879d07f2 0x12de0808a5e895f 0x12be0588569095e))) (q (q (w 0x18438a81a504c5 0x118c18787051186 0x1e743dc8271095e 0x18bc15083550e9a) (w 0x4540ec85690a96 0x2c42b58997016a 0x2d653d84ee80c3 0x2d208ac0cd07f1)) (q (w 0x18408a80b10ad2 0x15a4252877c80c3 0x2d61fb80b10efe 0x33e06780d70829) (w 0x2b52030c0610169 0x89205ac1e905b2 0x4d429485a71032 0xafc067803305ae))))) (q (q (q (q (w 0x15242e3887f058a 0x10540e2822d016a 0x19140d18107020a 0x76431782a10a22) (w 0x15a452f806106ae 0x2c42b484b70162 0xd5c4698a5e8067 0xba205ac0b10ad2)) (q (w 0x7ac067c5490cfa 0x68c27c822d082a 0x15a41ab803314be 0xa8431780610162) (w 0xce05a86450a22 0x18637d815f0e51 0x1022058c2a70eb1 0x16a437840b588ce))) (q (q (w 0x68e0ec838a822b 0x1f5a0a8c26102a1 0x1a5c586422d8eaa 0x98e07e886484c3) (w 0x22b2018c19d0061 0x18ac44142d782fe 0xd563238a3c85b3 0x27e21abc5730ec5)) (q (w 0xe341fd43f78902 0xfee31086ac87f3 0x3a206fc63b01bd 0x18dc3fd40e98c76) (w 0x12de3128b30895f 0x27921a4c6230691 0xbf443644ef81f2 0xe2635283888a7b)))) (q (q (q (w 0x6a22a0c19f1441 0x156c1e941a98aa2 0x15163118ac887a7 0x532231cacd08c5) (w 0x18e401f414d8c3e 0x144e2a88512807f 0x23aa054c5510151 0x95c04a45498c16)) (q (w 0x26d212bc0a5013a 0x293c09e455188e2 0xf64421413d9392 0x63c25888208ad7) (w 0x169e16e89848b3b 0xb722d6c15f075d 0x215444945bb83b2 0x18564ba89b48b8f))) (q (q (w 0x18242c582530a85 0x3420a45438c7a 0x1ec42ac874c8c13 0xf3450f86e48c4b) (w 0x245c0fe46458796 0x195625287a08ca3 0x19a6311834b0ff1 0x19ee2b483dd0a4d)) (q (w 0x1a3607880fb0e21 0x190c28885691025 0x1efc24d87b08d5b 0x1bc608389f28dcb) (w 0x26f2379c6871081 0x10dc05247038532 0x1c8e03a893e8e27 0x1f1a3a3c75b13d9)))))))) (q (q (q (q (q (q (q (w 0x2a323a5c49b09da 0x9323aac3a51272 0x287414a424d83a6 0xf041de823711a2) (w 0x15b41fe4759871e 0x220448588108ec7 0x247a3bdc2f30c3a 0x126c3dc477d8d36)) (q (w 0x33446d47878f8e 0x1ee23c4c2a101aa 0x54c1d847a78946 0x1d2c3d387d28f53) (w 0x17ec4a8474b8f72 0x1ed62ff8a328f4f 0x218a3ebc0fb13dd 0xdfc05747e58542))) (q (q (w 0x18642a785148fd3 0x18662b9885a8a2b 0x161a3fcc0330f7d 0xdc2122c2450872) (w 0x21ba1b8c68904ea 0x102c36644398316 0x19e1fa80668ff7 0x204e1f9807b14f1)) (q (w 0x171a26ec40d09b9 0x2c022e3c3e514ae 0x1a8456c481981a2 0xd4413e8758903b) (w 0xdf410d427d8d3a 0xd462d489d08437 0x1d661bf815f0fb1 0x25323ecc37f075d)))) (q (q (q (w 0xd7c31682f70446 0x98c3f34223851a 0x18c43fc42f794b6 0x73c32847f99492) (w 0x210e18c873e8ca3 0xf0446785d70891 0x11261c786410626 0x11242ebc6570edd)) (q (w 0x210c14380c50696 0x135c21787c70e2e 0x13c44a384d50826 0x2084238859d0e7a) (w 0x297c3f187ab0d02 0x21562788b328b3b 0x2196476886389d2 0x16743e286830f8e))) (q (q (w 0x16763408a5f0fc6 0x13a452f88ed10a9 0x1a1c34787c70f76 0x1676340859d0f02) (w 0x1c1c42ac4a90f55 0x16fc4a3459d8b3a 0x11c426784d50bb6 0x1ef43cf89710b32)) (q (w 0x193c2a5854f0aae 0x166633385e08aaf 0x133c26a84f1128d 0x19c2436c64f12e2) (w 0xa1a2ccc59f0b32 0xd2c32b48439086 0xd5a43ec0c510df 0xa1a118ca5d0462))))) (q (q (q (q (w 0x63c4774883914e 0x224e3f187ab0b3a 0x1856238856d0c29 0x166244dc1d30f7d) (w 0x13c44a385090a0e 0x1cf451a84e90b72 0x21b450d8a3e8a0f 0x17041ac8717018a)) (q (w 0x1cf433387fd1166 0x18b414387ab0ce2 0x193c275859f0cd6 0x1a0434787bb09aa) (w 0x224c3c086870f8e 0x21b440087bc8a13 0x141c3df85570c62 0x1eec34387c70b3a))) (q (q (w 0x224c27587810d1e 0x1e5c52f45998d02 0x142414781930b32 0x13cc2d885c106b2) (w 0x19c43fe86671166 0x167439e84d50b3e 0x1a3c3dd86870f8e 0x1a0444984eb0f02)) (q (w 0x13c427489468327 0x1a3c3dd81930a13 0x21220c9c8930f02 0x54c1d4862d0c9e) (w 0x13544a343a98f02 0x5541d44599899e 0x13cc393837f0b3a 0x1a1c3e3868f0f76)))) (q (q (q (w 0x297a1d4c8930f02 0x133c4a385bf15a2 0x1a3c3dd86870f8e 0x1a0444984eb0f02) (w 0x12dc3cf45bf8326 0x19ac2e0858d15a2 0x1ef432785bf0eae 0x141c3df855710da)) (q (w 0x1a0434787bb0b3a 0x1cf4560862d0326 0x13ac3c086870f8e 0x12de14387ab1126) (w 0x1be40c680dd0e0d 0x12dc3a7826f03a6 0x167428387bf0752 0x1eec14384f30e4e))) (q (q (w 0x1e0434387c70d1e 0x376340889309d6 0x23dc2e0887f1091 0x18b44a280dd0ede) (w 0x1674340873d050e 0x193c34787bb09d6 0x224c3c086870f8e 0x1ef42f9874e81bb)) (q (w 0x1c5c0628a5f1326 0x251c2cf867106b2 0x13c42cc87ab09d2 0x155c43681550e7a) (w 0x1f1c2ce85070f7e 0x1e0434787bb0d0e 0x64c340889309d6 0x5544d3419381ba)))))) (q (q (q (q (q (w 0x37414c88930f02 0x1c5c0c188ee81bb 0x1e0434787bb01ba 0x1dbc3d5859d1126) (w 0x64c10e85c111ee 0x1e0427586870f8e 0x37639e86811126 0xcaa0c9c35f050d)) (q (w 0x1ee2195c5110ace 0xc3c23143a98986 0xdcc14344b78bfe 0x3ce03580f286e7) (w 0x3b607980ed0829 0x1d6c223804b13d9 0x128c3db40f388e2 0xfc43af84148987))) (q (q (w 0x93c39b44eb93b6 0xbcc31a87f105a2 0x1ac20a424f8532 0x1f42283c7230242) (w 0xfae26183eb09da 0x139452387d70829 0x155e4c384148987 0x167618c81790985)) (q (w 0xcc22dfc3190985 0xcc611281a30b16 0x1c8e06680f11355 0x244440388690579) (w 0xa844b2473786be 0x1f439d4757850e 0xd2c263841a8eb7 0x1204386441b8cd2)))) (q (q (q (w 0x23cc20a82a913b6 0x131e07e87d713fe 0x17da20dc3030835 0x40420a429d853a) (w 0x208c35545f7820e 0x1aae21a85868cd3 0x1c362b683f112ad 0x1d7e31986310f7d)) (q (w 0x2b7a3cbc28913ed 0x1c03a89ed0ec6 0x21523b1c3db081a 0x12c428647f18942) (w 0x1c5c24d87148ffb 0x12402382de9003 0x212627688629047 0x23e2080c101081d))) (q (q (w 0x104c22448558fe2 0x23e40c78821085e 0x2a5423886a50fe2 0x11261f5884909da) (w 0x1e7424d84ed0f3d 0x128c3d044498892 0x106a431c79d0892 0x276c0f8441b8d0a)) (q (w 0x25d44c846458c8a 0x1eea434c3bb1646 0x1c4080486d9156 0x9142c3809f09fe) (w 0x11d42f185e10ae6 0x16bc0a78a27032a 0xd74185869b0e7e 0x79c1a7894d06b6))))) (q (q (q (q (w 0x67c453825f04ba 0x406150830b11fe 0x1b8c47f8aad10d1 0x404320838f0d36) (w 0xc2c431844907d6 0x2472080c2870542 0x1c74350835f0446 0xfac143830b0202)) (q (w 0x53e2568a4c8203 0x32111c659002d 0x11b4286425d87be 0xd7e26c86708617) (w 0x33413182c70829 0x1b22163c2a101aa 0x62413e43df8686 0x11b625c814c84fb))) (q (q (w 0x1f1a256c38d0f35 0x105227fc7810ece 0x4a44c380ef00de 0x11c43a3406f8246) (w 0x134c26d8a088cb3 0x206403283cc8d43 0x187c45243cd8242 0x22bc143461f8b1e)) (q (w 0x1b8e24d87248d93 0x1c7614c82f51109 0x3400980170fc1 0x25ba3b3c4d50e8f) (w 0xa644cc865101d2 0x9c2ab479b835a 0x6d4069835d148e 0x2af446540278302)))) (q (q (q (w 0xbd44b64557919a 0xfd448384048fc3 0x1076006841c9033 0x218e3c083450e2d) (w 0x2b9c26880130c11 0x61c18544d189ae 0x1076009841c8617 0x134e26984db0e8d)) (q (w 0x1d1a111c2ab0445 0x99c05242ab88ca 0x18261bf8a0689b7 0xc2c22284e90e8d) (w 0xacc24485e68617 0x160a244c6231256 0x108e2e785d30846 0x4ae2c7812b0911))) (q (q (w 0x86a244c1d30aa9 0xd74143421b86f2 0x61414889de86bb 0xa4642b8286830b) (w 0x21ba2aac56d13ad 0x15b42a845d38176 0x17044e3867e8aa3 0x19fc2d0836e90af)) (q (w 0x188c2f6436f8c9e 0x34e06982868b43 0x1c02152c2a5050d 0x128447c45ed8bf6) (w 0xc6618c82868bf7 0xa1a1b3c367050d 0x6dc14341c18382 0xafe15f8286836f))))))) (q (q (q (q (q (q (w 0xa1a161c2c3050d 0xb0414346238fce 0xd3e1a782868583 0xa1a1adc35b050d) (w 0xaf414342c5858a 0x4ee09d8286857b 0x36206bc0d7050d 0x33414340d9855a)) (q (w 0x35606a8286819b 0xa1a316c62d050d 0xc5c143462f8c5e 0xc6e18d8286862f) (w 0xa1a0ddc1bb050d 0xc3c143430d861a 0xa861508286861f 0xa1a1bac2ad06e9))) (q (q (w 0xa8c14342b98572 0x6f60de82868547 0xa1a0e1c1c3050d 0xab418f41c5838a) (w 0x71e15681c6863f 0xa1a0e5c2ad0395 0xda4143436b86d6 0x6d60da828686d3)) (q (w 0xa1a380c89f050d 0x16bc14347e79152 0x3d607a82868b5f 0xa1a434c87f050d) (w 0x2174143487f9192 0x17662ec828690bb 0xa1a442c8e5050d 0x17f4143432f865e)))) (q (q (q (w 0xece15683b28bfb 0xa1a44ec89d050d 0x2434143489f926e 0x201e40382869147) (w 0xa1a418c831050d 0x8f414345d58baa 0x13962728286847b 0xa1a39fc73f050d)) (q (w 0x271414348a5934a 0x22a65058286914f 0xa1a3a4c749050d 0x27ec14346b38d66) (w 0x22be4fe8286915b 0xa1a461c9b3050d 0x25ec14348c9948e 0x23361568a449197))) (q (q (w 0xa1a467ca53050d 0x296c14348d394a2 0x237e1568a5491b7 0xa1a41fc83f050d) (w 0x235414348e19432 0x2396551828691ab 0xa1a087c10f050d 0x1cec14346758cea)) (q (w 0x4c609882868e77 0xa1a35ec6bd050d 0x2afc14348eb959e 0x209e413828691ef) (w 0xa1a387c70f050d 0x278414348ff95c6 0x225644a82869217 0xa1a04dc09b050d))))) (q (q (q (q (w 0x2aa414343898712 0x1b3e15686ce921b 0xa1a460c8c1050d 0xfe4143485390a6) (w 0x118e231828687f3 0xa1a1e4c3c9050d 0xab409e40338066 0x1f963f28286827b)) (q (w 0xa1a3d3c7a7050d 0x1e2414347b58f6a 0xbde17b82868f13 0xa1a163c2c7050d) (w 0x1fe414345bf8b7e 0x130e26182868ff3 0xa1a2cec59d050d 0x12dc143482d905a))) (q (q (w 0x24564908286896f 0xa1a391c723050d 0xcac143475b8eb6 0x1cde39b82868657) (w 0xa1a013c027050d 0xab41b742878aae 0x49c035882c855b 0x9cc101436f8246)) (q (w 0x29c444d45578ac6 0x9642f8864905a2 0xef419988830cc6 0xd3404683770782) (w 0x143425c84d11002 0x107c47684650f0e 0x1d3c37c84f10a12 0x1a7447b828714ea)))) (q (q (q (w 0x36c4308a490ede 0xc64272836f04c6 0x1e4439e87c11126 0x63c52f861b0f8a) (w 0x2363d584a90e0e 0x172c03a853f15bd 0xc9c33f8263156a 0xecc1ba858b12c6)) (q (w 0x19041e083bd046e 0x143426888ed071e 0x175c34e818f08ca 0x1344400834b018a) (w 0x23b423287870a1a 0x297c39e84f10a12 0x1eac2548707031e 0x1b82046c69d011a))) (q (q (w 0x48c09380cb00d6 0x13c4573434d91e2 0x1b8404686a51042 0x1c1c0c78a5f11e2) (w 0x101a29fc7ab0952 0x11c435288210c32 0x14c046858b831e 0x297c1a6853f008e)) (q (w 0x1eac2548707031e 0xd36466898680a7 0x297c0c786a510c9 0x14fe3d584a90e0e) (w 0x31429f886f0f0d 0x11243b780531002 0x1eac252808d0b9a 0x63c39e808d0e7e)))))) (q (q (q (q (q (w 0x14e3d584a90e0e 0x251a046c4f109a1 0x1fac27884e908ca 0x1c1c0c78a5f011a) (w 0x2192046c7ab0952 0x200442087c70d46 0x14c1758319011a 0x12a452f8707031e)) (q (w 0x19ea029c7ab1126 0xe14358408d8a22 0x1abc35c80eb0706 0x19744894005800a) (w 0x1492075c4bd0992 0x109e2cd85e5084e 0x2ec15986290f55 0x1c9424d872688cb))) (q (q (w 0xaae22d82aa8993 0x187a22dc1a50579 0xfec57886cb07aa 0x209c44a43d58b1e) (w 0x175e2f58a848a7f 0x13aa1efc33707bd 0x19c2275c3f113aa 0x22e22f5c4290856)) (q (w 0x17c40578a8301d6 0x3ae1bf8271059e 0x163c2c985890331 0x144431e899a8333) (w 0x188434486628b13 0xc3c3114619868a 0x18861a585a08c3f 0x211443240c18182)))) (q (q (q (w 0x1eac24f879d163a 0x13b435183a50a02 0x35418d82bc8cc7 0x1ebc3d185188cf7) (w 0x130422b86f68d13 0x16fc34188450316 0x6d438a83a50f6e 0xfcc4a946a580fa)) (q (w 0x15e410c81bb0daa 0x1f439186a5051a 0x168c0d146a58632 0x2ae433f80130bc2) (w 0x18fc34d84f509f2 0x250c28285b108a2 0x54c42286850982 0x1f5c0da860312a6))) (q (q (w 0x1c07d806b07e6 0x1ebc18c83a50e72 0x4043b686a50e9a 0x125a35cc5cd07fe) (w 0x12043a485f91512 0x1c8e3d780f1054a 0x14dc4a180ab07d1 0x36c3f681a90676)) (q (w 0x49434284c10e2a 0x233c03a88450302 0x22a439186d50036 0x1d3417d81d30d72) (w 0x1ebc352850f0a9e 0xc641d2878d0f66 0xffc080876d0c6a 0x2ae30b848d0b9a))))) (q (q (q (q (w 0xd6c44583c90111 0xdc2fe81810316 0x233c03a83dd121a 0x210a0d4c319038a) (w 0x144c05543c98316 0x18940e982310f5e 0x185c3ef84130f62 0x1a6c17d81f70e72)) (q (w 0x92c190859687d3 0x9341128a690a2e 0x1ec42e089150f5e 0x283c459859f120a) (w 0x1ce43dc864f146a 0x92e20f87b70d36 0x282412583e9029d 0x13b427a84f90f5a))) (q (q (w 0x18fc3db82fb103e 0xa6417982d08497 0x17e430382c2849b 0xa1e18c82868643) (w 0x3960e880e505a1 0x103420b84e30889 0x1ac07d812087d3 0x344065840e882f)) (q (w 0x111602987e2881f 0xeea271c2630b5d 0x102213fc69b04fe 0x1f1a289c573129e) (w 0xcfc1a0871706be 0xdfc393435f8666 0x6ce10d81b28a2f 0x175a29bc7f511e5)))) (q (q (q (w 0x236c13145af8b06 0x17e61bb86228baf 0x18e40e987e105a1 0x1d3c14b82a10ede) (w 0x18e60d282c28c4b 0x1ae63d3832111a1 0x1be406d80650249 0x1b841bf87e9059e)) (q (w 0xa5c15082a50ede 0xaf4160874f038a 0x1fe406e862f114a 0x24241d746d582aa) (w 0x1dbc14b837f059a 0x6f435e8069057e 0x5543fc80dd0c5e 0x34c38b8157105a))) (q (q (w 0x16543e242cd8daa 0x3741bf83af04e2 0x1c8e38b815702aa 0x98c38081c310b9) (w 0xb343a787230ede 0x34c06a88630f8e 0xe94317873d0daa 0xa9416041c38666)) (q (w 0x1b560698128859b 0x218439387ff0fc5 0x20b403581c301aa 0x1b8403581248e47) (w 0xb040e282a510c2 0xccc3178723057a 0x1be20e1ca5f0386 0x15d43e247239302)))))))))) (q (q (q (q (q (q (w 0x1d2613382750432 0x5ac3a6c4f30f75 0x1f860aa80dd0762 0x1c5c3f087490e45) (w 0x6f40e180d3105a 0x230a391c8af0ec2 0x84437c81cd13d6 0x5543fc82670e92)) (q (w 0x22b43b788af0ec2 0x18bc39182c3052e 0x2bbc1084749837a 0x5c43a642838506) (w 0x1be40aa80dd0762 0x1fe439e80db0506 0x22bc3b081c302aa 0xa8c14b88ad0ede))) (q (q (w 0x6f431787230586 0x1ea408f42838e92 0x37439187490506 0x22bc3b081c302aa) (w 0x47c06987168507 0x20a2391c15302ae 0xddc1bf876f0542 0x55406e8723075a)) (q (w 0x1c9c45787610386 0x22b408447238506 0xdfc1d5473d905a 0x3e4108876f04ce) (w 0x1c9c391873d00a2 0x6f445787610506 0xa0e0e1815501ba 0x58c3e28a2b0f75)))) (q (q (q (w 0xeb454186f904ce 0x21841bf88bf0756 0x374003804d008e 0x23452f404782aa) (w 0x36c37086250f7e 0x1dbc023882d0586 0x18bc0e182830e9e 0x11c41682c3054a)) (q (w 0x1d3c0e1862f0ede 0x298c3e240478506 0xdfc0aa80dd1506 0x70c02381c510c2) (w 0x1dbc0e987bf039a 0xb2c141874f0bae 0x21841bf80db02aa 0x175c3b78047038a))) (q (q (w 0x1361b78a5e808f 0x28c08f80911059 0x2460bb847500f6 0xc1c0ff82a50c71) (w 0x20b2051c11f00b2 0x1efc0e980a31302 0x2443cf88d90aca 0x1be4393817709fa)) (q (w 0x99c13787c506fe 0x3741d888c7075a 0x1d3c0e181550c5e 0x132048c0470506) (w 0x136023809102a6 0x1c5c0e68ab11181 0x1eec1bb816705be 0x9bc16983ab0762))))) (q (q (q (q (w 0x118a048c0dd02aa 0x1be43178065105a 0xcc3df85590122 0x1d3c023804d0ede) (w 0x11c09381c30506 0x54c51283ac80cb 0x1343b782a100ca 0x3740aa81c3008e)) (q (w 0x1362228780808f 0x2c943344047808e 0x5f41c440658626 0x28e2b489c08123) (w 0x1024200806b0795 0x5f634d896082ef 0x16220e1c2dd0cfd 0xa5c41442838ad2))) (q (q (w 0xe2630e89a0860f 0x18621e5c37f1231 0x35c0a244018996 0x215c43440818102) (w 0x206c23385408b13 0x285449284f90c1e 0x175e2b683f109ea 0x167c41e885706b1)) (q (w 0x8cc117461988ce 0x8ce2678766845f 0x14a267c4d51075 0x128402944d58936) (w 0x63c43244a189da 0x13b426a86a30e0a 0xc744b646258942 0x18e62768a5e863b)))) (q (q (q (w 0x2c5440246258c4a 0x145c1d7466989e2 0x2b2a28bc15302f6 0xbe44cc82990c3a) (w 0xbb40ab83ca8d47 0xf2e0c58a8685db 0x1c8e33688f50cdd 0x122a39ec34113b1)) (q (w 0x13b4384448b87a2 0x13d409b47498946 0x23e43a487048e9f 0x179e26585e68e93) (w 0x4aa3b0c6871445 0x1af44b6412b8682 0x13041d4871a8d7b 0x97612e8ada8753))) (q (q (w 0x1c6e37b849b0df1 0x20823b3c64f1339 0xff44e747a9831a 0x112c0a583610af2) (w 0xddc3b7896d0c82 0xcfc49e87dd117e 0x11c434f815501ba 0x63437c8aa50e2e)) (q (w 0x1d9c316817b0e4e 0x16644a38a990b3e 0x52e2788a5f09d2 0x1e821b0c4f90285) (w 0x17041ed87d107a6 0x1eb433f84f506c2 0x220c1da874b0f92 0x1e9c19083330326)))))) (q (q (q (q (q (w 0x2c01a86c9057a 0xd606a83190252 0xc8631685d50e6d 0xf4e2c7868310bd) (w 0x19542ccc94f0805 0xf4c3e8849509ea 0x6940dd87c90ea2 0x100c48787a08bab)) (q (w 0x17143e884950f96 0xee431f867f0b82 0x220c1da8089085a 0xaf43d3803706b6) (w 0xc843a584cb0baa 0x2c3e480350c7e 0x223c0c581b50f5a 0x35418c81250252))) (q (q (w 0x8442bf825c806b 0x97c2e285c109ea 0x25b2044c67f0b92 0xee404442198432) (w 0x64c44183b7076a 0x714303860d057a 0x4a401a81a9065e 0x2e06a800b0632)) (q (w 0x1eb400580750ca9 0x2e22284ed088a 0xc640c788c90829 0xc644648710806b) (w 0x226222800b006a 0x7161a784b5026d 0xc640e489ab0ca9 0x1d3a0e4c90d0d1a)))) (q (q (q (w 0xb0431781c9043e 0x2244238179038a 0xa9445387ad074a 0x111401a8711019a) (w 0x2442005c3190016 0xd60c98807086a 0x226218842b0805 0x1f240518b2b03f9)) (q (w 0x28e17d827307a6 0x25b439d8a2d0f91 0x119c3e886830146 0x20dc2a580110806) (w 0x1eb40d2848b00d6 0x17fc01a874b08f6 0x1ac18c81250176 0x13d400784f9083a))) (q (q (w 0x28e07d863f092e 0x19fc12f826500ad 0xafc44183b9076a 0x4418c806b0146) (w 0x184c301818b0df6 0x107401a874b0996 0x17fc27a800f09f2 0x1eb407d863f092e)) (q (w 0x463d68655111e 0x195201ac62d0069 0x138c3b8801107e6 0x1eb4222800b000e) (w 0xc643eb86548023 0x6f44b640578f5a 0x2c00880568147 0x2e22284ed088a))))) (q (q (q (w 0x462ff86130581 0x1ec2013c319004d 0xed44b040578946 0x69448687a71106) (w 0x76402b81d303fe 0xbec18c869b0bae 0x5e62df863f12da 0x4640bc84a311b9)) (q (w 0x1ec4b680590b7e 0x5e600584450fbe 0xd3c3738137114d 0x13d43da890d102a) (w 0x9c2df81130232 0xc6403a806b0b3a 0x80c53381a50fbe 0x5e44b6805905f6))) (w 0x13c00b088a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,144294014114227627264418196650797851262980),(5,869278847165186100),(6,119860593524869),(8,950362887817429044),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(18,7674638256168252850309),(19,477895635693901337420848619572),(21,112163609419913),(23,544759510679549850211432243333),(24,896314743211597958),(25,127008962437172),(26,139101979811892),(29,31434137561511938664620039),(31,31435871780643096209276935),(32,138547122937940),(35,8449572657244570042420),(38,14362001472),(39,113260906135695),(41,123709421002838),(43,15435874401),(48,8264852992934283845665),(50,42540285934636425535326250379173445785),(51,8560329696077853892743),(55,6789226065828122886289),(64,66497856775238581174181940),(68,1067465825119158408),(69,15099961385),(70,9003051565391755378821),(71,391848905400557599),(72,72846082535910471099473972),(73,95668115996815),(77,6235706646177697013812),(81,125905154768936),(84,287234129448912184986275586089),(85,40047618294785195788365332908155240500),(87,38688024583651681806573585),(88,860288146155643045),(90,8892375591354986168456),(91,14363025563),(92,7748474768760792842387),(96,38690238328048516579172377),(97,3726494533608875991045),(102,84122639949876),(103,609136323133309974745405767830),(105,86321931657268),(106,84122639835188),(107,86321663090740),(108,702643465285042229),(110,14362353750),(111,3800421122591875735577),(113,391847256200241171),(114,35665377961693286171402247),(116,3209985700644520271879),(117,52662423659436441640759931053217934724920947491322304026032463894),(118,60755311558117602966560900),(121,5192893615759947235172973626843296),(122,100615985504308),(128,869295340913229876),(129,8523251546600273862791),(135,77379738826905518246985780),(138,9445872497405053116589),(149,2596457948433226941124874688987189),(150,574474000705090703345956733090),(152,6420241645857945133108),(156,21270183513564692538113102577437835293),(157,56825417196149820548546612),(158,5111761502976050173704969630416949),(161,1008926177124515936),(165,76473450434696397474938945),(166,316950432715576974580040245289),(167,1245281),(168,12818972815),(170,117653516066873),(173,864777999537676313),(176,711654512695975969),(180,157908631861047200754963323571792169304070),(187,574467049787510320499193430148),(190,9224480054867213664431),(194,72845455400660107969831048),(200,68009752068149049088393352),(201,139101174472756),(204,2535581007852476854415173825634308),(205,10847144912193109417990),(208,105564056264806),(209,12953575596),(212,69218419633334002146910260),(217,2150183025642303247206571399487492),(218,869281050014056500),(219,95119098552372),(221,92919806599220),(224,95118829854772),(225,77380476935389484456181922),(227,774711505958502453),(229,1026913085091250229),(234,37783101119885884466307113),(236,163),(246,819750800968704134),(247,1035927981531660455),(248,1035923583082487942),(249,1035927981128999046),(250,1035927981531652230),(252,4058770141607484596265),(253,26587663490833593170085259791365873673),(268,8560118009300698333224),(269,14352044306644888641580),(273,74357940935334443680751763),(274,102266259734690),(277,35667111960142564081082390),(278,131956831748201),(279,4280113054991763611693),(280,5192893614852330425111442339733542),(281,139103322218702),(284,76473560971029159586537625),(286,4624934140076169104380334099824692),(288,8892371098750474723463),(289,68009641311112967805321352),(290,138554371768461),(293,64986884022179484223856681),(294,531454996156563478),(295,17614360195764928077464281604348329988),(296,1335383),(299,515045321926098099812703469702),(304,139102114029751),(305,824242854582845526),(309,14905446628855839596585),(310,4612194960923569881133),(316,8523364151435908800665),(318,609139043179488102065584226461),(319,8892199942722308997295),(321,69823915596862982781730967),(323,77378373628219829901205556),(325,72845197002109745213046920),(328,9002857885867223064628),(333,157908631861047200754963323571790759903236),(334,36876591452319023966363667),(335,391843957598109715),(336,12282388532),(337,12550823988),(338,12013690932),(341,123709689569481),(342,42540427923886377696164994615732305973),(343,270246767524872212),(346,3726494533608876089364),(347,1153060608666992819),(348,101716839407668),(349,864776898751397949),(350,846777896022474804),(351,9002857885867223318580),(352,9002857885867223187508),(353,9002839868169239298100),(354,9002857882567748780084),(355,69822255308806814402527284),(357,279253966913847318),(358,9002857885865209913396),(361,38689205188785398129958929),(363,8117414155484079988869),(364,9335097462319832735945),(366,105015642783906),(367,855785096552431766),(371,67707631352264328339570846),(374,4722659247085551083549),(376,391847256133115929),(379,609135717342171543727269134388),(387,855785096552300595),(389,9445746396612466548881),(390,101717107875892),(391,101717107744820),(395,106115288604724),(396,106115288473652),(397,101716168220724),(398,106115288473640),(399,864792845495894069),(401,1153060606586691772),(405,1085494519158644788),(408,58337607573913975198597274),(410,14905446628856040955950),(413,4722929496600915435549),(414,3726535067654991265837),(419,14905446626656480772125),(420,4611938249146934599721),(422,6789122480837670002741),(423,106115557187636),(424,9335151500566149431469),(425,16979599447),(426,7932955736241568268441),(427,9445818459157327061168),(428,1139514621251829917),(429,106115557072948),(430,106115556941876),(431,633896635039470614642577350709),(432,1008926177728495712),(435,103915459944500),(436,139100905906228),(437,139100905775156),(438,633898146676441610717452755106),(439,529899092125700871961054986292),(440,4612194960923167006737),(441,9261130317296189997108),(442,9298010295745312423989),(451,9224241334949502181530),(452,2398328960301788274708),(453,106115691282594),(456,7932969247588931018888),(458,9445602261634255151257),(460,105014904504479),(461,8523220018653901873302),(464,9003096605238333579428),(465,864796144030818462),(468,138548934877277),(473,1135011021691519029),(481,77378373727307818400456857),(483,12027736546106405347334),(484,8892199927326797078580),(485,62871559080369843699064974),(486,4279989567306056674019465418129553),(487,124804368744580),(489,4612194982366664163364),(490,1427417852666915983691998123186600310598909996),(491,11953868503918762827780),(495,15089999660526313381934),(496,131955757547605),(497,8744801651410163278022),(500,9445867996554338762908),(501,1966192),(502,8043748802220925706402),(507,1108003719121936531),(508,8449478085502699847732),(509,576529479028662357),(510,1035945575865442438),(512,4612235519710038859805),(517,14352044320389790793794),(519,7563894739682481840262),(521,8892371087755358773410),(522,9798992004),(523,7933005263191407755399),(524,9298244508218461790415),(525,563003283292266521),(528,4722929490004449828941),(529,174243349399718715085775684997939405914156),(531,77380144830940816575168676),(540,7416460413524660895889),(542,12027736547755672788998),(543,4722875449008145948720),(545,70126184003803232857030790),(546,14362878038),(547,126458200121478),(548,1013416031312281672),(549,1153060609338237118),(551,131957436235919),(555,4722875442960026279953),(557,846777894947946533),(559,8560329695528098078856),(561,9002839870917078843444),(562,64683028866459183354388530),(566,547208187602506664617863192617),(572,594281344819589377503037358216),(577,5829873724570430832665),(578,8523224525002509590663),(580,34155954726157224149065764),(588,9445872477612367298735),(592,15101075481),(598,8523265057949247488175),(599,4169432591651232735311),(603,7785350241959946649652),(608,85770296369245),(609,7933005276386017091636),(611,7933005276387560652953),(612,14362591262),(615,9445872508951267483836),(616,123709890871453),(617,139103053660317),(618,123709421002837),(621,7674566190327542120497),(622,138553499295951),(624,138553499295900),(626,7416419867933874888756),(627,1153056760510529715),(629,8523364150336397279385),(631,7932969247039242313863),(639,623986464415239727803475075113),(643,60754426100887967289737362),(644,123709421092950),(649,72846230222462399590498437),(650,59380540940356),(651,37388878215768879168136834541095936048),(652,4280113056093489889316),(653,574474001627504458328219648134),(658,1062977070777794724),(661,1071984270166614182),(665,6612357717889013334045957464637512),(667,64684320570944889677881477),(668,4058752127206894788649),(670,4612194960922965811241),(671,69822218352273220539940916),(672,574474001627545014367587459225),(673,75868876875959185482023074),(674,38690238328050715803951140),(675,1071984270166769830),(676,633901772605255651623102390408),(680,1085494518890438832),(682,8892402627247341117606),(683,4169216384779895840776),(686,4169419059958408093734),(693,9003096602489420095689),(702,1049465172316979241),(705,279808000370424893023302664236),(706,9445818464107209818161),(707,1135037413527748780),(708,42540427933791409278529129129310437428),(709,596755108429389551865135571080),(714,139104396026044),(715,37480832969660160073408558),(716,72845824317529935047622789),(718,7933005281333752307764),(720,38690238328050715803951124),(723,74355837817346209910931618),(725,5192923328738667914020240177209492),(726,38688024583651682276335633),(727,20439172605000955516624356598647980070),(731,3210026233591257939999),(733,12819292332),(734,74357830281905344559308966),(737,1044962122311262409),(739,2854838430085475524699910278713606360611479653),(741,1080995317645164718),(744,38689795687281930933903401),(745,671105067646361629),(747,1085494518219350169),(748,9076626847213594787892),(750,1035953273654026336),(755,4722929492202399170589),(756,576529479028670515),(757,1153060606855192764),(758,1130533264211607716),(759,824242854582845524),(761,5192923322689463487415883728756756),(763,118209782145156),(764,9076626847211916353588),(765,14362542167),(766,1022418281489924148),(769,138003139313814),(770,7933050317332106633369),(772,316950431387249268937386623007),(776,8301904128513567596697),(778,8892371098750475051170),(780,5192923331761646640428407432954013),(783,9076653868809882615860),(784,38690238328048516579172372),(785,9076653869361651695668),(786,16980385985),(787,77380587593317786634698909),(790,16980549684),(791,16443547700),(796,1843400),(802,35727079581903862787723366113033093174),(805,37783470270965980770877486),(806,633893309312767021187264168093),(808,292185283408942786960655982628),(809,8301958157414907936913),(810,123158724870229),(811,32989040254996),(812,633898146455049152787792527496),(815,562980193548083225),(816,38690238463189494440239133),(817,139103321989204),(818,55616491349508640773226512),(819,105016045478050),(820,1139544861244358740),(824,1153060608667254972),(826,8449478078354129362996),(829,6936736970222039244852),(836,8412183728603288600612),(838,8265109703064537825376),(840,4169450606599229415441),(848,1139532215585316948),(849,21269676334469964804663786143102418950),(850,4624921764605117210218205886971956),(852,1787965337157812228),(853,1135037413527888044),(854,1040457422434017446),(855,1823994134176776196),(856,1819512527466643500),(857,7748326147773932134452),(860,348489024481890060399170095508238422376500),(861,1301598570319036460),(862,1031427681042202664),(863,3252519),(864,77380587593335931865243849),(865,3318085),(866,3318087),(867,1783483730447679532),(869,262470492037476332793191841836),(870,14315051745353585434628),(871,497709930947399875603196969013),(872,14647097636781151133702),(874,6789122481387425824820),(875,14610298737421724516418),(876,9683563503006389360226722564636575695824484450308),(878,80273342496865),(879,1071983720276877513),(880,963850593599782998),(881,10603913246),(882,15436791910),(883,1035908187637710950),(884,5608458752490387791896),(885,1008927826928844958),(887,657604719426961424),(888,7932955736241568268423),(889,4612068860133600829469),(890,132506655170695),(896,9002857885867558862900),(897,4279937392065435312148),(902,8892371093253386739845),(903,5756073231430671646748),(904,1008886589873487968),(905,66800826302577616448790664),(909,14362476560),(910,2596440618177932288820118603341865),(911,9335083943823094063266),(912,711649014467035166),(913,633901773896676373164203671724),(917,8301426692520730353717),(918,1139516819536814132),(919,3984965149812410720297),(920,6752310066280509128768),(921,31435797858561011640344617),(922,125357748199465),(925,69218419633342799179481140),(926,37783101119882585729998880),(927,8892199939422029086772),(929,968380035038994585),(930,71939646596753318401589398),(931,14631420108),(932,1245208),(933,2064508),(934,117658415267926),(935,968376185070518427),(937,126459139391593),(938,76165905596840002057478161),(939,968380035038912564),(940,4169256925424154566673),(941,69218419633342799179620404),(942,8892362091551219982469),(943,15436791927),(944,4611978786491785797661),(945,72846082630497610763542661),(946,3726535069854014447636),(947,1139544861982859484),(948,3210026233591258038303),(953,14362787894),(954,14362869824),(955,4353927054535982620710),(956,77380144857962415681773744),(957,262463237633904823839481896966),(958,8892375605649107067056),(963,16913186940),(964,609126650177158989979445272628),(965,77380144857964065217847501),(967,6789226075725002719382),(969,4722659245985703919645),(971,77380144830927622167339181),(972,1638487),(973,19608263130767552960686159758172168221),(977,1867893),(978,126457259827241),(980,77380144799410671112626321),(993,4612194981816908029988),(999,1108003719927357575),(1002,126459138875433),(1003,7933005276386017091719),(1004,38688024556629534756306975),(1005,38688024574644483491364895),(1006,38688024574644483491356701),(1007,1638497),(1009,1835222),(1010,7932928714642998607924),(1011,851275997957562420),(1012,38688024556629534286536721),(1015,4462669916623847844076646281920657),(1016,1753113),(1017,3210012722792375951391),(1019,689133764974641182),(1021,2150158272584468679683760567369732),(1022,1153045214363517088),(1023,8301863582922177691784),(1024,14362574876),(1025,9335151506614470058146),(1027,139102986444852),(1028,4722875450107590475824),(1029,64987179143083960426365063),(1030,4722659249834464370717),(1031,76473561187226685007274180),(1032,30240126828564),(1033,532374972757682964120619630737),(1035,1153060609204256956),(1036,74357498236005667703390343),(1038,626470504780333200254396809376),(1039,106115691282516),(1040,9445818456959310438560),(1041,855785096552194183),(1042,7933005284632488460420),(1044,855785096552530070),(1045,8264848494286016135264),(1046,7895895596213285339188),(1047,131956697014356),(1048,9445872513899069415476),(1049,7047453443664200007712),(1050,689132662241525788),(1051,1044947826982305928),(1052,9445872513900344877244),(1055,1139511321576022068),(1056,4722929479556069236765),(1057,8892199927327266906164),(1058,725163659089313856),(1059,725165861937872960),(1060,1843404),(1061,725165861937872926),(1062,270246217769000979),(1063,7932991765588678590617),(1064,2398355981899418304541),(1065,824251650810110004),(1066,1753240),(1067,77380476935391137280688303),(1068,1153060608667254963),(1069,4624936622001504097633719058374792),(1070,6789226072425796649012),(1072,689133764974657566),(1073,7896071240446439505981),(1075,1080995317645164711),(1076,1139514621251829812),(1077,7416311777694326096017),(1078,15034138720),(1079,562980193548083220),(1080,828746453202690069),(1081,6789122481387425824901),(1082,4280018456858795089940),(1083,711652310518341665),(1084,40546241087151245450890641386961707046),(1085,292187098568775819360322641958),(1086,562996686356914205),(1087,77380587359119061139341364),(1088,4279914871868275204132),(1089,869298643609600052),(1090,73751264200040209642987572),(1091,4353724365611360108575),(1092,9076897086833690296498),(1094,31435797804513967284232230),(1096,9445818464106941382829),(1099,14352044306644888551455),(1100,633901471333153050184327233708),(1102,633901773785977887723682725940),(1103,134698496589876),(1104,56631627399206),(1105,7932969250889076490292),(1107,968358592548855860),(1108,689132665597231156),(1109,15033172055),(1110,8449437548706731819060),(1112,125359158239381),(1113,1153060609338491070),(1114,63475357754257671850197139),(1115,62870046267194771252543621),(1117,4722929499900859555885),(1118,7416419872882147139732),(1119,38688024574644482551832593),(1122,9445818464106941358256),(1123,38689795484595756835610656),(1125,6789122479187865673780),(1126,85771907293237),(1127,7416460400330521223220),(1129,9076622339214444511284),(1130,68009198643301143620517940),(1131,869298643609600157),(1134,1080943081043664937),(1135,864795044049289269),(1136,604182445769361457575457718324),(1137,828754151395762311),(1138,824250001542791220),(1139,531472589483565078),(1140,9445818460806728720560),(1141,8301904120816986226740),(1142,9445872500153832251552),(1143,117657945423957),(1144,7416419867934143488133),(1145,828750302635278469),(1147,9445602253386978426932),(1148,14362542104),(1149,15100739608),(1150,131956428775489),(1151,55617007907890002828402740),(1152,3837386691973973729321),(1153,7785431311701242953865),(1155,9076843046387410083975),(1157,8560320698774203703348),(1158,7121289979352054923316),(1170,1085494518957662409),(1171,122407539720160235898421252),(1172,6973445756352803045408),(1173,38690238400132502117711932),(1174,14429093918),(1175,108312969494662),(1176,38690238206452976108961823),(1177,3837174991453258162181),(1178,5497584628317693558825),(1181,123160135041180),(1182,38688024583651682611879965),(1184,576529477887762492),(1187,981902380337037398),(1188,968389382095954055),(1189,981897982156251301),(1190,1085473625552068770),(1191,1085487370991116421),(1193,8560316181430479683716),(1194,609136625549358428175966994566),(1196,923348437818286213),(1197,941322697374924832),(1198,8560316181430479790216),(1199,66498484090639526938181777),(1201,609124836788429574634028155030),(1203,1040432681274720431),(1205,981886983952621719),(1206,1376296),(1209,7932969247039242313876),(1210,1085494516742758562),(1211,968375087236694163),(1212,1139545961628442814),(1214,14905446628856175190060),(1215,8560329705973458854023),(1217,828746454008922135),(1219,828750302635262087),(1220,292764215905869846),(1221,869295345343078550),(1223,77380587615855029379383470),(1226,6973391708208868245524),(1228,67),(1231,4722929468560885669917),(1233,9076883578784056991945),(1235,3136239257296285614109),(1236,382841706145816605),(1238,1139536612759691426),(1239,1139544861244358813),(1240,7416307274094698725521),(1242,8892375605650248040624),(1243,38689205188783199039651871),(1245,2150098843603716459575852614696964),(1247,4611978785392207241236),(1249,8449545647194900054152),(1252,138554573168781),(1253,720660063086346249),(1254,720660062951104521),(1256,1139544861982818492),(1257,4279937389316521828372),(1260,37783101119884784954581024),(1261,1040449724912705683),(1262,5571448169104933314610),(1265,1062977070777794597),(1267,38689205188786497910145053),(1268,9445818460806795878576),(1270,8892375602350102446216),(1272,7416419880578728534151),(1274,869295344537772182),(1280,4612194984565083217980),(1281,824256599485046934),(1282,42540367076657264214541907287900389560),(1286,454893802491289620),(1287,9335160519309470965922),(1288,8523251547150365376678),(1289,132506655170758),(1291,711647912471830561),(1300,3732416506929019379756508645818400),(1303,1085494519158989001),(1306,139104396042430),(1307,73753035317191153793925269),(1308,633883637795466583818462560413),(1309,139104194404535),(1312,1139543210634780829),(1313,14362542165),(1316,14362787959),(1317,702645111263600673),(1326,1085493418036633764),(1327,1753288),(1329,132506655170726),(1330,74356870835014338048475289),(1331,463901001410486280),(1332,463904850171043881),(1333,828750302635253896),(1335,316950433158352898087337721873),(1337,1139537712271302818),(1338,15100870713),(1339,7932928714642595979400),(1342,1103486374659940518),(1343,8560226109437932413073),(1344,7932955736791659626649),(1345,38689795484596856615796777),(1348,109408320004134),(1349,34088551882774),(1354,1753251),(1355,855784546461073558),(1357,8264573720276410548248),(1360,3837174995301750185989),(1363,14610298723676822274079),(1365,141304223629408),(1366,1107989974287311011),(1367,141304223498304),(1369,1153058959735447742),(1371,38689795678274731679162409),(1372,9076883579881353781410),(1373,141300197097568),(1377,15100198996),(1378,59243416400319521383055493),(1379,4722929492202868973621),(1389,5111761501465224958596606862622853),(1390,3833831032339546779526326211854472),(1392,8523422693281114529927),(1394,4169432591651031146543),(1396,9445872513899338244253),(1397,7711315545692551577648),(1398,1035927981732978822),(1401,828750302635278345),(1404,1080989269927731296),(1406,77380587593332631518388400),(1407,8264843959344669401113),(1410,9445746396615687774361),(1412,9335083938325132976273),(1416,1107986675685154966),(1418,1139534415615606868),(1420,1139534415614607388),(1421,10201260116),(1422,1245271),(1423,554640663098753031765972418592),(1424,3726512549656988655657),(1428,1013430876397641881),(1430,15100739668),(1431,15100182558),(1433,119861130412236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2081034,get4 s2081034 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2081034 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe84293859b0055 0x1cd43d2862f0a22 0xae2b183eb0a96 0x276c1f883cf12a9) (w 0xa9416141138c86 0x1d4c373862f019a 0xac03a806b0226 0x25b42ac854b0632)) (q (w 0xb041a7874e8057 0x33415288a70cea 0x1d4c373862f0b3a 0x152c18c806b0226) (w 0xac014896d0ab2 0x241c1e4807e8227 0x1cd43d285110c86 0xac0ce80290226))) (q (q (w 0x9c2a5856307d6 0x9e4b684450592 0xae3ab84ab0ed5 0x191203fc4a30ed9) (w 0x3f43f288a3071a 0x1d4035807f0e86 0x111418c80270056 0x15ec4a940278016)) (q (w 0x173406a8789058e 0x228c080812507f2 0xc643a1864701fa 0x1eba015c44507fe) (w 0x44e37b88dd14de 0x1a144b683eb0946 0x128c05587b0826f 0x233c3a9818b026e)))) (q (q (q (w 0x111400580d50352 0x3ec078800b0dba 0x146c2fe4179888a 0x6f61f8864312aa) (w 0x6f42a5856d026d 0x3540d488cf0316 0x3c407d8179082a 0x2c013802b0632)) (q (w 0x1a1422b402b888a 0x4dc2eb83ea826f 0x5e625188350dee 0x2ac2b9895b080d) (w 0x1a1445487b107e6 0x13041c8843902c2 0x2ae0da8319024a 0x1bdc055813707d5))) (q (q (w 0x13040bc84a3106a 0x6d40158439024a 0x9c00584450632 0x24ea013c00b0fbe) (w 0xae40380350472 0x9c3a5862d0e5a 0x9e00585010632 0x76418c862d0055)) (q (w 0x1cec25186a48057 0x1d2c3ef807d03b2 0x9c22285010056 0x334166400b8016) (w 0xae4128496804f 0x125a055c58d0875 0x3ec092804b0022 0x22ac24e800a8023))))) (q (q (q (q (w 0x67446a804b8016 0xa420a4137921a 0x210a014c9870252 0x2c2468109002a) (w 0x2a540484015831e 0x2c2468319002a 0x207c34e86b8802b 0x158c46e8203034a)) (q (w 0x24653a896d0936 0x1ec02c835b0016 0x48c00a83eb0252 0x63c45e8987026e) (w 0x126c00540158632 0x42439c82868213 0x2443db4161831e 0x1bdc3ce805f1086))) (q (q (w 0x4dc1ad83190e72 0x2c4b68015031e 0x1a740b0800b0936 0x5412888ea802b) (w 0x56025800b031e 0x43a02fc4e501d9 0x12b4048c69d11ee 0x63c24d87391106)) (q (w 0x4dc00a82a10096 0x24200ac3190016 0x2460c781d90a5a 0x17c40cc86610d8d) (w 0xb2c1688383070a 0x1aa409380db0fee 0x299c0fe805900ba 0x237434181d3053e)))) (q (q (q (w 0x25b453a822d0dee 0x210c47b82870f6e 0x18943a586170d3a 0x1ecc01c80910eda) (w 0x266424d88011152 0x34c06a848d0632 0x18dc0ec852d002a 0xe6025818f0016)) (q (w 0x1212034c06912d9 0x216c28640918542 0x22a43ad8ae081db 0xe400a87b10e72) (w 0x23742c78aea821f 0xa0c14387af01da 0x43c4b685630d3a 0x198c3a581270d06))) (q (q (w 0x173418c80910e72 0x1ec445483f500d6 0x4240258039002a 0x12c24e88448097) (w 0x297c084800b074a 0x210a025c00b091a 0x12c3db8739031e 0x12ac3d640918212)) (q (w 0x246084879d0122 0x1edc04882410fc5 0x42445487b10096 0xe400a800b091a) (w 0x19ac1dc86728017 0xe610a896c802b 0x1eb2025c4290bc1 0x3f40ca4091894a)))))) (q (q (q (q (q (w 0x1e82084c3c105c6 0x50c20980918122 0x21b43a084f509f2 0x4de25487ac821f) (w 0x20cc46241618e12 0xc4c54041798cfe 0x1f2c35687a0833b 0x1f442a9856115f2)) (q (w 0x6d641b81428353 0x183c25989031346 0x21720dec56d0e82 0x91a0e2c0fd061e) (w 0xe2c1df41c98512 0x1d3439341ff8d36 0x251a101c15d02de 0x19b433784b1086a))) (q (q (w 0x1f1c327862d0896 0x1f9a10ac33310c6 0xa8455682e103b6 0x1294332421f861a) (w 0x34c07a830f0e4a 0x23e2116c2c90e1e 0x8b443b823989f6 0x54c0b5816302e2)) (q (w 0x126c53b871682e3 0x1c9a116c30f0e2a 0x55c392849b14ee 0x8740db88ff045a) (w 0x8b603c830f02a6 0x54c0ab88cb0e41 0x8b442e80ef10a6 0x1d240ec830f01ea)))) (q (q (q (w 0x105404d88008483 0x71442e80ef0482 0xc3c07a81d9045a 0x200204dc74910a6) (w 0x2b7407e82db043e 0x6ec039867b023e 0x19040a982a101aa 0x57c390421f861e)) (q (w 0x334091422d8dde 0x54c10f822d01de 0x87e429830f01ea 0x87c0b381570dd9) (w 0x1d2407a81d90136 0x3d427684c88137 0x5c40ab81678e52 0x59a10fc74901ea))) (q (q (w 0x232c37b416781ea 0x1b82116c30f0bde 0x8b424d86f91196 0x3bc07c80fd061e) (w 0x54c0b8816702be 0x13b440041678e92 0x12408f80d30e32 0x59c46988e503e2)) (q (w 0x1d24187809b043e 0x126320815302e2 0x57427686e30405 0x47e024809b89e6) (w 0x59e39484fb10d9 0x1240ae816f023e 0x47e253879e8093 0x23e4279815d0991))))) (q (q (q (q (w 0x259c01488fe82e3 0x7640b8830f01a6 0x5c602481530542 0x194c0ad86e90dfd) (w 0x2cc27484f1002e 0xe940b880ad01de 0x55c37f40ad89e6 0x120c37e415b82ca)) (q (w 0x55c400415b82b6 0x13b427984c9015a 0x1ca40ae8708815b 0x3f4082815d90ee) (w 0x4140b7886c820b 0x2b408288f9015a 0x8f426e86ea82cb 0x34c4b3853f0fce))) (q (q (w 0x3d418781a1107e 0x54c1d282a102ca 0x41402480330a5a 0x58c3854033815a) (w 0x55c38c410582d6 0x42c07a81051536 0x41601980ad0592 0x5965258aff0e11)) (q (w 0xce0568033020a 0x2b60ad84f302c9 0x57204dc09b11f5 0x13ec08f41058472) (w 0x2b143d680710936 0x35c04081c1085e 0x20c0a1813b0e22 0x5b40b786fb09fa)))) (q (q (q (w 0x67c09887e7020a 0x40c1cd8a0309ee 0x2b404d815d073e 0x12401981530542) (w 0xc3c069812280e3 0x1c418781228103 0x1c82041c1530066 0x354066801902ae)) (q (w 0xc3c24280810106 0x124019807101ea 0x17ba00cc1530542 0x182019c2630936) (w 0x18b44d74061942e 0x8fc380407186d6 0x20e34f84ce8103 0x1d1a04dc64f1071))) (q (q (w 0x19ca056c4f509f2 0x18ac40740d78bda 0x40e2bc896c81eb 0x12ba082c4ed0a11) (w 0x3fc45a411f8a9a 0x4c61778b2081ff 0x93209dc46f0309 0xe4c13f415b8c6a)) (q (w 0x5961c9817c82bb 0xbda0b6c30f0f11 0x2c444b1416f861e 0x5f617e81d482e3) (w 0x144a0c2c2f50911 0xbfc1c4419f87ba 0x70632081c28343 0x1d620e1c3c50ff5))))))) (q (q (q (q (q (q (w 0x61c18541d585f2 0x6662c08198830f 0x1fa2054c2ef0151 0x5fc1e6420385f2) (w 0x8b617e89d8843f 0x1d5211cc55b07a5 0x18ec3cd423d860a 0x93634982ac8483)) (q (w 0x25b2002c9990009 0xa144b642518502 0x6e60dc896c84bb 0x25b20dbc1b712d9) (w 0xa344b6426384ee 0x9de2ba896c84cb 0x25b213fc57712d9 0x15c44b642818ade))) (q (q (w 0xa16188896c8507 0x25b2143c31712d9 0x9ec4b6428d851e 0x836106896c84f7) (w 0x25b2103c20712d9 0x1f44b6407980f2 0x1ce039896c80fb 0x25b2036c06d12d9)) (q (w 0xc544b641bb8376 0xa7e186896c851f 0x25b2107c20f12d9 0x8244b6420b8416) (w 0x76e0ed896c8413 0x25b20eec1dd12d9 0x7944b641df83be 0x78e0f1896c83cb)))) (q (q (q (w 0x25b20dfc1bf12d9 0x8144b6407780ee 0x7860f0896c840b 0x25b2156c31b12d9) (w 0x8444b642138426 0x85e10b896c8423 0x7ba0f9c1f703e5 0x7dc0f641ef83ee)) (q (w 0x7c60fb81f083db 0x72a0e3c1f7038d 0x7dc14941cb83ee 0xa560fb82948527) (w 0xc7a163c1f70af5 0x99410b41f783ee 0x1f40818404859b 0x46408d821885df))) (q (q (w 0x1961c780648233 0x46e32084e705c1 0xb3212dc25b03d9 0x1f401c42cd850a) (w 0xa3c53242f5851e 0x78420a42f78c8e 0xc2e14383ba85fb 0x9ee12e827b0449)) (q (w 0x1412186c1e1109d 0xd044df431188a6 0x6fc1ee8ada862b 0x1f40818406837f) (w 0xc663498626862f 0x11605280450141 0x29ac09380f90829 0x28441184148143))))) (q (q (q (q (w 0x28403484148637 0x13bc0658414863f 0xc4c0c0897311e6 0xc0c060432181fa) (w 0x1f4408787828183 0x4a2181c6830d0e 0xcbe3c18847063a 0xebc37d81530fdd)) (q (w 0x1ca40a1837f03aa 0x276c27c84fb09ea 0x1dc413881850f96 0xbac18782ad034a) (w 0x2c3c182c1058a 0x54c0bf8b1e869f 0xa943e882b90052 0x1e0c150877105f2))) (q (q (w 0xb5c34640298016 0x80c37d817f10d6 0xdfc01482bd055a 0xa8427d87710e52) (w 0x1e0c47e87d1069e 0x277443542d78016 0xab410186fb02fe 0xbe41bf8029057a)) (q (w 0x13ec3b887290c6a 0x1e0c47e82970542 0x8e43e940298016 0x1ab427c87c909a6) (w 0x6140fe87cb039a 0x6943b8856304e2 0xb14175830f055a 0xb5c25c80290582)))) (q (q (q (w 0xa600587830fa2 0xdfc11cc4fb0e51 0xbe447e87d11506 0x54c3ed884a8583) (w 0xbe416082ad0986 0xccc1b381c50ee2 0x2c3c188fd0e82 0x36c07582ac8583)) (q (w 0x1bec0bf886b0986 0x1e5431a82f903aa 0x23f43e883ff0f9a 0x6da075c00b0f06) (w 0x17643f282bd03e2 0x3f413c830f038a 0x1ca407587711292 0x13ec3e987c915f2))) (q (q (w 0xa42ff862d0c5e 0xa631f87410582 0x25dc414839d03e1 0x1ac20a89db0552) (w 0x3f4092807500fa 0x50c2d280d681d7 0x1c4427c83dd09a6 0x1f4c357862b014e)) (q (w 0xccc1a0833500b6 0x54c0bf83b10df6 0x6940d580590242 0x7f410082490f92) (w 0x1e540e681f10aba 0x9c407e84f50f9a 0x3ac147856305fe 0xc843c188fd0fa2)))))) (q (q (q (q (q (w 0xbc26987d280b7 0xec401b83330682 0x54c08e83db010e 0x13ec28387110286) (w 0xe741aa82a909f2 0xbfc07e84f50442 0x3ac147827111fa 0x16c19087830fa2)) (q (w 0x50c2698350805f 0x180415384f9044a 0xd041bb87d306aa 0x1d041d883af0666) (w 0x1e0c47e82ff09ea 0x3fc03040378642 0x54c283886b0902 0x183c067408781fa))) (q (q (w 0x18fc13c83f10c26 0xbc01b40a781fa 0x3ac1478271014e 0xc843c180870fa2) (w 0x10a41ac89d0805f 0x22433f84eb0d4e 0x11e40a1853b07b6 0x182c2ff8903043e)) (q (w 0xfc427c81e90e22 0xb5402d89db04f2 0xc8431f8741005e 0xbe07580fd09ea) (w 0x1a9c19984d313a1 0xb542e5867f0762 0x1e0c47e81e703d6 0x1bc40a8880a806f)))) (q (q (q (w 0x13e40a18089006e 0x182c2ff8613043e 0x3c4a483f300d6 0xa3c1388087005e) (w 0x13d43c182ff01d6 0x18fc3a080fd0642 0x75437d402f8fa2 0xde425884702fe)) (q (w 0x36c07b89890e51 0x16e3b883a50d9e 0x121c368822f0d8d 0x1ab43e482b50262) (w 0x74c0e783830f96 0x1e541688a8b01ca 0xa6431a861b0f9a 0x1a3403a832f05e6))) (q (q (w 0x1dc401b805b01b6 0xa401781a90fa2 0x4dc38487e30f5a 0x1f2c1398a66810f) (w 0xc7402c89db0df6 0x48c090850710d6 0x21c39440598fa2 0x16c3c1805901ee)) (q (w 0xbc3b887d1006e 0x1c243f187ad0052 0x36c0ad4087826e 0xdc02d878300b2) (w 0x73401787710fa2 0x16627a81b4805f 0x1f43e583f109f2 0x16e2a585630aa6))))) (q (q (q (q (w 0x1eb4014802f010d 0xa609b87090fc6 0x78447180370ee1 0x71c294402f8412) (w 0xb1c0f783d9043a 0x33e15a87c8810f 0xb2414c80870ad2 0xf6443c40878602)) (q (w 0x7ac3c182c704e2 0xc0404387710642 0x1f4402d81cd005e 0x18fc24b860f0bfe) (w 0x13e400988370112 0xfcc03580fb09ea 0xb1c23489c2805f 0x13e417380a702a2))) (q (q (w 0x874049405b906e 0x100c2948469038e 0xa64067808907b2 0x13ec180805b0ee2) (w 0x18fc24b860f0bfe 0xfcc27a84f90026 0x16e07d806b1016 0x1bec23480850089)) (q (w 0xc74106878303aa 0xbdc3b880370fae 0x4c41b802f00b6 0x125c394861309f2) (w 0xfcc03584fb09ea 0x20ac06880d301f6 0x1c243e880290176 0xa63f1863f026e)))) (q (q (q (w 0x1792017c1330171 0xbc13d85df0cee 0x10c434684150902 0xfcc204840f07b6) (w 0x1f43a0883708ce 0xfb41fb402f8206 0x18fc3a0841509ea 0xfb44a78316806f)) (q (w 0xbc3a0803709ea 0x4dc38487e30052 0xc5c22e8142806f 0xbc01b83f309ea) (w 0xa43f181370e12 0xf942878900806f 0x16643e485dd0f96 0x1d41ed819f0e1a))) (q (q (w 0x13d407e868d0ee2 0x22843e4404588ce 0xbec2ac823100b7 0x272c100406b83a6) (w 0x1e0c101826f1096 0xbec2ac86811576 0xf942e6806b03a6 0xfc43e583f3081e)) (q (w 0x1143a088130df6 0x13ec030406b8e12 0xd0413786870762 0x21e3c182eb0fa6) (w 0xc84075831911ca 0x103c37d806b0ee2 0x1143a083f31026 0x5fc145406b8e12)))))))) (q (q (q (q (q (q (q (w 0x2e637885bb02a2 0x87c3eb81f701a5 0x33e481817f0276 0x215c3c186810405) (w 0x1bec04980d782ca 0x202c05c8771019e 0x100c1ed8433082a 0x1ca430989030112)) (q (w 0x13ec1fb84970c06 0xd84233804500d6 0x1c243a0803709ea 0xa43f1863f026e) (w 0x1dc406b81ee806f 0xd0406984b680d7 0x18413786870762 0xc643c187d3060a))) (q (q (w 0x1d0437d806b0642 0x272030c7290c7e 0x100c219806102fe 0x13c48181bd0112) (w 0x13ec1fb84970c06 0x119c206863f0e82 0x234a030c02f008a 0x3ac1908319010e)) (q (w 0x103c0f981f10df6 0x1841f983f11026 0x18fc3a0802f008a 0x11627a8360805f) (w 0x1f8c0148037005e 0xa604881370e12 0x9e407e85ff11c1 0x267c3c1402f8a5a)))) (q (q (q (w 0xde17d88410016 0x1e0c3e881570459 0x183c1a5898b124a 0x9e407e802f0c26) (w 0xde18180370ee2 0x18619f87650f91 0x262c41b87830ad2 0xbc3098903018a)) (q (w 0x276c3a0827901fa 0xfc427a84f90286 0x26c1388aaa805f 0xccc19f862d075e) (w 0xdfc0ab82fb101a 0x15b42dc86c080d7 0x21e035868111fa 0x29cc19185eb09d5))) (q (q (w 0x1dc40438783155e 0x1ca401b87d3005e 0x13d427c814309f6 0x1d043f184a50f42) (w 0xbe3d680290e32 0x2abc31589950135 0x1f4a01bc29905f6 0x1f2430d803710fa)) (q (w 0x1e0c00580c5141a 0x167c2c44037808a 0x1a0447e809b08ce 0x18b4327874100d6) (w 0x1d843e989a906c2 0xdc27d872906fe 0x1e8427a863f05f6 0x1f4c43f809a806f))))) (q (q (q (q (w 0x1f3c3b086790bfe 0x234c31181f106ee 0x1d0418788e51536 0x3f4022863f0216) (w 0x182035c3050ee2 0x269a030c60f01ea 0x19f41aa8087852e 0x10bc030894903e2)) (q (w 0xe9404d866b049a 0x167c42b8719018a 0x18fc327804508ce 0x214433e858480c3) (w 0x18044a481f1152e 0x167c42b80610bfe 0xeb434088fd08ce 0xc1407e80450c7e))) (q (q (w 0x24e3278719067e 0x215c30081f106a9 0x1a4c233859f00c2 0x27632780450c7e) (w 0xc143e888fd118d 0x2742ff89488173 0x24c1bb869300c2 0x1c6419f80b9060a)) (q (w 0x1840ab823880c3 0xc1403586f30fa6 0x1882030c7710e32 0x19fc3e986810996) (w 0x23340f8825f1476 0x31418080eb0c1a 0xc4c1c789f51316 0x3f403087830016)))) (q (q (q (w 0x18fc3d080370ee2 0xa438c87e3094a 0x1dc2017c02f0f5a 0x31419f80378cae) (w 0xfd40f2854680c3 0x24e133821080d7 0x4940918079032d 0x18607e806080f3)) (q (w 0x10240278433013d 0x1034081828d042e 0x21c171409d88d2 0xbfc31f83ad06ee) (w 0x1c0c3b8408791fa 0x49c0cb809d010e 0x12943d0807d008a 0x55c0a383a5005e))) (q (q (w 0x1eb403080c50c52 0x186014871902ce 0x1dc2043c10315f9 0x314030828f13a6) (w 0xa438c802f0c52 0x2740cb40618f5a 0x27603e8045024e 0x6ec0cb828d0431)) (q (w 0x40c04e868d09ca 0xa425287a100fa 0x1eb40b38147074a 0x203204ec02f055a) (w 0x78438840b991fa 0x3ac3f280d5019a 0xab405c877101fa 0x1c64030809d0caa)))))) (q (q (q (q (q (w 0x1eb40b3802f0052 0x434309802a80c3 0x9c15e82bf01aa 0x100c05188b08057) (w 0x11404484690ce6 0x6ec346882500f2 0x1f426181970056 0x18b401384a50f42)) (q (w 0xcfc3e982ad0c9e 0x18fc0308333068a 0xbc01487190e82 0x1eb40b38147074a) (w 0x7844fa40618fc6 0x1e5c022407981f2 0x7d204ec69b0346 0x50c084883707e6))) (q (q (w 0xecc1ba84f5064e 0xf04507823b0316 0x85c10c809d0776 0x1d0403e810311d2) (w 0xe54087863f0016 0x24418e869b04ca 0x1843c1802f0052 0x1f4048409d8fc6)) (q (w 0xfc402c4091805e 0x1eb425287a10506 0x2443f1802f09f2 0x1a0c265813880b3) (w 0x262c00a87710fa6 0xc740058795024e 0x5630985ff0c16 0x13842148aaf0a91)))) (q (q (q (w 0x50c0448493002a 0x1c643d687cb0fa2 0x563c1849108fe 0x5600a840d0089) (w 0x94410c827f00b5 0x76c1f2803102e2 0x27d424b898b039a 0x1dc407e80eb00f2)) (q (w 0xc743e9834b0cae 0x1c643d680c50c7e 0x67401b40318016 0x25e4502825f0666) (w 0xc7431f81a3131e 0x13e40058719018a 0x540188aaf0c9e 0x1f2c3d684a50f42))) (q (q (w 0x1f8c04e809100b2 0x184014802f0f06 0x6944088770806f 0x263c21b8247071e) (w 0x94408a83630b52 0x13d40a18037043a 0x5427c8031155e 0x1eb406284a50f42)) (q (w 0x2c01780290e32 0x1f2c04887e30c7e 0x1843c1809d00b2 0x2094186401582c2) (w 0xf642b980b48053 0xaf40a98928805f 0x3540dd82ad0252 0x3540dd82bc8063))))) (q (q (q (q (w 0x49c034882a806f 0x2bb401c40458246 0x2c410b40598432 0x89202dc2df05ca) (w 0xb7415382df03b6 0x97410c40618f1e 0x27605188ac8123 0x2c60f18281042d)) (q (w 0x2d607782a91315 0x5ca05cc6410b4d 0x33e1a283370d76 0x204206bc63f141d) (w 0x3d600281ab1266 0x2e40b8805103e1 0x574132894d0512 0x215a05cc38f0776))) (q (q (w 0x26c33588690852 0x3fe316864f0b3e 0x35c084c4a30efd 0xa1405c410f8b2a) (w 0x45633e83ba8173 0x72404f819503fd 0x45418e820b041e 0x27e13285e10bca)) (q (w 0x1cc4251824b0ed9 0xcc451a80b303e2 0x27c0e581c90346 0x19c415b8429086e) (w 0x43c2cf8a41006a 0x2540ec80d7082a 0x13ec31f864f02ca 0x5a01ac4f90212)))) (q (q (q (w 0x13e420a803509ea 0x40c03b8408802f 0x10a421b809e806b 0x167c06b8a410ce2) (w 0x2ae4534878480ef 0x27e1bb867d0bc2 0x22cc2d8853900ad 0x10243ea83e5013e)) (q (w 0x253c1ed80350b32 0x342cf863f00ea 0x1da01ac4f909ea 0x18fc3278165012a) (w 0xd43ef405789f2 0x5c0ec810f029e 0x1a3c345835301ba 0x5403f8681002a))) (q (q (w 0x12544ac857c806b 0x207417485e5032a 0xe1c0f88429129a 0x15c09a8671056e) (w 0x59406b838f00ca 0x167c18c810909f6 0x193c01a84f5001a 0x76408784f90c7e)) (q (w 0xd4c06e80170012 0x1a0400a868f0d16 0x3fc27a800c8013 0x76427c863f0012) (w 0x1a2c1a980dd002e 0x2634080150d1e 0x35c4ba804b0ce1 0x13d4006859f0212))))))) (q (q (q (q (q (q (w 0x1a2c00b80090b72 0x7641a980dd09f2 0x2634080150d1e 0x72c2f281030fbd) (w 0x10dc19881c90512 0x19c415b81350852 0x10442cf80ff1482 0x193c0b284fb021e)) (q (w 0x4a006c0d70c7e 0x3c27c800d09ea 0xd4c06e8009000e 0x1a0400a868f03b2) (w 0x1e00a868f0212 0x52004c1b70345 0x784166400d8946 0x1aa007c06d0206))) (q (q (w 0x102009c1030b72 0x1e00a8007001a 0x59433f85b903e1 0x67407e898b0c1a) (w 0x46a00bc63f071e 0x1201ac5c103b6 0x77c2de4005834e 0x1a2c1f540418502)) (q (w 0x21ea003c007002a 0x18943bf404b83a6 0xd4c27680dc80af 0x13b40034065800e) (w 0x1e1c343877480d7 0x1e2a03bc06500d6 0x22442a1407f8ace 0x2ce2dc89b5013f)))) (q (q (q (w 0x1e1c24d86830f6d 0x1d1a06bc06501ba 0x62451c410989ea 0x23142308746821f) (w 0x13a414082650efa 0x18e400341158b72 0x11242e680d68237 0x46c1ff8077000e)) (q (w 0x40c0798316823b 0x35c38284710c2a 0x13b406e849b00ee 0x764003811b0d02) (w 0x74c073815a81e7 0x185427986e50e4a 0x76403b80d70ee6 0x13b408e80dd0936))) (q (q (w 0x3ce00380f30236 0x170403b867d021d 0x13b406b84710bc6 0x47608d80070d02) (w 0x1dcc08e865f1001 0x173408182650892 0x1dc03280d70f72 0x3cc24d81d907fe)) (q (w 0x46c00384ed01ba 0x1b9406f877280cb 0x1942e686150892 0x13b406e80f301ae) (w 0x46c1ff8077000e 0x17ec06e406583b2 0x1dc032818f09da 0x1ac42a4007800e))))) (q (q (q (q (w 0x1e03b80070016 0x19603480730829 0xbf200ac7df0029 0xc1a02dc05b0372) (w 0x6dc380406986ee 0x3bc066846280d7 0xab4442831e80e7 0x35417e40778542)) (q (w 0xab4039846311ca 0x78408387e4819b 0xda403540d5853e 0x1c8a035c62d053e) (w 0x18b443f806b0d7a 0x35e14f81d90c9e 0x13e434980ff0211 0x1cc086807681bb))) (q (q (w 0xa3c317809d019a 0x27607f874680ef 0x25f40d98927049d 0x75c35140cd86f2) (w 0x18c4003888706fe 0x1a5426c818681bf 0x41e156804681e7 0x2a2c086c37f0e49)) (q (w 0xeb207bc0db01ee 0x13b400a410d821a 0x11844f4411b94be 0x9dc05184270e8e) (w 0x16c10c411d8d32 0xea409c412380c2 0x1ee43c680070e2a 0x4ce0c088728263)))) (q (q (q (w 0x94413181a30c99 0x4d618e869d0786 0x23c453587d70db9 0x13d430c8746826f) (w 0x4e6327869309f2 0x32c06880290db9 0x2742014c28f01d6 0x17fc3a384d30112)) (q (w 0x2094199849709f2 0x32c068865709ea 0x18fc0ec80bb0222 0x32e31f81388113) (w 0x34627c83190211 0x279a088c4ed0019 0x2ec19f81a100d2 0x3f401480eb0e2a))) (q (q (w 0xbfc0ec8007051e 0x54c0ba810c80d3 0x3dc32b80bb0d9e 0x1dfc17f80070eda) (w 0x49c04486ce821b 0x1bdc0ea87248113 0x1dfc044817f02ea 0x1bda044c76d0f6e)) (q (w 0x1c9413a80bb1362 0xcfc3ee87930342 0xa6417f800702d6 0x2241a087b8824f) (w 0x3dc0938715021a 0x1eb403e80690eda 0x46c0a7877f0f6e 0x1c52044c1110f5a)))))) (q (q (q (q (q (w 0xd0419f87b90196 0x332065c77f03b2 0x1e4c4f380bd0452 0x434010871502d6) (w 0x1db406586571102 0x18743c687b300d2 0x53c3bf82ff000e 0x1ec408d87ad0112)) (q (w 0x1f8c034c4ed0222 0x3360c188008113 0x1f414788f10141 0x48406f886081ef) (w 0x195c23280bf037e 0x3da06fc7730532 0x12644c740f78306 0x269c49e829706ee))) (q (q (w 0x190414780f71002 0x13cc39382ff000e 0x43624d86950236 0x75440080f30e35) (w 0x1c9c08687731352 0x3ce24d87c509e6 0x60c07b827f01bd 0x1bcc09588010f7a)) (q (w 0x1f407987870682 0x46c3e287f111f2 0xbfc003849b0dca 0x196437980cc81bf) (w 0x1f40a583170f0e 0x40c238849b05fe 0x46c06f869911de 0xbc08240cd8936)))) (q (q (q (w 0x1ef4477849b00fa 0x3342a9854f0f8a 0x46c04486e50936 0x336034877500d2) (w 0xf5a06fc5ef00c1 0x21c3db40238046 0x14340c6871b04ea 0x99c2258b151666)) (q (w 0x55c49e83b106ee 0x190407b8801067e 0x13cc392808f0eda 0x1eac34a84e90556) (w 0x136a043c2ff000e 0x55c0508793005a 0x1c94239818d00de 0x1c1b884f30dee))) (q (q (w 0xa3c08d807d05fe 0x10c428f8586805b 0x99c2f28219047e 0x27b439281570f26) (w 0x11c4081869909e6 0x3dc400802d0f6e 0x1ee403e8007051e 0x1db2016c11b010e)) (q (w 0x1fc447c802d0e56 0x1dfc03487ab0112 0x94c434402d819a 0x28c10c802b0072) (w 0xab403e862d04fe 0xa440ed886880d3 0x1e3c2dd85f705c2 0x18fc150829f00d6))))) (q (q (q (q (w 0x18fc06e406b8c5a 0x3ac0b6895c80df 0xa7c31f807d00ee 0x2460db80908113) (w 0x1a615680690985 0x28625e865d0845 0x227439183a30429 0x13cc39387dd0666)) (q (w 0x35c41887731002 0x1c34a864f0c5a 0x41c156877502aa 0x200443185e6819b) (w 0x60c36a40d7800e 0x1e1c2c780d681bb 0x41c3de85cd019a 0x1f415680dd0936))) (q (q (w 0x27b42e38406819b 0x40c23886990296 0x41c3de80cd0f8a 0x3ce24d877500fa) (w 0x23ba07bc64f1061 0x4443af87bf01e6 0xb408d849b001a 0xe40ee805881e7)) (q (w 0x43603e82ad11fe 0x153c3de81071485 0x3cc088849b0dca 0x4340a740f3805a) (w 0xb408d827f0146 0x41e07987ad0e72 0xdc01380110829 0xdac31682ad01a6)))) (q (q (q (w 0x4631f802d029e 0x53c156817f0985 0x1ee42c786910dee 0x46c08387af0022) (w 0x1edc2a9877f005a 0x4607987ad0f62 0x46c0088029029d 0x4607987ad0e72)) (q (w 0x1a639c8069029d 0xf4440580990805 0x3ec4a98689040a 0xac20a8825034a) (w 0x20340188333004e 0x13ec0cb872506fe 0x18b403e82ad0986 0x1eb4008871500d2))) (q (q (w 0x1db417c811b0c7e 0x1dfc016873900d6 0x1ec43db8553000e 0x3cc3d6814f01e6) (w 0x35445480ea804f 0x13ec392880d0eda 0x1ee415d814f055a 0x1eb40088715004e)) (q (w 0x1dfc016811b000e 0x1052008c4ed01e6 0x4940dd80fb01e2 0xab401480d3021a) (w 0x44081814f00fa 0x3cc08d802d0e72 0x1c94406876c804f 0xaec0a784fb0112))))))))) (q (q (q (q (q (q (q (q (w 0x1dfc00380270e2a 0x4403787b90206 0x3cc08d802d0e72 0x4627680f30f5a) (w 0xab406e40278fc6 0x9c58d802980fa 0x443d5802d0236 0x75438d402b81e6)) (q (w 0x238c3ff818d0e4a 0x28c01c805900a2 0x1f4008877f04fe 0x1db408d802d055a) (w 0x17c3ff403181e6 0x6dc391405182f6 0x227c15f86950c9e 0x1d8414b83330f72))) (q (q (w 0xc41bf8769101a 0x1dfc003876d05f2 0x1c543db80110f56 0x9c02887250056) (w 0x46c016807d055a 0x6ec06f403181e6 0x17e1568739036e 0x239409281e11151)) (q (w 0x199c1084069855a 0x142c33f406b85b6 0xb840e685350b62 0xdc272837300d6) (w 0x1a407c85ef1152 0x1dc3d7850f00be 0x9c01886410542 0xb408d807d055a)))) (q (q (q (w 0x1edc2a986310e72 0x2c6c01580f30f62 0xae07980110f56 0xc601c805500b1) (w 0x1e8c3d7854f0a31 0xf4401881a50146 0x9c23889ed062e 0xac08180f30f62)) (q (w 0xb4156811b00fa 0x11c42238316804f 0x9c03080f90fc6 0xb403e82ad0122) (w 0x40c00880f30e72 0x1eac58d811b0056 0x112008c0f30022 0x60409981370d1a))) (q (q (w 0x14a013c31d00fa 0xb624d802b89da 0xde0088031801a 0x18ac27a809b0e8d) (w 0xe60ec86970e3e 0x18402d82510231 0x2d407e84c701d6 0xa1432081d900fa)) (q (w 0x14e1ee8442808b 0xf642d289e31101 0xe427a87470666 0x53a01cc1d90e3e) (w 0x9fc01c8131004e 0x1ec43b682f30f5a 0x46c00883eb006e 0x53a01cc7e30c3a))))) (q (q (q (q (w 0x1f8c08d8011008a 0x105202ac0370f5a 0x2d403c804500a6 0xe2022c27f00fa) (w 0xe608d827f00aa 0x4d409485d30e29 0x76403e831d031e 0xdc1d280570f72)) (q (w 0x1fc2029c11b0022 0x14c596405589da 0x16601b803900a7 0x1db402284a10e09) (w 0x4401b803900b2 0x9c3f140398236 0x1aa2013c11b0022 0x1b2c36b8339109a))) (q (q (w 0x20240e68092808b 0x140c02285b30eee 0x69406184c50976 0xfc572877b035e) (w 0x18c42a982990a1e 0x25e2022c2f3000e 0x3842d882cf06ee 0xfc36286af0a66)) (q (w 0x2ec4c18a8a80b3 0xd1c35886570706 0x564022831100b2 0x123431f84fb0e4a) (w 0x6bc061831d00fa 0x1ecc572878d0ef6 0x154c14c850f007e 0x46c1ff801107d6)))) (q (q (q (w 0xbcc00387b10c62 0x1f8c01b80390f5e 0xfac01387150262 0x9e01b87ad0f62) (w 0x67424b81cd1511 0xe3c3f180fd0c0a 0x44013876d0c82 0xdc01c87af0f62)) (q (w 0x9e01b87ad029e 0xff201fc03700a6 0x63c03c80ed07d2 0x9f434e807d09da) (w 0xaac14281d90c82 0x47c015404589d2 0x133425f81b10386 0x1c1406085150f86))) (q (q (w 0xa1413e8715008a 0x163c01f876d0c82 0x1ebc01380570f72 0x7641d280070072) (w 0xfac01b87b10f66 0x9e08d83ff0022 0x9c005814f0f59 0x1c1402a80370022)) (q (w 0xdc00880270016 0x204443882d0804f 0x86410b81a5039a 0xae14c82f300fa) (w 0x864109806d03e9 0xe6132810302ba 0x1f405a80fd0245 0xbba01fc2850c82)))))) (q (q (q (q (q (w 0x1f405a8219125e 0xa14132800f0206 0x40c18e802a808b 0x4401382650236) (w 0x53c01b87b10c62 0xae01b87ad0eda 0xc740c786590b15 0x1c52029c10300fa)) (q (w 0xbc432f8377021e 0x1eac2e080530e0a 0x15c27685e30f72 0xe943b6802b08e2) (w 0x1a6c132811b0206 0xdc0ec8011004e 0xfc1fe80448057 0x1ee438a841b0e0a))) (q (q (w 0x283c01a87ad11ae 0xa1400784490172 0xdc0158641071e 0x23a42e683ff03b2) (w 0x1a6c08d810304ca 0xe2007c011004e 0x1a6c132830b0012 0xffc2e68101050e)) (q (w 0x11d427b81948013 0x23142f187790e8e 0x1cfc44185c11132 0x64c005869b11d2) (w 0xa1c004835b06ba 0x9c007810304ca 0x260ec811b0022 0x13d427c88370e8d)))) (q (q (q (w 0x3e1f8828300fa 0x85c11a85bb0259 0xa0c03e828f05ea 0xb64599401183c6) (w 0x13a4599402789d2 0x4f429283d90057 0x2ec0d284d10306 0x269c18a82b11002)) (q (w 0x1dcc14c82ff0c36 0x9c3c383410022 0x3427685110b86 0x764004811b0506) (w 0x60c155850c804f 0x1a54278823309d2 0x4ac4d387871002 0xa6401387bd0ab6))) (q (q (w 0x1f1400380110ee6 0x764004811b09da 0x23bc17f800d0936 0x1dd4006849b09da) (w 0x2c2013c00d09da 0x3bc1cb806504f6 0x14ac14787451422 0xd62dc828103c6)) (q (w 0x1be41bb85ad0e4d 0x99c146867f0732 0x11c42a880b31122 0x18f400382ff0c72) (w 0x13b424d86990b72 0x240138281001a 0x34276877503b2 0x13d426984de804f))))) (q (q (q (q (w 0x29cc31588030136 0xde34b84f903b2 0xb0a013c031004d 0x10451b82250546) (w 0x144419580a30c5e 0x1052018c28103b2 0x1042e182250446 0x28c317856b011a)) (q (w 0xa0431e85110656 0x33438340138026 0x4443e287f114be 0xe6006849b004e) (w 0xfe34c84f10139 0x47400982070061 0x13a431e81d914c6 0x54c0a080d68027))) (q (q (w 0x1dd40aa800702f2 0x11ac2ed858d0936 0x91419683250d32 0x176c13d86ab1566) (w 0x11ac46288910166 0x1e1c00984190e8e 0x13a434c84ed007e 0x76401c85b90502)) (q (w 0x3401380090c7a 0x1f7a009c00d005a 0x1f8c004814f001e 0x13b4007c0130f5a) (w 0x297c0088704804f 0x240ec84ed0fe2 0x21c02b40118026 0x4c3f88705001e)))) (q (q (q (w 0xaa016c02714be 0x117c0338257010a 0x54c38a86f708e6 0x51c30482ed02be) (w 0x443b682f3000e 0x1f40048283001e 0x9c3f8870514be 0xae009802d0f72)) (q (w 0x2b1c10d84250d99 0x163c19e892b1516 0x1fdc0df87af105e 0x2ec010812101b6) (w 0x1ecc00383151102 0xa6417987b70c3a 0x5ec3dc834100fa 0x443b6802b0e4a))) (q (q (w 0xa0c3d5849f001e 0x1fc43828a5f0012 0x86009802d004e 0x29ac094853701b1) (w 0x211418e813509e6 0x1c1403e80210efe 0x4401387f114be 0x3c280801303b2)) (q (w 0x1db401a8b1c8043 0x1dfc27687ab011e 0x13cc3928699022a 0x764004800f0042) (w 0x4400740098026 0xccc3ee87248023 0x3dc33484f31002 0x2400386950c5a))))))) (q (q (q (q (q (q (w 0x443b682f9001e 0x1ee2010c013004e 0x1c941bf80210ec2 0x1f401480511002) (w 0x1fc452f8705055a 0x3c00482f9004e 0x3e00980110eda 0x2c38280270fe1)) (q (w 0x24009800f0efe 0x28ec43389f48013 0x460ab8792801f 0x2a5c08b82430e35) (w 0x216453e88df117e 0x16343b3867106be 0x9642d8844f0b9e 0x9c44c788b304be))) (q (q (w 0x41427984c90d2a 0x156432084f10466 0x1c00483010dca 0xd7a009c7810f8a) (w 0xddc16e8a830b52 0x1c34a81050026 0x1e043e2830103b2 0x21405540138012)) (q (w 0x22fc2c1871b0b9e 0xaac20f83d906f6 0x13a408284d10e4e 0x20044a084f109e6) (w 0xd0429e817d0f7a 0x4c3c384ff1082 0x1c1c52f89990ee6 0x13543c082710952)))) (q (q (q (w 0x1b942ac849b0f8a 0xc040038111001a 0x36c57940138012 0x8ac533851703ee) (w 0x1e0413880130592 0x135437287c50e0e 0x126c00681110ebe 0x2418080070952)) (q (w 0x860bf895e8027 0x56a013c6d10535 0x15a416c40298076 0x16943b3402b8a22) (w 0x3142f9402d8c56 0xb40c187bd1002 0x13a41558b330a1a 0x1a542b1830114be))) (q (q (w 0x13c4004849b0466 0x4140428256805b 0x57c38d847300f6 0x1bcc1d8880102a6) (w 0x297c2b485c312fe 0x9c41808007028e 0x14443c087870682 0x135401684ff0f7a)) (q (w 0x444004849b001a 0x13cc39340138026 0x126c00680130063 0xa401340138222) (w 0xde41be89bb0d8e 0x2fc063853d0e3a 0x4c3b98a490cae 0x1c01687870682))))) (q (q (q (q (w 0x1e442b183010c36 0x13543c082710f82 0x24088849b001a 0xf84088849b11de) (w 0x3f451440138222 0x9e150830f0032 0x7f2014c41704ad 0x3e40e6882d08b6)) (q (w 0xa84187862305c2 0x23c4019836e805b 0x1c8a019c30f0306 0x18b443f88170102) (w 0x280201ac6950c9e 0x1e1c431858f0996 0x1ef40198717006a 0x297c383830f008e))) (q (q (w 0x4c0ec876f0952 0x126c00684d50f02 0xdfc01840338222 0x22c0038a830073) (w 0x2424d84d50f02 0xf64444894a8077 0x2dc29185210572 0x13440a2813f1392)) (q (w 0x11c28885690b86 0x18f406980710c5e 0x80404b84588083 0x412022c1cf0db6) (w 0x17a2023c69511da 0x28400f81fb0332 0x18d4138818514ce 0xcdc1a180070ac6)))) (q (q (q (w 0x1c01c83ae803f 0x13543c082710116 0x7a01cc0090936 0x158c31a804b0b6a) (w 0x102c02283d4803f 0xfec55b843f0842 0x1efc02087bd0b1e 0xe9c1a18337003e)) (q (w 0x1e44069803b0666 0x1e1c25285010f82 0x1c2b18517008e 0x13543c082710116) (w 0x126c3838a5f0072 0x44400680330012 0x74c2d7401f8026 0x218441689b08077))) (q (q (w 0x14442b4890b00ce 0x1ef4239803b0f7e 0x164c19d871b0e4e 0x55c4a085910b1e) (w 0x35c265840106e2 0xe400f871710c6 0x145c52f80470f0e 0x9c43c880130e0e)) (q (w 0x44424d84d50f02 0x22c00385630066 0x4e30d8009001a 0x4a00fc4410ba1) (w 0x4e08883e10952 0x2b453f8b09058d 0x114422a879d1026 0x1c3488ab70dee)))))) (q (q (q (q (q (w 0x4c3db856303b2 0x58c49640338012 0x73444687ae8073 0x19cc300862b152e) (w 0xcc2c684f90d42 0x1e4c19983770e2a 0x1c01c83b1075e 0x1edc13883050ac6)) (q (w 0x3f432780090026 0xac2ae87ae8067 0xcc05381cd015a 0xae00480130f6e) (w 0xda405686790135 0x227c18781c50c46 0x53c3ef80fd0056 0x1db431f81d90f72))) (q (q (w 0x1cf2015c0130f5a 0x58c0a78027060a 0x9c401584fb0e4a 0x1edc0048007060a) (w 0xae00987ad0eda 0x3f43028279001d 0xe3c130814f0fbe 0xd2c05d85a0801f)) (q (w 0x1c54260830101d6 0x1f7c190800b0626 0x1dfc00787b9029e 0x2400387ad0056) (w 0x3e27680130eda 0xbec00389b71259 0x1edc13887ad001e 0x1eba015c0130012)))) (q (q (q (w 0x1a8457485ab126a 0xce00583650302 0x2204070801d0009 0x29a41158a670cae) (w 0xdc04d87b10666 0x1a5c24687b30c56 0xbec30e80e50216 0x2427d87250c6a)) (q (w 0xac3bf800b0532 0x16056800f0026 0xbec14c86510ef5 0x10a41e5401d8c6a) (w 0x19ac13388dd089e 0x26b42d280051166 0x6b43d7862b006e 0x1f7c0198715003a))) (q (q (w 0xa6407284f9015a 0x1e343d981d90016 0x18d431f87b70ac6 0x1eb4004800f05f6) (w 0x13ec39286970c9e 0x53c009802b0efe 0x3d2002c0130f5a 0x29a411581d301c2)) (q (w 0xa6431a82fb01ca 0x20642e281ec8067 0x1b7c35685690a22 0x13aa01bc63f07b2) (w 0x163c234872f07a2 0x1ec401b87af0226 0x1ecc3ef80ad0066 0x42c3d682c9091a))))) (q (q (q (q (w 0x1dfc00582990692 0x158c00287b90056 0xbec00380130f6e 0x4c496800f0012) (w 0x13b400987ad029e 0x42007c7e3000b 0x2c645824011800e 0x147c0bb402b8e2a)) (q (w 0x1c04148866d0a3a 0xc3c01a807310fe 0xaac32786950542 0x1f643b6403589d2) (w 0x440ab889f006a 0xaac27987250056 0x1fc43cc84e90e0a 0x1ee434a805704e2))) (q (q (w 0x1eac3db81d9000e 0x3c0458013000a 0x192c2e740358012 0x14bc1f38531053a) (w 0xc23e819b091e 0xacc02188e6806f 0x5a201cc0c90d52 0xe2000c0011542)) (q (w 0x123a01bc6bf006e 0xc01e80c910ea 0x401b820100c6 0x4446388bf0292) (w 0x185c2b180070682 0x1ad455383810c66 0x1392001c8970d6e 0x27642f782bb0306)))) (q (q (q (w 0xc18780190c46 0x22c3c687b3074a 0xe1bb876d0e0a 0x1d414a843704ad) (w 0x105411b83b31652 0xf041de89f10556 0x184442484f10626 0x1a7400584e9016a)) (q (w 0x51c001877f108a 0x14043db800903b2 0x127c01a865b001e 0x1fc438287ab0f32) (w 0x4c3b68641000a 0x64463400386ee 0x22ea01bc53d0686 0x1a7400581c10c92))) (q (q (w 0x173c2d880370efe 0x22c0ec82270b26 0xdc0018b2e806f 0x143f887050eda) (w 0x1edc2b1800f006a 0xe00380090026 0xde0be8019075d 0xa5445b84f30129)) (q (w 0x2ca411b83b3086e 0xc6c1a683c1077a 0x212427883130556 0x13a41c780b50c22) (w 0x1dfc422869d0016 0xe632d850103b2 0xe41388003006d 0x22c01a80070eda)))))))) (q (q (q (q (w 0x1e6400487b7001e 0x143f887050f56 0x7c1e340038026 0xdfc597401f887a) (w 0xde0018013001e 0x7400080bd0db1 0x1c541a5886f0482 0x13c41558b2909a2)) (q (w 0x1ecc1c2838309d2 0x1e6430b85630f1a 0xc14c834901d2 0x3c04587b70f56) (w 0x1dfc0058009006a 0x143f88705006e 0x4c0078b2f0026 0x1b4c00f848e8003))) (q (q (w 0x73c0e981d107be 0x39c3b485b70bea 0xb142ff86b2803b 0x141c0d282a5025e) (w 0x6c02e87f70aae 0x1ecc0e789bb019e 0xccc0a987b70f1a 0xe9415d80d3066e)) (q (w 0x80200dc7250e0a 0x7400d82cb139a 0xeac0a982bb01a6 0xe94136817d075e) (w 0x1c142b187b3000e 0x6e3db863301c6 0x1dfc00587f3165d 0xd428080010036)))) (q (q (q (w 0x127c004800f0116 0x1fc438287ab0f32 0x60018013000a 0x1ff422684371665) (w 0x1a740c880a51652 0x1dfc422807b08e6 0x4133827111ba 0x14043f887990e0a)) (q (w 0x1edc00287ab001e 0x187a000c0090026 0x52c477400381fa 0x126c00081110f0e) (w 0x8d40e34005801a 0x5bc0828a5d06ae 0x12a452f87070eba 0x126c1bb80090f7a))) (q (w 0x1904000800d0d32 0x642368820801f 0x22c00383b102a6 0x15442b6809e8027) (w 0x11c434c85b91566 0x33 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,240),(1,9076766462650870865972),(2,8322195521),(3,129),(4,40),(5,12953264180),(6,1835093),(7,963870932282810431),(8,292763116058697757),(9,348489191284453875207553781743475231162409),(10,1835208),(11,633898145827715729194900045865),(12,8892371098750475026594),(16,66498484090637877402304657),(17,11953868503918762827797),(18,7674638256168252850309),(19,532369530894241070536678866992),(20,292677399658571565002097136423106950299784),(21,77380587521261839850307612),(22,2743282972698329415763156120064377692092760105),(23,1085493418036633736),(24,123709420126238),(25,17614380569790557116990148299632926744),(31,76473634974200780285034548),(36,1035928523971657761),(38,14362001472),(39,113260906135695),(55,1139543211305615412),(63,77380144857963515462033613),(65,1139543211977056444),(69,15099961385),(84,35062759942494163139207209),(87,38688024583651681806573585),(101,72845713637062186738622517),(104,9335137987017011642525),(105,86321931657268),(127,77380587615855577457246260),(130,15101165654),(132,14430093516),(136,1761365),(166,316950432715576974580040245289),(167,1245281),(226,7932924204995788873780),(236,163),(252,4058770141607484596265),(277,35667111960142564081082390),(280,5192893614852330425111442339733542),(286,9297595898051757940753),(293,64986884022179484223856681),(301,860287595594170409),(309,14905446628855839596585),(329,7084346957107567919145),(336,12282388532),(343,270246767524872212),(349,864776898751397949),(361,38689205188785398129958929),(391,101717107744820),(427,9445818459157327061168),(438,633898146676441610717452755106),(497,8744801651410163278022),(521,8892371087755358773410),(548,1013416031312281672),(672,574474001627545014367587459225),(674,38690238328050715803951140),(680,1085494518890438832),(682,8892402627247341117606),(706,9445818464107209818161),(715,37480832969660160073408558),(731,3210026233591257939999),(759,824242854582845524),(764,9076626847211916353588),(770,7933050317332106633369),(778,8892371098750475051170),(785,9076653869361651695668),(796,1843400),(809,8301958157414907936913),(812,633898146455049152787792527496),(865,3318085),(882,15436791910),(890,132506655170695),(905,66800826302577616448790664),(909,14362476560),(921,31435797858561011640344617),(931,14631420108),(944,4611978786491785797661),(945,72846082630497610763542661),(963,16913186940),(980,77380144799410671112626321),(1007,1638497),(1009,1835222),(1011,851275997957562420),(1016,1753113),(1040,9445818456959310438560),(1050,689132662241525788),(1073,7896071240446439505981),(1096,9445818464106941382829),(1119,38688024574644482551832593),(1129,9076622339214444511284),(1170,1085494518957662409),(1174,14429093918),(1176,38690238206452976108961823),(1188,968389382095954055),(1205,981886983952621719),(1289,132506655170758),(1303,1085494519158989001),(1326,1085493418036633764),(1327,1753288),(1329,132506655170726),(1377,15100198996),(1418,1139534415615606868),(1431,15100182558),(1433,119861130412236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2081034 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x4c19983410059 0x3c2548a5f0e0e 0x14088876f0c82 0x22c000869906ee) (w 0x16006849b0012 0x14007c4ed0099 0xc2002c00d0936 0x14007837f09da)) (q (w 0x1e7a002c00d0936 0x159427686e50032 0x400481d90ab2 0xddc006849b000a) (w 0x298c37a825a800b 0x404181048027 0x208426b81048037 0x6c3c3886314be))) (q (q (w 0xeac0a983330222 0x1400383a5075e 0x22c00086990936 0x126c0078009001a) (w 0x119c3a34005801a 0x41200dc4f50a82 0x1ec3d4818d0e26 0x99c2548a5f0e0e)) (q (w 0x1c6c23b86990936 0x14004826f0222 0x126c0078001001a 0x165c0fc4005801a) (w 0x17841bd87af0b62 0x99c13483ad06ae 0x167c38a8011067e 0x1ee434980d101fe)))) (q (q (q (w 0x142e681d9000e 0x107c31f8009060a 0xaba006c00108ce 0x1ebc0d687330046) (w 0x9ac03d86c3005e 0xd0416983b10dee 0xc14003841f0f66 0x19e42d18584801f)) (q (w 0xc0e280270cfa 0x119c0068931001e 0x24b427c81630e8e 0x53c3ef84ab09ea) (w 0x40ec80070eda 0x1ec43d68009060a 0xeb2001c63f000a 0x1400080070196))) (q (q (w 0x360048305074a 0x1ec0bf80850051 0x1d8437b82bb106a 0x1bc3dc823d075a) (w 0x58c3a38467001a 0x13ec27c84f506fe 0xc0a787df125a 0xe9400081d9000e)) (q (w 0x143d68009060a 0x183c00d40038fc6 0x13e42b68555124a 0x16e40a787df0fc6) (w 0x1400087ad0006 0x1904274803e8007 0x25ac46987e6801b 0x34c32980210652))))) (q (q (q (q (w 0x13c012400f89ae 0x99c31182e10bde 0xaec3b083b106ee 0xc3c0c6800f0e2a) (w 0xa841d281d9000e 0x16dc561400f8e4a 0x9bc008401b83a6 0x11c43d4802b0dee)) (q (w 0x1fc452f8b150e0a 0x3427684f10e4a 0x1400481d909e6 0x3600080030d32) (w 0x2ccc0d28a5d0f5d 0x12c42788545029a 0x297c38287a90972 0x22fc37b84ed0fe2))) (q (q (w 0x400186990682 0xc14003800d0f72 0xa008c0050012 0x17e4057401d89da) (w 0x3c3b186f70bde 0xc3c27884e90e8e 0x1fc452f870508e2 0x51c0088049003a)) (q (w 0x1ee432080010006 0x241828007001a 0xc0028b2f000a 0x15b41b68018800f) (w 0x16e42768a5f08e2 0xc34c81d9000e 0x6c39240078002 0xc004830509e6)))) (q (q (q (w 0x3600280070eda 0xa4c03d818d0cb1 0x176c448801307c6 0x15442b6801904aa) (w 0x1fc452f870508e2 0x343d885b9003a 0x7640018699000e 0xe9400280010012)) (q (w 0x13a403f87468007 0xfbc3f185b90d32 0x1e743d78a13145e 0x15642b2855f0f62) (w 0x1400080090006 0xc2400587048007 0xcc49640078602 0x15643d9810b0016))) (q (q (w 0x241258227091a 0x173400280030efe 0x13dc3a3400d8002 0x39c118872509fa) (w 0x1874054822b0f5e 0x434d87b30016 0x14001877f000e 0x240e985590c62)) (q (w 0x5c3028948800f 0x1db2005c69b071e 0x1eb40a7800b001a 0xc3bf87e3002a) (w 0x2600280090002 0x1ec427c84130211 0x7643f180150012 0x400280030efe)))))) (q (q (w 0x1fc400387048013 0x2427687ab14be 0xffc31c4007800a 0x1ec4003876d0892) (w 0xc3bf80010b9a 0x18e2003c009000a 0x1dfc00480070c2a 0x76400080050006)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h44 h60 h106 h111 h127 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2081034 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1014 u148 148),(R Z1865 u108 108),(R u121 Z2934 121)⟩,⟨Z284,Z1219,(R u121 Z2106 121),Z3264⟩,⟨Z554,(R u60 Z1409 60),Z2435,Z3923⟩,⟨Z815,Z1561,(R u37 (R u21 Z2710 21) 37),Z4069⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1066 85),(R u37 Z1906 37),(R u57 Z2952 57)⟩,⟨Z403,(R u121 Z1265 121),(R u60 (R u44 Z2233 44) 60),Z3305⟩,⟨(R Z613 u108 108),Z1447,Z2588,Z3968⟩,⟨(R u85 (R u65 Z873 65) 85),(R u127 Z1599 127),Z2794,Z4105⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1110 85),(R u37 Z1970 37),(R u127 (R u121 Z3038 121) 127)⟩,⟨Z471,Z1337,Z2341,Z3495⟩,⟨Z721,Z1513,Z2641,Z4000⟩,⟨Z926,Z1657,(R u127 Z2841 127),Z4127⟩⟩,⟨⟨Z161,(R u85 Z1169 85),Z2045,(R Z3180 u190 190)⟩,⟨Z524,Z1389,(R Z2378 u106 106),Z3823⟩,⟨Z786,Z1540,(R u60 Z2664 60),Z4040⟩,⟨Z970,(R Z1760 u106 106),Z2909,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1024,(R Z1870 u108 108),(R u121 Z2939 121)⟩,⟨(R Z297 u69 69),Z1223,Z2135,Z3279⟩,⟨Z564,(R u60 Z1414 60),(R u111 Z2470 111),Z3931⟩,⟨Z819,Z1582,(R u101 (R u85 Z2742 85) 101),Z4077⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1077 21),(R u101 Z1933 101),(R u57 Z2956 57)⟩,⟨(R u1 Z408 1),(R u121 Z1277 121),(R u60 (R u44 Z2239 44) 60),Z3321⟩,⟨(R Z617 u108 108),(R u85 Z1481 85),Z2592,Z3972⟩,⟨Z896,(R Z1627 u160 160),Z2799,Z4112⟩⟩,⟨⟨(R u65 Z117 65),Z1129,(R u101 Z1996 101),Z3105⟩,⟨Z481,Z1341,Z2346,Z3524⟩,⟨Z730,Z1518,Z2646,Z4021⟩,⟨Z932,(R u101 (R u65 Z1692 65) 101),(R u127 Z2852 127),Z4133⟩⟩,⟨⟨Z175,Z1187,Z2050,Z3193⟩,⟨Z532,Z1393,(R u127 (R u111 Z2411 111) 127),Z3895⟩,⟨Z792,Z1544,Z2676,Z4052⟩,⟨Z980,Z1787,(R u57 Z2918 57),Z980⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1036,(R u101 Z1891 101),(R u121 Z2943 121)⟩,⟨Z331,Z1228,(R u111 Z2207 111),Z3284⟩,⟨Z594,Z1425,(R u121 Z2516 121),Z3948⟩,⟨Z823,Z1587,Z2767,Z4083⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1083 21),(R u101 Z1937 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u65 Z441 65),(R Z1310 u154 154),(R u111 (R u101 Z2304 101) 111),Z3327⟩,⟨Z647,Z1496,Z2613,Z3988⟩,⟨Z903,(R Z1632 u160 160),Z2806,(R Z4117 u106 106)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1144 21),Z2011,(R u121 Z3137 121)⟩,⟨Z496,(R Z1365 u155 155),Z2359,Z3649⟩,⟨(R u111 Z770 111),Z1529,Z2651,Z4025⟩,⟨Z944,Z1712,(R Z2884 u184 184),Z4137⟩⟩,⟨⟨Z180,Z1200,Z2054,Z3208⟩,⟨Z542,Z1397,(R u127 (R u111 Z2416 111) 127),Z3903⟩,⟨Z797,Z1548,Z2683,Z4056⟩,⟨Z985,Z1799,(R u57 Z2925 57),Z985⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1041,(R u101 Z1896 101),(R u60 (R u57 Z2948 57) 60)⟩,⟨Z388,(R u57 Z1239 57),(R u44 Z2225 44),(R u127 Z3298 127)⟩,⟨Z602,Z1432,(R Z2565 u178 178),Z3952⟩,⟨(R u21 (R u1 Z836 1) 21),(R u127 Z1595 127),Z2790,Z4090⟩⟩,⟨⟨Z88,(R u85 Z1106 85),(R u101 Z1941 101),(R u57 Z3014 57)⟩,⟨Z455,Z1316,Z2329,Z3427⟩,⟨(R Z670 u69 69),Z1506,(R Z2619 u179 179),(R Z3996 u106 106)⟩,⟨Z921,Z1648,(R u127 Z2837 127),(R Z4122 u106 106)⟩⟩,⟨⟨Z141,(R u85 Z1159 85),Z2033,(R u121 Z3150 121)⟩,⟨(R Z510 u106 106),Z1375,Z2371,Z3668⟩,⟨Z781,Z1536,(R u60 Z2656 60),Z4034⟩,⟨Z962,Z1750,Z2897,Z4163⟩⟩,⟨⟨Z184,Z1214,Z2061,(R u127 (R u111 Z3247 111) 127)⟩,⟨Z546,(R u60 Z1401 60),(R u127 (R u111 Z2425 111) 127),Z3908⟩,⟨Z809,Z1554,Z2692,Z4063⟩,⟨Z990,Z1811,(R u121 Z2930 121),Z990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1015 u148 148),(R Z1866 u108 108),(R u121 Z2935 121)⟩,⟨Z287,Z1220,(R u121 Z2109 121),(R u60 Z3275 60)⟩,⟨Z555,(R u60 Z1410 60),(R u44 Z2446 44),Z3928⟩,⟨Z816,Z1565,(R u37 (R u21 Z2716 21) 37),Z4070⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1069 85),(R u37 Z1907 37),(R u57 Z2953 57)⟩,⟨Z404,(R u121 Z1268 121),(R u60 (R u44 Z2235 44) 60),Z3306⟩,⟨(R Z614 u108 108),(R u21 Z1449 21),Z2589,Z3969⟩,⟨(R u85 (R u65 Z875 65) 85),Z1600,Z2795,Z4106⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1111 85),(R u101 Z1985 101),(R u121 Z3039 121)⟩,⟨Z476,Z1338,Z2342,Z3501⟩,⟨Z722,Z1515,Z2642,Z4004⟩,⟨Z927,Z1658,(R u127 Z2849 127),Z4128⟩⟩,⟨⟨Z163,(R u85 Z1170 85),Z2046,(R Z3181 u190 190)⟩,⟨Z528,Z1390,(R Z2380 u106 106),Z3825⟩,⟨Z787,Z1541,(R u60 Z2665 60),Z4041⟩,⟨Z971,(R Z1763 u106 106),Z2910,Z971⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1030,(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121)⟩,⟨(R Z298 u69 69),Z1224,(R Z2142 u170 170),(R u60 Z3281 60)⟩,⟨Z565,Z1421,(R u111 Z2471 111),Z3940⟩,⟨Z820,(R u127 Z1583 127),(R u101 (R u85 Z2746 85) 101),Z4080⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1078 21),(R u101 Z1934 101),(R u121 Z2977 121)⟩,⟨(R u1 Z420 1),(R u121 Z1280 121),(R u60 (R u44 Z2240 44) 60),Z3322⟩,⟨Z621,(R u85 Z1482 85),Z2593,Z3982⟩,⟨Z897,(R Z1628 u160 160),Z2802,(R Z4114 u106 106)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1131 21),(R u111 (R u101 Z1998 101) 111),(R u57 Z3111 57)⟩,⟨Z486,(R Z1362 u155 155),Z2348,Z3525⟩,⟨(R (R Z747 u47 47) u143 143),Z1519,Z2647,Z4022⟩,⟨Z933,(R u101 (R u65 Z1698 65) 101),Z2855,Z4134⟩⟩,⟨⟨Z176,Z1193,Z2051,Z3205⟩,⟨Z534,Z1394,(R u111 Z2413 111),Z3896⟩,⟨Z793,Z1545,Z2677,Z4053⟩,⟨Z982,Z1788,(R u57 Z2919 57),Z982⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1037,(R u101 Z1892 101),(R u121 Z2944 121)⟩,⟨(R Z350 u69 69),Z1229,(R u111 Z2209 111),(R u127 Z3292 127)⟩,⟨Z596,Z1426,Z2541,Z3949⟩,⟨Z824,(R u127 Z1588 127),Z2768,Z4084⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1085 21),(R u101 Z1938 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u65 Z443 65),(R Z1311 u154 154),(R u111 (R u101 Z2313 101) 111),Z3328⟩,⟨Z650,Z1500,(R Z2615 u179 179),Z3992⟩,⟨Z906,Z1634,Z2812,(R Z4118 u106 106)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1156 85),Z2019,(R u121 Z3138 121)⟩,⟨Z497,(R Z1366 u155 155),Z2365,Z3651⟩,⟨Z777,Z1530,(R u60 Z2652 60),Z4026⟩,⟨Z945,Z1726,(R Z2885 u184 184),Z4139⟩⟩,⟨⟨Z181,Z1201,Z2055,Z3209⟩,⟨Z543,(R u60 Z1398 60),(R u127 (R u111 Z2418 111) 127),Z3905⟩,⟨Z799,Z1550,Z2685,Z4057⟩,⟨Z986,Z1800,(R u57 Z2927 57),Z986⟩⟩⟩,⟨⟨⟨Z35,(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),(R u60 (R u57 Z2949 57) 60)⟩,⟨Z400,(R u57 Z1242 57),(R u60 (R u44 Z2226 44) 60),(R u127 Z3299 127)⟩,⟨Z603,Z1434,(R Z2567 u178 178),Z3959⟩,⟨(R u21 (R u1 Z842 1) 21),Z1596,Z2791,Z4094⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1107 85),Z1957,(R u57 Z3015 57)⟩,⟨Z459,Z1325,Z2333,Z3473⟩,⟨Z718,Z1510,Z2627,Z3997⟩,⟨Z923,Z1654,Z2838,Z4124⟩⟩,⟨⟨Z147,(R u85 Z1166 85),Z2042,Z3158⟩,⟨Z512,Z1384,Z2375,Z3689⟩,⟨Z782,Z1537,(R u60 Z2658 60),Z4035⟩,⟨Z967,Z1751,Z2906,Z967⟩⟩,⟨⟨Z185,Z1215,Z2064,(R u127 Z3252 127)⟩,⟨Z547,(R u60 Z1403 60),(R u127 (R u111 Z2427 111) 127),Z3909⟩,⟨Z810,Z1556,(R Z2695 u124 124),Z4066⟩,⟨Z992,Z1813,(R u121 Z2931 121),Z992⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1019,(R Z1868 u108 108),(R u121 Z2937 121)⟩,⟨Z288,Z1221,(R Z2112 u106 106),(R u60 Z3276 60)⟩,⟨Z557,(R u60 Z1412 60),(R (R Z2459 u47 47) u176 176),(R Z3929 u106 106)⟩,⟨Z817,Z1570,(R u37 (R u21 Z2719 21) 37),Z4072⟩⟩,⟨⟨(R u65 Z62 65),(R u85 (R Z1075 u69 69) 85),(R u37 Z1910 37),(R u57 Z2954 57)⟩,⟨Z405,(R u121 Z1271 121),(R u60 (R u44 Z2237 44) 60),Z3310⟩,⟨(R Z615 u108 108),(R u85 Z1475 85),Z2590,(R Z3970 u106 106)⟩,⟨Z883,Z1606,Z2796,Z4107⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1112 85),(R u111 (R u101 Z1986 101) 111),(R u121 Z3040 121)⟩,⟨Z478,Z1339,Z2344,Z3517⟩,⟨Z723,Z1516,Z2644,Z4008⟩,⟨Z929,(R u37 (R u1 Z1666 1) 37),(R u127 Z2850 127),Z4129⟩⟩,⟨⟨Z172,(R u85 Z1171 85),Z2048,(R Z3182 u190 190)⟩,⟨Z529,Z1391,(R Z2381 u106 106),Z3854⟩,⟨Z789,Z1542,(R u60 Z2667 60),Z4043⟩,⟨Z972,Z1765,Z2911,Z972⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1033,(R u101 Z1889 101),(R u121 Z2941 121)⟩,⟨Z308,Z1226,Z2170,(R u60 Z3282 60)⟩,⟨Z592,Z1422,(R Z2487 u108 108),Z3942⟩,⟨Z821,Z1584,Z2753,(R Z4081 u106 106)⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1080 21),(R u101 Z1935 101),(R u121 Z2979 121)⟩,⟨(R u65 Z434 65),Z1288,(R u60 (R u44 Z2242 44) 60),Z3323⟩,⟨Z622,(R u85 Z1487 85),Z2594,Z3984⟩,⟨Z898,(R Z1629 u160 160),Z2803,(R Z4115 u106 106)⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1133 21),(R u111 (R u101 Z1999 101) 111),(R u57 Z3112 57)⟩,⟨Z488,(R Z1363 u155 155),Z2349,Z3632⟩,⟨(R (R Z749 u47 47) u143 143),Z1520,Z2648,(R Z4023 u106 106)⟩,⟨Z936,(R u101 (R u65 Z1703 65) 101),Z2859,Z4135⟩⟩,⟨⟨Z177,Z1197,Z2052,Z3206⟩,⟨Z539,Z1395,(R u127 (R u111 Z2414 111) 127),Z3897⟩,⟨Z794,Z1546,Z2679,(R Z4054 u106 106)⟩,⟨Z983,Z1796,(R u57 Z2922 57),Z983⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1039,(R u101 Z1894 101),(R u121 Z2945 121)⟩,⟨(R Z352 u69 69),Z1231,(R u111 Z2214 111),(R u127 Z3293 127)⟩,⟨Z597,Z1428,(R Z2562 u178 178),(R Z3950 u106 106)⟩,⟨Z825,(R u127 Z1589 127),Z2770,Z4085⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1103 85),(R u101 Z1939 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u65 Z447 65),(R Z1312 u154 154),(R u111 (R u101 Z2317 101) 111),Z3351⟩,⟨(R Z666 u69 69),Z1501,(R Z2616 u179 179),Z3994⟩,⟨Z908,Z1635,Z2813,(R Z4119 u106 106)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1157 85),Z2028,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z499,Z1372,Z2369,Z3661⟩,⟨Z779,Z1532,Z2654,Z4027⟩,⟨Z954,Z1729,Z2889,Z4141⟩⟩,⟨⟨Z182,Z1202,Z2056,Z3210⟩,⟨Z544,Z1399,(R u127 (R u111 Z2420 111) 127),Z3906⟩,⟨Z804,Z1551,Z2686,Z4060⟩,⟨Z988,Z1801,(R u57 Z2928 57),Z988⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z401,(R u57 Z1245 57),(R u60 (R u44 Z2229 44) 60),(R u127 Z3300 127)⟩,⟨Z608,Z1437,Z2580,Z3962⟩,⟨(R u85 (R u65 Z862 65) 85),(R u127 Z1597 127),Z2792,(R Z4103 u106 106)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1108 85),(R u37 Z1959 37),(R u127 (R u121 Z3036 121) 127)⟩,⟨Z465,Z1335,Z2335,Z3488⟩,⟨Z719,Z1511,Z2630,Z3998⟩,⟨Z924,Z1655,Z2839,Z4125⟩⟩,⟨⟨Z153,(R u85 Z1167 85),Z2043,Z3178⟩,⟨Z518,Z1387,(R Z2376 u106 106),Z3756⟩,⟨Z783,Z1538,Z2660,Z4037⟩,⟨Z968,Z1754,Z2907,Z968⟩⟩,⟨⟨Z187,Z1216,(R u57 Z2080 57),(R u127 (R u111 Z3257 111) 127)⟩,⟨Z548,Z1405,(R u127 (R u111 Z2428 111) 127),Z3918⟩,⟨Z813,Z1558,(R Z2697 u124 124),Z4067⟩,⟨(R Z1011 u148 148),Z1817,(R u121 Z2932 121),(R Z1011 u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1020,(R Z1869 u108 108),(R u121 Z2938 121)⟩,⟨Z291,Z1222,(R u44 Z2132 44),(R u60 Z3277 60)⟩,⟨Z558,(R u60 Z1413 60),(R u111 Z2465 111),Z3930⟩,⟨Z818,Z1580,(R u101 (R u85 Z2736 85) 101),Z4075⟩⟩,⟨⟨(R u65 Z63 65),Z1076,(R u101 Z1932 101),(R u57 Z2955 57)⟩,⟨Z406,(R u121 Z1274 121),(R u44 Z2238 44),(R Z3316 u124 124)⟩,⟨(R Z616 u108 108),(R u85 Z1478 85),Z2591,Z3971⟩,⟨Z894,Z1609,Z2797,Z4110⟩⟩,⟨⟨(R u65 Z116 65),Z1128,(R u111 (R u101 Z1995 101) 111),(R u121 Z3041 121)⟩,⟨Z479,Z1340,Z2345,Z3521⟩,⟨Z724,Z1517,Z2645,Z4010⟩,⟨Z930,(R u37 (R u1 Z1672 1) 37),Z2851,Z4131⟩⟩,⟨⟨Z174,Z1182,Z2049,(R Z3184 u190 190)⟩,⟨Z531,Z1392,(R u111 Z2409 111),Z3866⟩,⟨Z791,Z1543,Z2674,Z4045⟩,⟨Z979,Z1782,(R u57 Z2915 57),Z979⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1035,(R u101 Z1890 101),(R u121 Z2942 121)⟩,⟨Z309,Z1227,(R (R Z2196 u47 47) u171 171),(R u60 Z3283 60)⟩,⟨Z593,Z1423,(R u57 Z2490 57),Z3945⟩,⟨Z822,(R u127 Z1586 127),Z2764,(R Z4082 u106 106)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1081 21),(R u101 Z1936 101),(R u121 Z2981 121)⟩,⟨(R u65 Z440 65),(R Z1309 u154 154),(R u60 (R u44 Z2243 44) 60),Z3325⟩,⟨Z645,(R u85 Z1488 85),Z2610,Z3986⟩,⟨Z901,(R Z1631 u160 160),Z2804,(R Z4116 u106 106)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1140 21),(R u101 Z2000 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z491,(R Z1364 u155 155),Z2358,Z3639⟩,⟨(R u111 Z757 111),Z1527,(R u60 Z2649 60),Z4024⟩,⟨Z941,(R u101 (R u65 Z1704 65) 101),(R Z2881 u184 184),Z4136⟩⟩,⟨⟨Z178,Z1199,Z2053,Z3207⟩,⟨Z541,Z1396,(R u111 Z2415 111),Z3899⟩,⟨Z796,Z1547,Z2680,Z4055⟩,⟨Z984,Z1797,(R u57 Z2923 57),Z984⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1040,(R u101 Z1895 101),(R u60 (R u57 Z2947 57) 60)⟩,⟨Z371,Z1235,(R Z2220 u108 108),(R u127 Z3294 127)⟩,⟨Z599,Z1431,(R Z2563 u178 178),Z3951⟩,⟨Z827,(R u127 Z1592 127),Z2777,Z4086⟩⟩,⟨⟨Z87,(R u85 Z1104 85),(R u101 Z1940 101),(R u57 Z3013 57)⟩,⟨(R u65 Z450 65),(R Z1314 u154 154),(R u101 Z2320 101),Z3412⟩,⟨(R Z668 u69 69),Z1504,(R Z2618 u179 179),(R Z3995 u106 106)⟩,⟨Z920,Z1646,(R Z2830 u63 63),(R Z4120 u106 106)⟩⟩,⟨⟨Z139,(R u85 Z1158 85),Z2031,(R u127 (R u121 Z3144 121) 127)⟩,⟨Z502,Z1373,Z2370,Z3665⟩,⟨Z780,Z1533,(R u60 Z2655 60),Z4030⟩,⟨Z956,Z1734,Z2892,Z4150⟩⟩,⟨⟨Z183,Z1213,Z2057,(R u127 (R u111 Z3245 111) 127)⟩,⟨Z545,Z1400,(R u127 (R u111 Z2424 111) 127),(R Z3907 u106 106)⟩,⟨Z808,Z1553,Z2689,Z4061⟩,⟨Z989,Z1808,(R (R u57 Z2929 57) u185 185),Z989⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1062 85),Z1905,(R u57 Z2951 57)⟩,⟨Z402,(R u57 Z1251 57),(R u60 (R u44 Z2231 44) 60),Z3304⟩,⟨Z612,(R Z1442 u124 124),Z2586,Z3966⟩,⟨(R u85 (R u65 Z868 65) 85),(R u127 Z1598 127),Z2793,Z4104⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1109 85),(R u37 Z1961 37),(R u127 (R u121 Z3037 121) 127)⟩,⟨Z469,Z1336,Z2339,Z3491⟩,⟨Z720,Z1512,Z2639,Z3999⟩,⟨Z925,Z1656,(R u127 Z2840 127),Z4126⟩⟩,⟨⟨Z160,(R u85 Z1168 85),Z2044,(R Z3179 u190 190)⟩,⟨Z522,Z1388,(R Z2377 u106 106),Z3817⟩,⟨Z785,Z1539,(R u60 Z2662 60),(R Z4039 u106 106)⟩,⟨Z969,Z1757,Z2908,Z969⟩⟩,⟨⟨Z190,Z1217,(R u121 Z2102 121),(R u127 Z3259 127)⟩,⟨Z550,(R u60 Z1407 60),(R u111 Z2430 111),Z3919⟩,⟨Z814,Z1559,(R Z2698 u124 124),(R Z4068 u106 106)⟩,⟨(R Z1013 u148 148),Z1818,(R u121 Z2933 121),(R Z1013 u148 148)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
