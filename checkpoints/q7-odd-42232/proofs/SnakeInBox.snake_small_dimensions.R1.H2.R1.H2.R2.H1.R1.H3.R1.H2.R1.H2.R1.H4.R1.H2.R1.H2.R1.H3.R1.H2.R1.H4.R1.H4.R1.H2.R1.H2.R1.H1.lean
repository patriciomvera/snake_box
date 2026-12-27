import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3375457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10994736874783114616866) (lf 139652339056726) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 99135754527527676485877768) (lf 130857723322538)) (node (node (lf 1712273) (lf 1089636) (lf 1712273) (lf 1712273)) (lf 8855234388183685070992) (lf 62127843418185) (lf 13577312605488510795824)) (node (node (lf 102815008792731) (lf 15033171985) (lf 102815008792731) (lf 102815008792731)) (lf 11584834534455803985946) (lf 123709622395033) (lf 210015244632126)) (node (node (lf 93469629776035) (lf 116560447045686) (lf 93469629776035) (lf 93469629776035)) (lf 35738222010417) (lf 1153045214564909216) (lf 3277083))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 4094042157) (lf 15435874404) (lf 4094042157) (lf 4094042157)) (lf 58829979639883) (lf 132507057873101)) (node (node (lf 117110136316053) (lf 12080701492) (lf 117110136316053) (lf 117110136316053)) (lf 1396149973103861782) (lf 119311307415701) (lf 9445818464107209818288)) (node (node (lf 6241624093) (lf 98966247473176) (lf 6241624093) (lf 6241624093)) (lf 95509714830349899516968988) (lf 122060489179290) (lf 141304224751841)) (node (node (lf 30239724216359) (lf 123157785346106) (lf 30239724216359) (lf 30239724216359)) (lf 7121298999747529801888) (lf 62129454243941) (lf 3309873))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 138554572243056) (lf 4228259887) (lf 4228259887)) (lf 5167996997) (lf 69826572574823)) (node (node (lf 100615582834835) (lf 15033491552) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136281) (lf 53332287348821) (lf 2039991)) (node (node (lf 10805829783) (lf 100066832859176) (lf 10805829783) (lf 10805829783)) (lf 139100905971869) (lf 69825498701855) (lf 3227907)) (node (node (lf 8486322024707362447494) (lf 131954281152576) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55530505183301) (lf 66528037642313) (lf 3375425))) (node (node (node (lf 9961593105864873607174) (lf 12080021509) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 7449731143) (lf 131407411994831)) (node (node (lf 101715631349909) (lf 10201735192) (lf 101715631349909) (lf 101715631349909)) (lf 106115288703129) (lf 66526963769369) (lf 16712016057)) (node (node (lf 87045020344130017658339344) (lf 105565196386356) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823216672799) (lf 9371954918371161194702) (lf 3162383)) (node (node (lf 128105521160357) (lf 123159530176596) (lf 128105521160357) (lf 128105521160357)) (lf 56630687899719) (lf 1080992019110232232) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 129205167038635) (lf 128657491050586) (lf 129205167038635) (lf 129205167038635)) (lf 119311039013061) (lf 1941613)) (node (node (lf 1234000593027235859) (lf 16107217008) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 11363464596172608667668) (lf 101553901283135817486237712) (lf 141303419363561)) (node (node (lf 120409073885339) (lf 15435874321) (lf 120409073885339) (lf 120409073885339)) (lf 105015911211163) (lf 9150593986187843141784) (lf 1720444884026638398)) (node (node (lf 88253503491431971867082756) (lf 12214632502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11806208975238779568160) (lf 7047258149) (lf 3227941))) (node (node (node (lf 73735) (lf 3441009) (lf 73735) (lf 73735)) (node (lf 11611234469) (lf 16912449636) (lf 11611234469) (lf 11611234469)) (lf 120410416455883) (lf 139104396091597)) (node (node (lf 7822230220957683957892) (lf 12483354682) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819308727) (lf 14295793812) (lf 991333)) (node (node (lf 10805813397) (lf 109961363914776) (lf 10805813397) (lf 10805813397)) (lf 139101174472891) (lf 53332555817037) (lf 141304224555201)) (node (node (lf 56628003266595) (lf 131953878499386) (lf 56628003266595) (lf 56628003266595)) (lf 9445602264933327044768) (lf 66528037642343) (lf 3424567))) (node (node (node (lf 7379454313395251101828) (lf 3383707) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449468967) (lf 139654889193596) (lf 7449468967) (lf 7449468967)) (lf 13758980293) (lf 69826438324327)) (node (node (lf 7896026205551422750854) (lf 15436144742) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279119913) (lf 53332287348809) (lf 1892567)) (node (node (lf 12819095707) (lf 116559507521576) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 69825364418639) (lf 3514795)) (node (node (lf 57727112241161) (lf 116561655005256) (lf 57727112241161) (lf 57727112241161)) (lf 117111478853827) (lf 136905372803303) (lf 3506497))) (node (node (node (lf 1695879) (lf 12482723845) (lf 1695879) (lf 1695879)) (lf 62126769446957) (lf 16040730831) (lf 9372026984762366017710)) (node (node (lf 6789122479188201341064) (lf 12214255633) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280857) (lf 136903762043093) (lf 141303956054201)) (node (node (lf 106113677893785) (lf 119858847760436) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117051) (lf 9371950412022486253726) (lf 3293455)) (node (node (lf 6789194545579406164104) (lf 131955623329876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 113812943986883) (lf 61030211084363) (lf 3211601)))) (node (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 129205167022243) (lf 139652607492186) (lf 129205167022243) (lf 129205167022243)) (lf 8560262142083443769540) (lf 62129722712109)) (node (node (lf 84672462880915) (lf 17046683653) (lf 84672462880915) (lf 84672462880915)) (lf 103366442524820) (lf 132505178579145) (lf 141303419347121)) (node (node (lf 837756402579759250) (lf 16107315312) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466155389082) (lf 52232909840411) (lf 17114587327)) (node (node (lf 99517413531813) (lf 136351656640566) (lf 99517413531813) (lf 99517413531813)) (lf 141300197744829) (lf 1612349146718330950) (lf 3424553))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (node (lf 12685025453) (lf 136354877866086) (lf 12685025453) (lf 12685025453)) (lf 120410416439491) (lf 1080994218401956012)) (node (node (lf 30238650343447) (lf 13422878792) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558581) (lf 1540282755513507862) (lf 1024085)) (node (node (lf 1302559) (lf 10201366552) (lf 1302559) (lf 1302559)) (lf 139100906021037) (lf 1826911) (lf 141303419248833)) (node (node (lf 96218610196643) (lf 109964048269376) (lf 96218610196643) (lf 96218610196643)) (lf 5033746499) (lf 66527500754985) (lf 3178809))) (node (node (node (lf 9887797121271134814212) (lf 3506559) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702695) (lf 15906480325) (lf 69826438291503)) (node (node (lf 84628054252200188107210772) (lf 16107233392) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279021593) (lf 48934106505241) (lf 2039929)) (node (node (lf 14966841503) (lf 11275108392) (lf 14966841503) (lf 14966841503)) (lf 69823350956091) (lf 140202833862875) (lf 3211529)) (node (node (lf 97318121824421) (lf 126457259802696) (lf 97318121824421) (lf 97318121824421)) (lf 954873085387358340) (lf 136904835915945) (lf 3178821))) (node (node (node (lf 927837191354318982) (lf 13422862408) (lf 927837191354318982) (lf 927837191354318982)) (lf 91882494649641645356941328) (lf 14966972615) (lf 1974385)) (node (node (lf 7969822190145161560200) (lf 12886089792) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614182553) (lf 136903762043081) (lf 17181941996)) (node (node (lf 8264866511433774596240) (lf 128654940913716) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551866527) (lf 12986944728738600517664) (lf 3162391)) (node (node (lf 8560118009301034123400) (lf 119861129461846) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486189767) (lf 1630363545496281130) (lf 3473751)))) (node (node (node (node (lf 73733) (lf 3391851) (lf 73733) (lf 73733)) (node (lf 1053944578930204834) (lf 131956428636256) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8560262142083443769480) (lf 68727060930661)) (node (node (lf 117108257235091) (lf 10200743943) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 8855378520966094717072) (lf 141303419117745)) (node (node (lf 981886983952621714) (lf 16912621692) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738222026781) (lf 1558297154224209946) (lf 141304359002337)) (node (node (lf 810742502202318980) (lf 109963645616186) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115557171361) (lf 16040927463) (lf 3457325))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 15906349229) (lf 136355146301546) (lf 15906349229) (lf 15906349229)) (lf 1053962173263995074) (lf 62129856929895)) (node (node (lf 47832446984211) (lf 14362402902) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558553) (lf 122610110881991) (lf 696373)) (node (node (lf 6375612447) (lf 136349643374616) (lf 6375612447) (lf 6375612447)) (lf 139101174472885) (lf 53332690001999) (lf 3162371)) (node (node (lf 127005338443943) (lf 123158187999296) (lf 127005338443943) (lf 127005338443943)) (lf 13624729795) (lf 62129454227497) (lf 3522875))) (node (node (node (lf 918828892453732484) (lf 1187973) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226791) (lf 5436465223) (lf 132507192090799)) (node (node (lf 88520954929301) (lf 16912539772) (lf 88520954929301) (lf 88520954929301)) (lf 101717107974297) (lf 53332287332377) (lf 17249018089)) (node (node (lf 35736342732825) (lf 138549740404776) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956063) (lf 140202699612375) (lf 3244301)) (node (node (lf 101716705222823) (lf 138551887888456) (lf 101716705222823) (lf 101716705222823)) (lf 43435608825923) (lf 132506789159081) (lf 3375433))) (node (node (node (lf 663569) (lf 14362386518) (lf 663569) (lf 663569)) (lf 132503030833321) (lf 1712209) (lf 62129722695729)) (node (node (lf 50031738740763) (lf 14362001425) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 136903762026697) (lf 140754468831420)) (node (node (lf 2886000675) (lf 139650057355316) (lf 2886000675) (lf 2886000675)) (lf 9371810785588483047582) (lf 141302345490593) (lf 3522841)) (node (node (lf 58827831877675) (lf 128657222615126) (lf 58827831877675) (lf 58827831877675)) (lf 8486466157489772093574) (lf 131407546245291) (lf 3440987))))) (node (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 102816082665643) (lf 123159932829786) (lf 102816082665643) (lf 102816082665643)) (lf 99135754527527676485861384) (lf 1071986469458493610)) (node (node (lf 1204243) (lf 15435874309) (lf 1204243) (lf 1204243)) (lf 8855301943827497320592) (lf 62128917192781) (lf 13577312605488242360368)) (node (node (lf 120407194837147) (lf 15033573472) (lf 120407194837147) (lf 120407194837147)) (lf 1414164371814563866) (lf 136904298930329) (lf 210015244501054)) (node (node (lf 1351717) (lf 117659958689846) (lf 1351717) (lf 1351717)) (lf 35738221944865) (lf 1153045214564843680) (lf 3490079))) (node (node (node (lf 1220741) (lf 3342703) (lf 1220741) (lf 1220741)) (node (lf 7315267629) (lf 15704342628) (lf 7315267629) (lf 7315267629)) (lf 58829979607107) (lf 132507057873069)) (node (node (lf 117110136348821) (lf 12214255623) (lf 117110136348821) (lf 117110136348821)) (lf 1396146674501730326) (lf 14497259716) (lf 9445818464106941382832)) (node (node (lf 10805813403) (lf 100065759117336) (lf 10805813403) (lf 10805813403)) (lf 106115557187765) (lf 14698496154) (lf 141304224751809)) (node (node (lf 56628003282983) (lf 12483067962) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595545776) (lf 66527500755045) (lf 3375413))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449485359) (lf 139654083887216) (lf 7449485359) (lf 7449485359)) (lf 6241755211) (lf 62129856897103)) (node (node (lf 100615985504407) (lf 819207) (lf 100615985504407) (lf 100615985504407)) (lf 35737953542185) (lf 48934106603593) (lf 2089191)) (node (node (lf 12819112095) (lf 102265856147496) (lf 12819112095) (lf 12819112095)) (lf 7084401006900703232156) (lf 69825364451415) (lf 3350935)) (node (node (lf 8486322024707295297670) (lf 136352327729216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55531042054213) (lf 66528037642281) (lf 3408193))) (node (node (node (lf 1695889) (lf 12080685108) (lf 1695889) (lf 1695889)) (lf 62125695688749) (lf 7449862223) (lf 140203773485263)) (node (node (lf 101715094446217) (lf 11274616849) (lf 101715094446217) (lf 101715094446217)) (lf 136902151184565) (lf 66526426767385) (lf 16711884985)) (node (node (lf 106113677910169) (lf 109963242962996) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405495) (lf 8265145767599913156766) (lf 3211535)) (node (node (lf 101716705222793) (lf 14227898452) (lf 101716705222793) (lf 101716705222793)) (lf 56630687883331) (lf 1117020816129196200) (lf 3293515)))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (node (lf 102816082649251) (lf 131956025983066) (lf 102816082649251) (lf 102816082649251)) (lf 128107132035269) (lf 62129722712165)) (node (node (lf 10134659219) (lf 16643981317) (lf 10134659219) (lf 10134659219)) (lf 103916265447573) (lf 114912858317001) (lf 132507192074449)) (node (node (lf 120407194820755) (lf 15436226662) (lf 120407194820755) (lf 120407194820755)) (lf 104466222637226) (lf 1794139) (lf 17249067247)) (node (node (lf 95119098552483) (lf 126456051843126) (lf 95119098552483) (lf 95119098552483)) (lf 11806208975238779502624) (lf 7315693605) (lf 3227943))) (node (node (node (lf 188423) (lf 3457393) (lf 188423) (lf 188423)) (node (lf 12684992683) (lf 17046683748) (lf 12684992683) (lf 12684992683)) (lf 120410282221763) (lf 139104396091565)) (node (node (lf 1237015) (lf 12885426183) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 118761551593620) (lf 991317)) (node (node (lf 12684894365) (lf 116558433779736) (lf 12684894365) (lf 12684894365)) (lf 103916399665325) (lf 68725987057755) (lf 141303956250849)) (node (node (lf 56628540137507) (lf 136351925076026) (lf 56628540137507) (lf 56628540137507)) (lf 9445602263833815416992) (lf 62129454243913) (lf 3473719))) (node (node (node (lf 237585) (lf 3408255) (lf 237585) (lf 237585)) (lf 7449600047) (lf 15906480331) (lf 69826438324303)) (node (node (lf 1253401) (lf 15704342535) (lf 1253401) (lf 1253401)) (lf 35737953443865) (lf 66526963769431) (lf 1892535)) (node (node (lf 14966579355) (lf 117659019165736) (lf 14966579355) (lf 14966579355)) (lf 35738356244535) (lf 69825364418591) (lf 3547567)) (node (node (lf 89464347826477860678582308) (lf 117661166649416) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 117111747289283) (lf 132506789404873) (lf 3522881))) (node (node (node (lf 1433759) (lf 12483338298) (lf 1433759) (lf 1433759)) (lf 62126769446953) (lf 13893198023) (lf 8855513644349823500462)) (node (node (lf 7969714099905612644488) (lf 12215001142) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288604825) (lf 119311441764505) (lf 1153058409375531192)) (node (node (lf 123705863938201) (lf 123157382692916) (lf 123705863938201) (lf 123705863938201)) (lf 105015911309487) (lf 1843297) (lf 3326223)) (node (node (lf 8560118009301034123428) (lf 136353669906516) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118210990497987) (lf 59930564976683) (lf 3359063)))) (node (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 837765199746654370) (lf 15033204832) (lf 837765199746654370) (lf 837765199746654370)) (lf 7969930299079227113608) (lf 68726792478821)) (node (node (lf 1220629) (lf 17046741118) (lf 1220629) (lf 1220629)) (lf 101167217803412) (lf 132506252353741) (lf 141303419314385)) (node (node (lf 981871590655615122) (lf 16643981329) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 1558297154291458122) (lf 140203773386943)) (node (node (lf 774711505958748292) (lf 138550679928886) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115691389105) (lf 1612349146718330918) (lf 3457321))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 15906250925) (lf 138553901154406) (lf 15906250925) (lf 15906250925)) (lf 129207314800843) (lf 1135037413930401964)) (node (node (lf 47830836387863) (lf 14227767303) (lf 47830836387863) (lf 47830836387863)) (lf 31339772813337) (lf 1540279456911376406) (lf 1024053)) (node (node (lf 2214846491) (lf 126454038577176) (lf 2214846491) (lf 2214846491)) (lf 139100906021021) (lf 53332690034775) (lf 9482770506747171569856)) (node (node (lf 100616656707747) (lf 116561118134336) (lf 100616656707747) (lf 100616656707747)) (lf 1450199766641705027) (lf 57731273269289) (lf 3391803))) (node (node (node (lf 1417373) (lf 3539327) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 1062963875027697860) (lf 110621361574202983892762670)) (node (node (lf 84628054252196339615170568) (lf 16643981319) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 94300641405253634983526424) (lf 66526426882073) (lf 8121032793)) (node (node (lf 1318945) (lf 126455112319016) (lf 1318945) (lf 1318945)) (lf 35738356211743) (lf 123710025195679) (lf 3227913)) (node (node (lf 101716168335525) (lf 128656283091016) (lf 101716168335525) (lf 101716168335525)) (lf 954875284410613892) (lf 128108608430249) (lf 3342661))) (node (node (node (lf 139273) (lf 14227767301) (lf 139273) (lf 139273)) (lf 97318524526761) (lf 16040714439) (lf 62129856946225)) (node (node (lf 1269787) (lf 13422960712) (lf 1269787) (lf 1269787)) (lf 7084382990303170461848) (lf 123709622493385) (lf 140754468831420)) (node (node (lf 8265006124671624773776) (lf 131953475846196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9371810785588751548590) (lf 12986944728738332016672) (lf 3375385)) (node (node (lf 8560118009301034107016) (lf 123159664394326) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007486173379) (lf 1630362445917274154) (lf 3490135)))) (node (node (node (node (lf 172037) (lf 3441003) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (lf 8560262142083443753096) (lf 62129722662989)) (node (node (lf 117110136283283) (lf 10201653272) (lf 117110136283283) (lf 117110136283283)) (lf 34638441930775) (lf 8855446076609906966672) (lf 9445818464107210014928)) (node (node (lf 1286173) (lf 17046683665) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 14899962058) (lf 141304359002305)) (node (node (lf 1368103) (lf 116560715481146) (lf 1368103) (lf 1368103)) (lf 106115557105825) (lf 15638257831) (lf 3522863))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709976289488486564) (lf 138554169589866) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1053962173398212802) (lf 69826572574827)) (node (node (lf 47832447049751) (lf 14630469639) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023607) (lf 14967054551) (lf 2089209)) (node (node (lf 4228112411) (lf 138548666662936) (lf 4228112411) (lf 4228112411)) (lf 139101174472877) (lf 69825498701911) (lf 3187075)) (node (node (lf 127005338427555) (lf 12885721152) (lf 127005338427555) (lf 127005338427555)) (lf 111063963566275) (lf 66527500738633) (lf 3277117))) (node (node (node (lf 253969) (lf 10200743941) (lf 253969) (lf 253969)) (lf 16040452263) (lf 5302214727) (lf 132507192058063)) (node (node (lf 84122774184073) (lf 17046683655) (lf 84122774184073) (lf 84122774184073)) (lf 136901614297269) (lf 66526426865689) (lf 17249018073)) (node (node (lf 53328528777241) (lf 139649252048936) (lf 53328528777241) (lf 53328528777241)) (lf 69823216705591) (lf 122610245099679) (lf 3260685)) (node (node (lf 128104984289447) (lf 139651399532616) (lf 128104984289447) (lf 128104984289447)) (lf 47833655337027) (lf 136904835670185) (lf 3457353))) (node (node (node (lf 1187977) (lf 14630821978) (lf 1187977) (lf 1187977)) (lf 132504104607917) (lf 53331750412361) (lf 62129454063665)) (node (node (lf 50031738707987) (lf 14362484822) (lf 50031738707987) (lf 50031738707987)) (lf 33539064422427) (lf 119311307448473) (lf 2089087)) (node (node (lf 11208532131) (lf 102266795671606) (lf 11208532131) (lf 11208532131)) (lf 9371806279240076607646) (lf 141302345441441) (lf 3162395)) (node (node (lf 58827831894059) (lf 131955757547606) (lf 58827831894059) (lf 58827831894059)) (lf 8486466157489704943750) (lf 130307900137643) (lf 3490139))))) (node (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 102815948431523) (lf 14630551642) (lf 102815948431523) (lf 102815948431523)) (lf 119310502125765) (lf 129758144315562)) (node (node (lf 1543675923) (lf 15436128358) (lf 1543675923) (lf 1543675923)) (lf 8855301943827497287824) (lf 62128917192777) (lf 13577312604388730732592)) (node (node (lf 102814874558611) (lf 819217) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559963) (lf 136903761928345) (lf 1720444884026638398)) (node (node (lf 55528357437477) (lf 119858981978166) (lf 55528357437477) (lf 55528357437477)) (lf 35737953509409) (lf 9445746397715736690848) (lf 3522847))) (node (node (node (lf 1351813) (lf 3375473) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 16107044964) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12175256455500821782594) (lf 139104127639757)) (node (node (lf 6641530511650192507012) (lf 12214919222) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437260579666835849238) (lf 14497259668) (lf 9445818463007429755056)) (node (node (lf 10537361557) (lf 102264782405656) (lf 10537361557) (lf 10537361557)) (lf 106115557187757) (lf 122060489179290) (lf 141304224686305)) (node (node (lf 56628540153895) (lf 126456320278586) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933595545760) (lf 57731273498697) (lf 3359031))) (node (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154468903) (lf 138555109113976) (lf 3154468903) (lf 3154468903)) (lf 6241787981) (lf 62129856897071)) (node (node (lf 118208171548823) (lf 1106020) (lf 118208171548823) (lf 118208171548823)) (lf 35737953542169) (lf 66526426882133) (lf 2089175)) (node (node (lf 14966595743) (lf 105564391079976) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401632412) (lf 52232909938719) (lf 3449251)) (node (node (lf 1384489) (lf 138551351017536) (lf 1384489) (lf 1384489)) (lf 97926090784102505085681668) (lf 62129453998121) (lf 3440961))) (node (node (node (lf 1302663) (lf 12214255621) (lf 1302663) (lf 1302663)) (lf 62126769446959) (lf 14027448523) (lf 140203773485231)) (node (node (lf 119309428007061) (lf 11275477032) (lf 119309428007061) (lf 119309428007061)) (lf 101716973658265) (lf 123709622509781) (lf 141303956185305)) (node (node (lf 123705863954585) (lf 116560312827956) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405487) (lf 9371954918371161194654) (lf 3244303)) (node (node (lf 128105521225897) (lf 126458065109076) (lf 128105521225897) (lf 128105521225897)) (lf 56630687948871) (lf 1117024664621220008) (lf 3342667)))) (node (node (node (node (lf 1597575) (lf 3424613) (lf 1597575) (lf 1597575)) (node (lf 129204361715875) (lf 136354072559706) (lf 129204361715875) (lf 129204361715875)) (lf 128107668906181) (lf 68727060930667)) (node (node (lf 10403094675) (lf 16644087928) (lf 10403094675) (lf 10403094675)) (lf 103915996881045) (lf 123709085573321) (lf 141303419347177)) (node (node (lf 120409073901723) (lf 15704662122) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637210) (lf 52233044189259) (lf 17249067231)) (node (node (lf 99517145063587) (lf 128655075131446) (lf 99517145063587) (lf 99517145063587)) (lf 11806208975238511067168) (lf 13134568226422339960868) (lf 3309863))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 15906218155) (lf 128658296356966) (lf 15906218155) (lf 15906218155)) (lf 129206375243971) (lf 1135039063399416012)) (node (node (lf 30238247673875) (lf 12886007872) (lf 30238247673875) (lf 30238247673875)) (lf 855785096552431766) (lf 1761367) (lf 991285)) (node (node (lf 12684861589) (lf 117657945423896) (lf 12684861589) (lf 12684861589)) (lf 103916399665309) (lf 53332555816989) (lf 141303956250817)) (node (node (lf 56628540203047) (lf 138550948364346) (lf 56628540203047) (lf 56628540203047)) (lf 1597507) (lf 62129454243881) (lf 3506487))) (node (node (node (lf 368657) (lf 3441023) (lf 368657) (lf 368657)) (lf 91277957943850287122169894) (lf 14027432133) (lf 69826438324271)) (node (node (lf 31338296188951) (lf 15704580202) (lf 31338296188951) (lf 31338296188951)) (lf 66524816023593) (lf 53332287348761) (lf 1761463)) (node (node (lf 12819095703) (lf 119858042454056) (lf 12819095703) (lf 12819095703)) (lf 35738356244527) (lf 123710025195735) (lf 3383707)) (node (node (lf 89464347826477860678582280) (lf 123158724870216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 117111747322053) (lf 132506789404841) (lf 3547567))) (node (node (node (lf 1695903) (lf 12885426181) (lf 1695903) (lf 1695903)) (lf 91880723694654925561987088) (lf 14966972619) (lf 9372026984762097385646)) (node (node (lf 7969822186296669536392) (lf 12482723857) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184553) (lf 123709622509769) (lf 2072701)) (node (node (lf 123708011454617) (lf 12080414772) (lf 123708011454617) (lf 123708011454617)) (lf 105015911309471) (lf 53332555800657) (lf 3424531)) (node (node (lf 8560081976655523119240) (lf 138552693194836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007083520195) (lf 61030076604459) (lf 3408215)))) (node (node (node (node (lf 873787397950718084) (lf 3506535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1053937981860438178) (lf 126458870415456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560226109437932765320) (lf 59930565189709)) (node (node (lf 83418980840616371656237060) (lf 1105937) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 103366241058964) (lf 132506252353737) (lf 141303419314353)) (node (node (lf 981886983952629915) (lf 16644186232) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738222026805) (lf 1558297154291458074) (lf 141304359002361)) (node (node (lf 810740302977712260) (lf 139650191573046) (lf 810740302977712260) (lf 810740302977712260)) (lf 141300197744825) (lf 1612345848116068390) (lf 3162411))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 12684992677) (lf 139653412798566) (lf 12684992677) (lf 12684992677)) (lf 129207314768067) (lf 1135039063399170220)) (node (node (lf 47832447000599) (lf 14228185172) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136309) (lf 12617996333166656798742) (lf 827477)) (node (node (lf 2214846487) (lf 128653061865496) (lf 2214846487) (lf 2214846487)) (lf 106115557138605) (lf 69825498701915) (lf 9482770506746634698944)) (node (node (lf 127004935774371) (lf 117660629778496) (lf 127004935774371) (lf 127004935774371)) (lf 13356277955) (lf 66528037642341) (lf 3440955))) (node (node (node (lf 1679517) (lf 1105925) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 1695823) (lf 132507192090855)) (node (node (lf 84628054252200188107210760) (lf 16644104312) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288719541) (lf 53332287332425) (lf 8120901689)) (node (node (lf 35736342749209) (lf 131952670539816) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956087) (lf 123710025162959) (lf 3178765)) (node (node (lf 92919941079177) (lf 131954818023496) (lf 92919941079177) (lf 92919941079177)) (lf 954875284611965060) (lf 136905372803273) (lf 3162439))) (node (node (node (lf 270353) (lf 14228168788) (lf 270353) (lf 270353)) (lf 106114751783081) (lf 16040845519) (lf 62129856913489)) (node (node (lf 50029859676187) (lf 14227767313) (lf 50029859676187) (lf 50029859676187)) (lf 9150449853405433594024) (lf 136904298930389) (lf 17181941948)) (node (node (lf 8265006124671624741008) (lf 136351522422836) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9371810785588751548574) (lf 12986944727638820388896) (lf 3424537)) (node (node (lf 1400875) (lf 14362116182) (lf 1400875) (lf 1400875)) (lf 127008023044291) (lf 1630363545428901930) (lf 3539287)))) (node (node (node (node (lf 303109) (lf 3457387) (lf 303109) (lf 303109)) (node (lf 3288703019) (lf 138553498501216) (lf 3288703019) (lf 3288703019)) (lf 1663051) (lf 62129722662957)) (node (node (lf 99516339658901) (lf 11275395112) (lf 99516339658901) (lf 99516339658901)) (lf 34638307581975) (lf 8855446076609906933904) (lf 9445818464107210014896)) (node (node (lf 6241361947) (lf 17046839422) (lf 6241361947) (lf 6241361947)) (lf 68723839311925) (lf 122060489179290) (lf 141304358969585)) (node (node (lf 30239321546787) (lf 117660227125306) (lf 30239321546787) (lf 30239321546787)) (lf 141300197728433) (lf 1071984270166769830) (lf 3211569))) (node (node (node (lf 79790579942186610048679940) (lf 3506553) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719403) (lf 139653681234026) (lf 3288719403) (lf 3288719403)) (lf 1679437) (lf 62129856929871)) (node (node (lf 84022336846697872777953286) (lf 14630838362) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339772715033) (lf 999917878962077846) (lf 2040039)) (node (node (lf 86441664369572614550798358) (lf 139648178307096) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472861) (lf 53332690001951) (lf 3195139)) (node (node (lf 8486285992611741450374) (lf 126456722931776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1613893) (lf 66527500738601) (lf 3309885))) (node (node (node (lf 385041) (lf 10201636888) (lf 385041) (lf 385041)) (lf 16040583343) (lf 6375989323) (lf 132507192058031)) (node (node (lf 101715094462613) (lf 17046757502) (lf 101715094462613) (lf 101715094462613)) (lf 106115288719529) (lf 66526963769417) (lf 17249018041)) (node (node (lf 53330676293661) (lf 100067638165556) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705583) (lf 140202699612367) (lf 3293453)) (node (node (lf 128104447402121) (lf 117661971955796) (lf 128104447402121) (lf 128104447402121)) (lf 47834058006599) (lf 1117024664621465800) (lf 3490121))) (node (node (node (lf 1319057) (lf 15033475168) (lf 1319057) (lf 1319057)) (lf 132504104607913) (lf 62128917192783) (lf 13577312605488510992464)) (node (node (lf 10404224882845128286226) (lf 14630469649) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1414164371881812010) (lf 136903762026649) (lf 69826438225983)) (node (node (lf 11476967587) (lf 105565330604086) (lf 11476967587) (lf 11476967587)) (lf 1581121) (lf 1153045214564909264) (lf 3195163)) (node (node (lf 58827831861283) (lf 136353804124246) (lf 58827831861283) (lf 58827831861283)) (lf 1646665) (lf 131407411765419) (lf 3342685))))) (node (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 129204227498147) (lf 126458467762266) (lf 129204227498147) (lf 129204227498147)) (lf 128106595147973) (lf 130857655943338)) (node (node (lf 1812127763) (lf 15704563818) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 101553310987325458780586000) (lf 141303419363565)) (node (node (lf 120407060603027) (lf 1187940) (lf 120407060603027) (lf 120407060603027)) (lf 103916399583387) (lf 8265118743802991411352) (lf 1720444884026638398)) (node (node (lf 55528894308389) (lf 123157516910646) (lf 55528894308389) (lf 55528894308389)) (lf 11806208975238779568176) (lf 1153045214162190496) (lf 3277089))) (node (node (node (lf 1613957) (lf 3408241) (lf 1613957) (lf 1613957)) (node (lf 11879686315) (lf 16643981412) (lf 11879686315) (lf 11879686315)) (lf 12175328513094859710530) (lf 139104127639725)) (node (node (lf 7822122132367603810436) (lf 12482723847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1396149973036613654) (lf 118761551593620) (lf 1024121)) (node (node (lf 12684861595) (lf 105563317338136) (lf 12684861595) (lf 12684861595)) (lf 106115557187741) (lf 53332555817045) (lf 141304224686273)) (node (node (lf 30239724199971) (lf 128655343566906) (lf 30239724199971) (lf 30239724199971)) (lf 9445602264933595480224) (lf 57731273498665) (lf 3408183))) (node (node (node (lf 7379382255801213173892) (lf 3359103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228243495) (lf 139654620758136) (lf 4228243495) (lf 4228243495)) (lf 14027432139) (lf 69826572574767)) (node (node (lf 6715326495144419672198) (lf 15435874311) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023605) (lf 48934106603545) (lf 2089143)) (node (node (lf 10671579287) (lf 109962437656616) (lf 10671579287) (lf 10671579287)) (lf 9298023808193998979228) (lf 69825364451359) (lf 3482023)) (node (node (lf 22542605918217) (lf 139650862661696) (lf 22542605918217) (lf 22542605918217)) (lf 112713432342723) (lf 66527500509225) (lf 3473729))) (node (node (node (lf 1433735) (lf 12214902838) (lf 1433735) (lf 1433735)) (lf 35737416605737) (lf 14966989007) (lf 9372026984762366017742)) (node (node (lf 101715631349897) (lf 12080783412) (lf 101715631349897) (lf 101715631349897)) (lf 136901614280873) (lf 119311441764553) (lf 141303956185273)) (node (node (lf 123708011454623) (lf 117659824472116) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405471) (lf 9371954918370892693662) (lf 3260687)) (node (node (lf 128104984289417) (lf 128657088397396) (lf 128104984289417) (lf 128104984289417)) (lf 98530627489893313900199942) (lf 1925227) (lf 3178833)))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 129205167055019) (lf 138553095848026) (lf 129205167055019) (lf 129205167055019)) (lf 128106595131529) (lf 62129722712141)) (node (node (lf 10403111059) (lf 16912523388) (lf 10403111059) (lf 10403111059)) (lf 103366442524836) (lf 123709085556937) (lf 141303419347153)) (node (node (lf 120409073868947) (lf 16107044881) (lf 120409073868947) (lf 120409073868947)) (lf 103366643761306) (lf 51133398212635) (lf 141304358756543)) (node (node (lf 99517413499043) (lf 131953610063926) (lf 99517413499043) (lf 99517413499043)) (lf 11806208974138999439392) (lf 1892455) (lf 3375401))) (node (node (node (lf 581639) (lf 3506545) (lf 581639) (lf 581639)) (node (lf 11879686309) (lf 131956831289446) (lf 11879686309) (lf 11879686309)) (lf 129207314784459) (lf 1135039063399415980)) (node (node (lf 47830433718291) (lf 13422362631) (lf 47830433718291) (lf 47830433718291)) (lf 1515577) (lf 1540282755513507910) (lf 1024101)) (node (node (lf 846764701413228692) (lf 123155503644696) (lf 846764701413228692) (lf 846764701413228692)) (lf 139100906021045) (lf 105181121517887267174711324) (lf 141303956119745)) (node (node (lf 88858040197222780681601030) (lf 139650460008506) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5033730115) (lf 66527500755017) (lf 3522871))) (node (node (node (lf 630801) (lf 3473791) (lf 630801) (lf 630801)) (lf 11879702699) (lf 15906513101) (lf 69826438291535)) (node (node (lf 48932092846103) (lf 16107044871) (lf 48932092846103) (lf 48932092846103)) (lf 66524816023577) (lf 66526426882121) (lf 1144050660230742198)) (node (node (lf 14966579351) (lf 123156577386536) (lf 14966579351) (lf 14966579351)) (lf 35738356244511) (lf 123710025195727) (lf 3178761)) (node (node (lf 89464347826477860678565896) (lf 13422592072) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 918844288368394372) (lf 136904835915977) (lf 3424579))) (node (node (node (lf 1695919) (lf 12885991488) (lf 1695919) (lf 1695919)) (lf 91882494582086001678942224) (lf 16040714443) (lf 9372022478413690945710)) (node (node (lf 7969822190145161576584) (lf 12885426193) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184537) (lf 136904298930391) (lf 141304224653501)) (node (node (lf 7084274890716363292816) (lf 126455917625396) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551866543) (lf 12986944728738600517712) (lf 3227925)) (node (node (lf 8560118005452542083208) (lf 139652204838996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393167559) (lf 1630363545496281162) (lf 3424599)))) (node (node (node (node (lf 1089541) (lf 3539303) (lf 1089541) (lf 1089541)) (node (lf 1053944579064430763) (lf 128657893703776) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8560262138234951729288) (lf 59930565189677)) (node (node (lf 99516071190675) (lf 1187975) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163456660) (lf 8265082710607389065360) (lf 132506789224625)) (node (node (lf 981886983818403986) (lf 16912449553) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026797) (lf 12765570287955624935450) (lf 141304359002353)) (node (node (lf 810742502000967812) (lf 105565599039546) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115691323553) (lf 1612349146650951718) (lf 3260715))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 15906218149) (lf 131957099724906) (lf 15906218149) (lf 15906218149)) (lf 1053955576194228418) (lf 1957999)) (node (node (lf 47830836371475) (lf 14362001415) (lf 47830836371475) (lf 47830836371475)) (lf 35737953558569) (lf 1540282755446259734) (lf 827445)) (node (node (lf 4228128799) (lf 131951596797976) (lf 4228128799) (lf 4228128799)) (lf 106115557138589) (lf 53332690034719) (lf 9482770504547611443392)) (node (node (lf 100617059377319) (lf 119859653066816) (lf 100617059377319) (lf 100617059377319)) (lf 13624713411) (lf 62129454227529) (lf 3506491))) (node (node (node (lf 1679533) (lf 1089553) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 5436465227) (lf 132507192090831)) (node (node (lf 84628054252200188107194376) (lf 16912449543) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101717107974313) (lf 66526963769429) (lf 1693419987324829752)) (node (node (lf 53330676293663) (lf 136350717116456) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956079) (lf 122610245099727) (lf 3195149)) (node (node (lf 128104447402149) (lf 136352864600136) (lf 128104447402149) (lf 128104447402149)) (lf 1630279) (lf 136905372803241) (lf 3211591))) (node (node (node (lf 401425) (lf 14362001413) (lf 401425) (lf 401425)) (lf 106114751766697) (lf 8781650092566125297862) (lf 62129856716849)) (node (node (lf 50031738724379) (lf 14228267092) (lf 50031738724379) (lf 50031738724379)) (lf 9150449853405433495704) (lf 123709622493337) (lf 16980476092)) (node (node (lf 1335331) (lf 138550545711156) (lf 1335331) (lf 1335331)) (lf 9371810785588751483038) (lf 141302345490649) (lf 3490073)) (node (node (lf 32438613270563) (lf 126458199326806) (lf 32438613270563) (lf 32438613270563)) (lf 7896134315035445444742) (lf 131407546245323) (lf 3391835)))) (node (node (node (node (lf 565253) (lf 3539307) (lf 565253) (lf 565253)) (node (lf 4094009387) (lf 139653010145376) (lf 4094009387) (lf 4094009387)) (lf 58829979623499) (lf 139104396091627)) (node (node (lf 117108525703317) (lf 12080021511) (lf 117108525703317) (lf 117108525703317)) (lf 1396149973103861798) (lf 1744981) (lf 8892402629997261095088)) (node (node (lf 6241394717) (lf 92369177608216) (lf 6241394717) (lf 6241394717)) (lf 95509714816837451367415836) (lf 14899962010) (lf 141304224751857)) (node (node (lf 56627600613411) (lf 119859250413626) (lf 56627600613411) (lf 56627600613411)) (lf 141300197728417) (lf 1908841) (lf 3244337))) (node (node (node (lf 79791760533807327459983364) (lf 3539321) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 136355548954736) (lf 3288719399) (lf 3288719399)) (lf 5436448843) (lf 62129856929839)) (node (node (lf 87421443301523) (lf 15033171975) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136297) (lf 1777753) (lf 2040023)) (node (node (lf 10805829787) (lf 98967321215016) (lf 10805829787) (lf 10805829787)) (lf 139100905971885) (lf 69825498701903) (lf 3219847)) (node (node (lf 8486322021408760414342) (lf 128655746220096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 55530236715075) (lf 57731139051561) (lf 3350935))) (node (node (node (lf 647185) (lf 11275378728) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 7449731147) (lf 140203773485287)) (node (node (lf 119307280507029) (lf 10200743953) (lf 119307280507029) (lf 119307280507029)) (lf 106115288703145) (lf 53332287234073) (lf 16712016089)) (node (node (lf 53330676293657) (lf 102266661453876) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705567) (lf 140202699612319) (lf 3326221)) (node (node (lf 128104984289445) (lf 119860995244116) (lf 128104984289445) (lf 128104984289445)) (lf 56630151028807) (lf 1117024664621465768) (lf 3162443))) (node (node (node (lf 1450129) (lf 819205) (lf 1450129) (lf 1450129)) (lf 7084346957107568115856) (lf 53331750395977) (lf 13577312605488510992432)) (node (node (lf 10404368998033204142098) (lf 14630920282) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1414164371881811994) (lf 136904298930377) (lf 210015244632158)) (node (node (lf 11476983971) (lf 109963377180726) (lf 11476983971) (lf 11476983971)) (lf 35738356162593) (lf 1013431976446263456) (lf 3244315)) (node (node (lf 10994520702001000833058) (lf 138552827412566) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 99135754527527676485877828) (lf 130857723322570) (lf 3318163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x292e35486ab13c5 0x27ac4fe84c11435 0x135c26289f2949b 0x277426589e0898b) (w 0x284a262ca4d098a 0x28ba26bc9f50996 0x2892526c5a30b6a 0x29365268a210b52)) (q (w 0x289c51885a1147d 0xaec4b04a4f949a 0xb1c4ae4a51856a 0xabc1478a5112fa) (w 0x132c26789cc858f 0x27cc26e89ca94a3 0xb344a04a5194a2 0x262252ac97d14a7))) (q (q (w 0x296615d8a578d52 0x129a52dc6a91375 0x1aa45094a5d8142 0x29861db85fe94bf) (w 0x1d8a531c76300c1 0x4030873d1086 0x29960d581ad0e7b 0x1c02533c4310775)) (q (w 0xc8c1864a6986b6 0x29b62ae851a94d7 0x189402c4a6f8866 0x203c2c84a718c4e) (w 0x29d642487a494e7 0x21043aa4a779066 0x29e600080510e72 0x164a39cc7390001)))) (q (q (q (w 0x1cfc3ab4a7b8c72 0x1d5e3b1873f80a2 0x1623b1c2590301 0x180430382390896) (w 0x29fe1998a7094fb 0xa82540c1a5053d 0xf5c23b4a83816a 0x2a16087851e88ef)) (q (w 0x2a1e18681510a3d 0x1eac544c82d1025 0x2ec05c8a649517 0x2a3e22586f0951b) (w 0x72c40788490f1d 0x1e3e22585228397 0x2a46225822d00b1 0x181a549c60b0be1))) (q (q (w 0x21043e84a958422 0x8f40ff4a978fbe 0x1e04410879683ff 0x2a6619c83aa8f2f) (w 0x218643086b710fd 0x21fa54dc6c11115 0x219454d8a9d8d52 0x2a7e41c884c9537)) (q (w 0x1d243ee4aa18fde 0x1f7638d86f08e93 0x2a8e3a688330dad 0x1e2a552c6bf1115) (w 0x2124423478b9062 0x1c04554c833154f 0x2a92555c6410dae 0x16243bc877153a))))) (q (q (q (q (w 0x2d454d433b8676 0x14d4381487790ee 0x2a7629887029537 0x21fa3d1caa70f45) (w 0x1bfa552c8730d6a 0x128a556c74d108e 0x1d1c3c94aaf8796 0x1e4e197830c8e8f)) (q (w 0x2ac63a688470e05 0x2ace25784610dfd 0x1df255ac3290619 0xd5414f477d9086) (w 0x1c0c2318700956f 0x20dc41c87c488c7 0x1dee420877a9573 0x1f0255dc745106d))) (q (q (w 0x2afe3d28abd9092 0xa7a560c3cd0945 0x2b0e42687450f52 0x1c02562c6490b2d) (w 0x20243bb4a9f953e 0x2b1e31580588eef 0x2012405c8451015 0x9640384ac98e8a)) (q (w 0x2b3655388009597 0x12ba567c53b0e05 0x16842c94ad187c2 0x19042c84ad38c82) (w 0x2b1e3148ac695ab 0x1bfa3c8c8390f21 0xce437a4ad78c9e 0x2b6e242857295b3)))) (q (q (q (w 0x1d0e03087430ed5 0x1623b5c323051d 0xf842c84add8c52 0xd0419f8adc95bf) (w 0x2b8605084a495bb 0x2a92571c8490fd5 0x13f45524ae595c2 0x1fbe41c87ee954b)) (q (w 0x2b3c573caa1095d 0x2b92574c3e10a76 0x2a9643b885b154a 0x14ec572c3550e05) (w 0x222c552886095d7 0x1d343f584ae90c3 0x2bb61aa8700954b 0x1f6a577c35b159d))) (q (q (w 0x6c40f747db905a 0x2bce12d81f095e3 0x3ba57ac3390521 0x251a57bc2eb02da) (w 0x254a57cc5a50b4e 0x2be657c89d10b7e 0x2bee4ea85bf12a9 0x18a402c833d0de9)) (q (w 0x289257ec6f10c56 0x16fc5154afb95f6 0x16844fb4aff93b6 0x16dc4a84b0193ea) (w 0x16e44e745c58b8a 0x171657d85c5128e 0x2bf219dc33d0675 0x11241e94afb8e4e)))))) (q (q (q (q (q (w 0x21043ef4afd876e 0x1c161a887048fbf 0x3ec211841f14f1 0x7f428a851301ee) (w 0x1cec39c4b0383f2 0x1cee3aa80508e73 0x20943aac84914e5 0x2d41514a738cfa)) (q (w 0x1d5e3ab8060960b 0x1ea2583c84d0e01 0xd54584c29f153e 0x1e9442487729617) (w 0x23da586c0d50f4b 0x29dc1504b0f8d6a 0x2c461a582a094ef 0x1aa448a4b13816a))) (q (q (w 0x2c5e3248592962b 0x19f258cc4850d09 0x1abc48c4b1b890a 0x2c7e29d86fe963b) (w 0xf84590c6490b21 0x1d2e3a587ca9647 0x1bc23e5c8530712 0xd4454d4b258e2e)) (q (w 0x2ca638f8b14964f 0x1bfa595c3130ded 0x14cc2b74b2d8c76 0x2cc6135867e965f) (w 0x241a599c0b50961 0x15c259ac8f70d6a 0x12c43f5874d1002 0x20da3a6c0b502be)))) (q (q (q (w 0x1aa448348379592 0x1fcc40487ac9593 0x2ce641c8810966f 0x20e43d44b3b909a) (w 0x2b9259ec84d0f53 0x164a561c3551586 0x213437f4b3f834a 0x1bfa3a2c8110e8a)) (q (w 0x17243514b418c82 0x2d0e040807f0e3e 0xbda564cac91229 0x15ba17ac2f50142) (w 0x16425a2c48509ba 0x1abc4834b478c72 0x2840784b499232 0x2d3633685fe9697))) (q (q (w 0x211c424c8491049 0x20025a8c67d169f 0x13f45a54b5395c6 0x2d2e03e807b05d2) (w 0x1b5a403c809100d 0x2cf41504837906e 0x15c25aac35b0e06 0x204c2c84b57959a)) (q (w 0x12bc3f88813905a 0x211a5adc3e116b3 0x1d9403048479546 0xa84546829e8ecb) (w 0x1f41718a989547 0x2cdc1504a9980fe 0xae4599835516bb 0x2b9c37f4b5f816a))))) (q (q (q (q (w 0x2cd25b0c64107c2 0xd443804b3589ea 0xf8424283fe96c7 0x20aa5b2c5ab0992) (w 0x2d44596482b905a 0x1b5a5b4c63b16cf 0x2d2c4734b6b89c6 0x2b5459d87029697)) (q (w 0x1aec48e4b6d8b42 0x1a8430f890c923b 0x20403f86370c92 0x106c1e483fa921b) (w 0x1ec44b80630832 0x2a243f840638102 0x1ebe3e687ae96df 0x1dd2409c813109d))) (q (q (w 0x214437f47759072 0x20325b8c7f31012 0x9ac342480d9072 0x18e2ea806296e7) (w 0x2a663918a9911cd 0x2dd64b686b913c5 0x2dde01180270951 0x2b764408add12d9)) (q (w 0x2de6011812d158d 0x1d825bdc3b7086d 0x49c29147619082 0x1aec36289fc96fb) (w 0x2e0646a807096ff 0x2e0e35c86b713c5 0x129a5c2c2310685 0x2b2a5c3c023004e)))) (q (q (q (w 0xd2c14f4acb806a 0x125a5c5c2b71713 0x5441bb4b8d889e 0x15402b8342971f) (w 0x15cc22c84ae9723 0x2a7c40845398a72 0x2e4e4098700953f 0x2e5605a84d10965)) (q (w 0x1c0a5cbcb5114d1 0x2af43f54b998a96 0xae40af8b330712 0xdd403583728fd7) (w 0x2d45ae8b9486e7 0x49c547805886eb 0x2af628f851b0472 0x14c3184b5d8dea))) (q (q (w 0xd444be4b9b80aa 0x2e7e5348701173b 0x2cc25d0c35b05fd 0x20442c94ba38b72) (w 0x21043ea48119072 0x18b402b862e8fab 0xc2c0938a7c8c5b 0x1aa44f1462f8622)) (q (w 0x19042d08810974b 0x21244074811909a 0x27aa424c67d101f 0x48c0b84ba5974a) (w 0xc8c1d24ba7827e 0x2eae32486fe9753 0x2cca0d5c1ab0b25 0x2d44954bad9542))))))) (q (q (q (q (q (q (w 0x10c28280ee975f 0x2ece5a7867e9763 0x10620bfc17f0615 0x279a5dac47907ae) (w 0x14143754bb78c16 0x2cdc25a4bb98bb6 0x2eee05a82b30546 0x2ef64f686af13c5)) (q (w 0x2efe2428b51163d 0x1d725e0c543095d 0xa7a3aec0510ffe 0x852124c24b0492) (w 0x1d840304bc3845a 0x2f16104830a8ec3 0x2f1e310862300b1 0x97a5e4c14b0619))) (q (q (w 0x48c1d24bcb8406 0x20664228818979b 0x3c25e7c5fb0a45 0x20b440e4bd18086) (w 0x2f4e1598a82903b 0x198621986610bfd 0x1bd25eacb4f0e01 0x18ec5834bd78652)) (q (w 0x2f6602180ee960f 0xb160af82c50711 0xa0a5edc5051255 0x64410a4bdd844e) (w 0x9c57e4bdf831a 0x2dee2248b7a95fb 0x6525d3c07d174d 0x940c94195804a)))) (q (q (q (w 0x65e01281968327 0xf3a1eac02707a9 0x9c1e943cf804e 0x6f601a81bc87a7) (w 0x6fa0e1c0350385 0x1f40b941bf806a 0x666012819882e7 0x322141c07f0505)) (q (w 0xd40e040c98066 0x31e01980c68383 0x7fa0b8c07d02e1 0xc402341ff843a) (w 0x1160188044808f 0x5ba0bac07d02e9 0x1fc142416f80fa 0x9fe03f827e850b))) (q (q (w 0x2a2140c07f0501 0x8c05340a98046 0x29601180a4814f 0x126a24cc0810931) (w 0x20424b449b8102 0x1260188048892f 0xfe2013c02707a1 0xdc1fb43d1806e)) (q (w 0xfe601b83fa87ef 0x2e321fdc0810939 0x1fc5ee449d8102 0x2f76171876a971b) (w 0x1222020c0190081 0x6c04a448980f2 0xf600c803c812b 0x121a01fc019007d))))) (q (q (q (q (w 0x7c1e2448780f2 0xf9e01783e6878b 0x2f20d7c02d035d 0x740c440bd8056) (w 0x9b603b826c8313 0x9c20b0c07502c1 0x1dc137427180ee 0x2ec61788bb084df)) (q (w 0x18a5dcc2f11771 0xb4532406389f2 0x2a360158a8c94cb 0x142000c7410001) (w 0x1d6402847418eb6 0x1463af80508eb3 0x1823adc76700c1 0x1db404440618ed2))) (q (q (w 0x1d7e3c1813c8113 0x89209ec7850279 0x1e6c12642258f32 0xece3e783b2849b) (w 0x1fca112c82d0449 0x20243fd47679012 0x1d7e404875e8ed3 0x1ee23b6c7cd0ef1)) (q (w 0x1f3409e47798f9a 0x9363e6824c827b 0x1fda3c1c8450f65 0x20e40444785908a) (w 0xece41c83b28113 0x1e523b8c8410ee1 0x210c3f047959082 0x1d4e41887528f33)))) (q (q (q (w 0x1e223b7c8310edd 0x20c400047899062 0x1d0641087408003 0x1f8a3adc8210eb5) (w 0x1ffc030479b8ffe 0x1463df805080c3 0x52019c0330029 0x215400a406980d2)) (q (w 0xc601880148f67 0x5201ac0350029 0x19400a4037806e 0x19e033801480cb) (w 0x523dcc8950029 0x22f400a47bf912e 0x1f3e45480148f9b 0x523f0c89d0029))) (q (q (w 0x232400a47e3918a 0x1fde44d80148fe7 0x523fdc8a10029 0x233400a47ff9162) (w 0x208646e80149013 0x52416c8d50029 0x236400a48319182 0x210645280149073)) (q (w 0x52421c8ad0029 0x22e400a4845916a 0x56468801490ab 0x1c2004c00900e1) (w 0x34038400b8016 0x1060148040801b 0xfa01ec0290079 0x1cc020403f8052)))))) (q (q (q (q (q (w 0xf6039803c8083 0x11a01fc073007d 0x8402240478042 0x1260108048808b) (w 0x1eca038c24f1719 0x840184017802e 0xc642b87b88043 0x2ad2039c8590f7d)) (q (w 0x21ec3e647b386c6 0x1efe43587ce8f73 0x1f8a3e6c85f0fc1 0x22143f947cf9102) (w 0x1f8e42e87f68fc3 0x1ffa3f9c8630ff5 0x221c40447f790e2 0x1ffe44988208ff7))) (q (q (w 0x20c2404c88d1059 0x223c41c482190fa 0x20c64338840905b 0x211241cc86f1085) (w 0x21e442a484190ea 0x5644480149087 0x2aaa422c5a115a9 0x2afc1c345a98b52)) (q (w 0xd2c15b81a5053e 0x17fc116860690ab 0x216621a83ba90af 0x21761a582b7070d) (w 0x10d421783cf0945 0xa4411a819290bf 0x21ae04d88678526 0x21be2ff88570c69)))) (q (q (q (w 0x25d2438c0550221 0x21e64b589670996 0x286c4fe84cd1271 0x21ae007886a90f7) (w 0x21f61db83cb10dd 0x221641084cb1085 0x221e26584e11259 0x221c4f984d3125d)) (q (w 0x284c2708930910f 0x183430c8a229113 0xb2c15b89228c1b 0x250415c891e8c33) (w 0x1ec02446198c32 0x16e42e18a268093 0x223e0a780c8911b 0x275a43dc88710f5))) (q (q (w 0x221e50d893909be 0x13864e684e11251 0x138426e84e3125d 0x1942b344e1910e) (w 0x1b42b0488780d2 0x1ac2b345618aca 0x1c0a2b2c4750cda 0x184c512489386b6)) (q (w 0x25ea306c60d146e 0x44244ac99715ca 0x18e42f748978296 0x263c596898c9137) (w 0x224c5ce489d9126 0xd6c4be48a18e06 0x228444a48a586a2 0x22a623383fa912b))))) (q (q (q (q (w 0x22b6238846d0775 0x11b430388570425 0x2f1c2ff48b180de 0x95c12d8180916b) (w 0x5c60a2817084b7 0x22e616082bf123d 0x22e44a082d11245 0x22f605a84b49173)) (q (w 0x230605183370521 0x1026204840d0d3d 0x2316241847d0ead 0x2702464c2110c5d) (w 0x1062466c9450b72 0x2842468c46708e2 0x235650f8a010a66 0x236629a853b13e1))) (q (q (w 0x2364501854313e5 0x1df453148d591aa 0x25a429989668efb 0x5843a0878691b3) (w 0x27c622886f091bb 0x29c2501ca8f0776 0x2aae37886f5067a 0x3f2112c6170449)) (q (w 0x9ac42a40fd8efa 0x2400587b88efb 0x281242ac8ff001a 0x23fe50989f50a66) (w 0x2ad603c80750ae5 0x29e256ac4850801 0x7e41124a7981f6 0x6160c2831704ce)))) (q (q (q (w 0x8961af835d0ead 0x1baa133c35b0541 0xb0c1c34b8d85de 0x1d2c4294b9d84d6) (w 0x130426489c897c3 0x278426189cc97c7 0x12144e94be397c6 0x69458b4be5946e)) (q (w 0x2fa6135838697cf 0x11fe294847f0add 0x1cf25f5c4eb0945 0x273a5f6c1a3033e) (w 0x1d5a5f7c5bd0b8e 0x2da2484c909118e 0x28625b4c60b090a 0x214a5f8ca150c82))) (q (q (w 0x18ec5344bf38ef2 0x1641db8b7c97eb 0x12a427c8451079e 0x2df611c8b77094a) (w 0x148c5fbc08d112d 0x2df40968059151e 0x1bc411c8b7716ba 0x2fcc17f4b5d8dea)) (q (w 0x2df62368b7a96ef 0x2af637a8abd0de1 0x14be02887fd0a5d 0x11442918bf70951) (w 0x1ff619e833b151e 0x186e30d84830cf9 0x2fde00680090069 0x26ea5fcc2070c01)))))))) (q (q (q (q (q (q (q (w 0x18ec4e04bfb86a2 0x18ec5114bfd937e 0x1e5c1004bff944a 0x19044de420181fe) (w 0x300655d87b48f2f 0x300e4e3834b1329 0x301650c863b142d 0x12c2603c649142d)) (q (w 0x19044b74c098a76 0x1ff455e4c0b92e6 0x2b5a3fec6f10dea 0x2aca606c54915ce) (w 0x21c2584ab38a92 0x6443b80d2981f 0x11ec2b9401b8036 0x30463248a3088f7))) (q (q (w 0x2022042c0850961 0x2c3e64c138016 0x3400587f2982b 0xe22473c8e70012) (w 0x306618d8c1782be 0x298a60dc447092d 0x10021afc35f06ba 0x2b544574c1d807a)) (q (w 0x292014c02f0052 0x15c256ac125011a 0x1e1a222c573088a 0x148a0b0c1610eb6) (w 0x16d44a8475b8296 0x307e56a85228f0f 0x308628a84430a31 0x19f2611c0f70a29)))) (q (q (q (w 0xb12612c4810c1e 0x308a162c351062a 0x1d6c28d4c238a5a 0x309e1a887028eb7) (w 0x262a18ac3151739 0x1f625cec6bd0d82 0x1e44624c2995c6 0xf7c4098ad6918b)) (q (w 0x112429143df8c9e 0x2b5e27584a49027 0x12ba615c4e70945 0x30a41ff4c2d87b6) (w 0x30c63a98758985f 0xf3a60bc351182d 0x30d61db8c338892 0xe3261bc19f0b25))) (q (q (w 0x270a61cc2cb02be 0x161a164c2c90586 0x1c0203ec07d0102 0x1dc3414c3b8c8e) (w 0x19045164c3d80f2 0x2b7a61fc6ff165a 0x8e41a14c419672 0x311623284989887)) (q (w 0x1bd2623c76d0fe9 0x9ec3504c498e4a 0x124e249858684f7 0x27f2625c54313e9) (w 0xca626c4e309a2 0xa8a627c00b001a 0x31a123c2a1048e 0x2441040c7828e))))) (q (q (q (q (w 0xf12628c9030016 0x4b425243c58882 0x31560a2816e98a7 0x113c2be85870732) (w 0x1bd411c8c5300b2 0x217c29143998de2 0x1d82629c4a515aa 0x91e150824706a6)) (q (w 0xc3418782551785 0x2f0e09f857e86a7 0xc4218dc31b0ef9 0xd1a62bc30d0456) (w 0x316618683110456 0x28aa62dc6b31491 0x12542c34c5d8d6e 0x31861da83f898bf))) (q (q (w 0x148a631c4950831 0x114402c4c658212 0x319e37883310666 0x162634cb5d0dea) (w 0x106a635c33f0682 0xdfc1524c6d8baa 0x1db43d781cd01aa 0x2e543f887f50e8e)) (q (w 0x2d41f085b30076 0x2dbc2ca437f834a 0x18ca638c4b318df 0xa42319c05500a6) (w 0x31d61748c738142 0x225263bc4e50949 0x1ad44404c798a76 0x5140b9487590ea)))) (q (q (q (w 0x31f6236852298f7 0x220263fc1530ae1 0x187c2ff4c818d6e 0x32161f08b469907) (w 0x34a42ec26b10b9 0x20ac58c4c47988e 0x32263548808990f 0x1fca645c6ab1011)) (q (w 0x1ca437a4c8d8d5a 0x160c2808c44991f 0x20b2622c16d0b02 0xce414a4c918d5e) (w 0x325605d84b09927 0x109264bc7af0545 0x1d043dd4c99875e 0xd24079830c8f77))) (q (q (w 0x326e29a87030a2a 0x2c61b080b10541 0xd8639685d50dd5 0x32264ec3e11775) (w 0x18ec38041418282 0x15241ee84ae993f 0x2ae655c83888a93 0x3286107836f0621)) (q (w 0xf2651c25d06f1 0xdbc185403d9862 0x21d65c38874994b 0xa4a5c3c32f0529) (w 0x218c01180250dc6 0x1e7a011c8751902 0x8c64440258f16 0x220400380050006)))))) (q (q (q (q (q (w 0x165b784b28007 0x1e09b81390e05 0x146c011c4750bfd 0x12ce29984b08273) (w 0x12c23c5c5430e05 0x3234404479f8a86 0x3e41a7813c90c7 0x21d62a18b2c827b)) (q (w 0x342440c5d70dd5 0xb7415640d1816a 0x32263948aaa9903 0x1bc2646c48f08a5) (w 0xb5c0c94ca78e32 0x32260018c889953 0x1bd2655c6a90f9d 0xd0465588090e46))) (q (q (w 0x14ec2608b5e995b 0x1fdc64387c6995f 0x208424d84131872 0xf4c37a87210dd2) (w 0x9ac2dc82950146 0xb9c3f187cd0326 0xdc010806905d2 0xc1a080150f9e)) (q (w 0x321e2428b968f8f 0x20843f087f70c82 0x1efc2cf85d10bb6 0x1bd43c981f10e42) (w 0xa4414781250326 0x20e414183550f8e 0x843ff8cad06f2 0x189c304806500ce)))) (q (q (q (w 0xd0430f80150c4a 0x1b04418807314e2 0x1bd201ac003006a 0xd0401a87c78e2a) (w 0xd6001807314e2 0xd4039ccab1011 0x20863938ad8806b 0x1ca645cc8b1081)) (q (w 0x84a655cad90e46 0x1c943784cad8452 0x32ce35b87ce9963 0xa0a65ac1270221) (w 0x150c37f4cb78462 0x32ee22883ce9973 0x29c253fc00314fd 0xc53e4a718006))) (q (q (w 0x166001805894fb 0x2bea548c0031521 0xc19d4afb8006 0x2b1e0018ac68677) (w 0x18ba5e3c003178d 0xc01b462f8006 0x1a60018068806f 0x192019c0030065)) (q (w 0xc45a40658006 0x221e0018886916b 0x2322033c00300cd 0xc55548c98006) (w 0x1ff600187fc9557 0x2af25fbc00317ed 0xc1cc4abd8006 0x313e0018c4e8733))))) (q (q (q (q (w 0x319a635c00318d5 0xc6344c678006 0x31a613487568007 0x292540ca8113ed) (w 0xac414f4cbd825a 0x3400487e2997f 0x147a3f1c8e10016 0x28c0894c7d98fa)) (q (w 0x742c64cc18136 0x90c531401d803e 0x1e3808463000e 0x2c004800d1061) (w 0x107c2f7401f91d6 0xd0437a42438c1e 0xccc5634cc394e2 0x3f2662c6f50de2))) (q (q (w 0x1464289813b023a 0x4ee27484a281fb 0x112274c76910a1 0x30ea3b4c2e705d2) (w 0x1d8c31742418482 0x208a3b1c5f7046e 0x8e402c48238e86 0xcac19680589877)) (q (w 0x30ea664c28f198f 0x30ee149828f025a 0x269a665c2110c09 0x33364bd89af17ce) (w 0x17ba619ca611865 0xcbc1854ccf8c16 0x334e16a829099a3 0xd8c669812514d5)))) (q (q (q (w 0x1843c681ae99a7 0x1064630841a8f1b 0x3bc04580c88837 0x1acc4734cd581e2) (w 0x336635b88e699af 0x2d5a66dc10f0a45 0x1c7c58e4b5782be 0xa26189828899bb)) (q (w 0xc3a66fc7e90911 0xc4c1c34ce1821e 0x182433986f719c7 0x339638c86f48ce7) (w 0x1f21c2c3851631 0x1f64838b15166a 0x2a0a59ac4350a35 0x1c845644ce786aa))) (q (q (w 0x18ec5b1407d80fa 0x2b8c5538ab29593 0x2cc2a584b09567 0xf8455287d88a97) (w 0x2a961328c688fb3 0x2b42634c00f0221 0x1f45a44ce98a86 0x2d2653a8a8280fb)) (q (w 0x22f2620cc411099 0x14ec2668a83166e 0x2ac4400857299d7 0x1af458a480182be) (w 0x33b63208ab19216 0x33be20c86e303e1 0x23cc1eb819b0bb6 0x2ce456f884515a6))))))) (q (q (q (q (q (q (w 0x14ec2d08707109a 0x1afc35e88fb1216 0x1ec67686a9122a 0x1f4481808100fe) (w 0x33ba676c8eb06aa 0x164c47983d70336 0x1fc03d8adf0b22 0x1afc47d8b390102)) (q (w 0x2c3a03dc6bd1216 0x1ec2d288f300c6 0x175c35f86bd1216 0x18e6768911109a) (w 0x1c0203dc61f0de1 0x2c54475835500c6 0x23ce29a8ae480c7 0x24542eb8cdd0d45))) (q (q (w 0x244403186370d52 0x18e040807f19da 0x1fe31d8bd51745 0x19044888b291219) (w 0x1b2447d4081963a 0x23ac03e890315d6 0x2432040c0811216 0x23ee32089110e3e)) (q (w 0x1ad435b8b4b11ed 0x24441358c3911c2 0x245447d890b1686 0x204429874b0d52) (w 0xd5403e89030c6e 0x2c74475806311ca 0x205c3d78ab680fb 0x169c0d285930103)))) (q (q (q (w 0x1f455888e1856e 0x18e475806311ca 0x302203ec17b0325 0x1b0448a48e58982) (w 0x602031c0630d52 0x1d4401f48eb8332 0x11ee29f847a807f 0x24623a8cb3b0e0d)) (q (w 0x23c435786b71532 0x194a031cb1500c6 0x1c6c56c46539046 0x2454031891c9047) (w 0x2845e840638d52 0xa52478c2e509f6 0x13ec25248f78142 0xc7e3dd831e91f7))) (q (q (w 0x64a3ddc32f0ded 0x132c259490382fa 0x24363968b8c9217 0x32fa488cc97102d) (w 0xb94149491586aa 0x44248ec0a11233 0x2a845674a998022 0x14ec5964ab1896a)) (q (w 0x18e0318906961f 0x2b2a483c00b17ed 0x3441c4acb80c6 0x2c56031800b0012) (w 0x2c004800d0fc1 0x23c0634b1d80c6 0x2ca60be8cac818f 0xf125a1c6bb18b9))))) (q (q (q (q (w 0x192438043af875e 0x2d2e2d58c84878b 0x2422458c4751161 0x1d40b048839106) (w 0x5860168bec80eb 0x1faa1bfc2b706fd 0x1bc33447eb899a 0x49402c46678cce)) (q (w 0xae4673466980c6 0x2f561be8c789213 0x241a1bfc4d106fd 0x10c0f8490780c6) (w 0x2fde02181f297db 0x105c20c844d07a5 0x20b263cc3f91813 0x18c005800d0012))) (q (q (w 0x12146178ad0990b 0x13042d083e10786 0x325e09683468787 0x126a656cafd0a35) (w 0x7aa65fc465088e 0x255266ec19b04c2 0x339e2c885a70b42 0x313e0318009189d)) (q (w 0x33b62d285a113a9 0x306615c834b1831 0x2502677c08f0221 0x268a678c2b10586) (w 0x13045974cf38d6e 0x125427f857c965f 0x1643b1806699eb 0x10d42178109021e)))) (q (q (q (w 0x6d40f7476380c6 0x33e60fa85f099ef 0x306a153c35b054d 0xbc45e8446588ca) (w 0x33ee0a885829837 0xf0624083c107fd 0x25da240c6a912d9 0x2fb267ec96d0d5e)) (q (w 0x19244b84cff8bb2 0x340e084830e9a03 0x34160a881490a3d 0x12d2677c14719dd) (w 0x13445a58b6f96de 0x1cb44404d0787c2 0x16cc2ca488185da 0x14ec5684d09834a))) (q (q (w 0x342e40a87670992 0x343603187231555 0x343e0318cc30de1 0x18142ff82570425) (w 0x2400680349a23 0xd543834d1380c6 0x19043a88ad29a2b 0x345e59d85928ea3)) (q (w 0x13245684d198e0e 0x27b635a89ec9a37 0x129425484f3079d 0x2f260a88bc89a3b) (w 0x3056031800d1829 0x347e0318a710c01 0x2e4a663c063198d 0xa825c9c6410b56)))))) (q (q (q (q (q (w 0xd544e04d2186aa 0x157c5c04d239486 0x304a5c0c0630aba 0xa52609c063001a) (w 0x134c36b4d25846e 0x14cc5684d27859e 0x29fe0318a7e9a53 0x29f2538c06314e1)) (q (w 0x18c02c4a7d80c6 0x11e031804680b3 0x2a42022c0630089 0x18c57d4a9180c6) (w 0xcee031833a95f7 0x2de2563c063158d 0x18c56e4b7980c6 0x2f1e0318bc695bb))) (q (q (w 0x32317c0630c5d 0x18c004400d80c6 0x2e031800a8013 0x232245ac0631169) (w 0x18c55548c980c6 0x1ff603187fc9557 0x2af25aec06316b9 0x18c1cc4abd80c6)) (q (w 0x31ae0318c6a8733 0xa633c06318cd 0x18c644400380c6 0x33160318cc49913) (w 0x3322661c0631985 0x18c61d4cc980c6 0x18e03187689877 0x1da62d185bd12a5)))) (q (q (q (w 0x1da44a885b11441 0x1da604c88fa8b63 0x23ee32b86590011 0x34ae35786b312d9) (w 0xcc4696c2050615 0x34be08980590292 0x2e82698c48112e9 0x19b2699c84b0f06)) (q (w 0x1c7c38a8d358d7a 0x81c30086a912ea 0x1ac28d8b7b14e2 0x44444b8abd00da) (w 0x1fcc4b6809f022e 0x129433487690792 0x1fce27d84a3079a 0xa5269bc7251989))) (q (q (w 0x1d5a17ac28f05ea 0xcc402c4d39883e 0x16269ec3331a77 0x15fa193c327064a) (w 0x14ac64d4d3f82de 0xc3c0a481129937 0x350e34985809a83 0x2a6a2c6a913e9)) (q (w 0x1abc4fa420d841a 0x259c35b89f49a8f 0x351e6a389fe9a93 0x1bc46a5c62918d5) (w 0x6341474d4d8dea 0x30e61358c389a9f 0x2c5e3248745162d 0x85a68bcd170dfd))))) (q (q (q (q (w 0x31542be42178456 0x14cc3f54c558b0e 0x26ac4c88a1b0696 0x27f449c8a0d1386) (w 0xb3c160897c8fd7 0x249c15d89229aa3 0xb5c61d4d519aa2 0x2f161988bc49aa7)) (q (w 0x146c084842f00b1 0x114402c4d558a3e 0xcdc19a80589aaf 0x3566116830a866f) (w 0x12926adc3ef0979 0x8bc1404d5d89ee 0x357e65d84a88503 0x7c40f7822f0505))) (q (q (w 0x35863a780408507 0x210a6b1c3191189 0x359600680090016 0x254267cccf90615) (w 0x1e243ac4d678b76 0x1a6c119827e8f13 0x974005469b8d46 0x1ffa6b4c47502a2)) (q (w 0x9746b5c009001a 0x31226b6c15108ea 0x27ba624c6f11a96 0xd8c1864d4b8d6a) (w 0x35c640385729adf 0x35b26b9c6a91455 0x57c50f4d699ad2 0xc7618e83889adb)))) (q (q (q (w 0x128a1fac3f5006d 0x37c2514d758aee 0x6dc15640df8952 0x35e655d8b6a9aef) (w 0x28826bdc5bb1441 0x32cc4734d7d8d5e 0x2fbc6b389469967 0x359e38b8d4c97df)) (q (w 0x29e25f4c2cd17d1 0x57c01e4a7981ee 0x64414b403d82ba 0x35fe2758ae0852f) (w 0x360629984cb095d 0xeea67bc18d19ed 0x10561e38415088e 0x111e45a8bc71865))) (q (q (w 0x360e63e8b7b0a45 0x35aa249c7310925 0x1aa451447318016 0x51c04780c89ad7) (w 0x340e6638d02828f 0x2f1e3008621178e 0x361602c842f1169 0x32146c3c6af0f9d)) (q (w 0xc3a6c5c00d1b13 0x304a6c6c109025a 0xccc02c4d8f8d4e 0x364e3578a449b23) (w 0x1ab42404d95944e 0x29126cbcd950903 0x2e0c6984d999ad6 0x8ec0ed81809a63))))))))) (q (q (q (q (q (q (q (q (w 0xc2408480590316 0x17746568c7d079a 0x76e2ae86c30bbe 0x76e0ed830518f9) (w 0x32b629083050ded 0x32b42148d3d0ded 0x277426c892c9b37 0x131c4974d9d93e6)) (q (w 0x13344f04d9f8982 0x36766ce8d9f1256 0x367e35786b113c5 0x27b66cf89ed1451) (w 0x27f20edc6bb03b5 0x166c0c04da19a8a 0x28943548a3e8b37 0x36966cf8d989b47))) (q (q (w 0xa3c14a82e5014d 0x36a629d8a129b4f 0x1cda6cdcd9b1b49 0x36ae37b86f10652) (w 0x366c6d6c54f1b4a 0x6346cb4d9b83b6 0x17742f281b50302 0x36c60c7859a9b5f)) (q (w 0x34aa6d9c4d7144d 0x33246954db19b62 0x177c0c5823b03ca 0xf3402c8d991b62) (w 0x1bdc08483091b5e 0x7966cd8c7d060a 0x36664fe853b1435 0xc146cdc6f713d9)))) (q (q (q (w 0x1adc4bc4daf8a46 0x28826daca2b1b63 0x36ba6dbca23162e 0xf844ea4daf95fa) (w 0x19245ac4db9945e 0x28cc6858b4a9b77 0x29244ff8a3b143a 0x2f7466a80a49b7b)) (q (w 0xa141c9839706c6 0xe4e037806d0476 0x290c4fd853b1431 0x285429d89f6872f) (w 0x36a66d489f49b7f 0x28726e0cdb50d5e 0x370e52489ff0a76 0x69468c4dc19b82))) (q (q (w 0x25544c786491b8b 0x371e5218a2f146e 0x288c6e4c63b0bdd 0x212c40688190b1a) (w 0x18346da8c3f109a 0x28a435b89769b97 0x37046e58dc69b9b 0x1b641bc8dcd188a)) (q (w 0x60c0c780a50d82 0x103c2ed84a50726 0xf3c02c86bf081a 0x146c20e84290866) (w 0x3c1a483bd0b3e 0x76c037806d0026 0xc1437b81090612 0x7946d786bd18fa))))) (q (q (q (q (w 0x31163578a24814b 0xa3a6e0c6af1455 0x2d2c4e74dcb85ce 0x29026e7c9f51442) (w 0x353a6dec9d91b7a 0x36f46958dd185ce 0x69458b4dd38bc2 0x28844a889891bab)) (q (w 0x2134406858d1446 0x371c3068db5187e 0x60c0c786c11b9a 0xf3425280590726) (w 0x374c206840f0bb6 0x155c236854f1996 0xef42cf80a50a62 0xc240ed800f0692))) (q (q (w 0x31f418286f70212 0x2960f28daf0d7a 0x76e51886ab13c9 0x79613f87330d41) (w 0x1b3a1c9cd9f1b99 0x1bc37b81e506c6 0x30fe6b98a4683cb 0x153c2ae847503c9)) (q (w 0x148c28d83050aae 0x76e2c981da83cb 0x11342e585d903c9 0xf4c57e802700ae) (w 0x9a0f2c0a50026 0x29400981e50baa 0x288c3248a2083cb 0x30466088a389b3f)))) (q (q (q (w 0x31ca6e3cd2b1b99 0x1a9c6b542e185c2 0x1bdc6cacd951ad7 0x374e63e8dcd860a) (w 0x273a6ebcd2b1491 0x288c4fa8a211646 0x28ec5918a329bb3 0x2ce469589d913fe)) (q (w 0xa3c6eb8703109a 0x167c13f86a10dce 0x175c2ea806f0692 0x21343814b238b92) (w 0x2c8c5ee8dc69bb7 0x332c63e83050dee 0x146c2ab84750a62 0x37066e08a489647))) (q (q (w 0x377659c86af1bb1 0xaf41ba4ddb9bb6 0x264c49d8a3307c2 0x376c4ec89ff12b2) (w 0x66463a86c11b82 0x146c29885571646 0x11242268ccb14da 0x175c2e483cf00ae)) (q (w 0xd242cf8dd30baa 0xc1437b80a50026 0x1482052c1e518fa 0xe4437841e58aba) (w 0xddc6d285218dee 0xf4c02a811103ca 0x1b457e800f0026 0xdec36080a500de)))))) (q (q (q (q (q (w 0x2bf402a811103ca 0x1b4009800f07a6 0xa3a0f2c0a500de 0xcec37b4b2385aa) (w 0x26f418a896e9b4b 0x7026e9c953134a 0x258a6edc1810d8e 0x25bc4b389711696)) (q (w 0x378620684a49bbf 0x292451d8b171465 0x1540888c7c9bc7 0x294009800f079e) (w 0x2a9c1e24de580da 0x27f42648a1a9bcf 0x377a528ca5113ae 0x25e44b989631a16))) (q (q (w 0x37a64b7896712d6 0x12946f5c1250221 0x1034036800f18fa 0x29605281e51bca) (w 0x79600781110a45 0x37960a881490a39 0x1c844f641e583ca 0x2bf402a81e49bdb)) (q (w 0x18020f2c01307a6 0x266a6f7c25d04aa 0x19046df4df18d72 0x37ce3818701072e) (w 0x27944a4863b11c1 0x26044d989e313d2 0x2cec5f34df593ce 0x288c4c483c51bef)))) (q (q (q (w 0x27b26fcc9511442 0x1eec4f64cad995a 0x27b43dd8d309bf7 0x28ec3058a409bfb) (w 0x27b43dd88ea9bff 0x2b2c1058dfd0bb6 0x15c65681510016 0x4c1e98afd004e)) (q (w 0x6020f2c1e5014a 0x32b612c88eb8416 0x1546fecde1079d 0x3c6c181111bd6) (w 0x37bc03581e50026 0x18346ff8a289c03 0x1adc3598a288c1b 0x380e13589ba9bff))) (q (q (w 0x341a1fbc4b907ed 0x24ec4c984b9816a 0x28ec51989ff1482 0x38040054d0793b2) (w 0x360a700c0a51a0a 0xf3a6e6ce011b9a 0x38162ea86a1089a 0xf3402c818f0475)) (q (w 0x1b647028dd10bc2 0x37346e386bd0026 0x424129825504ba 0x2c6c183050dee) (w 0x380405281e51a0a 0x294682800b1bde 0x15402b8344814b 0x102c22683d483cb))))) (q (q (q (q (w 0x37360468dea87ab 0x289a6f5c70f0de1 0x2e965d286b50d56 0x2e9265accb50ded) (w 0x27b46f583730d82 0x27b42908afd0a36 0x2443883d28a43 0x36bc2904871801a)) (q (w 0x36be0d28a7a8a43 0x5226ac4d513e5 0xedc6fe4deb8012 0x5246e6851b0892) (w 0x125a6fec5211b06 0xa42700c40b089a 0x1aa44d54e0785ca 0x12e44984e099346))) (q (q (w 0x26245118a2113ea 0x341c62286af139e 0x340048d889a0f 0x1c463888dfc9c17) (w 0x37f651d86491465 0x38360378b7b0a35 0x3652707c6cd0acd 0x37342524e118d82)) (q (w 0x1bc7074e139b06 0x363e6c78c849c1f 0x34044b74e158012 0x385e61a851a9a03) (w 0x365270cc28f1b8d 0xdec03785670d7e 0x384a70dcd051c22 0x383470d8d9509ea)))) (q (q (q (w 0x34143888e1106f6 0x383c1b947118a42 0x146c387857706ee 0xe44252840d186a) (w 0x1bdc6c186f11b9a 0x1c462908d050e22 0x38365bd83b700d1 0x362a707c54f1b15)) (q (w 0x1772536c36f14da 0x380435f87330d42 0x24ea399c54d0d92 0x27144ff89931212) (w 0x1c0c42687a91bba 0x380632487089bbb 0x65463a8ddd1b81 0x371a0cac59f0bae))) (q (q (w 0x1af40ca85e10322 0x16411d87331b2a 0x94c03383c90796 0x29b41bc8ca300de) (w 0xc2468283491c22 0x14c418286f70212 0x360c0878e0d0a36 0x6562908711014a)) (q (w 0x372a399c5571b15 0x17846958a6d8322 0x1af436c827b1b7a 0x119c1e483cb00b2) (w 0x383c2b3888708ea 0xd941b487331b2a 0x1bdc706851b032a 0x360c08783050212))))))) (q (q (q (q (q (q (w 0x2942908d050e22 0x26fc1e289bc832b 0x26f45a589c084f7 0x27a2290c9b51362) (w 0x27244f2892b0972 0x12e64f389dd1302 0x2c8200dc01b10b5 0x28c41e283e11676)) (q (w 0x291c51c89d713fa 0xf8431c8b588e23 0x276c5218a01146a 0x130c5004733947a) (w 0xbfc4d5485b93b6 0x377619b82949b17 0x2a064c18a811295 0x383e4d286411351))) (q (q (w 0x250a42dc85b13dd 0x2562666c9a5199a 0x28ec4c98a3317ce 0x242368cda9c23) (w 0x3836706851a9c27 0x2cec1e24e1b950a 0x387e12e85fe9c3b 0x388657e88710a45)) (q (w 0x387c71088b10a35 0x24c270fcafd1bca 0x25d2710c9890582 0x38965138e238d6e) (w 0x37bc0ca4e278902 0x30d46e68de09c53 0x17fa715c51b0a3e 0x29bc7054c339866)))) (q (q (q (w 0x38a405281951a0a 0x4440298d109c17 0x363a716cc350a46 0x38b41e480690d82) (w 0x387c6828e0b06f6 0xdee71480a5032a 0x11d46e68de11865 0x38ac1bd800918fa)) (q (w 0x2940ca8e1f1a0a 0x1c3c1bb437b9c52 0x1bdc3788e2b0722 0x387c6828e2906f6) (w 0x19a1bdc195014a 0x19b212ec25d14c2 0x1a464585d50b9e 0x1c4c23a800d004e))) (q (q (w 0x336c28d825d0bfe 0x6540528afd1bca 0x1abc642425d86f6 0x1f3c03483050dee) (w 0x2cd4542851f00ce 0x34141bd8195014a 0x173e1988dc68723 0x30d429183090c09)) (q (w 0x1c3e64887ce8613 0x65405283090792 0xdec1c88e291c26 0x162052c25d1a0a) (w 0xcc419983051026 0x2961bd80a50dee 0x36520caccc70529 0x2c6c3425d8d76))))) (q (q (q (q (w 0x340048c850613 0xe466958dbc86f7 0x5340a4809100c9 0x298616c82929027) (w 0x2492619cddf12e5 0xa4a645c99d016a 0xf845c94c9185ae 0x14ec2648c9c9a57)) (q (w 0x26944ce8925034a 0x250c4d7895f1332 0x259a64ec9a112f6 0x25cc4b789631a56) (w 0x10cc3364d2b92f2 0x37bc10486010c0a 0x264c5e9893a9b0f 0xde24bbc9ff12ee))) (q (q (w 0x17641e74d8f80ce 0x262415a896c9bbf 0x37966638dc6856b 0x28da705c2e30521) (w 0x28b2709ca2f0c92 0x384e70986410c76 0x365270fc34b1375 0x1a5412f4e298e2e)) (q (w 0x38ac0368b7a9c5b 0x240884e2f8a36 0x38ce5928d949c63 0x38d64d38351137d) (w 0x2bf25fdcbfb1345 0x3b271bc51b1c5e 0x3c6078886b0282 0x5064d6835b1325)))) (q (q (q (w 0x38e649684cf1251 0xb5c64881d70559 0x2642648c6cb0bc6 0x1b5c4d58e3b9742) (w 0x21344258abb0f06 0x21ac1578c3f112a 0x173425d86ce90d7 0x129425f8c9110d6)) (q (w 0x33bc1898b91011a 0x1bdc57d80f3112e 0xf3c013852300aa 0x38cc052859f186a) (w 0x21ae6ca8e370a62 0x373271ec6a917f5 0x360c2528e3f8296 0x390e5f08c169c83))) (q (q (w 0x286c4e18939184e 0xc4c52580eb1356 0xabc57d86f718f6 0x159c03781bd055a) (w 0x33bc2988c3f0d9a 0x225c046800f0296 0x2bf429183d300aa 0x1a2471641bd9c82)) (q (w 0x52c2ab8e310de2 0x2940de81bf0d9e 0x172c71985d9081e 0x15444b800f0432) (w 0xf4c02b8afd0a46 0x38dc435840d1c82 0xd6c4c041bd9b2a 0x365465881bc90d7)))))) (q (q (q (q (q (w 0x31ee5fc8064837b 0x147c7158669011a 0x178c32a85fe9c5b 0x38fc2914e33986a) (w 0x31ec02c4e458a36 0x17fa63dc1030216 0xd544bd4e4795fa 0x8ac68f4e49932e)) (q (w 0x1294635812d0686 0x1bdc3448e47079a 0x10346ca807b15f6 0xc0268fc1bd1c66) (w 0x382445288a117e6 0x324430181f5187e 0x23c1898b9111f6 0x2bec29880f3112e))) (q (q (w 0x148c722875b0dee 0x176402a84491c2e 0x36545928d1f1bbe 0x2dea047c0a5037a) (w 0x390471741bd88de 0x180e35789888603 0x344247dc191051d 0x15c302875b041a)) (q (w 0x83633083d315fa 0x1925c8cbf900b1 0x1ac336410b8216 0x12947158e2d1923) (w 0x60268fc51b0866 0x3c6884ddf8316 0x15c29188971c5b 0x225e1e98afd00aa)))) (q (q (q (w 0x38be4d288931315 0x19044c788931351 0x29a44c44e2f9c5e 0x95c3024e339346) (w 0xb7c1494e478bfe 0x393635489909c97 0x34cc44e4e4f9312 0x1b2c61f8e4f1c12)) (q (w 0x1bdc6c1831301e6 0x38dc298808f0d86 0x1c343784d339b2a 0x164c5d089a49ca3) (w 0x21344258b390f06 0x66c7098e4f0dfe 0xc4c1ce825f187e 0x38c437886f70e6e))) (q (q (w 0x3cc29885570d9a 0x2ce40ed439d8cce 0x384c37f819b109a 0x1cdc3678c3f1902) (w 0x864728839d0de2 0x148c0888cef001e 0xf4c57e805500ae 0x17742ef840d1c82)) (q (w 0x23c052859f1a66 0x76e6ca8e370a62 0x3ac10cc2f710cd 0x1b2c39485790686) (w 0x33bc00786f10dee 0x103420785d30222 0xf4c013805500ae 0x39042bb86f0873b))))) (q (q (q (q (w 0xd0c16b8d76881f 0x1bc437b87290d9e 0x15402b85df19de 0x103c1e98871073a) (w 0x15345bd85231c8a 0x38dc0ed85510a9e 0x76e6ca808f014a 0xe7636486c30acd)) (q (w 0x76c330820d1c56 0x103e1a589b2841b 0x15e657e88970a35 0x389a045c08b0065) (w 0x1bdc1e6866198d6 0x23c10685dd0af2 0x442106c1db1b2a 0x15402b85231c5a))) (q (q (w 0x15e60ed83d315fa 0x1982433ce3d1ae5 0x15dc2528e45085e 0x15e437b86f11c56) (w 0x76e6ca81db041a 0x1fcc35686b7144d 0x31ac2af851f15aa 0x1b45bd842f0dee)) (q (w 0x2bf461a840d094a 0x8366ca81db0eb6 0x1cdc2a98bc30a3d 0x103420586f1041a) (w 0x10bc61a86f70676 0x76c036875b16f6 0x2542047cd95011e 0x103c4c041db9c06)))) (q (q (q (w 0x27041a5898e841b 0x6263c48188881f 0x27222bccdf112bd 0x27944ee89e11a36) (w 0x26d41a58a808cc3 0x2f323c4c99d1306 0x40c02c47f3824e 0x1a0c111867c90e3)) (q (w 0x27dc59989328447 0xf846178d1a912f 0x15745bd4a81890a 0x146a5e1c51f0a46) (w 0x146a5e6c4330a9e 0xb5c1474c2f8aca 0x1e5e3cb89c09903 0xd444d0853b1339))) (q (q (w 0x8e21980229a67 0x26a209cc4330271 0x38bc37f4d77965a 0x380e58f89a09be3) (w 0x265a716cd99148d 0xd444de4e3186aa 0xd444e14e3d934a 0x26ba728c9ab0e22)) (q (w 0x35dc4d34c039806 0xb7c147489d913a 0x38f2729c3371aef 0x38f63818e350c92) (w 0x272a72ac4f715c1 0x38e671c8c4d09a6 0x395e61387970dfd 0x2e2a72cc54d0a35)))))))) (q (q (q (q (q (q (q (w 0x19045b14b8b834a 0x2b3c5508ad09cb7 0x291c52889fd1c5a 0x29a72eca1b13ae) (w 0x397e14a828f05d2 0x2f8c4e584d513b9 0x268c35a899a89ab 0x398635789a297c7)) (q (w 0x2884731c6b712dd 0x33ce679895e9ccb 0x23a733c2e31b8d 0xc6c4ca4e698d76) (w 0x28d4521895b138e 0x4e45a6431b935e 0xaf46754b4d9c8e 0x25845c5895c99d7))) (q (q (w 0x1b46e64e6b927e 0x39146c18b7b1cdb 0x39c635989789cdf 0x39ce49f8b3f12b9) (w 0x256c4e3877d1329 0x39d64d78a351486 0x263c4a0831512f9 0x102c36c8c54862b)) (q (w 0x13d425280a315c2 0xa3a205c08f13da 0xcdc39783a3045e 0x28c02c840b05c6) (w 0x23c27a84a5014a 0x102e6e389ed079a 0x12942058c351c89 0x102e04789ed09ea)))) (q (q (q (w 0x13d473bce450949 0xc6e18d8a489cf3 0x1afc443856517f1 0x26c2058e691a3e) (w 0x103425280a300b2 0x39bc4f683cd011e 0x347e20689ed094a 0x264c734c64111c1)) (q (w 0x28a45208959138a 0x347c6e34e7b9466 0xa442508e769a3f 0x1abc50941e583ca) (w 0x5c45d3851c9cfb 0x13f472581df0752 0x79473b84a10dca 0xf3c02a85e105ce))) (q (q (w 0x29468f8dc7186a 0x796205808f13da 0x175461a86df1ced 0x1af404789ed03ca) (w 0x352c51541e5811e 0x102e36c86f08753 0x19b2047c08f03ca 0x1c420f2c5ff1c8e)) (q (w 0x347e4c889c306aa 0x1472475c8eb0015 0x23a725c10d0aa6 0x3941474dfb9bf6) (w 0x1eec6ca4e7f852a 0xc8c1704e81811e 0x164696870e9d07 0x341a696c3cd198e))))) (q (q (q (q (w 0xc2c1918c550e56 0x1eec665800b0416 0x14c42a786c10e1e 0x385c3ad8e59089a) (w 0x1eec6968c35079e 0x28c0528e55011e 0x3a0427a84a50136 0x396674086bd1bf6)) (q (w 0x34b604d80a31a59 0x341e36086bf1a0d 0x1b847028ba904fd 0x37e213fc5d70db2) (w 0x2ea64c489bb06aa 0x159c037847504fd 0x5c41e780570eb6 0x1aec6658d070146))) (q (q (w 0x34b470b8531186a 0x396457080a5094a 0x3a040478dfb0f76 0x385c35d86bf110e) (w 0x3a043dd80a51a5a 0x129404d8e59011e 0x1b7c74086bd1bf6 0x84418841719d02)) (q (w 0x26f41aa898a84ff 0x348e691898e9a0f 0x97a696c1711b8d 0xdfc49e41d783ae) (w 0x276c5008995138e 0x25c26fcca3512b6 0x8140c049718d6e 0x23ac0dd800a9bf7)))) (q (q (q (w 0x1b0c0398dad11d7 0x336c3ad851b0332 0x9c57e80570ba6 0x9e047817107a6) (w 0xf4e10285cf0615 0x4242f283cd00b2 0x166412f45cf9b06 0x2c475820b03be)) (q (w 0x2eca0efc1b50a9e 0x371a5d9cb2d0c76 0x174c70b81df1b56 0x43c36180730b9e) (w 0x2940138d83021a 0x166a013c08f02e2 0x218c6ca86f7060e 0x360c66d80570332))) (q (q (w 0x172c2e68c35079e 0x9e0478171004e 0x1620ccc3310ded 0x2f142ff83330892) (w 0x29469685990dee 0x26fa013c027011e 0x1620efc98d06aa 0x146c28f84490212)) (q (w 0x2df466d88628b33 0x166e04781711c36 0x34c21e9c3d30b31 0x173e1988059079a) (w 0x82c18588639b8e 0x17741e9855d0016 0x166c0138171014a 0x23c5e18109021a)))))) (q (q (q (q (q (w 0x5c45928dc69787 0x384c37f4bc39786 0x42443185dc9b5b 0x166c1e98b7d0a46) (w 0x23c0528171004e 0x218e0b88dc70dee 0x166c0b880a507a5 0x173c37b43d3811e)) (q (w 0x42401381710bc6 0x23c1e98b7d0a46 0x6c412f45cf9a5a 0xd543c68b169c0b) (w 0x28c4388835706b2 0x234c4898a391386 0x11542ab8c3f0902 0x1a2434a8e050016))) (q (q (w 0x1bdc57d8c67060e 0x34b42e781c50bb2 0x14c45be85230eb6 0x5c4052859f07a6) (w 0x2f0c2cd8177011e 0x1812013c863004e 0x365a1e9c523060e 0x365a2cdc1710dee)) (q (w 0x5c41e984491a7a 0x9e2cd808f004e 0x284a047cd0b15bd 0x273c5158dd91a16) (w 0x102c696417193ea 0x216c3994027804e 0x4e4723800c87a7 0x2b944c641398eb6)))) (q (q (q (w 0x11d4350459b937e 0xafc4a2446788ce 0x8ea15fca550576 0x270a0ebc20303ae) (w 0x348a2e7c99106aa 0x1a26381859b165a 0x4246ca819900b1 0x1a5601383b70a46)) (q (w 0x1eec34a83cb1a61 0x34ea34ac0271b2a 0x1bfa388c6f70796 0x387c4d147339c7a) (w 0x2604582892a8f1b 0x148c3ad8cb490b7 0xedc00886951b2a 0x350c2bf4695804e))) (q (q (w 0x1a5c3458bca90c7 0x1b042c38059037e 0x175c00984f50796 0x166a0dfc72b0b92) (w 0x161a2cdc6ff0c92 0x1cac0df83d50dbe 0x4242a9854f001a 0xc2a0dfc3b70a46)) (q (w 0x39546e343d5864e 0x16410183d502de 0x2940df89ed0796 0x1a541db85230212) (w 0x9c2a9854f001a 0x130c2638928837f 0xedc73c89ec87ab 0x1bc40138695037e))))) (q (q (q (q (w 0x119a0dfc6950e56 0x331c36c830b044e 0x29435f85671b8e 0x1a543ad86bb037e) (w 0x148c08483cb00b2 0x6fe4f68027076e 0x6fc2c3c71f0de1 0xedc09c83010d2a)) (q (w 0x27b434a86df004e 0xe8a0dfc6950b0e 0x1782127c30b049e 0x37940eb46978d7a) (w 0x1a5c2e882730cce 0x27b41e483cb00b2 0x148c08481bf03af 0x4e405286950d76))) (q (q (w 0xedc3ad854f001a 0xb8c1274273804e 0x1abc4e746978646 0x17846638a6c94ab) (w 0xf2c02c86bd0722 0x342ab89ed0792 0xedc29181090eb6 0x4e434a80a503ae)) (q (w 0xedc2918109037e 0x26fa052c273004e 0x1aec05241bf8a42 0x154c00640a58d2a) (w 0x1b7c18041d78a9e 0xedc09c869513da 0x218a052c0a5004e 0x13f4570427389ea)))) (q (q (q (w 0x2941db851a8723 0x9e01386950816 0x27444bf8b8b1361 0x2872052c999128e) (w 0x5c451043b79cfa 0x1ad44b6440b8d5e 0x2dba290cb8312ca 0x289234acadf07c2)) (q (w 0x29b64f488638d6a 0x2902582c6b712cd 0x2a2c5c54b6f988a 0x271c4ca89af1b5e) (w 0x2f0e51a895b147a 0x12f25e5c6b912d5 0x2602622c0370066 0x397a65ac949034a))) (q (q (w 0x12144e44d0b998e 0x22946014d2d93c2 0x1b7c36c85809a63 0x3408685249a77) (w 0x28c45908a389a87 0xc3c12a82149bcb 0x2842844e1f861a 0x1fda71ec4a30952)) (q (w 0x340048d65099e 0x246094e598016 0xc940bf8dfa9827 0x424215805882ff) (w 0x2a73cc51f0a36 0xc46188825f021a 0x2060d2808117cd 0x2f9e4ec83e113fd))))))) (q (q (q (q (q (q (w 0x17ba2e7c5cf148d 0xc946ac4e7d9032 0x348c3208d06864b 0x12a2691c7030dfe) (w 0x1d4c60e4d598146 0x131452e887a8ea7 0x3040194c1d897e 0x297627d8a5c8183)) (q (w 0x3a062a684ed0979 0x263a742c81d109d 0x25f2743c9a914d2 0x2fa64c7894117d2) (w 0x28dc50b8be50cf9 0x3a2e04d84a89d13 0x3a364d28649134d 0x3a3e16682cf123d))) (q (q (w 0x3a4625484fb15a9 0x48e09f812302dd 0xa22749c7250df1 0xa2625486f70126) (w 0x2d8a624c7251891 0xc4c4d189311c86 0x9c37b87bb14ba 0x26ec509868d059a)) (q (w 0x31246a68d9f12a2 0x35ac5d286a915f6 0x240a74ac4810bc6 0x13cc25149038452) (w 0x3a6621784529d2f 0x3a6e017802d0b29 0x164a74ec20900b1 0x3a720d1c1a30ca2)))) (q (q (q (w 0x3a76186830b0212 0x364274fcc6b0ded 0x114a6c8ce9d178a 0x187c2178ea18922) (w 0x3a9622c85909d47 0x114a60ac0091829 0x10bc248c491079a 0x331c74e4ea78c42)) (q (w 0x35640518de09d53 0x3aae74f84809bc3 0x3a545d28ea71b2a 0x187c6ca4ea78bc6) (w 0x304a74ace951d4e 0x1642753c36d06d6 0x388a327c64f07ca 0x289c2f18ea31d3e))) (q (q (w 0x3a8e6ca80271d2a 0xb2437f87a30511 0x30ac4ba8d99030e 0x2e9457d87bb1d2e) (w 0x9c4ab8a270bc6 0x3a8c51c86491b2a 0x38b20c3ce951462 0xa265d28e971856)) (q (w 0x286c49c82cb182d 0x270c74b831309f6 0x2e9457d86f70946 0xa2437f88530e96) (w 0x28e432481871356 0x178c0138d951d46 0x61e74a89571462 0x25d4144cc6b0de9))))) (q (q (q (q (w 0x1a346ca86290d6e 0x61e74a8a27030e 0x1812164cd0300b1 0x332a2f1c2c9085e) (w 0xcac47d47a3885e 0x394c64085ce9997 0x340e02b832b0322 0x3aaa193c3271d39)) (q (w 0x9c37886931d32 0x270a6cccd950c3e 0x1a4c74c4e9595f6 0x187c0138e9f1a1e) (w 0x36546cc8a271c46 0x1a343dd84808d27 0xc4c17f4d99998a 0x1a3442586f70f06))) (q (q (w 0x2fec55e80f316c6 0x268c57d851f1376 0x36543548d9f1b32 0x35fc4984d998d26) (w 0x1b5c24082cf1d3b 0x2bec50989bb09ba 0x2aec6ec8a4b0a9a 0x288c5d5884d1672)) (q (w 0x14c43548a21139e 0x61c2ec859f1b32 0x3a526ccc6931b2a 0x37664d5864916c6) (w 0x304c68f81b10559 0x13ac06f80e51012 0xc1456a8e790852 0x1eec08683311a7a)))) (q (q (q (w 0x23437b84a30a36 0x38ea06fc51f0952 0x376442587830d9a 0xc4c06f89ab1ca2) (w 0x3cc61a868d0dee 0x167c28f851b157a 0x28e451881870bb2 0x2e9457d86931b32)) (q (w 0x12ec25140df9b2a 0x3314346802701cb 0x39425d8e408363 0x2ce456f89fd0362) (w 0x37c2988bab109a 0x275c51c8649174a 0x36543498d991462 0x37e2cf81870bb2))) (q (q (w 0x12a2072c00d18a1 0x2b1c5bc81271b06 0x61e37a807b0de2 0xc320d8c7af0549) (w 0x1a3437b42a584aa 0x5f42f143318dea 0x18843d144298326 0x1a4e27d8ae08bc7)) (q (w 0x30fa628cb790de1 0x123c2be40df81be 0x136e26d85a89a3f 0x29044e28e5b1359) (w 0x376642b8d549b33 0x31a71dc19100b1 0x3a5c2038e810d9a 0x123c74c44079caa)))))) (q (q (q (q (q (w 0x39466878c6b0dde 0xb9404e816b17a1 0x394437b45018a02 0x344a728ca71004e) (w 0x954108854f0aa6 0x14c6c882c91aaa 0xb22689c0551d3e 0x3452164c109179e)) (q (w 0x13ec2514bcf8a76 0x396e0fa8a929b23 0x1bd2740c20919c1 0x1f2c1e24a7f94fe) (w 0x1e6e3cd87a08f97 0x2fec16784db13c5 0x344c4dd8de11262 0x136e7288c890a02))) (q (q (w 0x140642687a91211 0x354c1e289fd1322 0x64468184071386 0x28e46c18301191e) (w 0x11447288c6b0c62 0x129474b80a3004e 0x24e451885df09e6 0x365435b89750d26)) (q (w 0x1aa45d280df0bba 0x1bdc6f08a709a07 0x344e68787370672 0x112c6a9ce450951) (w 0x1bc41978c6b08a2 0x334471b4de18dea 0xd2428d8c2b1522 0xf142988e2d1c6f)))) (q (q (q (w 0x1092728ca391756 0x87413684258f36 0x19f422b83b1047a 0x333c549861b0cfe) (w 0x2ce440c882b1bca 0x3944426884b109e 0xdf419c86f71736 0x28e43058de10e6e)) (q (w 0x19046818a1b1a26 0x1adc5188a3f12ea 0x17742cf850b0d52 0x2e9406f85df038a) (w 0xd242d4479b9b2a 0x8144fa8cd109a6 0x1cc3188407059e 0x11441e48d831376))) (q (q (w 0x1ca4180809b004e 0x13cc2528e9709b6 0x37845108a250bbe 0x289c24086931262) (w 0x2e9406f85dd1b2a 0x38dc6d440738f36 0x288c5d583c50a62 0x9b401281ae8603)) (q (w 0xb0411e8179043a 0x29ec36b85f10cfe 0x2ce455d88191056 0xc04426884b109e) (w 0xce437b86091736 0x344c39b8a2306fa 0x378449880731112 0x289c32084810d26))))) (q (q (q (q (w 0x2e943cd8a251442 0x177c0e285dd0b3e 0x1ff2012cd9501be 0x9461f407397ae) (w 0x164c11f867e804b 0x37e544882b0c8a 0x4e20d7c09d1c0d 0x23240334139886a)) (q (w 0x335c642430186de 0x101e0af80d086df 0x25444dd8b8b1311 0x177e714802489b7) (w 0x27944ee8adf1391 0x36540c38ba48f37 0x101c49845df8bbe 0x26ec50989f51312))) (q (q (w 0x2c00687ce880f 0x340e2198dd894f7 0x344e28f8dcd0951 0x376665a829f1301) (w 0x1926f2c13f1b99 0x2a2c6844e29950a 0x38de1f08a8b9716 0xe82715ce2b1a25)) (q (w 0x8ac1a24e5184ee 0xf8c546422b94fa 0x21be219886e868b 0x19ae036806b0cd5) (w 0x40c2178a7118f5 0x147c7158b350a36 0x3a660c88c809d2b 0xe2411e81330401)))) (q (q (q (w 0x3a442514133870e 0x8f63858d0e8403 0x162748c7191579 0xd2c53b4ea3824e) (w 0x27d44c486d7016a 0x1b1c4448d511376 0x268c49888230d8a 0x2e9435484810d26)) (q (w 0x17746ca80250b3e 0x38ac5d24a778bbe 0x1ff45d2466b8cd6 0x2a0c49a4e2b8e36) (w 0x2e2c4aa493593f2 0x265a755c9c1131e 0x3ab64d489431662 0x946ca8e9114ed))) (q (q (w 0x365474a8ba494ef 0x3abe53b8e249d2b 0xd2c758c6c71321 0xe045514eb39386) (w 0x26445a383e305fe 0x11f436286c713fa 0x1de4413867d0cfe 0x207c40c87a91672)) (q (w 0x3cc20e889b1036 0x234c445851f0a36 0x182c51886391226 0x3acc50d8a271472) (w 0x3a544e18d951d22 0x29dc4d5859f147e 0x36523bcc0250bbe 0x1de601287791c56)))))))))) (q (q (q (q (q (q (w 0x42e59a810b0a3d 0x1de4012823d1d5d 0x19ac3bc423d9b2a 0x28ca11ec5df047a) (w 0x27ba2efca210d5e 0x28aa335c9e70c92 0x19244ed47799b3e 0x21ac4cd481f93a6)) (q (w 0x9cc6f284a490d7 0x380a139c51f09ea 0x29de56f8a89109e 0x2a8e1f084c916b1) (w 0x2d1e5778b3b1a11 0x2d415e81b10fe9 0x1adc4af41b1972a 0x24c41ad8cea972b))) (q (q (w 0x371c36083911312 0x254450989f507c2 0x175c35789cf1346 0x17544f686bf04e6) (w 0x13f40784ceb847a 0x264a078c0a105d2 0x28744ac86c1168e 0x9cc35f89ff07c2)) (q (w 0x33ac4d689d913da 0x370411e85d70baa 0x9ce2ef823d0d76 0x8f253dc00914f5) (w 0x2b7c4ee4b478d7e 0x37dc7434ceb9672 0x28de51b8955131e 0x128a6f2c00b1bd5)))) (q (q (q (w 0x1b0411e4deb89ea 0x178427c84a29bef 0x30ea701c273047a 0xf3431a82370dc2) (w 0x178411e8e03004e 0x18e451e427384e6 0x38cc5154e039c26 0x9ce13989ec9c57)) (q (w 0x385c11e86df0945 0x9cc4f6823d0bb6 0x32460368c9084e7 0x38ce51286411455) (w 0x3a1e52086411491 0x3532139c2731b8d 0x14ec6e24e958e3e 0x25f44a28797114a))) (q (q (w 0x2b0a452c9c7136a 0x36a44c481a5056e 0x39a44dc4eaf9456 0x284c50f894f130e) (w 0x27bc73489809d67 0x254275aceaf0d6a 0x229475a89490d6a 0x265a452ceb30b3e)) (q (w 0x268c4a1897b1cd2 0x1b04452c8a5135e 0x343c686872114da 0x8f41398e95168e) (w 0x3ad635a89b29d67 0x182c03f4eb79376 0x290c7098a3680ff 0x3ae63918ad8946f))))) (q (q (q (q (w 0x13fc37a8d1f18d5 0x1afc4524d1f8e42 0x37dc51b8eb91a3e 0x3a542cf85e11d66) (w 0x27a22f0c23d04e6 0x8f41398e950d6a 0x8f41398e95144a 0x2ce435a879a914b)) (q (w 0x14ec1e14a37909a 0x3ace3908abc9a3f 0x2e7a75dce9514d9 0x266251bc641146e) (w 0x190451b899d14ee 0x2d844fa4a779a96 0x29dc4e78a2b1b52 0x343c686872109aa))) (q (q (w 0x29dc0b84d4b9d76 0x31ac225851a94ef 0x3aee39086f50de2 0x3af64f286b51441) (w 0x3ae453b45e18bc2 0x2d1c75e8a779a96 0x37dc45285e10bb6 0x9cc11e859f1d76)) (q (w 0x178611e86bb0a42 0x229651286b712e5 0x4940138a711cdd 0x1b94252851f0946) (w 0x8f413985e116ba 0x9ce2d98950847b 0x29a2f0c6b51311 0x273a053c08d024a)))) (q (q (q (w 0x12542be46e58b56 0x11ac1fc4b478e56 0xee657e84110772 0x2e321fcc2b91625) (w 0x2d1a208c72f0a06 0x2afc1fc4afd89fe 0x2e361fc892e9627 0x18125f0cbe1159d)) (q (w 0xf2594ce471652 0x1baa01ecb7304d2 0xba43754df785e2 0x140c6fb4e478a06) (w 0x306e2828c1a9d77 0x33ae32085ab19d5 0x252465a83e10361 0x24ac4c0886b1392))) (q (q (w 0x6c64f289dd13de 0x3fa5d7cbaf13b9 0x3a54290477b8ef6 0x37d44f74ebf93da) (w 0x28ac2d08bc29beb 0x26ec75789509787 0x1ad45154eaf8d6a 0x3b0e55e89ec9d83)) (q (w 0x26cc4b28cf11bb1 0x33c435c8e6a99e3 0x214c3d4874b1ba6 0x15e46988b9f109a) (w 0x16841a285928af3 0xd1649989231262 0x27d25c6cb8d130d 0x1ad44984cf18d6a)))))) (q (q (q (w 0x29dc2d086e49ba7 0x376622586308dcb 0x26cc49583f91301 0x2eb45874e6b93ba) (w 0x24944bd89a70a76 0x36744d0899d1352 0x24c41fc89f49d8b 0x39ac35a89bb1312)) (q (w 0x3b145cf884d0f52 0x1c8c75f83a91c26 0x27b476187210d76 0x26e2762c6bf0d82) (w 0x3b1e1fc80b511ca 0xee25e1cbc31469 0xee6282851b197e 0x3b142908a6d0dca))) (w 0x3afc35d8ec30e42 0x1b9675e823d13da 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696116740),(1,9445872513348911407301),(2,1616840650576674838),(3,970660447901263577446470516742),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,106663500726277),(13,1261091464453488645),(14,1603340847951945733),(15,927841590474686518),(16,106663500726409),(17,1062978719642771663),(18,1144050660432199899),(19,129758010237125),(20,99139296414993015154343943),(24,106663500726289),(25,106663500767378),(26,76473302905768810835624082),(27,109414427410578),(30,33615797797733748540274692975569056055747600785412),(31,215509111078921),(32,145140367032329),(34,11275534473),(35,13423018121),(36,13423149193),(40,15089778950057228369924),(44,13691617436),(48,14942214005766452543494),(49,136901614280841),(50,106663500832914),(51,106664373272722),(52,113812473921682),(56,131954281685163),(57,1153060607526346945),(58,193137990638882247014594314246),(61,140754468872427),(62,94569275646117),(63,38387564218865824484016169),(64,314469112581547954985893290025),(66,12617996333166656397331),(68,1896029738250698771),(69,106663500767381),(71,38387453524891685003911241),(74,10182981059645553180693),(82,767592344971126034494074978376),(83,116558635663509),(84,954862087519248530),(88,11437553313642614874137),(94,10256632915856673923090),(96,873798943896707223),(99,100065961246871),(100,963870386419851410),(104,693273021577830176428665282580),(111,15680241428791619805231),(114,1008919577906888800),(120,616558824954601489610138919048),(126,470966416093421721140699818178605127696390),(133,1058467972920918175),(145,105563922063512),(153,29231214808626033813761762493379106538569716686866),(156,129758144454851),(157,136903627808964),(158,1072084487135500449676905406486),(160,9297996782744386895935),(163,117659959255191),(176,2089281327771039405301756061679620),(183,864779649745649816),(184,5152311464787409578717732441743460),(185,1008911880453079196),(186,1008911880453079192),(191,7121298999197035692195),(194,128452316392185424108691497),(195,1153060609002791125),(196,1541591888941272553707278082113540),(201,94569275629730),(202,918837140468826260),(203,98967590576290),(204,139104060137645),(209,13208440771110232252457),(213,13208364209916567019555),(215,846776247090651289),(216,42207654350282336111011114116126539860),(222,131407344656581),(223,886437612311621326649788203072),(224,1035927981531660455),(225,1035927981531652258),(229,108504929485408270180204580),(235,1013432526403297454),(237,864783495015989297),(239,8633941017688607113279),(242,76775645045663053291045066),(255,1342104578082299938),(256,959377234703319195),(262,7822284278442500808763),(267,1053946229137195179),(268,614076294640320205283031974036),(273,13577312605488242360365),(274,21103076649220553042591711637287256068),(277,76171108344352201986490524),(286,1049465171914481850),(288,1720444884227596335),(289,13355951676603929157709),(291,7890624882221308542132586534797318),(292,1396176911138742319),(294,130870278536229392593797158),(295,77378373754336014912389295),(301,131403384914083),(302,2089212),(307,11437553315291949621270),(310,11215908654132681343016),(311,11216124826914795126824),(312,11216124835161333661736),(313,756662468671733833),(317,115461049885357058189426750),(319,1058450378587398298),(320,1080961229026295973),(321,594281343638898662748470952072),(322,1080969475564880040),(324,140754468569269),(331,6936804533563641110676),(338,846779546028302490),(339,11437553315291882373142),(346,819754096348921913),(351,864791195288543289),(354,96718751479049958145302553),(355,7084396501100978446393),(356,586854611093765351191451369629),(368,959372836119945369),(378,614082641869839596455638401188),(384,77077802709064273244840082),(388,7600932352364161155197),(392,4827755765672994872631162500858019),(394,6490965342422546231178928872407093),(397,5152356033651359663286203113078910),(398,96718677547956825762471968),(399,2515206976177037316018260806860804),(402,1067459227311104173),(403,8670956115125022998715),(408,139104396058812),(411,112163139592373),(413,139101912703165),(418,32703663968727604559016497860846203699816931917828),(425,8744810636617775857818),(431,118479416146543790858043398),(432,9187564034978299257016),(439,1135020367876047006),(441,1144019871287689398),(442,26296830116539008679338009),(445,138552290951326),(447,31133049917344037327937561),(450,7464206541237527701206335371026465),(456,136903493329049),(457,16913170612),(459,9372026976514685665375),(460,77380587521266241924178072),(462,1040454674191859870),(468,17047388286),(471,1459212463790161989),(473,1896056129751384131),(475,16913268832),(476,338961118999216805259004275690006635946137),(480,812122821762991252885641699398),(481,279805582445030222564520796233),(482,1720444883825385534),(487,112163609419970),(488,1035945575865450695),(489,42207857223901414881944767962855309406),(490,900803494331211861),(495,4685941425714630352969),(499,12027664488512367419458),(506,1040449724778561682),(507,8228225251256720482498),(508,11437373174605591011353),(509,1080987069898670280),(515,46527523642119645494591916106435723284),(516,72846562344929316084162736),(517,628944270603931833339567120488),(519,8855301946572114747451),(520,1121523865665151129),(522,8560212598639050645640),(525,574473699433001613256558190728),(530,11252919251815344201794),(532,584378731015118026148848926885),(546,12986944728738331992096),(547,8892402629445357707420),(561,210015244378174),(562,123159329726664),(563,9445818463006825767088),(571,8781650092566125297735),(573,106390158035979637269012512),(575,106389051217826065685258313),(576,1474681),(579,12396644407632502292552),(580,12396716465226540220488),(584,8892393610151810646217),(585,8892344072205176938656),(587,1008921229322191048),(588,1080978823360118984),(589,1080987069898670284),(590,1067476271016558792),(601,12618009845614873600022),(604,39881586526911834102938031823738617940),(610,1117015867253227609),(618,1008923978503880793),(619,1008923972396154969),(621,93698835389605563578744891),(624,1117015866313211993),(628,3137883),(640,14130777965447310925849),(656,1736884),(663,2515249074904044549931892847280132),(668,106398090135931332913127456),(676,12618144951954360098889),(677,12618144951954359705625),(688,1144037465621479638),(690,76775645059171102991573206),(700,345765104396898556381140339169425426882670),(707,139104932995308),(716,999919527021469868),(717,115461049714214774791528542),(724,38387859393793702656196664),(728,126455112474729),(738,131954818482281),(743,9372062987717371166783),(751,16913317990),(752,12214509622),(753,8892389109850718036131),(769,12214837302),(774,138554573144173),(780,819747501359243321),(781,111225344864159682825822285),(790,138554573168874),(791,1071985916682657962),(793,138554371817629),(807,13208440771110232580175),(809,2555858464789129534723152861593606),(816,846820508370933181112338071636),(819,1144046262788374758),(820,112161730027669),(821,9371999948312939389012),(825,792358093870198121375482757176),(836,945862965659067162234245341278),(841,117111478722713),(842,272378244514546306769840840726),(843,77380439803184168775884975),(845,633898146676441610717519790248),(882,5050899416769077462147403313791158),(898,14093884489946221781051),(903,138551485546642),(904,76473265913203121821540508),(920,1144027566728003710),(921,115461049885357062149365854),(924,14351864145614343290884),(925,14315015698961427202052),(926,1582191371073917402547305542893572),(927,14499483139698522718212),(928,14794631044877875544068),(929,15089787958356128956422),(930,197370860912734),(931,3481897),(932,3514697),(933,3547457),(934,240188780772721991278920130585),(936,38387564200851427920691238),(937,8052928732750802665032831071485976),(938,1860047126223708230),(939,1582216129875072045039775274549252),(940,14610163604140780027908),(941,14698496159),(942,14942204997467551956996),(943,129660762420795607546544150),(944,14351918195407746891782),(945,586854611093760847591421329563),(946,14610172612439680614406),(947,3514711),(948,117111478493331),(949,869297544769216676),(950,3547417),(951,3252501),(952,3186967),(954,3449113),(955,3514649),(956,1144042963648503908),(957,14351972229807048187922),(958,34155954726159423440871465),(961,3416379),(962,3416411),(963,756671265435885608),(964,6288116494234704843226664334442552),(965,1720444882751512638),(966,864793389747920951),(967,130306826412186),(968,3449129),(969,1139515171880214682),(970,3186987),(971,8855473088856519991360),(972,3219787),(973,886434589259121454632554790996),(975,12618144953603694714902),(977,8707921669113622519971),(978,2547993),(980,3449143),(983,3547447),(985,1139516821147672730),(988,981891382267494490),(989,139104060137653),(991,873800593164091450),(995,140204713124028),(997,314469112544483328403635109920),(998,873790697559441448),(999,106663500726372),(1002,3187015),(1004,12138421522945456922697),(1005,3481929),(1006,140204713017537),(1007,3187019),(1008,1035934577795940454),(1009,927837191354384408),(1013,41210611668890151778355659470762082364),(1015,3449175),(1017,9445602264933326889115),(1019,900826588974825544),(1021,1053948976305422442),(1022,9445872496855834173626),(1023,1144020968852832382),(1024,314466089897996491191296180249),(1027,3514721),(1028,1116999371088609400),(1029,3416421),(1030,3449189),(1031,3023207),(1032,14130777979743512600614),(1033,873803341943267476),(1036,3416427),(1038,3481963),(1039,9371999941715869622344),(1040,139104395731125),(1041,140204712665269),(1045,3481969),(1046,1135013769598091388),(1048,873798394140835894),(1051,1589837195895308344),(1052,873803891698974784),(1056,954869784503271508),(1057,963876983758012502),(1058,13208440776058035019846),(1059,1724945184716423224),(1060,13245271212161739063376),(1066,981897980142665818),(1067,130857655943341),(1068,1058466322244468931),(1069,767586904140674783591746961446),(1070,96718234826097957422948393),(1071,8670956121723435049160),(1072,8053252101),(1073,16107044949),(1075,1144019870951612479),(1077,7822257256847622438975),(1079,76171182144862937220243660),(1080,986400480124199067),(1082,14093884491596361850967),(1083,1677910021),(1084,9150593984536293089332),(1085,1117015867252736089),(1086,76171182144862936817508547),(1088,1121528812863496361),(1089,569483248557709473859642834972),(1090,67707741978670179422249049),(1091,76775054691294352141205650),(1092,1008889887535693913),(1094,136347026006057),(1095,1004420376862843026),(1097,1720444882952609847),(1098,14094177265709348806750),(1099,846820508001719015980996952119),(1101,13355951675504417628234),(1102,115461271264297046370148446),(1104,14094177263506634293307),(1106,16107602032),(1108,1080987070838218952),(1110,122609439637699),(1112,1058468521871622306),(1114,1085498367852232860),(1116,819747501359702073),(1118,103366625961301252495564825),(1120,959372835851509917),(1122,2292152470062705267505270049783812),(1124,1071985916682657955),(1126,8855301938875063902272),(1128,8560293671679284551816),(1130,1144037465285902431),(1132,8043744285420178628660),(1134,1541621599501957116888347532460036),(1136,38387453520386983717167145),(1138,12618144956902162472982),(1139,927840490963058740),(1141,8523323606392395554974),(1144,7859218298442515480729),(1145,14093884482799194873911),(1147,959370086870974617),(1149,846777897163530409),(1151,1008926177660534879),(1153,11476992165),(1155,113261375971486),(1156,11437553330685716389913),(1157,12618117935304666701846),(1158,9187564043775398912153),(1160,1616823056242884630),(1162,11437553318590417379366),(1164,815244452293714068),(1166,959366237774971033),(1178,767593554413274295213503217719),(1208,128654940913765),(1211,767598994579597709721581092926),(1270,2064596),(1272,140754468577477),(1281,1153060606586699971),(1307,2564877014765704830246319112414649564812582971),(1317,1736825),(1318,131956831363177),(1319,136355549855849),(1320,1117015867253129305),(1321,6715371514092491055158),(1322,13422796872),(1323,12214804534),(1324,100063678832697),(1325,12885893184),(1326,959377234703327385),(1327,15033376864),(1328,824258248618221716),(1329,14462598659850004201478),(1330,2089281327771555914135819929124868),(1331,986402131136774339),(1332,1720444884026351671),(1333,869299194237984922),(1334,16107864176),(1335,140203504918735),(1336,139104127639708),(1337,34156213174255431560331334),(1338,3383607),(1339,190088477703005431826301587978943439716861740141314151),(1340,15121510078609214046209153087049875460),(1341,113261375897700),(1342,1071985916615409820),(1343,1153060608734486715),(1344,2292169807874229063816968638373956),(1345,11437373172956122243097),(1346,122060489056403),(1347,986391685037809818),(1348,3481959),(1349,31132533394999174846930985),(1350,2089303614319446410256819423412228),(1351,140754468577483),(1352,130305752391836),(1353,13355951676603929239594),(1354,1071985917487964323),(1355,2711877),(1356,878304192523108507),(1357,1720444883154198590),(1358,210021687222334),(1359,197370860912702),(1360,3137879),(1361,33249297426093728133210185),(1362,18776927656597554358921924727409786884),(1363,3383679),(1364,3137913),(1365,140754468823233),(1366,227057674862686),(1367,118761551667395),(1368,314466089897996495039922421782),(1369,1860056470998671439),(1370,1585320401457315857),(1371,11437553318590484504614),(1372,13909137799641668452384),(1373,3449209),(1374,140754468716763),(1375,2629943),(1376,118761551667401),(1377,4685896368825085386790),(1378,13208440772759499882534),(1379,139104396091548),(1380,14093884491596361637947),(1381,113262516822174),(1382,3137889),(1383,1720444883154165822),(1384,12618036868861905264713),(1385,13208440776058035019814),(1386,98966449619093),(1387,118211795427476),(1388,140754468479157),(1389,106389641527148872540430368),(1390,9335137999112041693236),(1391,13208364209916567281737),(1392,118761551470745),(1393,3383639),(1394,1720444882952658999),(1395,1724930340235698246),(1396,38387195238941208670183486),(1397,14093884482798926438455),(1398,1720444884026400823),(1399,14093884482798926389303),(1400,70124486727690471777525896),(1401,72241877839983394625495176),(1402,1139516820946329748),(1403,68010047216050380687458440),(1404,1035937876733141093),(1405,16980517057),(1406,1121528813467713737),(1407,1144024264971460649),(1408,1035945569623547990),(1409,57491281268285738268900803298793144324),(1410,117659824595030),(1411,1891581670068150334),(1412,4685968424769855873062),(1413,4685968426419123314726),(1414,93997229354213564211183624),(1415,14093884491596361900119),(1416,11437274092115052650518),(1417,11843201544227201146905),(1418,927847088032825408),(1419,4685954937063872380966),(1420,111225344855152483302449200),(1421,111225344864161882050404425),(1422,1035941175671111782),(1423,1720444884026662999),(1424,13208440772759567261766),(1425,869298094457921700),(1426,140204713058540),(1427,14093884482799194873915),(1428,1062978718233215141),(1429,16980475965),(1430,1720444884228071518),(1431,106389051208818866363474000),(1432,111225344864161882050142249),(1433,12617996333166656675865),(1434,129207516225731),(1435,2810167),(1436,3449191),(1437,3137895),(1438,3137847),(1439,13208364209916567019561),(1440,1720444884228038750),(1441,16711139381),(1442,106389936747113295601434697),(1443,9187564039927511056585),(1444,15237402452140289875993),(1445,13208377722364716834889),(1446,76775645045663053291151562),(1447,3137905),(1448,14130714927699797540944),(1449,2892119),(1450,4685896365526550503446),(1451,115758226319839991544946713),(1452,33249297426092078463115334),(1453,33249297426092078463115337),(1454,9445872513348911407290),(1455,38386863157014934019563545),(1456,38387564200847579227545673),(1457,1720444884026400827),(1458,99136086636484344456749124),(1459,314470926191660846905272549456),(1460,314470926080962364765501112393),(1461,13872496536163998695449),(1462,38387564200851427920756798),(1463,16913399920),(1464,188574767890526),(1465,111225344855152482161532969),(1466,14228553828),(1467,1724912746170376218),(1468,1139543212782231701),(1469,128656686538949),(1470,128657827389637),(1471,17113743446),(1472,9408956492909703970936),(1473,1736757),(1474,7084401006900703273116),(1475,1139513522209980564),(1476,11437274092115052650534),(1477,11437445232199628939305),(1478,767590530918133632427274805307),(1479,9371950397727291424942),(1480,8781713157804113813660),(1481,4685981958109867327550),(1482,102266661806138),(1483,314470926191660845254394208311),(1484,1720444882482872351),(1485,131957302050973),(1486,16710942774),(1487,14094177263506634424379),(1488,11585127268431583174682),(1489,111225344864161881848815657),(1490,2031828),(1491,123156108107928),(1492,579425458704555281634485403748),(1493,1720444883825385566),(1494,14130629347210839908377),(1495,7896161310237211942935),(1496,9187383865151929393302),(1497,38387564223372725263777840),(1498,8560262138230790037575),(1499,8634031051746795364436),(1500,1153058407294771353),(1501,232759326963731764562383650841),(1502,16913170516),(1503,314470926191660845255535288393),(1504,12618144953603694714950),(1505,5152311464786228860986334154571889),(1506,1139539911093215405),(1507,72846562340426815028764842),(1508,122608164495519),(1509,123157382692949),(1510,129207717552335),(1511,115457101741641099574255671),(1512,65289410679062857581273236),(1513,11437373172956055117849),(1514,115459278781717463817707585),(1515,140754468479163),(1516,65289410679062857581273238),(1517,9187455946388218216472),(1518,1121502422638174372),(1519,8633891473697612832933),(1520,1445725305884565566),(1521,14228602938),(1522,8855491107651666583633),(1523,9298122893429356421191),(1524,6490965342422546231211364666802230),(1525,118211795779737),(1526,70125113957525223174881433),(1527,109962438058089),(1528,8855473106448706035808),(1529,3137851),(1530,14093884491596361588791),(1531,70125113957525223174865049),(1532,1071986469458256035),(1533,864793391560163391),(1534,8855491103255029473344),(1535,1080992561953103972),(1536,3088699),(1537,9371810782839703584831),(1538,8855491120847215517792),(1539,8634085102639039438944),(1540,70125667485961969869537416),(1541,8855473082259450224692),(1542,4685936913868196012102),(1543,12617996333166656446483),(1544,9150639029325103300719),(1545,1117005968963780728),(1546,927837192025522216),(1547,792320012116377257676477235225),(1548,96718677692073663307112473),(1549,9187383865151929393300),(1550,9150593984537367584857),(1551,986399381149384853),(1552,1558297154224234522),(1553,12765583799854018551837),(1554,111225344864161332294426697),(1555,1720444882952659003),(1556,2810185),(1557,118211795820740),(1558,12617996333166656823363),(1559,628946084324729675706699268298),(1560,9777116656828877504516),(1561,886437612311621326649788104756),(1562,13624737989),(1563,13208364209916566904867),(1564,96718234970215894479085593),(1565,1067465274222354596),(1566,1657386792662138897),(1567,17047683198),(1568,14130701413602044862537),(1569,8744621485983115149468),(1570,8191327264457073377426),(1571,103668635911126749116792840),(1572,139104395993269),(1573,963840145957314651),(1574,1117010361305341977),(1575,113261375897751),(1576,1153060609002545301),(1577,71032472549158379721228440),(1578,77379554463061318086918296),(1579,104466155413658),(1580,76169411041232688092774554),(1581,139654889193525),(1582,17046683701),(1583,9445818456959042003104),(1584,1035945575865442501),(1585,72846340934460285912662152),(1586,120410080764061),(1587,1153060606049755323),(1588,837759151493054619),(1589,139101912670389),(1590,75264524574546076341141640),(1591,1544791853705510950),(1592,31435871735624143372337174),(1593,959370087072440473),(1594,1121513417821560985),(1595,123709488275604),(1596,4706088545755149233812123208401032),(1597,589330793994154389098380648603),(1598,14698537114),(1599,12987232960764153921624),(1600,846777347407683748),(1601,1139543212849717450),(1602,1135020367473262716),(1603,2576145827362085644333344142876727),(1604,139103993340097),(1605,7896044216645155479575),(1606,8707876625420566208708),(1607,139103321989308),(1608,1144046262788341919),(1609,1139516820744863892),(1610,12617996333166656675871),(1611,9298023808193998979221),(1612,12175256455500821782597),(1613,945890769034245210119030448219),(1614,345765104640341945218076892606478867955770),(1615,1720444884228071486),(1616,1148547110146531482),(1617,9372022455321329320094),(1618,1148521271623278762),(1619,140204713017569),(1620,6826119565521689288866),(1621,9334926305739763105938),(1622,860290344910356643),(1623,38386973832974677137874969),(1624,139104396083425),(1625,62266837857597603114631314),(1626,7822239234750920949799),(1627,1080969476370210990),(1628,1720444884026613847),(1629,130305551278274),(1630,851279295821291666),(1631,131956429430987),(1632,8043739782374401204373),(1633,1153060608734486709),(1634,140754468872379),(1635,112162871140533),(1636,918837140670292132),(1637,842274297536159913),(1638,7261731582377901772452075353735226),(1639,13355951676603929239626),(1640,1139515171880214698),(1641,7121289991998452179101),(1642,534854781291855223646099546248),(1643,927840490963058813),(1644,927840490963058789),(1645,120410080764051),(1646,8560118005452406923303),(1647,14462751801482010001480),(1648,986391685037899923),(1649,11806767423241975169072),(1650,140204712927420),(1651,108207716049329909171789894),(1652,103367843513966311968006217),(1653,1042410198431631080660755185737),(1654,1080973868778971237),(1655,102265051635863),(1656,14362001493),(1657,12483723322),(1658,9445854494552758141129),(1659,70126220762172394527023240),(1660,109414797284651491606233195),(1661,9445746390017477181599),(1662,16912908340),(1663,72845197051658138817970329),(1664,8634112153374935605300),(1665,8781708647058667856059),(1666,14698406047),(1667,8486367065098930667583),(1668,13208332667674530603049),(1669,616558220159672806966648078482),(1670,139104932946113),(1671,140754468823221),(1672,8707921659766498492578),(1673,8191340774156578275486),(1674,14093884489946221781047),(1675,4685968447862754492454),(1676,38387453524891684802379814),(1677,12618036870511575359561),(1678,1013427027838517396),(1679,314470925933374899177248170057),(1680,11437553318590484504598),(1681,945862965659049147835735859294),(1682,1067456477927940244),(1683,13872496536164938293273),(1684,103366958043229176145305673),(1685,628946083992616211589131386932),(1686,8265096218101628436561),(1687,626463553862685261213461602450),(1688,9371810782839703068731),(1689,67707741942622137526788159),(1690,9372067517709103513774),(1691,139104395993275),(1692,145655974592827369775372087065332959723524),(1693,1121524415421202592),(1694,139101912670395),(1695,557140121031340029752542199960),(1696,65893504672012992762839186),(1697,67103463590368790980288686),(1698,14362288214),(1699,16913186902),(1700,14362771542),(1701,23204159875855986141425903758166456529158406996071),(1702,140754468872373),(1703,846777897163497635),(1704,864791194214801465),(1705,986405429940093114),(1706,1058467972921122988),(1707,130305349746844),(1708,117111143178397),(1709,8191327264457946112150),(1710,123709353566356),(1711,1067470223098527892),(1712,213310087954441),(1713,153823748380749206129592357108796140601348),(1714,963883581633183830),(1715,140204713058485),(1716,1144045711958466686),(1717,2064505),(1718,9371954865034578108441),(1719,869298094726373530),(1720,15827743316089602965536),(1721,17046683769),(1722,1157548814259364036),(1723,869298094323605668),(1724,15532703502797858340889),(1725,1035894441795960905),(1726,15436062822),(1727,118211795656857),(1728,12618117935304666701894),(1729,128657558904986),(1730,8892402629446632571036),(1731,5152326321881675633140641840980141),(1732,76169927568074002436178066),(1733,94909827262544455701856282),(1734,986391134141128853),(1735,628932179943634501063454998674),(1736,117111478845593),(1737,138555109081189),(1738,2064632),(1739,16913465524),(1740,945862361195968200433082531943),(1741,15839428796),(1742,1008923978503487577),(1743,1053968765165625444),(1744,16644751446),(1745,16644964464),(1746,139104060276929),(1747,64080005230591513344573586),(1748,1008923972798808159),(1749,76776124715054914449703099),(1750,14094393464882962882654),(1751,108203030301612311140818985),(1752,139650057355365),(1753,1117015867252310105),(1754,17047126142),(1755,70730646521744047106408486),(1756,8855473093253559672903),(1757,314469112581547970930959638598),(1758,5152356033651507408396471498244220),(1759,8486511197879192567903),(1760,17047715966),(1761,9372081019710214209631),(1762,314470019275912681901095575593),(1763,2064564),(1764,13356014728648047026250),(1765,1121499673456353444),(1766,102265185853589),(1767,108207347321663496534188132),(1768,1121499673456353443),(1769,10201243672),(1770,38387342844427242545012777),(1771,139654889635966),(1772,1080994218401947820),(1773,77077507286426321207722147),(1774,918840439003709588),(1775,779216205366214819),(1776,1153060607526346933),(1777,628949710917721023873827979302),(1778,8855365003568129228912),(1779,1860056472273870910),(1780,5152326321277028228868244218740788),(1781,136904298897604),(1782,141303956119764),(1783,129758144225455),(1784,115461271246282647860666462),(1785,945862965659049165430069387326),(1786,5152326321277028174812952854331476),(1787,9445854489604351402137),(1788,5152301556430506474412395380015230),(1789,842268249215500451),(1790,9298212981914779746415),(1791,2064437),(1792,14093884488297558556734),(1793,76775645036653097404719207),(1794,71938096822548198619160739),(1795,846776247090618516),(1796,16644522042),(1797,1121502422705283220),(1798,8634076146023091421330),(1799,8855473085557985108026),(1800,7261726630617744612908877915062376),(1801,1080992568865448047),(1802,1135043459365060766),(1803,122060489162949),(1804,138551083073700),(1805,8634076146023091626146),(1806,1616862092395864126),(1807,8633923006041897058458),(1808,819738703186133049),(1809,136351522422885),(1810,16644472952),(1811,2031796),(1812,8191340763710613635231),(1813,14094456488886245638244),(1814,9372063005311704694879),(1815,945858734049547451274579796062),(1816,7084387463658375430199),(1817,1144046254197366884),(1818,8633941019887630368831),(1819,31133049917344037596487721),(1820,9150548940841559203929),(1821,918833841128644764),(1822,74961665921339462379929781),(1823,122608030015637),(1824,70730388681719761126072506),(1825,948300457066335172313766887449),(1826,120410080755861),(1827,9445854489604955480217),(1828,7084387493899240202298),(1829,1013430326239125663),(1830,136351656484918),(1831,16644489270),(1832,58337681405931763935813792),(1833,918840439003750564),(1834,123709353795737),(1835,115461271246285942704291899),(1836,64685132308756622771953753),(1837,13356212887031785545829),(1838,628948501622894511958939983934),(1839,75263454537274165730443410),(1840,12483272762),(1841,126455917625445),(1842,15436513382),(1843,138555176788153),(1844,38387564200851425974476841),(1845,767587509710569431545368182843),(1846,113811936993429),(1847,1053962722549907605),(1848,139650057355389),(1849,886420080894709274208178593844),(1850,5152326320066700285549632944062524),(1851,986407079945781434),(1852,999919526887252140),(1853,623994323835375601401323315324),(1854,1878061525001658442),(1855,977384485380456601),(1856,8670956106328527184019),(1857,959372836052836505),(1858,3137899),(1859,9372081028500267327591),(1860,7464521016093097188125774514569320),(1861,117111143178387),(1862,8634112156673470488634),(1863,756688308402659385),(1864,1148557008301703387),(1865,1139543212715417788),(1866,139104932995253),(1867,123709353959620),(1868,846777347407716521),(1869,196819561537543),(1870,968391030020538392),(1871,139104060276917),(1872,8892393605753562800324),(1873,112162871017627),(1874,13208364209916567232591),(1875,9150512907099087233144),(1876,8670956115124821647541),(1877,767595366990482119991082410043),(1878,7464521003397973985507378178359354),(1879,628941247698942853625515139157),(1880,140204376522806),(1881,1139547610023706843),(1882,116561118273600),(1883,14228652096),(1884,139104932602037),(1885,9445854489604955381913),(1886,15436775526),(1887,16712081620),(1888,17046683733),(1891,56830784921437456309525895453088342041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2223197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27044ea835115d1 0x3b0e50c89a913f6 0x1b9635f86c10dc9 0x1782762c6bb0751) (w 0x21841f2834507f2 0x14ec4728ab5095e 0x1fbc59c87a90c82 0x25f21a2c7a9171a)) (q (w 0x1ea41a289271d8e 0x2144403884d0fde 0x39ac6788641173e 0x36745cf884d0f52) (w 0x1fbc44b43458c82 0x37cc6df898b109a 0x21866ce8d31068a 0x190429d8bad1a29))) (q (q (w 0x26744cb892512f6 0x1b0443089a51342 0x3afc3688d9d14da 0x1b9476286bb1a1a) (w 0x3afc11e83b913da 0x13547618a2e847b 0x266468f89a28773 0x225e4cd89a1133a)) (q (w 0x23964e78ced146d 0x225c47285ab1a95 0x14843608d0d0772 0x1b9435d8ec5047a) (w 0x1afc75e8ebf13da 0x2eaa11ec9ed1d66 0x6b42c943b98a76 0x19140d48592835b)))) (q (q (q (w 0x225e1758bf68dcb 0x1cec53186e50e71 0x1c4c6b446e58e7e 0x11062208c988e27) (w 0x38e21fbc47107ed 0xb5457a4a378da2 0x2ad617c8d3094db 0x380a5c6c4c91a51)) (q (w 0x19941804bf78b1e 0x32662618ad08603 0x2cba5eac2f917a9 0x16dc1e04b2f8a4e) (w 0x68e2d381a28783 0x33d234bc3650d2d 0x17ec3b14ced8e5a 0x33d672084a28ec7))) (q (q (w 0x202127c365049d 0x168406f40818586 0x30361f28c0c81bf 0x45a1ccc4f50731) (w 0x13245744d159a5e 0x1e03b800695d3 0x162344c6fb0d11 0x6401e42c98592)) (q (w 0xcb61968cd2807b 0x36ba5fbc67117ed 0x169456f4cd38b5a 0xe6639083989a3f) (w 0x37ca68ac00f1a29 0x113c24d4d298df6 0x34c631c89e69a5f 0x168431c860b14e5))))) (q (q (q (q (w 0x352e005884094e7 0x24006800b0fed 0x53c0a28bb09ad3 0x10c2ed88d10ace) (w 0x346a541458a0a 0x14141b04d4b8012 0x39844d64daf85de 0x37ce3598c849b7f)) (q (w 0x1276351849d0d39 0x106a34ecb3717a5 0x12544408e03808a 0x13fc62f4e3989fe) (w 0x1bac36082f298bf 0x37de2eb8df685e7 0x1baa720c107025d 0x3ace1768e6b8bb6))) (q (q (w 0x16845d1880f167d 0x21840a28cb4901f 0x309c4268ceb1392 0xd444f485310ea2) (w 0x278c36089b313de 0x259435d8bbd1d2a 0xfe23a8c23d1706 0x26244b2cb33166e)) (q (w 0x5142bc4bbd9262 0x13045af89631242 0x302c4b9895d15d2 0x14c44bc896b12c2) (w 0xd147604579956a 0x23944ed4345828a 0x218c1a28a770b56 0x3afc35d857913da)))) (q (q (q (w 0xd165c1823d0ea2 0xd143a886bb1d5d 0x21840a28a76868b 0x1ea45c5894b1602) (w 0x27ec4c18d23109a 0xd144b38a01136a 0x1aec11e853113da 0x2f8c3608b831d7e)) (q (w 0x3ae44f641459d7a 0x5142bcc521068b 0xfe43d280d0828b 0x2e923a8c15f0572) (w 0x9440e14145828a 0x264a3d2c1f303de 0x1abc4dd46038c06 0xbfc079852290c3))) (q (q (w 0x2ad4384884b0f06 0x2a3c1d48e130d82 0x1bd4687831318d6 0x14c44f68e950e42) (w 0x218e290823d0aa2 0x125437580630835 0x2ada472c72b09fe 0x218c5f14a77856e)) (q (w 0x2c062818cd490c7 0xc26004800d0611 0x1bfc1a486371191 0x10d430348c98e06) (w 0xc06332820f0602 0x38a45c1c4351a85 0x43413f806b0abe 0xc040878ca08abf)))))) (q (q (q (q (q (w 0x32141b8855e8603 0xac0168c708abf 0x16ac4244ca1805e 0x212631c84851696) (w 0x20adc15b0ae1 0x358406a4ceb816e 0x358603582829a87 0xf8c2c84e298336)) (q (w 0x1214552868287c7 0x1f6c3a987649d5f 0x3af61f08d088ea7 0x331c02c81091c3d) (w 0x3b0e42489b09d7f 0x6443dd86250591 0x8dc6c38bc48593 0xa3a164c2c90326))) (q (q (w 0x343c1648bc58dba 0x10d45a642c9865e 0x22b645685669d8b 0x18d42288b350eb6) (w 0x18d2762c4351d8a 0x10bc663478f8f1e 0x8c2b381e51792 0x1c3c087878f1aaa)) (q (w 0x1b440a281911d8a 0x8d46c3830a9793 0x2f240c98903046e 0x7925e4c6d1028a) (w 0x43c3c785250046 0xcac2178ec50e1e 0x34141bc4023998e 0x29c187830d041e)))) (q (q (q (w 0x8c147829505d2 0x148436082c91792 0x10a2011c6d1028a 0x4245388e5f1b0e) (w 0xcbc6688dd1061e 0x8c4f68211001e 0x8e36881450a42 0xa0a0f2c7151a1d)) (q (w 0x27b2164c2e70bb6 0x8e290802303ca 0x79632c820f178d 0x8c107ce9513d9) (w 0x178c66340238a42 0x195c005810d061e 0x79610881e5178e 0x43428d88ad110d))) (q (q (w 0x387c3dd84510896 0xcbc6e581911d7e 0x1c1a108c6d1028a 0x16b45d4432b9c26) (w 0x28845128a2b12a2 0x37d4292c6b50853 0x8c10886c10bc7 0x2f1437942118a42)) (q (w 0x338470f83530452 0xcbc0118211021e 0x27b436881450a42 0x1b0401185e28423) (w 0x1b440a2832f1ba2 0x8e4f682110a42 0x8c4f6832f0f8d 0x83c36881450a42))))) (q (q (q (q (w 0x33c44ee40238a42 0x83e65a8b16828b 0x8465158e33163d 0x8e29083450045) (w 0x1bc21a2cbdf1205 0x8e41a345e394fe 0x8e35f8022868f 0x26f44a28dd5137d)) (q (w 0xcac5d581de8f1f 0x2eaa195c32b1a0e 0x3a223e3c573159a 0x221e40c882b0bde) (w 0x263a456c3790615 0x29fe4c4898d0c16 0x2582566c6b712b9 0xadc49f4bc58d72))) (q (q (w 0x182c5d142b18562 0x2f265178953178f 0x33e2590ce1d1641 0x28b25efc6090dde) (w 0x20ac67389bd1792 0xcac426884f1672 0xd545904bc99c26 0x339e483828299c3)) (q (w 0x38bc4508e490e0d 0xa841338e309143 0x268c470897a99e3 0x126a67cc9971286) (w 0x341620c8417089a 0x372e2b9867b0719 0x166e2cd8d070e05 0x1e926eac6af1261)))) (q (q (q (w 0x21844e24197832e 0x2d5e5ab870290c3 0x264a152c2a5061d 0x26b44e289591716) (w 0x261c5c5894e9c3b 0x7c24a7c9a11372 0x24143ab4e2f836e 0x378a3abc87f1186)) (q (w 0x28cc4ac8993034a 0x3a1c0a08dc49bc7 0x28cc52489591326 0x392c281816e9b8b) (w 0x113c54785830afa 0x1bc45eb83331a7a 0x2e0a2c1c7210dea 0x1925c1c06b00da))) (q (q (w 0x2e0c0868a8504fe 0x25641bf899284ff 0x27fc51989d91276 0x2bb67098aec86ff) (w 0x8c2c1c58313d9 0xf842d58ce09707 0x210c41c87ff1062 0x1fec3fb80150fc2)) (q (w 0x1fde70987008fc3 0x276c52185ab07a5 0x1c842f143d3946a 0x20e601189ed0fff) (w 0x12e459c86b91865 0x12e4426832a8973 0x1bac0f380ec8973 0x2c29282f11c0a))))))) (q (q (q (q (q (q (w 0x82292c6670fc2 0x3b40f381dd0622 0x37d20eec2f10dd6 0xc1418381dd0a4a) (w 0x12e42818a030a46 0x112c66d888f0152 0x1bc4199832f1a7a 0xf442a987210dea)) (q (w 0x199c36080230a9e 0x2e0c298883907a6 0x5b458040a993da 0x2f5c4f641dd85de) (w 0x2a601180a90e5e 0x218a0f3c6af1359 0x8c05483058af2 0x32143588d4a8153))) (q (q (w 0x80c73c80668623 0x1a8a105ca850416 0x2d0c4bc425384a6 0x7c04087fa87a7) (w 0x305458a800d163a 0x8dc685408191ce 0x9ce1398a208973 0x42408789031cbd)) (q (w 0x27b2292c30d0616 0x2a605480231a6e 0x2542333c9711445 0x273c51089891d7a) (w 0x9cc4e746b193ea 0x2a4182427395f2 0x154c13f40a98046 0x1f862478c5484ff)))) (q (q (q (w 0x1baa3fdc42b08a5 0x13fc2ed82e71bda 0x20e629080230152 0x361c1bc85531aa9) (w 0x2cec66948439bde 0x25644c98a3b15da 0x28cc5248a41138a 0x223e2d68b3090c7)) (q (w 0x1484292832f13d9 0x95430345259072 0x10bc7258ca306f2 0x14c74084b884ab) (w 0x210c12a8cc70c6a 0x1bd212ac0230ffe 0x1ffe39084b9865e 0x210e43186af0851))) (q (q (w 0x1b0429282550ffe 0x95601185211072 0x78c18886590d45 0x39c62f45258baa) (w 0x106c29280e785e6 0x125413f8afd0a9e 0x175439586eb1a6e 0x8c05484ff04aa)) (q (w 0x328c129837884ff 0x9fc57e855304a7 0x175439586c1092a 0x9fe01180a904aa) (w 0x95c31983470615 0x78c18886a30d4a 0x154c20d80e70baa 0x34dc24a8afd0a9e))))) (q (q (q (q (w 0x9542ea872b0dd6 0x9fc01180a909fe 0x154c0a1858481cf 0x153c5a3414384a6) (w 0x1b040a180e711ca 0x95439585d5092a 0x39e01180a909fe 0x380a0a1cdd51275)) (q (w 0x1cbc27f8eb30822 0x1cbc5eb839283c7 0xc3a129c02301ce 0xa44481816d014e) (w 0xb8c34b82810756 0x3acc1298bdd0646 0x39c39780a909fe 0x153c67640a78046))) (q (q (w 0x29c6d785d51c72 0xc1401180a901ce 0x2a635f80a78046 0x39e39585d71d75) (w 0x2fb2129c81f13a1 0x8f212ac5db05e2 0x8c05485510b06 0x8f635a8a7a8047)) (q (w 0x262429d8ae7179d 0x284a12bc9f51456 0x287a13fc96b0d6e 0x1af40114281980a) (w 0xc163918bd685e7 0xc462f78e850e01 0xc3a1a3c63b0c16 0x18ec1884393840a)))) (q (q (q (w 0x26ec12b8a128757 0x14965ff8a2a84af 0x82610486230c01 0x24c22c1c85b13b9) (w 0x18ce4fa898917a6 0x2a3c66d469792da 0x8f611e8d4a8d47 0x1ffe4d686b312bd)) (q (w 0xaf405a89111a11 0x34a40fc3e1034a 0x3b0c4da40d38126 0x12a241cc9bd1372) (w 0x378437a8003197a 0x218e00184a290b7 0x26c44a2881f12f9 0x23964de8927136a))) (q (q (w 0x26244d1875113e9 0xc72488ca131262 0x29ea18ec2a1157e 0x20e44df495f8d6e) (w 0xb9c66548399382 0x181e61a860692e3 0x3062501cd591b8d 0x1adc4e74a859626)) (q (w 0x4a42524aed92c6 0x198c6814af982e6 0x318468246638aba 0x2be657c8cd495fb) (w 0x371a580c15f1261 0x296c4e14b1385ce 0x289c3098a449687 0x1aa460946139472)))))) (q (q (q (q (q (w 0x1c5c0c34b4794f6 0x20ea5e7c25d1707 0x3652443c835110e 0x2e0c6ca4bd39d22) (w 0x30162db8a2697db 0x28c260cc5c1139d 0x28e450d8a3f1092 0x1bd2619c9d713fa)) (q (w 0x32f66ca8c6798ce 0x30ca670ce3d0901 0x28e451f8a270c16 0x30ca670cce11867) (w 0x32f46704c338902 0x1b0c2ac85510e1a 0x1c6c3fe4cbd8d76 0x310e5cd8c428ffb))) (q (q (w 0x33b637886f51bc2 0x1aec6ca87fd0e1a 0x2a923fecbcf197a 0x38f46cb4bcf82ae) (w 0x340e38d8abc997b 0xc1e1838a910ded 0x146c3618c3519c1 0x338636286bb0ffa)) (q (w 0x16be2d185af139d 0x1aec6708b831979 0x1b143fe851b186a 0x9e40c881f29707) (w 0x342e748825c99c3 0x28823fec7fd1706 0x2a044fa4b838d52 0x1aa451289cf1426)))) (q (q (q (w 0x38f41de8a4f1706 0x294436185310902 0x2a062a886bb0ab2 0x27c0338a711721) (w 0x3914284842f0132 0x32f425484a310b2 0x12143ec83ff077a 0xc0433283e10b56)) (q (w 0x286c51889fd147e 0x1ff454089d71702 0x1b0c2ae83d10a62 0x1aec2ac855114a2) (w 0x2aaa1e8c6bb17da 0x385c68943ff8e36 0x66631381988abb 0x40c538870b18f5))) (q (q (w 0x2cd428d855d085e 0xf443fe8abd0a3e 0x267468f89a28abb 0x147c56a84a88ccb) (w 0x216670b8e3c8e17 0xc0433181990abd 0x157e1e887fd1aaa 0x157c35d855d1b2d)) (q (w 0x1aec42c455d8d4e 0x1576362855d07a2 0x342a2afc6651331 0x388a2aec55d07a2) (w 0xf443628e171c7a 0x157635d855d144e 0x1aec2ae83d117a5 0x112c100852287a3))))) (q (q (q (q (w 0x1aa42034201879a 0x157636b883d0eee 0x1c346f046638126 0x26243c686328ccb) (w 0x1ff61f683ba8c67 0x216612e86650901 0x2a0674f8c6b1a49 0x1bd410082390c61)) (q (w 0x1102100cde10de2 0x3892220c3af152e 0x365242cc6bb10b2 0x199642c86bb0cca) (w 0x3a7c42cca810c61 0x57c15c80d0952f 0x2e0635d8e2681a3 0x1b1c6a88c1d0cc5))) (q (q (w 0x29746818c2b0952 0x2e043618a4f07a2 0x3292331c6bb0cca 0x7646ef420b8416) (w 0x198e3318d6a83b3 0x24c43d8a4f0ab9 0x2a0416386c50d86 0x1a4c2cc82370d8e)) (q (w 0x199435d8d030f76 0xf4433183cd198e 0x76414242c79702 0xc2c11d8cc906d2) (w 0x16641058205031e 0xf441e68cc71c36 0x199433182c70c5a 0xd245a441d99702)))) (q (q (q (w 0xae4068830b0ee6 0x27f460e80931322 0x146c4e18dd9045a 0x1eec61584a90d8e) (w 0x24e450d8d03065e 0x365435d83d114ba 0x1aec0ec8b810cca 0x3445a487728417)) (q (w 0x24c1a489fd10f6 0xc2c15786c51322 0x30ec49c86c71502 0x16644e1822d046e) (w 0x286c68187bb0d26 0xf441e68cc70d76 0x1aec0ec820b1b2a 0x1c2a0eccb810cca))) (q (q (w 0xbac5ec420b9b22 0xa1648889ba8477 0x28ec520889b1465 0xda67378a96858f) (w 0x7645c083cd1b2a 0x198e35d83d10cc6 0x27f460e80930ea1 0x340c61584a91386)) (q (w 0xf4452e89391436 0x26ac4c88d950d76 0x198c0ec86651702 0x364a332c6c70d76) (w 0x19941e68a2706d2 0x1aec0ec8b810cc6 0x154468541d987a2 0x178a0ecc1d906d3)))))))) (q (q (q (q (q (q (q (w 0x1d4449c45518e1a 0x26ac4e1899113fa 0x1b1c24086639436 0x3a7a332c09307fe) (w 0x10bc3328d5914e2 0x12fc27d85511c8a 0xf4435d84a30952 0x97612e855903b2)) (q (w 0x82e12e820b07a1 0xc0603583010221 0x1aec08681991c29 0x1aa4331455183b2) (w 0x1b1c6ed8e53050a 0x194361818f040e 0x24c18085511a26 0x30ac2548059097e))) (q (q (w 0x1a4c6ac8e8b0946 0x146c28f842f0416 0xf4435d8a6f166a 0x28ca103c25d03b2) (w 0x664088420b8b22 0x18cc4b6411180b2 0xa16438851e84bb 0x343a180c5bd12a9)) (q (w 0x76435d8d950e1a 0x390453845519702 0x3a7c635876902ea 0x156604d83d107fe) (w 0xa54148818d05ed 0x29c401a80a30d8e 0x340c74f8c6b0d26 0x7646ca83d10d76)))) (q (q (q (w 0x15445c083cd0792 0xd635d83d1040e 0x3654007810b0ab1 0xf345c08551006a) (w 0x7641e886bb040e 0xd635d8bed06d2 0x42e1d380e10745 0x27844e68c9913e5)) (q (w 0xd45d241d9942a 0x1bd462186f0806b 0xda669689e8840f 0xf7458c8bcf0ae5) (w 0x1aec01a43a3890a 0xe9e35b89ba806b 0x2b344c443d192c2 0x156646689ba8aa3))) (q (q (w 0x16f648f89651281 0x16be2d78d7b13a1 0x3aba319c3170e7d 0xaec5294663984a) (w 0x14f629e8c948ccb 0x3062386c2bb1375 0xd2c4dc47518b6a 0x275a3b4c9a1130e)) (q (w 0x27523a8c751180a 0x1d4451f8a250b76 0x22343c389568ee7 0x28fc1808a248f0f) (w 0x1e344c443018f0e 0x21c605b80888f1b 0x233613486110cfd 0x70a488c2290429))))) (q (q (q (q (w 0x253c50a494182f6 0x25141688926929f 0x294e0068de492ab 0x389a52ec2b91271) (w 0x365401a87371bc2 0xc2c4758d8e94df 0x19a437b822d046e 0x2a5e1e483cd1a7a)) (q (w 0x25d44848e551271 0x2cd635486b71386 0x273c15d84cf0dad 0x368459a8a271376) (w 0x1a2442687a91576 0x30fc7278a970ea2 0x2df46c184a519b6 0x14c401a8d750aee))) (q (q (w 0x133e2a9854f0a9a 0x34f427b8a8f183d 0x319c37a84a30952 0x29bc6ca84cf1bc2) (w 0x154e3548a24899f 0x1cda267c4cf1b45 0xd467a8ced0aee 0x2e942678d9514df)) (q (w 0x100e01c8402899f 0x148c61984eb15a9 0x34f425184a9151e 0x378410086f518ce) (w 0x2e9401a873714de 0x8042a686ce8403 0x8062678d95006a 0x1bfa267c035187d)))) (q (q (q (w 0x149426b8847908e 0x21e2537c0350d52 0x21e625f887b15c2 0x268c4e78609190d) (w 0xce474186930dee 0x12042928a131262 0xd453782c10d52 0x22244234a6f94ae)) (q (w 0x12043548d7f0a4a 0x3a72423ca6f006a 0x211c16084810d52 0x14c410084cf14de) (w 0x1a4c49848479c9e 0x262416082b514df 0x12045998a6e856b 0x1b2454bc4d713ea))) (q (q (w 0x2624596884d0fde 0x1d442da8a2b1446 0x154c2988035108e 0x1ca40394847974a) (w 0x1ca456c848080e7 0x2a5c0b84b358402 0x1b5a0b8ca211312 0x35fc44489310582)) (q (w 0x1fbc55d81710902 0x288c4c48b2d109a 0x14c401a84cf0d52 0x211c5d28553149e) (w 0x2cca0b8cd95166a 0x24e436489fd10f2 0x133e35b89750d26 0x264433e848513ae)))))) (q (q (q (q (q (w 0x20ac42687ef0c16 0x286c31d8b2d109e 0x211c2678750908f 0x2cb442687ef1322) (w 0xd45238a3f0a62 0x1092267ca271472 0x874136847d0762 0x19f406f884519a6)) (q (w 0x293c5188bb30c36 0x20ac4268b390c16 0x20645498ccf109e 0x18ec5138b2d1096) (w 0x133c5d24425947e 0xdf42858a1b084a 0xd452385311322 0x1cc5d244259472))) (q (q (w 0x8040b88a45084a 0x183c308852e82e3 0x2d1433e8573023e 0xa8208fc4dd090a) (w 0x35ca09ac137026a 0x1c3436b4137806a 0xd544dd42018d52 0x4dc31d8701199e)) (q (w 0x20cc55388351032 0x13dc49a42018402 0x22b2212cc350946 0x1b40378d3d060e) (w 0x2dec2248e6f024a 0xd42798e97094a 0x28f40ef8424899f 0x139420e80350402)))) (q (q (q (w 0x354436b883314ea 0x30d425184bf09ee 0x263453f8dc883bf 0x20d440c81df132a) (w 0x107401a87510dae 0x128c27b8d51097e 0x29d448441df986a 0x27ec2dd8b6b1066)) (q (w 0x290c4e0898f144a 0x35440ef89d5126e 0x30d425184f709ca 0x77e01a8737099e) (w 0x284c15a811f139d 0x1aa436b8c3d10fe 0x214455d882b100e 0x142c596884d109e))) (q (q (w 0x221a08fc63b093e 0xb045b586f70c12 0x13ac38589310672 0x128c3548da9139e) (w 0x1cc28d841d186a 0xd240bf42018c76 0x16462285a9046e 0x2884092808d1b4a)) (q (w 0x129422483c91cde 0xad42738c2b0d92 0x147c08f82011b52 0x47e28d86a900e6) (w 0x2cb442687ef152d 0x293c3a886c91b52 0x77c03986a9023e 0x5c455e851f0a36))))) (q (q (q (q (w 0x1aa4511411f826e 0x36c20c411f823e 0x27e436484bd004a 0x30fc1d58a170996) (w 0xd241ca8cc915aa 0x369411b8609064a 0x1124737859908d6 0x128c2528b7b186a)) (q (w 0x32fc20e8035097e 0x2af428f81df00e6 0x47c52b40258a36 0x962a98171004a) (w 0x3652039c441058d 0x1a1c37b4025804a 0x14ac3a6411f8dea 0x15ac2568a1111aa))) (q (q (w 0x28c11b8058826f 0x1bc20bfc2911992 0x1c8c37941df8e42 0x72c59f42018672) (w 0x37e20e5c2b7034a 0x230215ac6bd0d7e 0x1ba414842c785c6 0x28c02a800318d6)) (q (w 0x23c45d240039ab2 0x2ee46ca43ab9836 0xbac148839f15ea 0x6cc0f7439f8756) (w 0xce01980c9031a 0x113419b829700b1 0x2f4420c841702d2 0xe8214bc2eb0086)))) (q (q (q (w 0x1ac13a81f11596 0xaac0e143ab80de 0xaae1d581f10742 0xeae28284fb1749) (w 0x6e60dc827503e1 0x113419b8e5100b1 0xfb404e8419082e 0x5340b1806517a2)) (q (w 0x10c67b83ab017e 0x32205fc5d305d6 0xa5c04b86cb0d92 0x6e405f8c4f07e2) (w 0xeac17580430ba6 0x16413b82aa817f 0x53604583c7066e 0x2c01983ef1811))) (q (q (w 0xce009818d15e2 0x313c06482751c5d 0x53420b83e907d6 0x27406c80330116) (w 0xbac02180a1012e 0xce1cf80bf0756 0xa3402c844f1b35 0x1b420d87a50322)) (q (w 0x31405f80c30086 0x58c5e8809d11e2 0x22e1d582eb0066 0x23c4045801318f1) (w 0xcc03680c502c6 0xce05f83ab0086 0x22e0c683391b4d 0xcc05fc5db1749))))))) (q (q (q (q (q (q (w 0x5a45e840338d26 0x1bda061c2eb013a 0x104c2ec848b1a5e 0x225a062c3c7082e) (w 0x1640c88277017e 0x32ac19c8af7018a 0x25c05080c30116 0x10c175803301da)) (q (w 0x42c3918ba4817f 0xfa400682750672 0x22c655823b02c6 0x3b404b80a10186) (w 0x31602182eb0066 0x31456582551749 0x58c1f4800d04ea 0x30c0458cab0476))) (q (q (w 0xbac07680970142 0x22e05f80330086 0x2fe2b180350acd 0x3b4050808b13d9) (w 0xeac019804305d6 0x22e2928e2a8067 0x30e63583cd0955 0x284a062c5551ab5)) (q (w 0x3664f18a050a4e 0x286450a8b41143d 0xf9c04288708217 0x1d6446287d70002) (w 0x8741d8850f0e7e 0x14a4549889b02f2 0x11642b687ef0a5a 0x14b40ad4085890a)))) (q (q (q (w 0x56e4b28994829b 0x58e05a84cd0965 0x5a658b8e351a31 0x25ea11dc8fb00b1) (w 0x2574491897d058a 0x2e7c724870084eb 0x9d613a898684ef 0x26a44d188451349)) (q (w 0x4ac09f8172852f 0x153c246857c8257 0x315c64b830c827f 0xb1655a829e8557) (w 0xbae6018ab51c91 0x328a1cfc3490616 0xeae187830b0292 0x2b921e3c5270e99))) (q (q (w 0x2cf41fc43e98a02 0x140457543eb95d6 0xfa21f7c99d07db 0x27144c98a491b86) (w 0x24bc1fc89a087d3 0x26221f8c9b9130e 0x1abc2588931016a 0xfa61f4893a8827)) (q (w 0x1292212c3190c65 0x53c077444189ea 0x11ae2a18b6088b3 0x23a245c4510675) (w 0x261225ec6410b56 0x14ec2998995006a 0x23f401a891a899f 0x14be16f8cca8a03))))) (q (q (q (q (w 0x155620d88d10af9 0x34ea263c4c712c9 0x283a2b1c41102da 0x1c0c61f45678d5e) (w 0x31da2b6c7c1154e 0x16522ddcac70146 0xfa44ff4633951a 0x1ba64a081f287d3)) (q (w 0x1ac20d869919fe 0x2ee41788af900da 0x29ea385c4fd0086 0xb8c375470d8b46) (w 0x1046208872f15aa 0x221424a85cb0831 0x2401b80211cb2 0x29ea2e5c00b001a))) (q (q (w 0x1b242e580150b6a 0x24005800d097e 0x16d435e88088b6b 0x16d6005800d0012) (w 0x16d458e85a514f5 0x1c2c26687e28b97 0x106424a80e51aca 0x169c3e686c11102)) (q (w 0x30242da8b1d0f9e 0x2401b80210b3e 0x35a425f800b001a 0x29ea2e5c6bf0b96) (w 0x172c00a87518b42 0x2c74005800d0012 0x1c3460945cb8b6a 0x16d62da8b1d0b96)))) (q (q (q (w 0x172e6728239194d 0x5ae04f816b01d5 0x1cc2386c5d518c5 0x176c67348099cd2) (w 0x3400580090042 0x1aec404801e908f 0xdf44238c150d82 0x1f3c35e8b1d0ce2)) (q (w 0x340058009168e 0xdec6558cd89013 0x1f3c4048b15108f 0x2026006800b0012) (w 0xe642b480e10b01 0x34141bd8863094a 0x1b8435d86bf0dba 0x3400480370042))) (q (q (w 0x8f45a384bf0016 0x32ca070c6711012 0xd545c9437b85d2 0x3943f181dd162a) (w 0x35941f084c909a2 0x1afc00f8b1d0e62 0x8436086bd0d76 0x2d1c006800b0012)) (q (w 0x335a070c0e11ad2 0x8462780ed0142 0x12fc006800b0012 0x1c340724399847a) (w 0x8426884cd1ad2 0x2d1c35f8d65006e 0x24005800d097e 0x202404c0e114a6)))))) (q (q (q (q (q (w 0x5cc39280e700f6 0x2841cc8129105a 0x313c35e80ef01da 0x3400580090042) (w 0x2d1c11e85b5097e 0x20243f180e114a6 0x2d1c40487e306f6 0x206004800b001a)) (q (w 0x7746b484c901c9 0x1afc6b280211b5e 0x24005800d168e 0x20243f180e114a6) (w 0x20435d873081c3 0x2d1c3608b4701c2 0x38627f870c8103 0x3622076cafb1be5))) (q (q (w 0x2407688e71956 0x3022076c00d0016 0x3534659437b89e2 0x2438e8309105a) (w 0x33621ccc00d0016 0x846fb85b581e2 0x8f427e86bf0d82 0x1c36004800b001a)) (q (w 0x1b0401080f119ad 0x2c006823d0d7e 0xbc457c471d8012 0x1c7c3958c850e3a) (w 0x8427e86bf0e1a 0x1b04006800b0012 0x335a386c23d01da 0x1cac27a86eb05ce)))) (q (q (q (w 0x1b0400f83ed01ca 0x1cc411e80ed162a 0x39238ec5d70732 0x1efc4268d3711e6) (w 0x150c3cf89650fde 0x20b438f818710aa 0x2c00480b50e3a 0x1b0400f8081001a)) (q (w 0x1cc411e80ed162a 0x1af458e423d8732 0x1f8c11e8c15103e 0x3594360801f0e1a) (w 0x1c2a1ccca7b0d7e 0x1f8a386c5d50d7a 0xd5429d870d1002 0x10643988d6508f2))) (q (q (w 0x20427c86bb0d7e 0x3b458a86c1003e 0x35a407080e50baa 0x2401b80210732) (w 0xdea386c00b001a 0x3400480370042 0xe646b485d50016 0x95434c841886f7)) (q (w 0x8f43f185051772 0x241c386837b1aca 0x3400480370042 0xe646b485d50016) (w 0x35a42ea8c08847b 0x2401b80210732 0x1d321bdc00b001a 0xd442a85270a66))))) (q (q (q (q (w 0x14143f18caf0e62 0x394040884106f6 0x35a407080ed162a 0x2401b80210732) (w 0x7c6b2800b001a 0x16d43f1437b8d82 0x23cc42687ef02c6 0x359411e86c1003e)) (q (w 0x3b458a86bb0e62 0xdc3e780e101ca 0xdec1cc8d690042 0x8f6006800b0012) (w 0x37340888ea906dd 0x2428f84a5024a 0xf3411e87b91c1a 0x13e435d841706f2))) (q (q (w 0x3b436080bf06f6 0xe646b480e10baa 0x3400480370042 0x20c201bc6bf0016) (w 0x12c42c98a8d0d82 0x1bfc606884d0fde 0x340408031002e 0xf8c29d800b0012)) (q (w 0x213459c86bf1aca 0x3594398853b0dfe 0x2c7400a87510d7e 0x2c00680370d7a) (w 0x1af458e86410012 0x3401b80150e62 0x5e35d800b0012 0xc6011846b10a9)))) (q (q (q (w 0xdc00a8081163a 0x39427a84ff1ad2 0x2c0068009002e 0xc2076c6bf1aca) (w 0x3401b80150102 0x1afc6b2800b0012 0x216c3874031963a 0x204018846b0f72)) (q (w 0x240068037002a 0x1cc435f8d650016 0x211c3e74081963a 0x4460058009001a) (w 0x8f63cf854316e1 0x2021b7c1a51611 0xb246b4803115c2 0x3b432088e10f9a))) (q (q (w 0x540108907163a 0x1cc40888b15006e 0x239c360801f0d76 0xc24416872112be) (w 0x243e7801701ca 0x2635e800d0016 0x2d1a005ca710ded 0xec4213400d8012)) (q (w 0x562a180fd095e 0x1bda00bc639111d 0x2edc4f1401f8c12 0x57c26f85748043) (w 0x2724263897e8063 0xde4cc89cb1252 0x25f2040c6b51255 0x1b044be40e585b6))))))))) (q (q (q (q (q (q (q (q (w 0x3b642687ef02c6 0x1c7c37f86bd0f2d 0x3f63918715138e 0x3f407686bf1369) (w 0x1c544e389270a6a 0x3b639187211372 0x29c40bf878f01c9 0x128c05184510d7a)) (q (w 0x1c544e3832f094a 0x20e2072c7bb0e46 0xc27c8a710d7a 0x1afc4da853b01ca) (w 0x3adc3dd86090ab2 0x26e438a89c70e3e 0x20e2001c7230e42 0x114435e84a309f2))) (q (q (w 0xb9c35f817f0c4a 0x3adc3dd86090006 0xcbc39187210e3e 0x3966a08cd08007) (w 0x1c8c00180ed136d 0xba46398eb48007 0x1c8c19789bb0006 0x39619780e48007)) (q (w 0x1a403380650011 0xa941bc830c8013 0x34d42ff40ed8226 0x164036871f085a) (w 0x1ac10a8a710012 0x1c8c38a86c101da 0x394147817d0452 0x27463982f3012e)))) (q (q (q (w 0x1bd419782e90522 0x11443344097865e 0x128a076c4a3094a 0x1b740bf84510db6) (w 0x3f625c87bb065e 0x29c4088c0a30949 0xb6e22884a28593 0x27944c58caf1429)) (q (w 0xc264998a3513ee 0xdee2f08caf1ba5 0x26045d786410479 0x42a1ccc9df13d2) (w 0x10664978987175a 0x24f21bdc37b0731 0x26544f78a11078e 0x23546ce841906f6))) (q (q (w 0x1af435f81450612 0x3f400186c105e6 0x1c7c38a8721012e 0xf2425140038972) (w 0x16416d86f6812f 0x3aac2d0867c81fb 0x213c67c87a91056 0x163c4508e13109a)) (q (w 0xdee5e18a428613 0xdec5e48bb50611 0x182431388d50852 0x1bd437b8c7d0dce) (w 0x63c14782e30b1e 0x25c0048dd1008a 0x3f404d8c750006 0x106a004c4a50146))))) (q (q (q (q (w 0x15c24d80630dc2 0x163c25280a301fa 0x1bcc36c841a80c7 0xa3c47d8237008a) (w 0x15c63a849b00c6 0x163c25280a301fa 0x1b46e6800880c7 0x1aec00184a500c6)) (q (w 0x26ec5de89a28013 0x34c44f4406393ea 0xc2635b8a0481fb 0xdee171872f0dd5) (w 0x15c21e3c5431b75 0xd44db44198996 0x5e4549441b938e 0x150c573878a8937))) (q (q (w 0x1e2c550879e8973 0x132e0518058898f 0x24ca2acc5b912b1 0x26944de898b07f2) (w 0x164e2a18a0e8aeb 0x16d632e865b0019 0x1b0402386e903e1 0x6ba0f8c5d709fa)) (q (w 0x12a20d7c05518d6 0x2eb444945b988a2 0x26444d589fd0a86 0x17865238939141a) (w 0x19e03480670019 0xb7c46083370475 0x8ee35e8d9480d3 0x2812032c06500cd)))) (q (q (q (w 0x18ec51f40678d52 0x174464785088cb7 0x174616f833918e6 0x1ca40b38cfb0749) (w 0x197435e8e3c8cbb 0xfd42e881b9001a 0xeec251804707e6 0x31cc0c680650ffa)) (q (w 0x3a2c11d8339051e 0x1a4228844b089e 0x1af45d241b985be 0x1aa404541b98372) (w 0x283211dc833154e 0xeee52389fd047a 0x321a2c06b0689 0xd9c18543f386ce))) (q (q (w 0x17460da818087eb 0x281200ec01d10fd 0x19765158a130a6a 0x18c234cc2370325) (w 0x15f468786f1089e 0x24e426889d68dc3 0x2682373ca3713fa 0xc2a374c9871126)) (q (w 0x32644b3470d8652 0x1214018470f92c6 0x1c7642688f28063 0x1fbc35c870f12dd) (w 0x32e2387c8f3109a 0x5241bc47318c82 0x28120a4c30f0616 0x29544ec43798ace)))))) (q (q (q (q (q (w 0x2d2c05a80048e9b 0x24c4511898907c2 0x1651289cf1442 0x1c544f0853513dd) (w 0x2b0463547518e42 0x13e451a80090f1f 0x3b044f786bd0d82 0x1e5e35f87210e3e)) (q (w 0x1e5c37584f90751 0xea61e985db05ce 0xdde036806f06ed 0x12923cbc71f1989) (w 0x3a9433e47b9813e 0x323dfc5a10c86 0x4da3e6c6570cb2 0x2cec65c4137899a))) (q (q (w 0x2e344f047cf95be 0x5b453b89b28fc7 0x198425f80ab01de 0x1d9c3d78ce9096e) (w 0x24ac40a881705d2 0xf842a1881f1a12 0x27bc4ee8981196a 0x279435d86bf0d82)) (q (w 0x27244a4802313be 0x30e401f47fd8092 0x1d1c3e2873f039a 0x1eac3d483170632) (w 0x8345c582b70efa 0x21cc47a8981196a 0x1b044d9894904d6 0x167c2ed85d513d2)))) (q (q (q (w 0x8041fe89e5087a 0x77c4f080031336 0x1054604403f8c4a 0x10c4f48b6d07ae) (w 0x2e2c37589490e3e 0x24ac3d4850505d2 0x83444a83eb109a 0x27bc0a288d51302)) (q (w 0xfc35d86bf0d82 0x77c4cd89b313c2 0x278c29080030402 0x189435e89e50046) (w 0x1894378403f93da 0x135423541cd93da 0x73438f872113d2 0x1aec35f89ef13ba))) (q (q (w 0x277c4f6803f1392 0xfe35e802313ca 0x18240e6ce9f0a41 0x1bfc427882b0cfa) (w 0x277c32085ab0ea2 0x1c544f7802313ca 0x1c841b489c913d2 0x2d445b142018e3e)) (q (w 0xfc35e82008633 0xfe01f81cc8403 0x55c09e80b31255 0x98455289dd04aa) (w 0x66c33f861b0d7e 0x2b4c2d087bf0ea2 0x8c4f2894913be 0x2ce441586bd1746))))) (q (q (q (q (w 0x2d8c426884f10a6 0x278c29080031336 0xfc3048a710236 0x27bc43988f51166) (w 0x26cc38f89e90e2a 0x80439089e10e46 0x190435e89e4807f 0x1c7c4f789e9007e)) (q (w 0x343c290403f8e2a 0x2cdc0b1403f807e 0x260449589dd0b06 0x4f665a8981057a) (w 0x2c0a01fc03f13d9 0x1e1440c8a93010a 0x213442582651642 0x5a45d983510632))) (q (q (w 0x27bc4d98e5713c2 0x1c5439187210ea2 0x279c43988f51166 0xc4cd802313be) (w 0x8407e89ed0a42 0x278c4f485a1007e 0x14d45b3408593ca 0x277427789e106d2)) (q (w 0x8c4ef89e70f9e 0xfc4f280fd13d2 0x14342b941699392 0x1e6a0e6c03102be) (w 0x168437586bf0bb6 0x213459c89e313d2 0x1aec4f782e714d2 0x1484001899b010a)))) (q (q (q (w 0x3f4360898113da 0x2772042c03f13ca 0x5a435f85050732 0x1aec4f78085097e) (w 0xfc4f480210b42 0x1b044f189e50046 0x19840b18bda810b 0x2784384884d0fde)) (q (w 0x21ac62489dd11aa 0x1bac4f7866b0d7e 0x2142eb871f0d76 0xb9c00186c11302) (w 0x279401f89ed0a42 0x2522042c02313be 0x2784360892b027a 0x279427f850509e2))) (q (q (w 0x3f6042802313be 0xf841e386bb13dd 0x279407e89c90b66 0x12fc4ee80851292) (w 0xfc4f3802313be 0x150c38440fd8d7e 0x213435d89ef0cd6 0x266c1068b890f52)) (q (w 0x8c4ef803f0006 0x279465a86bf13ba 0x2144a48981056e 0x1ff209ec5211366) (w 0x4f429082e306c2 0x27b407e86c1010a 0x4f623a80be81fb 0x27a44f38021002d))))))) (q (q (q (q (q (q (w 0x5a636089ea8043 0x20a44d9802113c9 0x5a44c08cd31672 0x25244f2803f13ce) (w 0x27ac07e89e9010a 0x5a63978ad88043 0x83a100c52113da 0x1afc36089ef11aa)) (q (w 0x8044a485ad0d76 0x21407e89e90042 0xfc4f3802313ca 0x864f586bd13d6) (w 0xfe2f886110dc9 0x21604e82d90521 0x3ec22d8423007d 0x14542898b0301f2))) (q (q (w 0x17c201fc2430b22 0x8204ec61103f2 0x2fec5ab40fb9496 0x3a5451340fd9376) (w 0x27b429086b50d56 0x3ec35a8a2501f6 0x1ccc27485128403 0x99a106c5270a6a)) (q (w 0x2d415e8b33166e 0x1bec35e80a8841f 0x11ac35e8a208153 0x1ad410080a9140a) (w 0x3ec35f81450986 0x40fb87408153 0x303c07f877f0f02 0x28aa07fc2ff05fa)))) (q (q (q (w 0x3ec35a80a90d76 0x19e40d4824c8153 0x17c407c8a790ec2 0x1cec2118421007e) (w 0x8346118b030a2a 0x281432e80d90486 0x230c43f8a210046 0x2ce44298bfb120a)) (q (w 0x206404e8785109a 0x26ec5158b631096 0xc4d18a230af2 0x1aec292852113da) (w 0x1ad450982010ce2 0x39aa01fc6bd01f6 0x13fc35e842905ce 0x1484338803f0d82))) (q (q (w 0x15e435d80a9139e 0x6a610080fb0d6a 0x27b40d48721007d 0x1ad426c80fc807f) (w 0x2f045da8b2e81fb 0x1afc02181450982 0x141436084db0bb6 0x1fbc40380fd1262)) (q (w 0x2c9c42688510f52 0x36435d8a2b0cba 0x1af45108023140a 0x27b400189a31426) (w 0x26ec05489cf0a42 0x2a607d86b50af2 0x2a406cc7211a1d 0x2e944f68521007e))))) (q (q (q (q (w 0x2a64038030807f 0xd341a783171ac5 0x3f62a18c2681f7 0x25720a2c6af12a1) (w 0x25d403f83550d82 0x3920d4c6a90d6e 0x2e1c187808d024a 0x1adc4c440e5865e)) (q (w 0x8066258a0483ef 0x2822106c35b1c01 0x26344df8a1711e6 0x28544798a068487) (w 0x90c32489bd173a 0x235436086bd0e12 0x2482121c6bb0d7e 0x1adc4b3896107f2))) (q (q (w 0x2594490424d84ba 0x259c4b588d912c2 0x97613a899484ab 0x19213ac4f9007d) (w 0x4c0cb40918122 0x1b8c27e80471976 0x1af425284f90952 0x353431586c1007e)) (q (w 0x161c38f86f516f2 0x1ea41268550832f 0xad464e8243109a 0x129427c84f509fa) (w 0x1afc175803f030e 0x187c35d86bd0d82 0x2de419e8d4d198a 0x161c563871f0dea)))) (q (q (q (w 0xd6c5414197832e 0x25a435c89de8487 0x24f40ad89c68633 0x1adc12a415b935e) (w 0x18c566806319e6 0x95625f84f50f2e 0x207c47285bd1285 0x2b346a480811cca)) (q (w 0xdc4d8408180c6 0x141c69b80378102 0x17242eb84bf04aa 0x6c2040c1970baa) (w 0xde6a4803707aa 0x6c65e2870f1795 0x24ac4a4881f13c9 0x2dd456681b11392))) (q (q (w 0xc646a480371a6e 0x1bd462884a4806f 0x20435d82b5006e 0x175c2e485d50e3e) (w 0x61c0114037832e 0x2060cb85c90e3e 0x1c220c3c6b712c5 0xbac6da86b71a02)) (q (w 0x5ac03d8ac7164a 0x346c25b894f0156 0x1ebc40a876707c2 0x6c6544884f102e) (w 0x24fa12ac30912d1 0xf8468482b58d6e 0xfc27e87970362 0x17540248081006e)))))) (q (q (q (q (q (w 0x1c7c0cb85d70b92 0x65c2e48e65159a 0x38dc5104037960a 0x268c4fa89891376) (w 0x17242eb803712a2 0x17545768797032e 0x259a01bc6bf032e 0x6c64fa86b71a9a)) (q (w 0x27d2184c49f007d 0x262449886bf103e 0x175c4a889cf1442 0xc660cb85d50b92) (w 0x207c4b3433d8d6e 0x61c35f833d1242 0xad40cb85d50632 0x2b340cb83190bae))) (q (q (w 0x65c2e48e630632 0x398a0c3ce950632 0x175c02486bf01e2 0x27942ea8a21030e) (w 0xad618481970b92 0x266c3b38d370fc5 0xf846848a8b102a 0xc6435f89dc8633)) (q (w 0x277c4a489811366 0x65c2ea85d71392 0x2bec15a83090102 0x36d42a18254856b) (w 0x20438f81b10d76 0x61c35f80f1006e 0x65c2eb85d50092 0x2b4201bcafb056a)))) (q (q (q (w 0xda040c3e118de 0x108469c40378d82 0x65e6cc8a32830f 0x302c0d8c35506dd) (w 0x163c4b0893f12f2 0xad63208b0a84ab 0x2cca12cc2590381 0x216a18cc57316a6)) (q (w 0x1bd427e8d3d0d46 0x322179c2f310c6 0x36d2064cbb10d82 0x37a219ec003006a) (w 0x6a449f86bf0192 0x3352064c03712da 0x4240b986c10d7e 0xbcc390810d060a))) (q (q (w 0x360c56a80db01ba 0x36e25280030946 0x373a06ec6b70851 0x36b44268b390d6e) (w 0x2ec461a851b0a62 0x36c36080dd0d7e 0x2b540b986bd0192 0x360c084810f021a)) (q (w 0xdc01a84a3094a 0xbcc39083050006 0x32617986db067a 0xdc06480031149) (w 0xf42064c0030cce 0x32618280c90006 0x2d7473786db0949 0xa341a140db8192))))) (q (q (q (q (w 0x2d7206ec12d046a 0x36c25180c90db6 0x276c4248a348193 0x1545cd8e9e81b7) (w 0x326064803e82e7 0x6a64c384cf1305 0xbce4b0835512f1 0x1672182c0c91b8d)) (q (w 0x193c039433d8b6a 0x203459c88190b1a 0xff4587884d1096 0xedc3068dbd1a8e) (w 0x28cc2d08a3b1492 0x1afc039ca411452 0xd401f849f0a16 0x2eca1b4c0c90d7a))) (q (q (w 0x370c2ed8b1719ba 0x371c17386bf1b7a 0x28cc2d083690306 0x292451d8a291482) (w 0x32401a86bd0c1a 0xdbe29d8dac86d3 0x107439a83231ced 0x13e42ed85ef0dd6)) (q (w 0x12f442589cf1032 0x288c3bc8a210422 0x351c3578a251456 0x183401f82e70d7e) (w 0x32401a86bd076e 0x8460648dc706d2 0x11c0328af10019 0x16641e683cb0a9e)))) (q (q (q (w 0xb9c1468ccb198e 0x43404683051caa 0x9c2208e6f1b06 0x18b401f82111bd6) (w 0xf2c03242118192 0xc1447d8dd11d7e 0x37ac7378d83011a 0xda6108803f0882)) (q (w 0x1a404d8aaf00c9 0xe666e886db0522 0x14721eac4a10521 0x22a41fd8e791cda) (w 0x19402c842b0ff6 0xf5474584a91ab2 0x11c31687a50322 0xda41cc873487ab))) (q (q (w 0x84401a80c9007e 0x13f427c83d48733 0x37441cc86eb0d82 0x1af401f83690422) (w 0x36c52142118192 0x8446e340db947a 0x8460648b130192 0x1d340478bbf145d)) (q (w 0x23e30680db1c26 0x2a9c1b7813b1a8d 0x384c3a68b1b104a 0x37ac1db8b6f1b82) (w 0x8442cf85db004e 0x32401a860d0c5a 0x15ca06dc6bd007e 0x1bc24e413b82ba)))))))) (q (q (q (q (q (q (w 0x1cb413e84f903e2 0x8462eb82ed1102 0x11046f58ad51b05 0xdbe6038a1e86d3) (w 0xfc17882e706d1 0xfc27a872b0dd6 0x28521b4c0db0bae 0x3246e0436f86de)) (q (w 0xf343344399806a 0xf5625184a51b06 0x1440ff85371845 0x1f443e987950ec2) (w 0x129404f800a83ff 0x8a1f5c4fd0192 0x32ec2ff43fb8d26 0x298220acc3510fa))) (q (q (w 0x1afc07844298142 0xe4445240f18092 0x12f601a8a0a893b 0x5b40ee84590ac5) (w 0xfa0b6c6bf05de 0x6e437941dd893a 0x12f41cb44598672 0xe5e256856b0a66)) (q (w 0x192062c4ed0189 0x5044bb4107820e 0x387459e81968283 0x16b45b941979466) (w 0x251415e897c893b 0x271225ec619124e 0x77449b437f86fe 0x1bfc72b8e0e83bb)))) (q (q (q (w 0x11ae268846a8983 0x45a261c00f0225 0x4408c400f801e 0x44e00881128233) (w 0x192008c011022d 0x23403240838106 0x43e0878064811b 0x19204cc09900c9)) (q (w 0x26c0324105820a 0x26e68680c880cb 0x29a08bc65f0bfd 0x133406840a7806a) (w 0x133e26e8ada81a3 0x4da162c2990589 0xd45a6413787da 0x13a629d8ab089b3))) (q (q (w 0x348a18cc4cd0631 0xbe412644ed8df6 0x13be6d7870a849b 0x1b92278c4c90fb1) (w 0xd645cc45079d36 0x1a042e084868a2b 0x4b4538451d8cfe 0x149e35d8e088a43)) (q (w 0x6c2260c5350981 0xe4401141b18586 0x14de04d8dbe8587 0x8c40f980431869) (w 0x29c406e8343004e 0xfac25184a51cee 0x13f43dc82f10192 0xb0c29b87ff0687))))) (q (q (q (q (w 0x2ce42af45378046 0x9dc35f8bb9109a 0x39844d686c10e42 0x26a435d89af0c82) (w 0xa0a13bc9a501ce 0x176c20b8afd00de 0x26942af80430a0a 0x66c35f827705e2)) (q (w 0x268c14b8ad307ae 0x213459c89a90c82 0x9dc4d080370982 0x26944d78537133e) (w 0xa5e6df86bb0507 0x23120f3c03703cd 0x19fc4a1861d0346 0x11f44928aa50506))) (q (q (w 0x15bc0af815d02ae 0x21a447688a70ae2 0x26bc32085a10c36 0x33aa1ebc997134a) (w 0x23143ac84b307c6 0x1b3430e8683133a 0x3ab413581a3186e 0x229c141894319f2)) (q (w 0x186c3f7886911da 0xf5c29689970b42 0x213c4158851100e 0x190437f884d1672) (w 0x39844d689af0a6a 0xa0e4d189a9134a 0x267448486c112f5 0x265c14189250d7e)))) (q (q (q (w 0x190437f884d0f52 0x26bc29a89a51352 0x1b047598ccc8507 0x182c58d899909f2) (w 0xa0c3918aab134e 0x21344278b391056 0x16845f185350dfe 0x26b44d486411346)) (q (w 0xa0e4d789a51cc2 0x128c37a848b0de1 0x105e39084f507af 0x5a64d181691729) (w 0x2694360827719f1 0x2674645823c84ef 0x9dc36086bf12f6 0x190414189a102d2))) (q (q (w 0x269473089ad1352 0x8e46ab4169935e 0x128c37a86f1025a 0x9de5f18721094a) (w 0x267414b81631249 0x1b0435f897b19f2 0x21343f789a90c82 0x9dc4d089a50982)) (q (w 0x39844d68169097e 0x3acc4cc4283935e 0x20ac3058ccd1636 0x213442789a71672) (w 0x1bfc39186c11556 0x9dc4d085350506 0x268c2d08169097e 0x26b44d789a90c82)))))) (q (q (q (q (q (w 0x24920b4c9a51cc2 0x33e429b86bf07de 0x26c4cb89a512f6 0x2f8c5ae87211342) (w 0x26b40b4899f0d82 0x26944d48e610c82 0x1aec4d181e7135e 0x79e27e890c82d3)) (q (w 0x5a20d8c6410361 0x13dc25541698d7a 0x1ee392807a84ef 0x371a141cb3d15dd) (w 0x155c0064297806e 0xda410843ef8ab6 0x175c078447d807e 0x37aa245c6c103ce))) (q (q (w 0x1abc5d44027804e 0x14de16c8c728983 0x15162a280b30961 0x155e39584f50dd5) (w 0x2cc42afcb4f1971 0x288c5a58a248ac7 0x15f422684a28af3 0xac412a457d80b2)) (q (w 0x1bec4b0896f12ba 0x148c09c810e84ab 0x3aa40f2842f0c42 0xac61f089b083cb) (w 0x160e1f084d11179 0x106a2c3c8110e61 0x23a20dc5330a76 0x18ec667408f8b8a)))) (q (q (q (w 0x4360868a868b23 0x147c291846d0019 0x29a2086c10d054a 0xa064c38a1f0502) (w 0x28d22ccce871465 0x5144ac45b397ee 0x16f626884c68b6b 0x1af42d945c5816a)) (q (w 0x18e451245b39486 0x1f222e4ca211446 0x1aec2d9460d9ae2 0x263c34e81628b67) (w 0x282c50c89fb12e6 0x1af4709461983ba 0x2a842a545b38b66 0x3cc04845158a2a))) (q (q (w 0x13340ad454b8156 0x2bc39e415b927a 0x1b044ca461d8166 0x271c515860b101e) (w 0x2b646da46219486 0x28f42d986210e46 0x16ac5514621946a 0x1afc4ed8a0111aa)) (q (w 0x28d4310895b0752 0x290c2d980c90d7a 0x31aa310cdc1143e 0x1bd40ef864f88a2) (w 0x27bc32fc7211bd6 0x81a310c6210612 0x1c8420b8deb18ce 0x28ac3108db0840f))))) (q (q (q (q (w 0x1afc2aa46219b82 0x175427f80450d7a 0x1a6a2aac4950e56 0x11ce630806f08e6) (w 0x11cc07080e31ab9 0x155427f86eb092a 0x1cac2ea86bf0d7a 0x129c0718c6c88e7)) (q (w 0x1cac375849508e6 0xfc2aa84ff0baa 0xdb41b5800c81c7 0x12744a8436b8616) (w 0x1abc4158b6f1442 0x65c12188610f56 0x50c30181690636 0x2343b18112832f))) (q (q (w 0xc3c656885700d6 0x65c18583ab0292 0x8dc1168239052a 0x18b431a8d4700a6) (w 0x218c01141978c12 0xdb62af86828637 0x36c212dc25b0cd9 0x1abc52487211a1e)) (q (w 0x31c2239c6710c42 0x265405a83e1034a 0x127650084d11402 0x316a239c4731455) (w 0xdc6eb44ff806e 0x290c01b8dc08aab 0x2b6c521447388e6 0x29c4388455f943e)))) (q (q (w 0x1294251809f0c5b 0xfc0788db48c6b 0x1b0424e46618d82 0x24f457f86bd146a) (w 0x256c4ed86bf0cc2 0x18846868dc0893b 0x127401f84f906c2 0xc524466185c6)) (w 0x287c46a813702b6 0x24f45008995138e 0x26f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696116740),(1,139104932552885),(2,4868357730335400604925356241780823),(3,118488824206697214043758598),(4,2821383228732960750267354405740159473290748007),(5,139103993036956),(6,13825851550),(7,981886984288174235),(8,981891933634003099),(10,17377114304397155384994743370734757860141452522148067866181638),(11,111225344855154132972478505),(13,1261091464453488645),(14,195720318353413),(15,16980082797),(16,14228062292),(17,136904634491092),(18,614090803668788126025115467897),(19,9187541526327622066389),(20,99139296414993015154343943),(24,106389641527147772022104089),(25,905329640121639065),(26,2089179),(27,16980582641),(30,4103490942106170476107750607369269538055127049),(31,212),(32,145140367032329),(34,11275534473),(35,13423018121),(36,13423149193),(40,15089778950057228369924),(44,13691617436),(48,14942214005766452543494),(49,529896372116492793978941063256),(50,959373385405841557),(51,14630723674),(52,959378883769442473),(56,131954281685163),(57,345768760341898434065071263813763875897380),(58,193137990638882247014594314246),(61,139104396075233),(62,94569275646117),(63,38387564218865824484016169),(64,31435871762646292033511462),(65,13020446739),(66,846777347407585433),(68,1896029738250698771),(69,115461787800179096549769316),(70,106663500800149),(71,5152356033651507408383274270859351),(72,873787398487720084),(74,10182981059645553180693),(75,118761551634627),(76,959373384130699413),(77,139104932815041),(78,13355951676603928895533),(82,767592344971126034494074978376),(83,1121522765751042260),(84,129661463554729383635197977),(88,11437553313642614874137),(94,10256632915856673923090),(95,1008928926440472734),(96,873798943896707223),(97,76472528043442372060029076),(98,1013428127551529110),(99,100065961246871),(100,139104932937947),(104,84628386433223247282774036),(105,84630304899105562887897096),(108,1139547610694820021),(109,1121528264315855017),(110,864795044787560597),(111,15680241428791552679983),(112,9187564039926101622920),(113,9187564039926101573800),(114,9335034388832285180068),(115,1121528813467279513),(118,1067471873238204571),(120,75263491484806059574755481),(125,2292152470063406329365508443389956),(126,14093884479500391555131),(127,17176075232764658855783719550024772785043564620736705826177028),(130,873801142919995547),(131,986394981894955163),(133,115461787800176900075946078),(134,120409141239962),(135,986394983572717723),(136,118761551470749),(137,981891931754954907),(139,1148547663124029642),(140,981891933634019483),(143,139104396107964),(145,105563922063512),(149,1008911882332151963),(153,29231214808626033813761762493379106538569716686866),(154,1396146674501689375),(155,42208039740825420183722052218149601406),(156,129758144454851),(157,106389051217824415880847389),(158,1076483471210889374),(159,9445746396066469241033),(160,6288170963596212021014376286773372),(161,16912678936),(162,11275313192),(163,117659959255191),(164,76773873942032803559751850),(166,106389051217826065684865049),(176,2089281327771039405301756061679620),(177,12618009845614806229017),(180,16711630906),(181,68010047306115776165101704),(182,75263934278727470022860936),(183,864779649745649816),(184,74962256307227312466083964),(185,1139542662825025693),(186,1008911880453079192),(191,71636714043979869497786549),(194,128452316392185424108691497),(195,17780270328602092265278209970992627716),(196,1541591888941272553707278082113540),(201,94569275629730),(202,918837140468826260),(203,1557204061054293705522102718007672458862629096057469534264),(204,139103993028781),(209,13208440770560342220841),(212,1008923976489754678),(213,13208364209916567019555),(214,13208364209916567019567),(215,1139510222869733529),(216,38387564200831634094071849),(220,1067480118233309353),(222,131407344656581),(223,886437612311621326649788203072),(224,1035927981531660455),(225,1035927981531652258),(229,272378244514415684236087730212),(230,58488323967009384977272709015541391385),(235,1013432526403297454),(236,846820508370933181112338088030),(237,864783495015989297),(238,136905304703000),(239,139104932954337),(241,5050894465009030978569448900337857),(242,8892389109849711403189),(243,9187564043775197585561),(248,41377109999037996752905982617736036521),(251,12214255669),(255,258937625890162415602954175163537931741801187295412228),(256,981902375034585183),(259,76473745650166571187478708),(260,1085498367852109997),(261,108208159050418552149180486),(262,115457101728133599696740407),(263,314465182982266336189729808409),(264,616566986126437288467179774121),(267,1053946229137195179),(268,614076294640320205283031974036),(273,13577312605488242360365),(274,21103076649220553042591711637287256068),(277,76171108344352201986490524),(285,113950630525660810081386617),(286,4685968440714922221590),(288,1720444884227596335),(289,93696436884974090198638617),(291,7890624882221308542132586534797318),(292,1396176911138742319),(294,767587508972654631501200580663),(295,9445602263834016809135),(297,9371999958214516793416),(298,594280739175979851533096312884),(299,5152286701149739856868333981466694),(300,1035932929870856359),(301,76775645059171101783130275),(302,6491000014415421794755905747877942),(307,11437553315291949621270),(310,11215908654132681343016),(311,11216124826914795126824),(312,11216124835161333661736),(313,126457260343401),(314,16711885001),(315,1013427027301310612),(317,115461049885357058189426750),(319,15033860192),(320,945862965659067179826431131707),(321,11474446824332170059831),(322,999919527491109023),(324,140754468569269),(331,16712081588),(338,103366643802266),(339,11437553315291882373142),(341,76169411041232688092758165),(344,7379562377242963664960),(346,38387564200831634161197094),(351,864791195288543289),(353,1121522765750771865),(354,93701122830846773298651174),(355,1121513418157105309),(356,9335119983615833448629),(365,130306625151181),(368,959372836119945369),(373,1144019870952112191),(377,9371810779533182165044),(378,614082641869839596455638401188),(384,136355549347945),(386,136904902926516),(387,9334966834837203419291),(388,85),(392,4685968450062046019646),(394,6490965342422546231178928872407093),(396,29319919505397766619922457),(397,9445872513349649653976),(398,309504657153562303408113975318),(399,2515206976177037316018260806860804),(402,1067459227311104173),(403,8670956115125022998715),(405,945858734197319567749109768286),(406,869297544702107805),(408,139104396058812),(411,112163139592373),(413,139101912703165),(414,8892375605648435757214),(417,5132066190059984538305297040875673),(418,1053941830083977375),(419,4685981960310769664062),(425,8744810636617775857818),(431,118479416146543790858043398),(432,9187564034978299257016),(436,1121524965176991913),(437,927844889882189994),(438,314470926191642823709529079856),(439,9371999958216127406176),(441,1144019871287689398),(442,26296830116539008679338009),(443,1144028117692047546),(444,16913219674),(445,9187523507530461880501),(447,5111736737223203133564500877443196),(450,7464206541237527701206335371026465),(456,136903493329049),(457,846779545894019226),(459,1080925489730412631),(460,136904902926462),(462,1040454674191859870),(463,9371810783939215573055),(465,151404096284806613938050096717820785006125775458246341141416951812),(467,12885426229),(468,9372085537052864880766),(469,76775607953990680858509482),(471,1459212463790161989),(473,1896056129751384131),(475,16913268832),(476,14093884488297558581335),(477,628948501401533539093289041942),(480,99136086627472196728594502),(481,279805582445030222564520796233),(482,1720444883825385534),(483,314469112581547969281692196934),(487,112163609419970),(488,12886376512),(489,139654688309374),(490,8634062633576015929516),(491,1153060607325020353),(495,4685941425714630352969),(497,13208364209916567281731),(499,12027664488512367419458),(500,628949710548714122194229330044),(501,9335174018015067340953),(502,4685909891719199383577),(503,122610245099694),(504,767590531287221683572158758999),(505,927847638929727662),(506,869298094726267039),(507,1004422027338637506),(508,11437373174605591011353),(509,9187514497031665524889),(511,140204713009345),(513,99136972084698533870510148),(515,46527523642119645494591916106435723284),(516,72846562344929316084162736),(517,628944270603931833339567120488),(519,8855301946572114747451),(520,75264192573689543724851349),(521,103369872876509493860171863),(522,76171182144862936817533125),(523,1139547610023633089),(524,106389936675054052161806368),(525,864744461145137216),(530,118779765975004035110010884),(532,959367338091905177),(544,136904298897556),(546,12986944728738331992096),(547,8892402629445357707420),(556,9445872503451561664681),(561,210015244378174),(562,123159329726664),(563,9445818463006825767088),(565,38387564200845929892880409),(569,139654688678014),(571,8781650092566125297735),(573,106390158035979637269012512),(574,616566986126455306164626792617),(575,106389051217826065685258313),(576,1474681),(579,12396644407632502292552),(580,12396716465226540220488),(581,75264524561030878875525273),(584,8892393610151810646217),(585,8892344072205176938656),(587,1008921229322191048),(588,1080978823360118984),(589,109411956134739388330729507),(590,1144051207972913278),(601,12618009845614873600022),(604,4685882870672667492414),(606,864791195288797241),(608,579425458704555281634485575784),(609,981874339568910491),(610,1117015867253227609),(611,4685882870672667426838),(613,959378882964062357),(615,106389936747113295601279008),(618,1008923978503880793),(619,1008923972396154969),(620,8855500134100697309386),(621,93698835389605563578744891),(624,1117015866313211993),(628,38386973837479376612474902),(630,115461271246285946395549790),(631,338961285152716278373193213731963214831769),(632,12138421524595127017545),(639,1144051210724032565),(640,8456454161),(643,32702359268957249806787212412437853517664546324484),(650,4685869359322552852505),(654,61151302995348602835073848606752079920),(656,1139541013624758421),(658,1144046262451822692),(659,17114284090),(663,869297544567824553),(667,959370087005331609),(668,106398090135931332913127456),(670,12618009843965538787359),(674,12617982822367774367769),(676,12618144951954360098889),(677,873787398084059159),(680,12215287862),(681,16107118704),(682,1144051210724475006),(683,9187564043776003055800),(684,9297915686064317341797),(686,37222724793056812717511004731463893012),(687,7140037126569158848137089570644000),(688,1144037465621479638),(689,2576145827362085644330046547566633),(690,76775645059171102991573206),(691,138553095659610),(694,1445795135006425150),(698,767592344675951105515920867415),(700,108207716346563636086104137),(702,77379554490087315307069596),(705,103366958029716177233043481),(707,38387564200851427719569446),(712,13356014728647979868234),(713,9298140867695691423831),(716,9372081028507380973679),(717,115461049885357061880930398),(724,38387859393793702656196664),(727,126457259958377),(728,126455112474729),(729,136905305702511),(730,16912810024),(732,130306423758996),(733,76473450488745644479127733),(734,38386752472039195351916566),(738,38386752472039195352162329),(740,1080992568865316964),(741,140204712927405),(743,9372062987717371166783),(744,1040424983753687203),(751,16913317990),(752,5152346123481363049529385952411736),(753,140754468823227),(769,16912924726),(771,1071985917353828522),(774,11843246596168339816480),(777,1135043461243666541),(780,5050914270236012560800576193822782),(781,111225344864159682825822285),(782,14456936645532034035208933836733857796),(784,1144051210657808510),(790,76473229019714974402437276),(791,1071985916682657962),(793,487301631484032697905494221091876817207300),(794,76473229033234569377570969),(807,1139541011074621621),(809,2555858464789129534723152861593606),(813,9150665994297548857451),(814,1144037465284968543),(815,1139547610023633077),(816,9372067491866687635582),(817,275380615581339697792283261488201052227716684684771332),(818,819747499278868537),(820,112161730027669),(825,792358093870198121375482757176),(836,115461271264300344905031774),(841,117111478722713),(842,272378244514546306769840840726),(843,93699647046351407157116990),(844,130303403532450),(856,108207347321663501165199460),(880,633901773527655913400682586284),(883,1117010368755073113),(884,115460680752311702836215902),(898,14093884489946221781051),(902,1139516821349032106),(905,131406606360702),(910,15495837032401120796727),(921,115461049885357062149365854),(924,14351864145614343290884),(925,14315015698961427202052),(926,1582191371073917402547305542893572),(927,14499483139698522718212),(929,15089787958356128956422),(930,197370860912734),(932,3514697),(933,3547457),(934,16913072200),(937,38822297000145119375525636012678427770286321565702),(938,1860047126223708230),(939,30226023524740091458338844),(940,14610163604140780027908),(941,14698496159),(942,14942204997467551956996),(943,129660762420795607546544150),(944,14351918195407746891782),(946,14610172612439680614406),(947,3514711),(948,8265006138417130242111),(949,869297544769216676),(950,3547417),(951,3252501),(952,3186967),(953,136355549610089),(954,3449113),(955,3514649),(957,14351972229807048187922),(961,3416379),(962,3416411),(963,136350717059177),(964,6288116494234704843226664334442552),(965,1720444882751512638),(966,864793395251150911),(967,9335025395928023933109),(968,3449129),(969,1139515171880214682),(972,3219787),(975,12618144953603694714902),(977,8707921669113622519971),(980,3449143),(983,3547447),(985,1139516821147672730),(988,118761551274137),(989,139104060137653),(995,314469112544627461185776255008),(997,314469112544483328403635109920),(998,132507192090782),(999,38387453524891684601258057),(1002,3187015),(1005,3481929),(1006,140204713017537),(1007,3187019),(1008,633893310161384811919370846360),(1013,41210611668890151778355659470762082364),(1015,3449175),(1017,9445602264933326889115),(1019,14094393464882962882622),(1027,3514721),(1029,3416421),(1030,3449189),(1033,873803341943267476),(1036,3416427),(1038,3481963),(1039,3800421132487614603289),(1040,139104395731125),(1041,140204712665269),(1045,3481969),(1051,1589837195895308344),(1057,628949711139100025436874653864),(1058,13208440776058035019846),(1060,34156139382774986936344649),(1067,130857655943341),(1068,76473413595262444123889812),(1070,96718234826097957422948393),(1071,8670956121723435049160),(1072,16913006656),(1075,1144019870951612479),(1079,76171182144862937220243660),(1082,14093884491596361850967),(1083,1677910021),(1085,1117015867252736089),(1088,1121528812863496361),(1089,569483248557709473859642834972),(1092,1008889887535693913),(1094,136347026006057),(1095,111225344864161881983033385),(1097,1720444882952609847),(1098,14094177265709348806750),(1101,13355951675504417628234),(1102,115461271264297046370148446),(1112,1058468521871622306),(1114,1085498367852232860),(1116,819747501359702073),(1118,103366625961301252495564825),(1120,959372835851509917),(1124,14094370921041806483550),(1126,111225344864161332294328365),(1130,1144037465285902431),(1134,1541621599501957116888347532460036),(1141,8523323606392395554974),(1144,7859218298442515480729),(1145,14093884482799194873911),(1147,959370086870974617),(1149,846777897163530409),(1151,1008926177660534879),(1153,11476992165),(1156,11437553330685716389913),(1157,12618117935304666701846),(1158,9187564043775398912153),(1160,1053937981793280162),(1162,11437553318590417379366),(1164,815244452293714068),(1166,959366237774971033),(1178,767593554413274295213503217719),(1194,7084306412612870471737),(1202,28413003779749664155688985),(1208,1121499123700572329),(1272,140754468577477),(1281,138552760893597),(1317,1736825),(1318,131956831363177),(1319,136355549855849),(1320,1117015867253129305),(1323,12214804534),(1324,100063678832697),(1325,12885893184),(1326,9150269673678358126647),(1327,15033376864),(1329,14462598659850004201478),(1330,2089281327771555914135819929124868),(1331,986402131136774339),(1332,1720444884026351671),(1333,869299194237984922),(1334,1139516820879220884),(1335,959377233696030744),(1336,139104127639708),(1337,4169446102450114789446),(1338,3383607),(1339,11437553318590417281062),(1340,15121510078609214046209153087049875460),(1342,1071985916615409820),(1344,1139522868058890388),(1345,11437373172956122243097),(1346,37782510923156367031590937),(1348,3481959),(1351,140754468577483),(1352,130305752391836),(1353,13355951676603929239594),(1354,1071985917487964323),(1356,878304192523108507),(1357,1720444883154198590),(1358,210021687222334),(1359,197370860912702),(1362,18776927656597554358921924727409786884),(1363,3383679),(1364,3137913),(1365,140754468823233),(1366,227057674862686),(1367,118761551667395),(1369,1860056470998671439),(1370,1144019870682701883),(1371,11437553318590484504614),(1372,13909137799641668452384),(1373,3449209),(1375,2629943),(1376,118761551667401),(1377,4685896368825085386790),(1378,13208440772759499882534),(1379,139104396091548),(1380,14093884491596361637947),(1382,100067638550582),(1383,1720444883154165822),(1384,12618036868861905264713),(1385,13208440776058035019814),(1386,98966449619093),(1387,118211795427476),(1388,140754468479157),(1390,9335137999112041693236),(1391,13208364209916567281737),(1392,118761551470745),(1393,3383639),(1394,1720444882952658999),(1396,4685936918815998287934),(1397,14093884482798926438455),(1399,14093884482798926389303),(1401,72241877839983394625495176),(1404,37222765412354752400533893656572272776),(1405,16980517057),(1408,684602125451796513),(1409,57491281268285738268900803298793144324),(1411,1891581670068150334),(1414,93997229354213564211183624),(1415,14093884491596361900119),(1416,11437274092115052650518),(1419,4685954937063872380966),(1420,111225344855152483302449200),(1421,111225344864161882050404425),(1423,1720444884026662999),(1424,4685954937063872184382),(1425,869298094457921700),(1426,140204713058540),(1427,14093884482799194873915),(1428,1062978718233215141),(1429,16980475965),(1430,1720444884228071518),(1433,12617996333166656675865),(1436,3449191),(1437,3137895),(1438,3137847),(1439,13208364209916567019561),(1441,16644571200),(1442,106389936747113295601434697),(1444,15237402452140289875993),(1449,2892119),(1450,4685896365526550503446),(1452,33249297426092078463115334),(1453,33249297426092078463115337),(1454,9445872513348911407290),(1455,38386863157014934019563545),(1458,99136086636484344456749124),(1460,314470926080962364765501112393),(1461,13872496536163998695449),(1463,16913399920),(1467,1724912746170376218),(1468,1139543212782231701),(1469,128656686538949),(1470,128657827389637),(1471,17113743446),(1474,7084401006900703273116),(1475,1139513522209980564),(1476,11437274092115052650534),(1478,12618036870511374032969),(1479,9371950397727291424942),(1483,314470926191660845254394208311),(1486,16710942774),(1487,14094177263506634424379),(1488,11585127268431583174682),(1491,123156108107928),(1492,579425458704555281634485403748),(1493,1720444883825385566),(1497,38387564223372725263777840),(1501,232759326963731764562383650841),(1504,12618144953603694714950),(1507,111225344864161332093001769),(1510,129207717552335),(1514,115459130960050401290231867),(1515,140754468479163),(1518,1121502422638174372),(1519,896346271261645517826315632747),(1520,1445725305884565566),(1522,8855491107651666583633),(1523,9298122893429356421191),(1524,6490965342422546231211364666802230),(1525,118211795779737),(1527,109962438058089),(1528,8855473106448706035808),(1529,3137851),(1530,14093884491596361588791),(1532,1071986469458256035),(1533,864793391560163391),(1534,8855491103255029473344),(1535,1080992561953103972),(1536,3088699),(1544,9150639029325103300719),(1547,792320012116377257676477235225),(1552,1558297154224234522),(1553,12765583799854018551837),(1555,1720444882952659003),(1556,2810185),(1557,118211795820740),(1558,12617996333166656823363),(1559,628946084324729675706699268298),(1560,9777116656828877504516),(1562,13624737989),(1565,1067465274222354596),(1566,1657386792662138897),(1567,17047683198),(1568,14130701413602044862537),(1571,103668635911126749116792840),(1572,139104395993269),(1574,1117010361305341977),(1577,71032472549158379721228440),(1578,77379554463061318086918296),(1580,76169411041232688092774554),(1582,17046683701),(1583,9445854494552757969056),(1584,1035945575865442501),(1586,120410080764061),(1588,837759151493054619),(1589,139101912670389),(1591,1544791853705510950),(1592,31435871735624143372337174),(1593,959370087072440473),(1595,123709488275604),(1599,12987232960764153921624),(1600,846777347407683748),(1601,1139543212849717450),(1604,139103993340097),(1606,8707876625420566208708),(1607,139103321989308),(1608,1144046262788341919),(1609,1139516820744863892),(1613,945890769034245210119030448219),(1615,1720444884228071486),(1616,468430992001654791),(1619,140204713017569),(1620,6826119565521689288866),(1622,860290344910356643),(1624,139104396083425),(1627,1080969476370210990),(1628,1720444884026613847),(1629,130305551278274),(1632,8043739782374401204373),(1633,1153060608734486709),(1634,140754468872379),(1635,112162871140533),(1636,918837140670292132),(1637,842274297536159913),(1640,1139515171880214698),(1641,13208377722364716572713),(1647,14462751801482010001480),(1648,72846340749793457857699976),(1649,11806767423241975169072),(1650,140204712927420),(1655,102265051635863),(1656,93698835407597418945372182),(1662,16912908340),(1667,8486367065098930667583),(1670,139104932946113),(1671,140754468823221),(1672,8707921659766498492578),(1674,9335034398176925941915),(1675,4685968447862754492454),(1676,38387453524891684802379814),(1677,12618036870511575359561),(1678,1013427027838517396),(1679,13208364209366677250121),(1680,11437553318590484504598),(1681,945862965659049147835735859294),(1683,13872496536164938293273),(1684,115461271246303540729077822),(1685,628946083992616211589131386932),(1689,67707741942622137526788159),(1691,139104395993275),(1694,139101912670395),(1695,557140121031340029752542199960),(1697,7870268199237872552337504540499990),(1698,14362288214),(1699,16913186902),(1700,14362771542),(1702,140754468872373),(1703,846777897163497635),(1704,864791194214801465),(1705,986405429940093114),(1706,1058467972921122988),(1708,117111143178397),(1711,1067470223098527892),(1712,594281343638898659999490498696),(1715,140204713058485),(1717,2064505),(1718,9371954865034578108441),(1719,869298094726373530),(1721,17046683769),(1722,1157548814259364036),(1723,869298094323605668),(1724,15532703502797858340889),(1726,15436062822),(1727,118211795656857),(1728,12618117935304666701894),(1729,128657558904986),(1730,8892402629446632571036),(1733,94909827262544455701856282),(1734,986391134141128853),(1738,2064632),(1743,1053968765165625444),(1744,16644751446),(1748,1008923972798808159),(1749,76776124715054914449703099),(1750,14094393464882962882654),(1751,1121528811856863385),(1752,139650057355365),(1753,1117015867252310105),(1754,17047126142),(1755,70730646521744047106408486),(1756,8855473093253559672903),(1759,16912957498),(1760,17047715966),(1762,42208100627671938140261624919783964766),(1763,2064564),(1765,479170744036685035132155797203229446963232),(1766,102265185853589),(1768,1121499673456353443),(1770,10201571352),(1772,1080994218401947820),(1774,918840439003709588),(1776,1153060607526346933),(1777,5152356031837970888818363579826270),(1779,1860056472273870910),(1780,5152326321277028228868244218740788),(1781,136904298897604),(1784,115461271246282647860666462),(1789,842268249215500451),(1790,9298212981914779746415),(1791,2064437),(1795,846776247090618516),(1796,16644522042),(1797,1121502422705283220),(1800,7261726630617744612908877915062376),(1801,1080992568865448047),(1804,138551083073700),(1805,8634076146023091626146),(1807,8633923006041897058458),(1808,819738703186133049),(1810,16644472952),(1811,2031796),(1812,594281343638898659999020548135),(1813,14094456488886245638244),(1814,9372063005311704694879),(1817,1144046254197366884),(1818,8633941019887630368831),(1821,918833841128644764),(1822,74961665921339462379929781),(1823,122608030015637),(1825,948300457066335172313766887449),(1826,120410080755861),(1827,9445854489604955480217),(1830,136351656484918),(1834,123709353795737),(1837,13356212887031785545829),(1838,628948501622894511958939983934),(1842,15436513382),(1843,138555176788153),(1846,113811936993429),(1847,1053962722549907605),(1848,139650057355389),(1849,886420080894709274208178593844),(1850,5152326320066700285549632944062524),(1851,986407079945781434),(1853,623994323835375601401323315324),(1854,1878061525001658442),(1855,977384485380456601),(1857,959372836052836505),(1860,7464521016093097188125774514569320),(1862,8634112156673470488634),(1863,756688308402659385),(1865,1139543212715417788),(1868,846777347407716521),(1871,139104060276917),(1872,8892393605753562800324),(1873,112162871017627),(1875,9150512907099087233144),(1879,275380615581335613240420343180608564062020228350001156),(1880,140204376522806),(1881,9445854480807251943593),(1884,139104932602037)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2223197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc00483131ce9 0x198451a8473006e 0xfc24e84f90d82 0x36c435e86bf1b82) (w 0xfe44fd415b9456 0x11ce49b89c1131e 0x351c10085430acd 0x19441ab8a9e893b)) (q (w 0x2fc28d41a38346 0x2c01245678eb6 0x9637683391646 0x141e0a680af0a0d) (w 0xf4e0ad82e707a5 0x175c1c8804719c1 0xe458682a28ca3 0x62c6fd81f30336))) (q (q (w 0x2b5425383c9021e 0x25e418e834918b2 0x2a140af89af12e2 0x24f426680b50572) (w 0x265435f8a0109de 0x287c13c8a490bae 0x56c27c8881138e 0x24120c5c035006e)) (q (w 0xacc5aa42798d5e 0x234c445873c8567 0x188436d8d0e863b 0x157a277cdc1006e) (w 0x284446a8b8d16a6 0x13bc6da455f943e 0x178e2f18b5c89df 0x7946aa87131b09)))) (q (q (q (w 0x1acc4bc80a312e2 0x12940ad80371492 0x62c328466189de 0x16435e82e70d82) (w 0x10bc27f89790146 0x13bc25286611cee 0x1b0409b418b82b6 0x56c27788810d7e)) (q (w 0xdc5248e71026f 0x13fc0508e7089ff 0x129227fc0371492 0x62e0c584ff09de) (w 0x62c2aa8399026d 0x4dc5708e70826f 0xfc27780371492 0x19143218752826f))) (q (q (w 0x2d640ab815f0fe2 0x284446a855f171a 0x13244e388db1236 0xf845218a1f090a) (w 0x18b4087418b9402 0x39dc2b28109152a 0x128c61a851b0a46 0xea468689db0316)) (q (w 0x56c0e285a11b82 0x4dc3108a4309de 0x28ac35f8a35007e 0x1c8466141378d7a) (w 0x4dc62e89791b82 0x175c1e986ea8317 0x4dc27a815b0e56 0x62c0ef8dc082b7))))) (q (q (q (q (w 0xfc0ad81370c42 0x56e084810c826f 0x2b020c5cac100b1 0xb7c3b541df89e6) (w 0xea609b8c3e8733 0x9b21e9c0c10121 0x1aa4489426d8482 0x12c3ab86bd09df)) (q (w 0x13c02d805d00be 0x1aa43ab44ff809a 0x16c02e805f0096 0x245a2aac04d009e) (w 0x17c02587570d5e 0x134027805b00ba 0xdb6320836c8abf 0x2cfc310c6c111d1))) (q (q (w 0x16b461e88291672 0x245c01b890f0c82 0x13c27f888304f2 0x174026805f0096) (w 0x1aec48d427980b6 0x9e648284ef04f2 0x244a277c3391645 0xdb22d6c5550d7e)) (q (w 0x13fc441807700f2 0x13402f804b009e 0x16b447c805b00ba 0x155435d891280ef) (w 0x1dc2d0890480f3 0x13fc44180791236 0x13402f804b009e 0xdc487805b00ba)))) (q (q (q (w 0x1882025c5551226 0x26c477850107da 0x3242f187211202 0x244c02588fd007e) (w 0x1362d688f90aaa 0x129431a87a30131 0x13f41a18d3d0dde 0x13446f82c307d6)) (q (w 0x23f404d80c90bc6 0x9e4471803f0096 0x157c27f85551226 0x6461880408097) (w 0x6a437f40198096 0x164c4ff404d94d2 0x1ea43598140809f 0x1360b4804d109a))) (q (q (w 0x1ac036836b0291 0xc34080800a80b7 0x1aa4461405d86e2 0x1de35b88c280bf) (w 0xa645784c90051 0x1e645d8543096d 0x14cc44c83fb1175 0xa465084b7099a)) (q (w 0x17c469858f0056 0x1d9c3a48077113e 0xb42cf8595102a 0x32403c4029805e) (w 0x236c35788d701b2 0xac01488bf0d76 0x1dc44f805f11a6 0x230c2ca88150ece)))))) (q (q (q (q (q (w 0xa6017802d0b3e 0x233c01b86af11ad 0x17c46988c30052 0x235c35788c28053) (w 0xac01784b680ef 0xd446d88bf0a76 0xbc320859680f3 0x2bac4554099805a)) (q (w 0x13f436088a3121a 0x227c0f2816881b3 0xac0178bbb054e 0x40601a88db005a) (w 0xd2408086c11145 0x36444c8acf099a 0x2b144658099119e 0x1fbc54487af109a))) (q (q (w 0x14ec03c87f10fea 0xa4016802f117e 0x163c011803511b6 0x4a40f18c548053) (w 0x13d424a8c5f027e 0x1e639580230882 0x8c27a87210635 0x163c01480770047)) (q (w 0x3662d188c28053 0xa4080c05f11a5 0x150c35d81368053 0x4fc63784b6827f) (w 0xac017805f11a6 0xb601488bb005a 0x264467803700ed 0x150c25b87f11512)))) (q (q (q (w 0xbc01488bb0056 0xae06c88d28053 0xb2014c02d0052 0x1aec46d402b8056) (w 0x22da014c02b0052 0xa608080290d7e 0xa601486bd118d 0x402015c71b08b1)) (q (w 0xcbc29b40298052 0xbe1978ce4805b 0x17e6688903170d 0x93a03bc5c11635) (w 0xd6c68c40998646 0x291c4c88641034a 0x293c51f8a3112ae 0x4062658d1c81b3))) (q (q (w 0x12fc2628ae110f5 0x1a2c0a78584827f 0xba472380ef0283 0x78e0b2872b0a06) (w 0x140c07781410dd5 0x136a077c1650e56 0x1e240528e651a3e 0x1c2442687a91672)) (q (w 0x3ac15582eb02d2 0x14c40a8814f0296 0x1240b68165026e 0xabc2c086cf0a06) (w 0x18dc0b281e301de 0x1cac35f80370d76 0x38a052c5030092 0x180a075c0e71b5e))))) (q (q (q (q (w 0xc2a077c6ed0d82 0x1aec3608149195a 0x1af405287cc8283 0x4c65d40a58d82) (w 0x129427c8c34829f 0x13e40f841518952 0x2204176827d0cb2 0x66402c41658422)) (q (w 0x264c001855082db 0x56a0ccc6c101de 0x13e4004415b8666 0x2427c878e8013) (w 0xdc5ce86bf0013 0x78e36080ef1326 0x25fc0fb895d007e 0x1fbc5ce856b171a))) (q (q (w 0x1af40cc8df1109a 0x1aec09b89850a86 0x264c01b86bf1306 0xfa0f2c6c101de) (w 0x264c0f289870cbe 0x262456686c101de 0xd0c18a41e58d82 0x2ad401b895d04ba)) (q (w 0x217a0fbc1690136 0x39dc3a581f703c6 0x178c5cf86db10a6 0x29c04d80c90046) (w 0x19040cc816903ca 0x3bc4c98037131e 0x1afc36086bd173a 0x3b2077c6bb026e)))) (q (q (q (w 0x30d426c85230c4e 0x3242f186db0946 0x1afc35e80a7006e 0x105461a8c2e8333) (w 0x1af405386bb0946 0x30ba0f1c1990d7e 0xd9c006886f0866 0x1afc35e832706ca)) (q (w 0x299c04641e58d76 0x11c42288a950952 0x355426c85670aca 0x79402b842f0a46) (w 0x1afc35e80a70d76 0x13a41f085de83cb 0x21840f28dbf06b6 0x13f40a183ed016a))) (q (q (w 0x132405380ef03c6 0x1afc6a381370e9a 0x66435e86bb076e 0x78c06d808e83c7) (w 0x1afc35e8d47076e 0x2bca047c1990d76 0x9f40f381f1008e 0x175c440847d05da)) (q (w 0x1af435f840a83c7 0xac44de41e78d76 0x7c629d83ed117a 0x7de49985a51261) (w 0x1fbc2c18d1f1261 0xfb449442119672 0x7c40fb424f9362 0x371a0f8c24f0992))))))) (q (q (q (q (q (q (w 0x21343f781f10586 0x79c13981e30b36 0x1afc05380ef0d82 0x14ec35e808f0332) (w 0x2c820f1c6bb026e 0x169434a8b17053a 0x37f451d8be70992 0x78c5198a2913b2)) (q (w 0x4dc35f86bd0a76 0x78e0cc80ef0d76 0x79e35f81991a8d 0x6640f381e3076d) (w 0x434096815083c7 0x8246c281090a46 0x43635f86bd014e 0x89c35086d90d3d))) (q (q (w 0x188c42b860108ca 0x66461a8a0283cf 0x361435f86bd014e 0x79e0f1808f03ce) (w 0x17fc6a9814f1161 0x4340f385670a36 0x23c35f86bd014e 0x844426410d83c6)) (q (w 0x224c4b3896312de 0x36342988169009a 0x1641428d59013e 0x10bc61a85fd02a2) (w 0x1aec09b86c10eb6 0x1afc35e80a701de 0x4343e686370332 0x3862026c08f03c6)))) (q (q (q (w 0x1b8c352822f0462 0x194204fc6db0dbe 0x63c0c081c105ce 0x1af405386c100ca) (w 0x27c2538dc70d7e 0x66435f86bd014e 0x15c24b86230cb2 0x10d40478657009a)) (q (w 0x78c08685fd186a 0x27e59d8d1e809b 0x43432b804d0acd 0x13635f808f03c6) (w 0x3a2451685ab13a5 0x50c2668412811f 0x21343f786c107f6 0x3246a3853b1b5a))) (q (q (w 0x1aec09b86bd0d7e 0x32402683b71b8e 0x1cc2c48e10821b 0x213459c810d1452) (w 0xedc06d853b1b5a 0x1aec09b86c11a8e 0x1af4053849f0a16 0xd82039c0c90d7e)) (q (w 0x106c4da40c985c6 0x63c0a040db9372 0x39bc0468cc7040a 0x128c2528d830792) (w 0x29c27c83d500ae 0x13418286bf0d7a 0x13e403983050192 0x1afc35e80a7009a))))) (q (q (q (q (w 0x18dc481862e80e7 0x37c458f834917ba 0x1afc36086bd1a52 0x32635d81370a76) (w 0xb8c1b0809b03c9 0x1afc35e80a709f2 0x90c15e8144821b 0x4dc064884d0f52)) (q (w 0x2902064c0ef0d76 0x3246e28a290ab2 0x1cc360810d02d2 0xedc29d83fb0286) (w 0x13e417183611a8e 0x1af435f80a7009a 0x1a435d81370136 0x29c02684f91582))) (q (q (w 0x371a064c6bf0d7a 0x39ea04dc0c90136 0x5b2064ccfd0d66 0x1adc26d410d82b6) (w 0x1af442687a91cca 0x34a412a81690d82 0xa5c064810d05d6 0x1cc35d81370d82)) (q (w 0x29c02684f91582 0x32604d86bf0d7a 0x9320a0c3ed0285 0xd0c694884d0f52) (w 0xdc086816905d6 0x4dc36080c91b8e 0x2b0403980ef0d76 0x1af4053804d09f2)))) (q (q (q (w 0x3a7a064c09b0d7e 0x5046a3410d8592 0x2b0408683b710c2 0x3241fd84f900e6) (w 0x4dc053804d0136 0x3bc35e86bf0d76 0x1ce3e688b4809b 0x314c61a81110eb6)) (q (w 0x318427a804501c2 0x1af40538deb179a 0x29422340458d7e 0x37ac02287b901d6) (w 0x1afc35e80a709ea 0x1e41738c52808b 0x11407385d70aae 0x1afc35e80a709ea))) (q (q (w 0x1af40118dc6808b 0x11e462a4079809a 0xabc36e82e3032e 0x16411c8237051e) (w 0x1afc36086bd08a2 0x96c5fc409b8d76 0x1942178059031e 0x395404d813909b2)) (q (w 0x8c35d80790222 0x29c27a8deb0882 0x11435e86bf179a 0x96c1154079809a) (w 0x10bc0c68dd11992 0x4e426c837b00ca 0x110401186bb004e 0x13d40888045179a)))))) (q (q (q (q (q (w 0xb9c35f86bd014e 0x114471d8c3a808b 0x37ac08882e7008a 0x1afc35e80a709ea) (w 0x13401180791b8e 0xda442140458d7a 0x13401186bb0d82 0x378a03cc0450d7a)) (q (w 0x146c5d485310d5e 0x1e40718c3504e6 0x1b04013841106d2 0x110401186bb026e) (w 0x37ac0228d8309ea 0x1afc35e80a7009a 0xd942608de2804f 0xf240eb853104e6))) (q (q (w 0x9646fd810f1c36 0x37ac011813706d2 0x8e411b822d0616 0x360c737802701da) (w 0x11046f584f5008a 0x29c35d86c1009a 0x2992011c6bf0d7a 0x12c58140278096)) (q (w 0x12c0b040458052 0x1e6025873a809b 0x1d6204dc04b0e7d 0x12c02840a58096) (w 0x29e025875c80a3 0x186014804b00c1 0x326014804b0e85 0x38602580290ec1)))) (q (q (q (w 0x39e014804b0ec9 0x3ae014804b14c5 0x2087c0290e71 0xa403a40018052) (w 0x12c014822480eb 0xa4025835e8273 0x12c01482468283 0x1e0148006828b)) (q (w 0x29e20a7c04b063d 0x2a920a8c0290096 0x3aba0adc0290096 0xf20b0c0290096) (w 0x12c331403d8096 0xa41d1416d8052 0x12c0c441978096 0x66602586328313))) (q (q (w 0x5602580290029 0x70602580290ca5 0x3fe014804b01fd 0x109207dc02901f5) (w 0xa40c341d78096 0x12c0ff41878096 0x12c30e41e38052 0x12c46e40298052)) (q (w 0x79e025850683cb 0x82a025c04b0639 0x13c2cc8be70e8a 0x310437f404f9466) (w 0x1d3435f8d470b3e 0x1cbc75984170dd6 0x7c635d813709ea 0x7c40fbc64116dd))))) (q (q (q (q (w 0x35f435d8137082e 0x1af4759804f093a 0x8c20b81370d7e 0x1cbc375859f0d76) (w 0x13e20b85b509ea 0x7c635e84170bbd 0x8c24e859f1a2d 0x1aec07781a5026e)) (q (w 0x105c0fb84170d7e 0x1bac0f886bb026e 0x13e02784f50e5e 0x13e02784171ccd) (w 0x1bc437a8521040d 0x13d425287210cbe 0x7de16d805883e3 0x351c1c889090285))) (q (q (w 0x21343d480ef10c2 0x1afc011849d1a46 0x7c435e81370d82 0x7c46e3804f0d76) (w 0xdfa0f8c297009f 0x395401b86bf0d5e 0x13c07186c103e2 0x207c4e741ff8d7a)) (q (w 0x1afc0ff89f51262 0x38c0f88e5501de 0xd542e241ff809e 0x252c4a68947123e) (w 0x1afc07181ff128a 0x8c07786bb026e 0x7fe02781f11caa 0x81e2eb82e70aad)))) (q (q (q (w 0x7c410380370b69 0x1344638420b809e 0x50c1f081a5016a 0x119c2b4414381de) (w 0x15f40fb81670736 0x1afc19b83350926 0x13c39580230d76 0x351a0b3c4f50222)) (q (w 0x395401b86bf0286 0x82c27a837b0b3e 0x13c0f8820703fe 0x7fc1bd85d50e9a) (w 0x7c4103803709ea 0x311c3cf4143809e 0x274404984d10076 0xdec0b385d51c16))) (q (q (w 0x281c27a86bb026e 0x1afc4fb80b50046 0x3bc72a8933057a 0x7c4103814312a6) (w 0x27420b3c6bd009e 0x59c0718d070b7a 0x27dc5038933016a 0x7c472a82070286)) (q (w 0x4dc35f86c10d7a 0x13c01180ef0d76 0x25440d8896c809f 0x1e2071ca211376) (w 0x13c01f414381c2 0xd6c5eb8168809f 0x1c8c07786bb026e 0x1bac2ed895082cf)))))))) (q (q (q (q (q (q (q (w 0x13f41778cd3139e 0x288434b8a230af2 0x3acc2d08e728363 0x1adc6f4896f09f2) (w 0x16cc01f8d490362 0x1ea459c8eb90c32 0x34342d98709109a 0x3bc09b86c10d7a)) (q (w 0x1afc011804f11aa 0x59c39180370d76 0x6c635f8d4882cf 0x7c64e786b71a55) (w 0x10c2ed8d6115f1 0x38c34b819b05e2 0x4dc35e86b7122a 0x13c30c80ef0d76))) (q (q (w 0x13e436086bf0046 0x161c7148af881c7 0x25b417880430bb6 0x38c12a89691242) (w 0x1fbc68d81f109f2 0x21343d489090c32 0x13c46a86bd09da 0x1b0401b86bf0046)) (q (w 0x4dc07781670362 0xf4435e8e650d76 0x10e027827f02ce 0x10c1aa83a705e5) (w 0x59c35d813701de 0x249c27c8ae08087 0x26f45c681631362 0x1afc35e89b5136e)))) (q (q (q (w 0x22071c02301de 0xdc02786bf0d82 0x6c612789ca8013 0x7c6146828b03e5) (w 0x1bdc15c8313182d 0x2c6c56f8609125a 0x2432081b10b56 0x2ce435d80ef026e)) (q (w 0x214c3a5884f1056 0x1b0435f839108e6 0xdc3d4800302d2 0x2642687ef01c6) (w 0x27ca071c57513ed 0xe44071800907e2 0x21343d480430006 0x235409b86bd09da))) (q (q (w 0x1aec35f8023009e 0xfc360803702ce 0x22d2004ccfd0007 0x5f41148215083a) (w 0x3cc3f9830b0a32 0x29ac04c876b0646 0xd241ad878502d2 0x4dc68d8ae90fda)) (q (w 0x1afc02788d501de 0x1cb417186bb0046 0x22d4163803e806f 0x23543c28513083a) (w 0x1aec01186bf009e 0x135463f40438a56 0xd247418323074a 0x2bbc567892902d2))))) (q (q (q (q (w 0x1fb4401884b02c6 0x2764129852b0086 0x4dc35e8637006e 0x1afc02788d501de) (w 0xb8c35d80230006 0x122c01f40378e5a 0x1fbc68d81631252 0x4dc01b86ff109a)) (q (w 0x1afc02788d501de 0x177a01bc6bb0046 0xde01b86bd0006 0x764497816501e1) (w 0x10e4e68a150b06 0x19a4046842d1169 0x382c18683a50252 0xc8c10488c90692))) (q (q (w 0x1fbc42686e90e06 0x1af431b836f0086 0x235407781370d82 0x1aec01186bf009e) (w 0x24ba021c72d05c6 0x1fbc2c181d90916 0x273402186ff109a 0x4dc35e8037142a)) (q (w 0x1afc02788d501de 0x39a01bc6bb0046 0x9d41b040018002 0x375201bc2e3006e) (w 0x8c02788d51666 0x10e07786bb0d7e 0x1fbc0218391007d 0x1afc46a86ff109a)))) (q (q (q (w 0x1aec0118137009e 0x2365708dd48087 0xfc0468163076d 0x1fbc0778043097e) (w 0x1afc46a86ff109a 0x8c0018137009e 0x2b8401f40438d76 0x58c4ec893b0a0a)) (q (w 0x10c5198a1d1a36 0x1af437f884d0fde 0x1afc46a80ef026e 0x13c00186bb0046) (w 0x42c1918c9a8087 0x1fbc3c2884d1be2 0x4dc36086bd0fda 0x1aec01186bf11aa))) (q (q (w 0x13f44994099809e 0x58c0ee808d0c82 0x166401f809917e2 0x1af400480370086) (w 0x13c07786bb026e 0x8c1bc40098006 0xc6ff80090006 0x8e0018d468013)) (q (w 0x8a004c6bf0012 0xfb450940238d7e 0x4dc35780379376 0x1aec077804f0012) (w 0x37541f440238046 0x1aec00486bf0006 0xfa401186c1009e 0x1aec00486bf0006)))))) (q (q (q (q (q (w 0x371c1c886c1009e 0x1e2001c03f0006 0x260ae81570ef6 0x24e443d80290775) (w 0x2832011c9fd1116 0x27f47168533006a 0x196c51c40439436 0x2360018d94809f)) (q (w 0x26649884d313e9 0x13a071c18d0731 0xdac0b8404f8b66 0x39dc076810d0406) (w 0x1b442a78577001a 0x1d6c291851b0d4e 0x39e01f8de10dde 0x1b4401280a31925))) (q (q (w 0x120c221856e804b 0x87c19087bd014e 0x1e0c403830305fe 0xd6c449884b10a2) (w 0x12fc53689a31312 0x3b4334811b0212 0xdf4012823700b2 0x1b440738a130e6e)) (q (w 0x146c29886ad0d4e 0x21fc20e852301e6 0x12046f080351456 0x963548a25007e) (w 0x212c1b1881917bd 0x354c6ba8b2d0e6e 0x11440b88a230a4a 0x1b4451280250c4a)))) (q (q (q (w 0x107428d85310d4e 0x378435480351456 0x16c2012c03f0902 0xabc16b86d70d96) (w 0x2053c4bf0522 0x115429e80b90762 0xfbc00689f504ae 0x2adc690819b04be)) (q (w 0x29c4c483730576 0x7d42f681fb03fa 0x1fbc55d87830606 0x309c426884b0f52) (w 0x288c25f89a317f6 0x19a44dd81091426 0x187c08f869101da 0x18a457d8ac70e4a))) (q (q (w 0x378437780250c56 0x1aa4240887f1456 0x146c298875b006a 0xfc20e852301e6) (w 0x966b586a9140a 0x309a053c35116ed 0x26ec5fd82ff17e6 0x1eec19c80e79346)) (q (w 0x14c407984811456 0x1bdc28d85230626 0x35ac0128067006a 0x1b5a012c6a9083a) (w 0xaec077c2ff1802 0x1dcc36389890f1a 0xf340738c3f164a 0x19425284a9097e))))) (q (q (q (q (w 0x1b44079800f0022 0xc4c74f87bb1346 0x1bdc19c89bb0682 0x3e3548481007e) (w 0x57c167860d0711 0x12fc05084791262 0xfc25184a908a6 0x2daa008c4810d52)) (q (w 0x3c60af82cf1572 0x201c17f850f1689 0x9441a883d0f06 0x26240c683d28217) (w 0xb3415d829312a2 0x28408586d7055e 0x1dcc26e80f11262 0x441e583cd139e))) (q (q (w 0x1204368841d007e 0x2c9450986a9144a 0x3a7c3dd89a30e32 0xce44dd83130de2) (w 0x3c35484810dee 0x288a007c0250a16 0xbf40fa80450c0a 0x212c28787830f0a)) (q (w 0x3c5158c2701ce 0x1eec4d1887f083a 0x1bdc19c89bb0626 0x3e01286a90902) (w 0x293a008c3cd1855 0x2aec36b810b8d96 0x13ec255410d8da2 0x2fec3638c3e8253)))) (q (q (q (w 0x1eec368800f0f1a 0x1aa424086f70672 0x23fc6538c3e801f 0x2fec07741658402) (w 0x329c6248a2b0ee6 0x1aa44d184810da2 0x1dcc41b803081df 0x284c32e8b25144a)) (q (w 0x273c27182cf01de 0x5946bf80111262 0x26ec007850d0a22 0x1bdc74f83130672) (w 0x142c35486d1007e 0x3e24087bb004a 0x7ec13785c70911 0x19ec181879d0fd2))) (q (q (w 0xe34287831703ae 0x1b5c2b885730712 0x2aec3c188070e96 0x2134425885110a6) (w 0x2fec167815f164e 0x1aa44d1887f1376 0x3be012841f0842 0x39c17e850f0089)) (q (w 0x1e0c5fd887f004a 0x26ec613884b0f0a 0x43a0b2c6a91346 0x7ec0fe80e1016e) (w 0x2de03c81390606 0x32ec11b80130325 0x1a4c25482951c0e 0xa209cc03f0142))))))) (q (q (q (q (q (q (w 0x20642f881fb03fa 0x1084596823d1096 0x288c51285250846 0x24c404c8a71158e) (w 0x9401f80a10146 0x27d4304887f0902 0x8f20b3c6fb0d52 0x21fc49880990052)) (q (w 0x1ca456c41b193ea 0x48450980e703b3 0x25404440e78a5a 0x29405b810f0ede) (w 0x6c406580e700f2 0x1140fd81fd0a1e 0x1e1440c809d0be2 0x2cb4426884b0f06))) (q (q (w 0xfc24f8a250a4a 0x182443f84810d5a 0x1aa44d189f5001e 0x108421185e70df6) (w 0x382022c025083e 0x54415d82c5034e 0x21405b898901f2 0x1e449887a90f06)) (q (w 0x3bc263884d1096 0x284c26b8b27062e 0x46c4dd8bfb02ca 0x2b745638afb1892) (w 0x108c210841f008a 0x21fc24080250d5a 0x1aa44d189f5001e 0x106428e40458df6)))) (q (q (q (w 0x3240a9864704c6 0x3cc07c850f025e 0xc0c10f82fe810b 0x1e0c4158807010a) (w 0x1e2c425884f10a2 0x1e6402887e70282 0x9421387e50fbe 0x29b44c440518236)) (q (w 0x268c381889317f6 0x284c2bd8110810b 0x3cc09781530832 0x9401f84431842) (w 0x1e143778a7113ea 0x21442888071096 0x59c0228a231a1e 0x1aa4240800f1346))) (q (q (w 0x76c01c81ce812b 0xb940b58c8912a2 0x135c04c80ab0306 0xa4425f86d50da6) (w 0xec425784b7052a 0x1aa44fa8481007e 0x12bc369867c8073 0x14422f845b08ae)) (q (w 0x1fbc41580950072 0x214426884f0f22 0x187c53886ef144a 0x59c0228a231a1e) (w 0x3c304887f0902 0xe635489a313ea 0x54c0af88f11261 0x1a042b989cf03b6))))) (q (q (q (q (w 0x1fbc415880500ee 0x116c22b84af0fe2 0x26ec240803f08be 0x55c0ad40458d52) (w 0x15cc340852900a3 0xe0417f40858ade 0x56c36b834f01f2 0x381c03140958cf6)) (q (w 0x19fc52787870d96 0x1b44042843f012a 0x1144dd887f0902 0x20143da89f5144a) (w 0x943fc8c231052 0x29ba042c6a91346 0x121433a89cf1a4e 0x1dcc4788786812b))) (q (q (w 0x55c498815b0d0a 0x15cc294815302be 0x296512887f0ade 0xe3a05bc693007d) (w 0x57c064c38d01f6 0x19dc05b8931059e 0x273c4dd887f0902 0x32205bc6a9090a)) (q (w 0x1514167815f02b6 0x20cc5718a6f0193 0x12144e780b7010a 0x20a461180a5087e) (w 0xfc3e287f9100a 0x21fc24080250da2 0x289402289bb1346 0x2622042c6a913ea)))) (q (q (q (w 0x1b5c51082bb0d96 0x1b444e7877315a2 0x18c167810c816f 0x2aec05b86931262) (w 0x27d4240803f0fde 0x6205bc6a91376 0x254693809d0b86 0x1d9c3b6883d01ae)) (q (w 0x57c0648a230fea 0x12144988a71059e 0x24c05080a3087e 0x20a40428c23014a) (w 0x1f143fc88051036 0x135c5128045016e 0x1bbc38c87171426 0x182443f8025007e))) (q (q (w 0x26ec4d189f5001e 0x1b4401c8c3f1046 0x18a00cc6a90902 0x1b4461f80990d8e) (w 0x28425440858d52 0x641448451010a 0x30fc411800f007e 0x6624086d10072)) (q (w 0x334201cc1390901 0x262416b89030552 0x65401c8931006e 0x31240bf80a31456) (w 0xfc3148ac70e2e 0xcbc37a86a913ea 0x1b2c51040398902 0x349a042c6fb1c66)))))) (q (q (q (q (q (w 0x1bfc4268abb0216 0x2645af8989010a 0x1aa44fa86d11262 0x26ec240832f0272) (w 0x4e2042c0390d52 0x7240204095865e 0x5141518d270e9e 0x1db43d7883d01aa)) (q (w 0xc643fa8767090a 0x57c15d80b502c6 0x10436389888083 0x135c02280951262) (w 0x21461f8ce51426 0x1b444dd8039144a 0x27d40078609004a 0x64240832f0d52))) (q (q (w 0x33041a28cd08073 0x35bc1b18b2314e2 0x106197832d14da 0x1b5c022c1b90f0d) (w 0x38cc41e8a21010b 0x2d40b1823d0ece 0x24c402089890582 0x284c26b8a251456)) (q (w 0x1ca457d882305c2 0x6419786f50072 0x9428586d1007e 0x1aa44fa800f0902) (w 0x1b1c36180048033 0x343c25f84f709e6 0x172c62487190dc2 0x14c410088ff187e)))) (q (q (q (w 0x1b4401f89f50032 0x1204012850b0d52 0x1dcc6bc87b4800b 0x1e3400882ff139e) (w 0x2b741978c6b1346 0xb3c35686d10626 0xfc6bf89311376 0x20f200cc6a90902)) (q (w 0x13945b58a130152 0x4425189cf0ee6 0x24c416786d108a2 0x2894240803f1afe) (w 0x2ffc38040398d52 0x28c5158a7106aa 0xc45098c7719ca 0x20cc41e8aa7100e))) (q (q (w 0x1b444e7877316d6 0xfc6bf8931059e 0xc63548a250902 0x20cc55386c51c55) (w 0x9c05680888083 0x22c2a382b5109a 0x1b5c4448ce51456 0x17241c984230082)) (q (w 0x345453880591446 0x293403280930146 0x1b241e484a51442 0xe40188c2b09ce) (w 0x3c43f850b144a 0x146bf8931059e 0x143422e8481007e 0x1aa44c480250a22))))) (q (q (q (q (w 0x1c5c624865c804f 0x142c35486f5004e 0x3c00c8481004a 0x144435489bb000a) (w 0x6600286cd004a 0x53a013c6cd0009 0xe241c680318442 0x3bc1aa82f90ada)) (q (w 0x2224515841f02be 0x359c08d8a231426 0x1b44563861f0b76 0x21fc01286ad0d4e) (w 0x24c44dd82cf001e 0x120401f80051afe 0x1aa401389890032 0x57c6e586d68073))) (q (q (w 0x24c41678a131112 0x9140bc80008083 0x149421184210be2 0x13940888a711446) (w 0xa8405880ad0082 0x2aec40c88070e96 0x212c42888530f52 0xd545728ac3109a)) (q (w 0x182443f80251456 0x35fc49882cf001e 0x64240803f000a 0xe451280271312) (w 0x293a000c6a91376 0x1b1400040198d92 0x1b245104001800a 0x20ec41580771c66)))) (q (q (q (w 0x139c4e787730dae 0x268c3c9832501da 0x1824368834906b6 0x284c4118a2b144a) (w 0xfc6bf89310582 0x212013c6a90902 0x16a44268a211576 0x1b4416080270e06)) (q (w 0x289401f8d7f1262 0x1aa424088231456 0x213c4158076804f 0x14940088b2d139e) (w 0x8dc53880591446 0x26245368b230146 0x182401f8a13004e 0x208c5158a250672))) (q (q (w 0xce464786a90902 0x323c32e40278902 0x9c64788888073 0xce401f8d7f0072) (w 0x2bec35484811046 0x142c00780050002 0x14458c4001804a 0x20a440285c1099e)) (q (w 0x117c22d8b58800b 0x9612481ac801f 0x1a9c35480011451 0x23cc59e8ab68003) (w 0x2e405d804a804f 0xa7c150819d0342 0xde01b89888073 0x6600186710031))))))))) (q (q (q (q (q (q (q (q (w 0x2832020c4a5007d 0x14c429a804b8a36 0x2cac1c440519436 0x57c4298ac70e96) (w 0x270c15c8ae50146 0x2bec4c885cf0082 0x312450d80510d9a 0x359c20e8d7f1272)) (q (w 0x139c0468001147e 0x28fc6b38c3f007e 0x23400180010032 0x3ac0eb80308083) (w 0xe341c4823f0242 0xa7c2b8847b088a 0x1ea4403874b0162 0x2b94426885110a6))) (q (q (w 0x1b2c4c885cf0572 0x14427089c302be 0x107439287271436 0x359c44582870dda) (w 0x35fc000893913ae 0x28c46a6808d007e 0x30fc02089d70b4a 0x289c00c8a3f1ace)) (q (w 0x66000808d0006 0x293a018cac70df1 0x1bdc57d8a3f008a 0x23400083390006) (w 0x1160508e068083 0xb2451c4085807e 0x13cc42686f7193e 0xfb44848a1b0f52)))) (q (q (q (w 0x26442e780851272 0x28fc3b98a4f0d96 0xc4e186fb007e 0x2560888ac68113) (w 0x16204ec6f7007e 0x28c2508ac71d42 0x264416b88fb0522 0x2742798a1b07da)) (q (w 0x296000841d007e 0x2a61f68c491435 0x169451886cb1322 0x23449c80a513ae) (w 0x224022800113fa 0x644fe8a27007e 0x23400180411386 0x152c17f40898002))) (q (q (w 0x1fbc3c1818d0962 0x2b3c426884b123a 0x12a450d80430796 0xd444fe8e55027e) (w 0x2b601f80a11386 0xec4287811d01fd 0x201c25782ff0ae2 0x212c42887ef0f06)) (q (w 0x57c5678515109a 0x222c50d804310f6 0x24e44e1835113fa 0x312404640b78002) (w 0x315437784528177 0x1dcc1e684f3091e 0x10f405680b70176 0xcbc63583411356))))) (q (q (q (q (w 0x107401f80890626 0x23400180410032 0x18a424840418002 0x1bdc6ac8ac68113) (w 0xc3c38a3f007e 0x167420284a4816f 0xa5403e811f007e 0xfc3158ac70146)) (q (w 0x28c42cf80b70dee 0x275c0448c6b0b4e 0x28fc51389570b7e 0x400180410f0e) (w 0x106046803f083a 0x350a05bc6cb1321 0x115c3b687af028a 0x57c0b183190fea))) (q (q (w 0xae450d804310f6 0x27f449c80b51386 0xd043f040bb8002 0x3394279871918d6) (w 0x1b2c4c886930176 0x22343c385b70056 0x283451f8773149e 0x10452380351ace)) (q (w 0xfc0018a270032 0x389200cc08d0002 0x400c802b8006 0x1060fe81508033) (w 0xb7c4e180a900e1 0x24e40c081ef03da 0x1c601f818d123a 0x2bec50d83ed1385)))) (q (q (q (w 0x189c51c40a99892 0x77c64f8e9f0202 0xfb43d48a1b109a 0x28fc4e185cf1212) (w 0x291c4c88e250152 0x35da064c003007e 0x1c402380c90672 0x38940c6891d1272)) (q (w 0x27f43618a47007e 0xc36589910d92 0x46ca81b50026 0x2c3c51c40718006) (w 0x26ac42688c901af 0x21ec599820f0fde 0x27f420e8a1b00a2 0x34a073c0011272))) (q (q (w 0x1eb401d84a90eee 0x24244eb86e71976 0x39c0ec89c30192 0x2d405482bd147e) (w 0x27f4523803f1272 0xc71280131322 0x1a4c6af403b8002 0x4c01f803b0142)) (q (w 0xee00080031c4a 0x1fbc2a48c2d0071 0x173c42682b70f52 0x1eec19c88951386) (w 0xe64c88a470dee 0x1a4c064c13f13ae 0x291c20e8e5500a2 0x34e01f800113fa)))))) (q (q (q (q (q (w 0x26ac6788abf10b9 0x1bdc3dd89c30626 0xaf451f80e70e52 0x34c49c80b50152) (w 0x234712803b0de2 0x1b0c523807112ae 0x1b2c4c886c913fa 0x32201dc0010006)) (q (w 0x28fc624808900a2 0x27f4523841d00fe 0x173c4e18e9f144e 0x389401f86f70672) (w 0x1ea458340718002 0x24e405483f9147e 0x28e40388957015a 0x26ac68889c30b9e))) (q (q (w 0x1eec02b83130672 0x291c20e8e9f0dee 0x4712899113fa 0x4e432784a880e3) (w 0x12a064c03f0142 0x2134572878b0a62 0x270c2e789090f52 0x44c88a47083a)) (q (w 0x29c442680d68097 0x324c59980a30fde 0x1a6450d8051027e 0x12c51f81b903b2) (w 0x1c406489390152 0x1b0c523841d007e 0x1b2c4c886c913fa 0x1c600080031c4a)))) (q (q (q (w 0xee0018d950076 0x33940ec804b1271 0x326000803f1caa 0x324021887b1665) (w 0x1e0c3b382ff0626 0xd2c1fc87a70f5a 0x449c899113fa 0x35e1cb89fa81a7)) (q (w 0xc49c80b5016d 0x39dc01f40b78002 0x3ee03284a481df 0x1b8207fc8230bc1) (w 0x312452385cb0e32 0x259429880430a86 0x1b2c4c880ff1386 0x2344d580ef141a))) (q (q (w 0x40018939083a 0xebc2c640ff895a 0xa8c05d81c70fa2 0x115c24280d5028a) (w 0xc64405876d0f5e 0x58c0af87ed0fea 0x33945068a1b0086 0x6401f849f006a)) (q (w 0x270c15c8a3f095a 0x24e402580011272 0x377206ac0011322 0xc9431289030cd2) (w 0xd2451c8cd114d6 0x1ebc4268a83161e 0x2ccc15e87f50fde 0x291c50d804312ae))))) (q (q (q (q (w 0x35441181d90372 0x1eec1988609147e 0x12b449c8a270076 0x23407f832f016e) (w 0x1b2c00080031322 0x35619780c8816f 0x338c00180c90119 0xd2c1fc87a90f8a)) (q (w 0x1b2c4c880d51356 0x270c4ab82cb04d6 0x31240ec85d3147e 0x12b405b887b0dce) (w 0xc49c808d0076 0x1b244fe40b78002 0x2b840018001016e 0x1b2c01c40b7807e))) (q (q (w 0x17946b38d4d0d1a 0xe64eb89fd12ae 0xc4c19780ad1355 0x291c39b82890dea) (w 0x10c01c85cd0d86 0x13f427584fb09ee 0x405b84bf007e 0x6e437b40ad8076)) (q (w 0xe405680c98672 0x10c27d84bf0076 0x13dc00084fd09d6 0x13f46ca80b7007e) (w 0x255a01cc0b7007e 0x76437b80e70372 0x2a451f804b0672 0x1b2c0388a471322)))) (q (q (q (w 0x27f401c89390d86 0xc3648d950002 0xa52015c0010056 0x2134406858d0306) (w 0x28c400c8a391756 0x14c401a8a470056 0x12a41de851b144e 0x1bbc304841d1c8a)) (q (w 0xfc0008e251bc2 0x19fc11081888073 0xbfc21f858d0356 0x203459c87831056) (w 0x213c1ad8b97038a 0x264406c884d1096 0x46c3208a6d0dfe 0x187c0058a3f0e6e))) (q (q (w 0x6430486ef0072 0x291c0158a311116 0x14c429180f3006a 0x15dc4d58a270d6e) (w 0x38946f0851b01de 0x391425483bd0002 0x309a01cc03f083a 0xc4c19c89c3014e)) (q (w 0x291c4d580390dee 0x14c429180f3006a 0x4712841d0a36 0x3a9c2a787368073) (w 0x212c40c8bdf06c6 0x28e470981711b5a 0x1eec6328a71158e 0x14c47128de10072))))))) (q (q (q (q (q (q (w 0xac20e86ed0a36 0x401a8a47007e 0x10c04040399b2a 0x275c25f84eb13fa) (w 0x401f869315c2 0x14437f403b8032 0x3654000841d03b2 0x12c53b89c28097)) (q (w 0x205c54487af109e 0x694513864115a6 0x12e000802b1462 0x2ce42c58829111d) (w 0x28c400c8b3f0396 0x44c88a270056 0xbdc148407184d6 0x1bbc538803b0146))) (q (q (w 0x28e468785ff0e32 0x270c03886370c72 0x10740258a471046 0x28c44ab8991034a) (w 0xfc6ca80010056 0x270c25e80268097 0x2bec5238a1b0076 0x12c51f8d671892)) (q (w 0xac5188991034a 0x255c6ca8039141a 0x187c74f40278002 0x2c5c4eb8a390112) (w 0x6420e803f0102 0x150c6ca802b1462 0xee0008039141a 0x2244d583511cb9)))) (q (q (q (w 0x107401f8e9f0f76 0x4523802b1462 0x8a025cd951892 0x4e451c84230c92) (w 0x67c02586ef0c3e 0x4fc00781a30076 0x28c400c8c491a9a 0x150c5138d950056)) (q (w 0x291c01c8a0d13fa 0x1cda01dc0011386 0x18243788e9f03be 0x19043e7856313ae) (w 0xfc4e1803b147e 0x28340158a310032 0x27f45238d950072 0xec4026403b8002))) (q (q (w 0x2d642c380b3015e 0x24e4320800f0776 0x7641708a3f027e 0xfc01d8afb0672) (w 0xac518888b0032 0x27f42a18a271b2a 0x45238039141a 0x255c01386c70d9a)) (q (w 0x14444b2400f8002 0xe450689fd01a6 0x449c89911b2a 0x395425184bf09ca) (w 0x339419789ab0d8e 0x9e0008d95007e 0x4451c849b0045 0x37c4eb80690c4a))))) (q (q (q (q (w 0xfc37b86091636 0x212c40c800f0032 0x116c569884f1056 0x213459c88450762) (w 0x283450d85350dfe 0x291c51386410072 0xce4000802b1462 0x365419c80851b2a)) (q (w 0x308c4d54023801e 0x16340c1818901ca 0x7d40bc81e3075e 0x2a4c4668b1b01be) (w 0x1bc451c86091766 0x8c4e187371a1e 0x2b4c422861b08b6 0x2ce43c288191056))) (q (q (w 0x2134425884f101a 0x127c50d85350dfe 0x28344458019007e 0x289c6ca82870072) (w 0x1904338800f038a 0x40158a31148e 0xd64059875e8047 0x26c1f380f502aa)) (q (w 0x1f9c3f487d501c2 0x19f4134843f090e 0x20ac320867f01be 0x323201dc3b108b6) (w 0xb6a026ce9f079a 0xfa038c03f09e6 0xec42240a78946 0x213442788511672)))) (q (q (q (w 0xee32085431972 0x1e0c3eb81d71741 0x26ac42583e702a2 0x2c842118421083e) (w 0x173c51c80e50e02 0x189c11681771322 0x19410d81911d32 0xec4fe8c770202)) (q (w 0x1c463580a70792 0x1a4c49c804d0c12 0x6420e89d709e6 0x289c01c8a0d1116) (w 0x28c45238641001e 0x270c01f856b0056 0x46ca802303b2 0xae40cd82b48077))) (q (q (w 0x3a64119899103da 0x114463580590322 0x7bc1288cb6809b 0x1bdc145828d03e2) (w 0x44449c8047009a 0x31dc2728d7f0946 0xff43e785dd13fa 0x8c0ec89c30076)) (q (w 0x6401f8a470c82 0xe4506802b1462 0x19c40078d950002 0x270c22880268047) (w 0x339465381d918d6 0x9e0118d950002 0x2dfa01dc4850399 0xec40287ef171a)))))) (q (q (q (q (q (w 0x28c44eb84e1009b 0x8c01c8a0d0056 0x449c80271436 0x71405d8eb080e3) (w 0xe450686c50002 0xff40138023001e 0x1c600089c300e2 0xf0458c803d0ae5)) (q (w 0x13c441588050802 0xf845c687f10fde 0x1a4c4eb8a51090a 0x1c46bf89fd0086) (w 0x28c400c803f1386 0x289c01c8a0d0056 0x182400080271436 0xf60118d951046))) (q (q (w 0x29cc31b85ff1471 0x294424283e116b6 0x27f4021869313ae 0x28c400c841d1afe) (w 0x9c50d8a270056 0x1c601f803d0002 0x1c449c84df0099 0x365401e87dd1386)) (q (w 0x9c50d802b1462 0x40118039141a 0x4436387ea809b 0x1eec189804d13ae) (w 0xe401f86f71d3e 0xf43ee802700e2 0x8e0008d950046 0xe241c682210135)))) (q (q (q (w 0x1d2c0758445029a 0x214442980b1100e 0x173c47982b9004a 0x14d444580191322) (w 0x44e1815f148e 0x1bda012cb390f52 0xa440518027958e 0x1c7201ec03f05ae)) (q (w 0x138401e8991004a 0x2bec4e1800f1272 0xac51889d707be 0x291c6248a1b0a6a) (w 0x36540118a3f1ace 0x640008039141a 0x6601f800f008a 0x57c17f850f0ae1))) (q (q (w 0x24e42708783100e 0x309c6bf884b10a2 0x1bbc4d5804b06a2 0x353400c8313065e) (w 0x286c29a8afb1386 0x28fc6b38a471892 0x283401f8d950046 0x27200cc0010072)) (q (w 0x24e405289fd09ce 0x640448c6b010a 0x359c57d8a471386 0x36540078023147e) (w 0x3e000841d007e 0x660ae815702d9 0x6000800f1c49 0x2007c54503cd))))) (q (q (q (q (w 0xf841e340018006 0x962dd8e928047 0xaf41218b3d17e9 0xe638d86f48057) (w 0xf6037806b017d 0x389a025c6a90131 0xe5402f404d9a1a 0x189446080a300d2)) (q (w 0x2bec6d58aab14e2 0x17e1ff8c891a1a 0x1bda038c0d91355 0x3772042c04d0672) (w 0x1a434c409d8146 0x27425483cf0026 0x21453886250146 0xaec4c74085809a))) (q (q (w 0x4188409d9382 0x29e06b8a18814b 0x1642054c28304cd 0x1843d040ad8002) (w 0x2ce747895480c3 0x144a05bcd4d1c49 0xc72640bb8002 0x18fc07540d39312)) (q (w 0xc0338a0c81ab 0x35e55780fa80cf 0x66206cc36507e5 0xf843aa84b50c86) (w 0x3ea06fcae3185a 0x17c0264097812e 0xa4416f8192809b 0x22072c323052a)))) (q (q (q (w 0xe241c3821d010e 0x1d2c58882fd05fe 0x20cc41f878314ea 0xbf2004c34b106a) (w 0x1c1c1809b043a 0x14dc01f400786a2 0x39e04d8cde810f 0x26aa077c137148d)) (q (w 0x331c0bf40f582d2 0x11d4234857e81f7 0x4062fc83aa81ff 0x102085c17d1221) (w 0xf8425c404183f2 0x43e58089ba821b 0x146201ac03500cd 0x1694040411182a2))) (q (q (w 0x4760018b428103 0x35444c88a5d1385 0x139c65d41218006 0x293a09bc4a50952) (w 0xc51341398006 0x51600185dc8283 0x1b3a0a6c0031461 0xc49c414f8006)) (q (w 0x59e001897482cb 0x14220b4c00313f9 0xc4eb416b8006 0x5c60018a3e82db) (w 0x28e20bec0031321 0xc39b417f8006 0x62600189c28307 0x286a0ccc0031115)))))))) (q (q (q (w 0xc4ab419d8006 0x68600182f6833f 0x13820d1c00310f5 0xc62641a58006) (w 0x6ae0018daa834f 0x36820d6c00314a1 0xc17a41b18006 0x6e60018e08836b)) (q (w 0x36ca0e3c0031b15 0xc71e41c98006 0x73600185ce8397 0x15b20e7c0030c25) (w 0xc37341db8006 0x77e001877283bb 0x1c209fc003027d 0xc10c40718006))) (q (w 0x146001805083c7 0xc02021c0030085 0xc71341e78006 0x2de00180b683df) (w 0x1c0031821 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,75),(1,1053968765165699183),(2,4683321207134556774826728451897320244611612676),(3,63477005789805021523071643244493504516),(4,62641836917947893782911136034483265540),(5,139103993036956),(6,13825851550),(7,1206602434930878510776937197151231050738908891886815537238936001896452),(8,118211795853513),(10,258939181333737900629561295669298736157140918406070290),(11,111225344855154132972478505),(12,500914421684391887160533336078880988209156),(13,1261091464453488645),(14,195720318353413),(15,16980082797),(16,14228062292),(17,314469112581547969281692196937),(18,76473450434696951258120373),(19,139104395690140),(20,215425143324316055107249823748),(21,314470926080885780479272624153),(22,9335011870834282635417),(23,1148557008301416629),(24,1153060609002537116),(25,905329640121639065),(26,2089050),(27,67706930267868496132759577),(28,140204712665276),(29,7139687984254075314605736073895961),(30,123160269340847),(31,212),(32,264946674273669980859874369540),(33,123159664590943),(34,959370086871015577),(35,13423018121),(36,13423149193),(37,117657945710681),(38,1139539912636768443),(39,1080992561953177711),(40,1008917375729205343),(44,13691617436),(45,9371810783939551117471),(46,9408979017502830321823),(47,9335110964320407085237),(48,167680758104094),(49,529896372116492793978941063256),(50,959373385405841557),(51,1785946),(52,959378883769442473),(56,628946083992490100903155531870),(57,1085496716369838236),(58,23576414872910430543773720),(59,111225640025578960065405001),(60,1747438439814627332),(61,139104396075233),(62,94569275646117),(63,38387564218865824484016169),(64,31133566520766339901628454),(65,13020446739),(66,1139539912636825793),(67,103366375415961),(68,9335137985918976737481),(69,115461787800179096549769316),(70,252),(71,61149356163836466439704809020683288682),(72,873787398487720084),(74,9335137999113854558389),(75,972894630990749858),(76,963853891261988953),(77,1769956437951479812),(78,8855301946572719128633),(79,14130701413052154830921),(82,572017633064214590),(83,1080987070233444447),(84,38386973832960382882734102),(86,1630372891680661605),(88,11437553313642614874137),(89,864783497633407033),(91,140754468872312),(93,190221820592219),(94,10256632915856673923090),(95,1008928926440472734),(96,873798943896707223),(97,76472528043442372060029076),(98,1013428127551529110),(99,100065961246871),(100,1139537712271237289),(104,84628386433223247282774036),(105,1490998),(106,14462756321576257962014),(107,972894631259185314),(108,113262651236539),(109,1008923977160843328),(110,864795044787560597),(111,562205955398371524500925653173606552100868),(112,213860246470686),(113,869297544567791779),(114,7121285485099551572116),(115,277323052425806766473933455364),(117,215509513912350),(118,1067471873238204571),(119,17046683768),(120,299612925157369155694870626329),(122,12483231802),(125,8744716069821694279861),(126,14093884479500391555131),(127,1076484020496883872),(128,628945782019510296158437597366),(130,873801142919995547),(131,986394981894955163),(133,128654538793125),(134,38387195211919610905960510),(135,864774698050527265),(136,57491017589528414231036787307671994372),(137,981891931754954907),(139,1148547663124029642),(140,981891933634019483),(142,1572928),(143,139104396107964),(144,105565331324985),(145,105563922063512),(148,959377234703098004),(149,1008911882332151963),(153,29231214808626033813761762493379106538569716686866),(154,1396146674501689375),(155,1067471323482570900),(156,16108011625),(157,106389051217824415880847389),(158,1076483471210889374),(159,123159665090649),(160,983140),(161,23576857594774246886965252),(162,131957033582792),(163,117659959255191),(164,76773873942032803559751850),(166,15436021862),(167,139653413519542),(168,225328059175747842285173432324),(173,279798025736176287515788148740),(176,4103490942438477475053375112721451581448617988),(177,12618009845614806229017),(178,10201530392),(179,12080578612),(180,14362280022),(181,1008925627905540248),(182,13422755912),(183,864779649745649816),(184,16107110512),(185,1139542662825025693),(186,1008911880453079192),(190,12214796342),(191,15704457322),(193,1157564758318907584),(194,128452316392185424108691497),(195,264946674236686412472698241028),(196,12885884992),(197,972894630990676124),(201,94569275629730),(202,918837140468826260),(203,2256096844148734419614823113647413030358042947325800972292),(204,983045),(206,15033368672),(207,11275272232),(208,864792845495894168),(209,123159664853081),(210,123158725328985),(211,117653717458969),(212,1008923976489754678),(213,9372085532107411816635),(214,123159665246297),(215,1139510222869733529),(216,1753174),(218,64382384290980105672786084),(220,1523770),(222,131407344656581),(223,886437612311621326649788203072),(224,38085258972482823352860702),(225,1035927981531652258),(227,11585393013795148234778),(228,123159664427097),(229,8265105232453548146869),(230,1144019870683168831),(231,138554169557101),(235,14499483151245609754628),(236,139103321989301),(237,176488662679614),(238,117661167190105),(239,16107765865),(241,58035154771588933066358932),(242,188186230407953749620159610884),(243,16107503721),(247,180),(262,115457101728133599696740407),(267,1053946229137195179),(273,13577312605488242360365),(285,113950630525660810081386617),(286,4685968440714922221590),(288,1720444884227596335),(292,1396176911138742319),(301,76775645059171101783130275),(310,945878073062303178507988336680),(312,11216124835161333661736),(315,1013427027301310612),(317,115461049885357058189426750),(320,945862965659067179826431131707),(324,140754468569269),(338,103366643802266),(345,38386863026392951834222614),(351,864791195288543289),(365,130306625151181),(368,959372836119945369),(373,1144019870952112191),(387,9334966834837203419291),(388,85),(392,4685968450062046019646),(396,29319919505397766619922457),(402,1067459227311104173),(405,945858734197319567749109768286),(408,139104396058812),(413,139101912703165),(414,8892375605648435757214),(419,4685981960310769664062),(425,8744810636617775857818),(437,927844889882189994),(442,26296830116539008679338009),(443,1144028117692047546),(450,7464206541237527701206335371026465),(457,846779545894019226),(460,869297544567791780),(462,1040454674191859870),(463,9371810783939215573055),(468,2080894),(473,1896056129751384131),(476,14093884488297558581335),(481,279805582445030222564520796233),(482,1720444883825385534),(487,112163609419970),(491,1153060607325020353),(497,13208364209916567281731),(502,4685909891719199383577),(506,869298094726267039),(507,1004422027338637506),(508,11437373174605591011353),(511,140204713009345),(513,99136972084698533870510148),(515,46527523642119645494591916106435723284),(516,72846562344929316084162736),(519,8855301946572114747451),(532,959367338091905177),(546,12986944728738331992096),(561,210015244378174),(565,38387564200845929892880409),(569,767595367802183902929842208827),(571,8781650092566125297735),(573,106390158035979637269012512),(575,106389051217826065685258313),(588,1080978823360118984),(601,12618009845614873600022),(604,4685882870672667492414),(609,981874339568910491),(611,4685882870672667426838),(615,106389936747113295601279008),(631,1139516820879220900),(658,1144046262451822692),(659,17114284090),(663,869297544567824553),(667,959370087005331609),(668,106398090135931332913127456),(681,16107118704),(686,37222724793056812717511004731463893012),(688,1144037465621479638),(712,13356014728647979868234),(717,115461049885357061880930398),(724,38387859393793702656196664),(727,126457259958377),(728,126455112474729),(732,130306423758996),(740,1080992568865316964),(744,1040424983753687203),(771,1071985917353828522),(818,819747499278868537),(825,792358093870198121375482757176),(836,115461271264300344905031774),(841,117111478722713),(844,130303403532450),(856,108207347321663501165199460),(898,14093884489946221781051),(902,1139516821349032106),(921,115461049885357062149365854),(932,3514697),(933,3547457),(939,30226023524740091458338844),(948,8265006138417130242111),(950,3547417),(952,3186967),(954,3449113),(955,3514649),(961,3416379),(962,3416411),(965,1720444882751512638),(966,864793395251150911),(972,3219787),(975,12618144953603694714902),(980,3449143),(985,1139516821147672730),(989,139104060137653),(995,314469112544627461185776255008),(997,314469112544483328403635109920),(998,132507192090782),(1005,3481929),(1015,3449175),(1019,14094393464882962882622),(1027,3514721),(1029,3416421),(1033,873803341943267476),(1036,3416427),(1038,3481963),(1040,139104395731125),(1041,140204712665269),(1045,3481969),(1060,34156139382774986936344649),(1068,76473413595262444123889812),(1075,1144019870951612479),(1082,14093884491596361850967),(1083,1677910021),(1092,1008889887535693913),(1097,1720444882952609847),(1098,14094177265709348806750),(1101,13355951675504417628234),(1102,115461271264297046370148446),(1116,819747501359702073),(1120,959372835851509917),(1141,8523323606392395554974),(1145,14093884482799194873911),(1147,959370086870974617),(1153,11476992165),(1156,11437553330685716389913),(1157,12618117935304666701846),(1164,815244452293714068),(1178,767593554413274295213503217719),(1202,28413003779749664155688985),(1272,140754468577477),(1317,1736825),(1323,12214804534),(1324,100063678832697),(1325,12885893184),(1327,15033376864),(1334,1139516820879220884),(1336,139104127639708),(1338,3383607),(1342,1071985916615409820),(1344,1139522868058890388),(1345,11437373172956122243097),(1348,3481959),(1351,140754468577483),(1352,130305752391836),(1356,878304192523108507),(1357,1720444883154198590),(1358,210021687222334),(1363,3383679),(1364,3137913),(1366,227057674862686),(1369,1860056470998671439),(1371,11437553318590484504614),(1373,3449209),(1376,118761551667401),(1379,139104396091548),(1380,14093884491596361637947),(1383,1720444883154165822),(1386,98966449619093),(1387,118211795427476),(1392,118761551470745),(1393,3383639),(1394,1720444882952658999),(1396,4685936918815998287934),(1397,14093884482798926438455),(1405,16980517057),(1415,14093884491596361900119),(1421,111225344864161882050404425),(1427,14093884482799194873915),(1428,1062978718233215141),(1430,1720444884228071518),(1436,3449191),(1444,15237402452140289875993),(1458,99136086636484344456749124),(1460,314470926080962364765501112393),(1468,1139543212782231701),(1469,128656686538949),(1470,128657827389637),(1474,7084401006900703273116),(1476,11437274092115052650534),(1478,12618036870511374032969),(1479,9371950397727291424942),(1488,11585127268431583174682),(1491,123156108107928),(1504,12618144953603694714950),(1507,111225344864161332093001769),(1514,115459130960050401290231867),(1515,140754468479163),(1520,1445725305884565566),(1522,8855491107651666583633),(1524,6490965342422546231211364666802230),(1525,118211795779737),(1527,109962438058089),(1533,864793391560163391),(1534,8855491103255029473344),(1547,792320012116377257676477235225),(1553,12765583799854018551837),(1555,1720444882952659003),(1556,2810185),(1557,118211795820740),(1558,12617996333166656823363),(1562,13624737989),(1572,139104395993269),(1578,77379554463061318086918296),(1588,837759151493054619),(1589,139101912670389),(1593,959370087072440473),(1595,123709488275604),(1600,846777347407683748),(1601,1139543212849717450),(1604,139103993340097),(1608,1144046262788341919),(1615,1720444884228071486),(1619,140204713017569),(1620,6826119565521689288866),(1624,139104396083425),(1628,1720444884026613847),(1629,130305551278274),(1634,140754468872379),(1637,842274297536159913),(1640,1139515171880214698),(1641,13208377722364716572713),(1650,140204712927420),(1655,102265051635863),(1671,140754468823221),(1678,1013427027838517396),(1679,13208364209366677250121),(1684,115461271246303540729077822),(1689,67707741942622137526788159),(1691,139104395993275),(1695,557140121031340029752542199960),(1698,14362288214),(1702,140754468872373),(1703,846777897163497635),(1711,1067470223098527892),(1715,140204713058485),(1718,9371954865034578108441),(1721,17046683769),(1722,1157548814259364036),(1727,118211795656857),(1728,12618117935304666701894),(1743,1053968765165625444),(1748,1008923972798808159),(1755,70730646521744047106408486),(1756,8855473093253559672903),(1766,102265185853589),(1772,1080994218401947820),(1779,1860056472273870910),(1801,1080992568865448047),(1807,8633923006041897058458),(1808,819738703186133049),(1813,14094456488886245638244),(1818,8633941019887630368831),(1823,122608030015637),(1825,948300457066335172313766887449),(1834,123709353795737),(1837,13356212887031785545829),(1846,113811936993429),(1854,1878061525001658442),(1855,977384485380456601),(1862,8634112156673470488634),(1868,846777347407716521),(1871,139104060276917),(1873,112162871017627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2223197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36da0f8c0a3026d 0x5020f9c1390d52 0x2740b841f79112 0x26604c8140813b) (w 0x16a014c8770051 0x13cc0c5405b87ea 0x7fe5f4817c8317 0xea031c09900c5)) (q (w 0x724203403b89be 0x23e338808e8133 0x19a0e4c42f00cd 0x10cc0334201886a) (w 0x81e2a680668407 0x19a104c54f00cd 0x10ac033420b8ab6 0x4260848066841f))) (q (q (w 0x19a081c10300cd 0x41c03342118862 0x85628f8066820f 0x19a10cc51b00cd) (w 0x142c2b040678a46 0x45628581148437 0x10e210fc50b0875 0x142c08c42218a16)) (q (w 0x44e28581128233 0x2a02112c50b0985 0x48404c422780ae 0x8a613682708133) (w 0x19940be82b7033d 0x70412586728457 0x36041ee819702c2 0x2b8c41d882b0df6)))) (q (q (q (w 0x11fc41f874b1066 0x55c242813b006a 0x1b5c41e8807099e 0x3520b0c4dd0b82) (w 0x183c0ae80190136 0x18f403b40198c22 0x1374242813b000a 0x1de10b8180800b)) (q (w 0x5fc0b8860b0281 0x4ee27384a481ab 0x184430783e5001d 0x288c510893107c6) (w 0x242c29981390b92 0x2da007c0d51b02 0x2de06a81cf0e2e 0x3ac1df83d90765))) (q (q (w 0x7ec0fe80f902a2 0x26c17e82ff0bd6 0x3aa0c0c6150c2e 0x212c593419781f2) (w 0x3e407b81428383 0x192c32685e90a2e 0x3ac07c85188287 0x17a40a1852d0136)) (q (w 0x1e1429a864b0c9a 0x5b410f80888287 0x7bc0c0845518d6 0xeb407c82fb01d6) (w 0x44428c86f70136 0x144c0fd81fd0a5a 0x73c06a86090bea 0x213440c87850f06))))) (q (q (q (q (w 0x185430b81430e0e 0x67429a819902fe 0x2dc077818906a2 0x75c0cb409b8002) (w 0x702088c2fd0606 0x2dc07781890136 0x1eec0f7409b833a 0x8404d80f50c12)) (q (w 0x13ec560409b839e 0xc04f83b88287 0x59a04fc17f029a 0x2e120c0c7bb0d6e) (w 0x85474f8409024e 0x2df42248c35037a 0x212c3c181c6824f 0x3d41a88703032f))) (q (q (w 0x49c03380f300a2 0x1bdc18984a9094a 0x8520dec0ef0312 0x7065be8b7b1cda) (w 0x7f610c8e3f00cd 0x59460b86cb0241 0x7ba10fc3130312 0x214c3a5821f0142)) (q (w 0x6741058169159e 0x3bc0c480f506a2 0x2b3a105c46d073a 0x3cc3648169032e) (w 0x6f40fe820b042a 0xd4437b8313033a 0x65e077818901ea 0x3d418980f305fd)))) (q (q (q (w 0x67c2ec869e8417 0x1f1c165826108f2 0x5940af8c170716 0x27c337816d09f6) (w 0x1d2c0ce8169007a 0x5fc0a683c510a6 0x14c425f80ef06a2 0x82c10a846d0976)) (q (w 0xc4c0fe81c10946 0x5341e2884b0f06 0x62407a835102fe 0x3cc0e3420b81de) (w 0x12a4252812700ce 0xf1442587830416 0x3d41a88197029a 0x26c37b83130302))) (q (q (w 0x3bc06a86090312 0x73c010817f016e 0xc240e780d515f6 0x1ac085805a8137) (w 0xc3c152810a816f 0x60620e82188217 0x54204dc09b0281 0x5a40d68c2d08fe)) (q (w 0x71e0b6819d0332 0x18240e78cb101a9 0x8242bf409b8136 0x1394011816881ab) (w 0x473e4023897e 0x42403341cf9096 0x8be0e48218843f 0x88c12080610451)))))) (q (q (q (q (q (w 0x150429f86fd0d06 0x826104821880c3 0x862114c44f0931 0x353c03242318a62) (w 0x7ac2ec80468483 0x30d425441e983d2 0x8545478ea283d7 0x1bc437a82390432)) (q (w 0x1bec0c18a9d0487 0x29c1a389f8848b 0x10743fb86c91b52 0x34a40dd859c848f) (w 0x12a409b8405081a 0x49408380ed001a 0x80c10085f70206 0x864123800b0c4e))) (q (q (w 0x7aa006c6f7042a 0x27e2081c00b024a 0x1fda053c0a7193e 0x3408180a70d92) (w 0x14c429d8219042a 0x29a006c7031536 0x8640e48e130d92 0x1c0c3808acf0a62)) (q (w 0x2a6c122800d0676 0x2fac17f899c801b 0xcec22484a915aa 0x90c07981830672) (w 0x14c429d8219042a 0x29e189856b0df6 0x1bda081c33905c1 0x18c402c84a5025a)))) (q (q (q (w 0x201c01d889a825b 0x2c6c413882f1032 0x5340b2816d0c72 0x6240b8817f0136) (w 0x112410c403b833a 0x6ee25284a90aee 0xa220acc15902b5 0x60c0e586f108a2)) (q (w 0x6220adce550d26 0x320a115c22b057e 0x1a4c050865503d6 0x9161978c728487) (w 0xf2c149818d0121 0x31ac5d080f30952 0x3d463982478626 0x10c572884b0f06))) (q (q (w 0x28408e8a5902fa 0x9141158e551afe 0x6a2125c2af0242 0x6a602180db0576) (w 0x100a126ca590239 0x54c25480e9077a 0x12143a488070ae6 0x26c61a8116849f)) (q (w 0x15cc1c284a90c12 0x31ca08bc16d090a 0x1eda128c121055e 0x2740ef82ff049e) (w 0xa6c12580ef1ace 0x5f40ce816d01ea 0x4fc0d482450d26 0x3cc1898d7f1caa))))) (q (q (q (q (w 0xabc149818d0122 0x94463583cb0156 0x48411580a10952 0x2d9408b814c8457) (w 0x1fbc41587db100a 0x12c404e81df0fe2 0xef409f81a91ace 0x6740c480a10952)) (q (w 0x1a4c0b681691caa 0x93411581211afe 0x131c0a38066813b 0xd2c04e80ef0496) (w 0x5f40b480f50456 0x12a461a824d0312 0x1a4c72a8245027e 0xabc09080a11afe))) (q (q (w 0x4f42ff81bc813b 0x1bc40a585770306 0x30d422880670432 0x1294254832f18d6) (w 0x45e25682af0522 0x19c66580ed0f75 0x5ac0e58c3503fa 0x35d410c41218142)) (q (w 0x90402c844b0796 0xcbc66587bb0dea 0x72463541478146 0x10741a3817f0016) (w 0x51c07a81fd06a2 0x67c0908c4902e2 0x28c05081650596 0x5040c482af022e)))) (q (q (q (w 0xa08bc0ef095a 0xa4409286cb0016 0xd4407a832f061a 0x48611e84c70692) (w 0x4840d68e5503b9 0x27415784ad022e 0x292092c0ef0312 0xcfc74c40038006)) (q (w 0x6f6366809c8353 0x4940e5c6cd02d1 0x49604e86c7013a 0xa4425483cd18d5) (w 0x2a3c19781fc8457 0x72410542458dea 0x18a404486f70f76 0x68c09082450306))) (q (q (w 0x5a4051818b00b2 0x3bc36586cd0456 0xabc0d486930d8e 0x4940a08189013a) (w 0x14dc27d80c28113 0x67c16581650142 0x62404e81250112 0x33c08681168113)) (q (w 0x27404486cb029a 0x5a2061c0ef02da 0x3bc1a880c3037a 0x10b433740c38312) (w 0x6dc0d9846f00ca 0x60c2ec81e90d3e 0x11e413084530de2 0x201c3a585730716))))))) (q (q (q (q (q (q (w 0x10c567885110a6 0x440b4818b033a 0x1b1c07780c306a2 0x1b2c0d480cd019e) (w 0x594165819f0112 0x154157809d0312 0xcbc07a80dd0626 0x33e1a880a4819b)) (q (w 0x5fc31c86c701de 0x18245bc8a7102e2 0x2740c486cb029a 0x43619780f500aa) (w 0x3341e686c70185 0x59419780f5021a 0x339401d40cd813a 0x3d4061803b806a))) (q (q (w 0x5340a0816d0b4a 0x43604e81650d96 0x3bc0c18023028d 0x2b1c08686f50076) (w 0xabc0b685a50dee 0x5fc365814d0282 0x594165819f0016 0x1bd2011c09d0312)) (q (w 0x2b1c363803b8306 0x8c0c586f700aa 0x334147818d01ae 0x594165819f0352) (w 0x154157809d0312 0x329c366816a8047 0xcbc22880f50186 0xa4411584a9094a)))) (q (q (q (w 0xabc04e81650046 0x16405182908047 0x67c0d4802318d6 0x27415781650596) (w 0xd408b40238312 0x24405e8131022a 0x1ec41e587710106 0x1a4c0c682d30952)) (q (w 0x2ac14c8287038a 0x31ac01680cb0112 0x10a456b81690682 0x8c050809d0a6e) (w 0x674574816c8107 0x39540a1814d01de 0xab436586c70692 0x2b5c0b4808300fa))) (q (q (w 0x28429b823518d6 0x22405580230852 0x2b1a011c09d055e 0x644059407d8146) (w 0xa4414780a300b2 0x2741578c6b0a6e 0x1aa449840838046 0x2ce52d82cf0113)) (q (w 0x296a044c0890045 0x39540118089059e 0x2f61e681288113 0x47416686a912a1) (w 0x2fc10c40c38046 0x1b1c4098377022a 0x4ac07481d5055a 0x11241e580c10122))))) (q (q (q (q (w 0x35fc061818d0952 0x10a4050802d0a6e 0x22402a809d055e 0x8e01180b30106) (w 0xa016cac70305 0xd5404d817f0d92 0x65a001c18902fa 0x30b40bc81f902a2)) (q (w 0x6b45d082fd013e 0x2f41898ab702da 0x3a7c37b80f5087a 0x5040cc80230f76) (w 0x28402183550df6 0x1fbc3d483ed02ca 0x2bac4258783109a 0x5f40ce800302d2))) (q (q (w 0x39fa041c17f0312 0x32ec00981af0326 0x2260508ae10952 0x18ac56386ef0d26) (w 0xfb40b28d4d0106 0x5f40ce800302d2 0x292001cc490312 0x6241aa8003009e)) (q (w 0xe04d817f02fa 0x20e00186c501dd 0x89c02c83cd0951 0x1db40b680d10126) (w 0x58c18c87f5090a 0x57c04181690086 0xd40be818902ca 0x359c0b9819d02e2)))) (q (q (q (w 0x532041c00301de 0x5c40b688490d86 0x35fc0b4819d1ace 0x2f411380588123) (w 0x5cc04180a10122 0x3bc6b3809b02fe 0x10417f40838006 0x1e0c40c85f307b6)) (q (w 0xfe43d3800106ea 0x1394279816902da 0xd2c0cc816518aa 0x28413b40418312) (w 0x10f4228844f0082 0x149c0b9831318d6 0x329c672802f0e32 0x3bc01a8d670106))) (q (q (w 0x8c0bf809b0006 0x724033400382fa 0x2a9c17f88f301e6 0x305c3e187c10f06) (w 0x3a7c37b80f50626 0x8c0b2817d0f76 0x1ec0ce861f0312 0x359c0e680ef0006)) (q (w 0x8740e38132805f 0xe241c3817902ba 0x1d2c14f8ba105fa 0x1ea43f78783100e) (w 0x212c42888530172 0x10c5ea80a9109a 0x3d405e831302d2 0x1eec74f86f715ae)))))) (q (q (q (q (q (w 0xbc050819d02fa 0x359c30f80ef039a 0x179c0c4802300f6 0xf240b5402f8006) (w 0x41407684a90d8a 0x6840978195031a 0x189407d81750146 0x1eec02e800b0c4e)) (q (w 0x1b140b54041865e 0x17600580a3094a 0x5a40d1804312c9 0x10407a86c502ca) (w 0x343c0c1817d0312 0x357a041c02f0006 0x11447b81930026 0x1bdc00580530142))) (q (q (w 0x30a45b240918d26 0x1b0c1de814d171a 0x2f40b680350952 0x2b5c0b4809118d6) (w 0x20c050819d02e2 0xbc0018d0f0306 0x15dc61a82188107 0x2d426384a50952)) (q (w 0x3bc63b8169034e 0x3fa048c16d0e32 0x1b2412d8c9102de 0x128c06b8c350bfe) (w 0x7240fe409d89ca 0x69c05a84c7014b 0x31ac06e809d02d2 0x28c0058a71065e)))) (q (q (q (w 0xbc0be816d0122 0x20c38c81cd01de 0xbe0b280031a1e 0xa54148818d0341) (w 0x62a048c00b0146 0x244054c33f0682 0x20c01784f3012e 0xe0418e550006)) (q (w 0xa5414880131951 0x18ac56380a303e2 0x1bda017c0030dee 0xbe017816b012a) (w 0x5345538b27032d 0xd4460b87cb0f82 0xcbc63580f50c52 0x57c011802f0626))) (q (q (w 0x3bc0ce818902ca 0x12e2017c17f1ace 0xd24110821b08ee 0xdac1878cd10212) (w 0x15cc29c80e68107 0x1fbc0c28807088a 0x309c426884f10a2 0x47c3478082812b)) (q (w 0x68c04a80f5198a 0x4c09b81690086 0xb5c0cf81931206 0x46c05182950522) (w 0x1bdc3158ac70c52 0x57c0bf80030332 0x19c40ce818902ca 0x5041fe8d6701de))))) (q (q (q (q (w 0x2f840b44083805e 0x3d40088351182e 0x20c189832f18d6 0x8c6b380ef005e) (w 0xbe0b2819d0312 0x20e00186c70076 0x2a9c3828535014d 0x305c3e187c10f06)) (q (w 0x3d4189804f06a2 0x29e36380ee812b 0x8c041832f012a 0x5940ce80030312) (w 0x33c07a402f805e 0x3bc365809e8107 0x5040ce80031ace 0x1b1c5b480ee812b))) (q (q (w 0x5b404a817103be 0x5040b48043017a 0x28429b8ad718d6 0x5fc001819d005e) (w 0x51a04acc49005f 0x90470f80b70226 0x6a4640818d0522 0x334204fcce505ae)) (q (w 0x209c1a488191cb6 0x27c0cf8bc700fe 0x13c0bf817102e6 0x20c0a08ce501de) (w 0x3bc027809b02fe 0x634640407f99ca 0x3bc02780ce8107 0x1b1c04d817f0312)))) (q (q (q (w 0x25403f832f01ea 0xbe0c48003005e 0x60a03fc61f0ded 0x347204acd0f0d8e) (w 0xb5c0c980b38026 0x189405182950522 0x25437b800b0c4e 0x1fe001802f00fe)) (q (w 0x5b43658ae90299 0xd440ce86cd02d2 0x6ea04ac0f501de 0x53423581c903fa) (w 0x5c40b681650d96 0x30d459440b982d2 0x10a405084f70956 0x25403d86cd0172))) (q (q (w 0x2563638d0f01de 0x2b3a05cc0a10179 0x67205ec3511c86 0xc4c07780bd0316) (w 0xcbc07a8341067e 0x2e40b2801102d2 0x1bbc04a86c718d6 0x343c03f832f18d6)) (q (w 0x8c0c48003005e 0x28c272802c8007 0x1462016c4a90946 0x166c42587850002) (w 0x387c10f80f30a6a 0x1fe2d786d6805f 0x2a9c3998a9b0461 0xbc175807f1066)))))))) (q (q (q (q (q (q (q (w 0x4c3648a5f1ae6 0x18a43158c35079e 0x1bdc0c1802d158e 0x35fc0d280230dea) (w 0x8fc075402d8006 0x2c41c4838d03ae 0x268c294847b1712 0x24c44e78989021e)) (q (w 0x201c00d86a90176 0x76c3ba87a90f0a 0x14d4426884b10a2 0x69452f82eb1536) (w 0x14c41148d3e805f 0x70c0f9806f00d6 0x6d40a281ed0336 0x4c11b82330d92))) (q (q (w 0x1bdc16d8cbb025a 0x31dc0518025008e 0xc6bf84e50946 0x24c427189ce808f) (w 0x35ca04ac6d70d52 0xb6001802d008e 0x222023c16b0949 0x2b1c05180470c56)) (q (w 0xb437b86f50306 0x2a6c3c589f28113 0x27ec1aa8c9e8163 0x1a2205dc9f91306) (w 0x24244c740bf8a86 0x24d44c640c1926e 0x2ec1cf80c1193e 0x30e23989a88183)))) (q (q (q (w 0x2fc10c8a910181 0x29d405d86890a62 0x77436b8833154e 0x5cc72a83a903be) (w 0xc01186f71892 0xb6044802d023a 0x3b2044c2110411 0xc1c11682190aee)) (q (w 0x4c1a9808906d6 0x1bdc62481730dea 0x1b2c1a487f68113 0x35d410c8a9119a2) (w 0x5cc37a80891976 0x38d2044c6f71892 0x1b2c70987f70bde 0x52c54c40bb883a))) (q (q (w 0x2ee05d821900ce 0x112c634806d086d 0x35d40fe8065042a 0x22405d8cbb0952) (w 0x20640b986090dea 0x1b5c4198aa7106a 0x77437b8c4903be 0x1b600180230a6e)) (q (w 0x27ec4fb80171295 0x1b2c7098cb913f2 0x31240b98609013e 0x21d44d440178dee) (w 0x150c3c58c271c6a 0x27ec564899c8113 0x5c044c08913f2 0x20cc553883b1056))))) (q (q (q (q (w 0x77462481df0dae 0x1b400180230a6e 0x21d44e04017805a 0x5c04fc9bf136a) (w 0x1b5c4198aa700da 0x14dc0ee8c4903be 0xea40018023005a 0x11c03e8182802f)) (q (w 0x1bd40168537002e 0x5e01686cd0dee 0x2a9c1d48089013d 0x77c016c6d71066) (w 0x309c5fe86fe80db 0x213455d809480fb 0x1cca03ec1b900fa 0x1aa404c40898a6a))) (q (q (w 0x20f43bb80470126 0x11e0ef81ad0dae 0x11436186a90d61 0x1b5c41d8a89008e) (w 0x33940018023035a 0x1b1400b8d6703be 0x5e00b86c7002e 0x74c0f081010b39)) (q (w 0x11607d819503c6 0x181c31b86a91c55 0x2a9c08c806b0426 0x77c0ee86d71066) (w 0x11c022814e808f 0x30d41da812f0432 0x12a468e857b0aee 0xc0118091094a)))) (q (q (q (w 0x28c63b805300aa 0x187c0c18e550016 0x11600b86f71a1e 0xa4416b80b30d31) (w 0x343c0c18045052a 0x187c00580a300aa 0x172022c0170dee 0x2e34510404799ca)) (q (w 0x1aa4029c9cf13ea 0x2b8c01a86c314be 0x35fc0d686d71066 0xc011804519ca) (w 0x5c37b861f03be 0x5e00b8045008e 0x11629985351401 0x63c14a819103c5))) (q (q (w 0x1aa40874047852a 0x1763818a1e80ab 0x20cc55380b10751 0x1b5c554832a8123) (w 0x4e4298804b1ae6 0x1bc21b88eb0432 0xe4c02d8149044a 0x4c02b818f040a)) (q (w 0x13cc04b80a30316 0x8c0018d37002e 0x89424680d48027 0xe4c02d836b0246) (w 0x4c0c58057840a 0x5c27980970146 0x7f40e084a28027 0x150c354806280df)))))) (q (q (q (q (q (w 0x4c0378d730362 0x25600b84f30006 0x312404181e70059 0x4c037804b012a) (w 0xc01184f3012e 0xdc4fa4013802e 0xb635483a91262 0x1ccc0588d3301b5)) (q (w 0x9e013803a806f 0x2dea009c0a30026 0xe4c10c80c7018a 0x139c103806f00ae) (w 0x12e615801100b2 0x8141c9805b0449 0x288c00f831080af 0xbac70980010d52))) (q (q (w 0x940018d730d92 0x25c02580570d9a 0x4c008805909ce 0x7da009c0a3002e) (w 0x16c436b80258d52 0x4c05180268097 0x15e27984a48027 0x1660338b7d0429)) (q (w 0x288c5fd8de71441 0x12c6b986a91066 0x41c0c6817b0b3a 0x101414a80590212) (w 0x60c34686870792 0x1bdc01384a50952 0x15c00180230dea 0xea013c0170026)))) (q (q (q (w 0x16740a7403b80ae 0xa5414881a103a6 0x16e25284a9080a 0x20cc0228d9f1559) (w 0x12c52f8d730d52 0x16c14882d70d96 0xc011811f0662 0x4c02b80270076)) (q (w 0x14d44f94027802e 0x9a01dccb90dfe 0x4e00980170276 0x4e0098693002d) (w 0x24c0d181390ab9 0xc6b380230d86 0x4c363801319ca 0x18c2013c0130d8a))) (q (q (w 0x1bdc25483cd008e 0x9c0098d67002e 0x1bda013c0130d8e 0x9c05080b910b2) (w 0x4e00b80131ace 0x343c00b80570305 0x2c05186f70c3e 0x2d2441940278026)) (q (w 0x1b5c49889f50f1a 0x34c36181390d52 0x8c02086c5027e 0x4c37b861f0006) (w 0x9c363802719ca 0x1b2009c0170d26 0x1ac10b401783ba 0x8540328dcd0ba2))))) (q (q (q (q (w 0x7f41228577041e 0x31ac19780dd00de 0x12a40dd89f0804f 0x66c03580768083) (w 0x854032829f1b9a 0x9c2bb820f03fe 0x1bc0fe824501ba 0x29d43a580170082)) (q (w 0x77436b8833107e 0xbac18980030046 0x4c63581df065e 0x8ec36b40178d92) (w 0x472013c1df03ba 0x15fc3a581530712 0x1f43fb853110a6 0x1394251844d0752))) (q (q (w 0x8c0ef8017004e 0xbac63583130006 0x280200bc013065e 0x5a013c9af07f2) (w 0x5e00980a91892 0x1292023c0110059 0x574003404b80de 0x9ec74683870712)) (q (w 0x3c449e40078e02 0x297c00389db138e 0x2a9c41a878305d6 0x6c41f874b1066) (w 0x69403f883d0eee 0x10f418986c90b5e 0xcbc6358017005a 0x1e01180030026)))) (q (q (q (w 0x1a016c02f0239 0x31ac0018017008e 0x7f402040078026 0x5e635832f0392) (w 0x267453e81f50221 0x1e2c31b8647136a 0x2652017c70108c6 0xbc4e3893d004e)) (q (w 0x29d43bb80c30036 0x20cc41e8783154e 0xbac0ee86d7106a 0x31dc06e809c804f) (w 0xc01181df004e 0x189421e8341065e 0x1c00b807b18d6 0xd0419f818b0026))) (q (q (w 0x52c03940278026 0xd040e4821900ce 0x343c0c1801318d6 0xea2003c027000e) (w 0xc0118007005a 0x11c0138013065e 0x4c6358003004e 0x38431e85ee800f)) (q (w 0x3e407b818700f2 0xbfc49a81f903f6 0x1b0c0df402785fa 0x7406180270696) (w 0x1e0c40c8a8914ea 0x20d441d88331016 0x77c25f84e50dae 0x2a42938c5501a6))))))) (q (q (q (q (q (q (w 0x329c6878609089e 0xc4c00180230e32 0x31ac21e8341065e 0x1c6b380350026) (w 0x9e02a8388803b 0x297a016c6a90f19 0x1b5c41f874b004e 0x9e08e81a503be)) (q (w 0x9a017c40f1351 0x18a013c313005a 0x297c35489f50a66 0x8c0138011006a) (w 0x4c635832f0006 0x1e00e80071ace 0x5c36587f70751 0x290c3c589fa802f))) (q (q (w 0x9e0aa8158803b 0x106496878b1279 0x20cc55384630751 0x9c1c440478dae) (w 0x1e2c4da4027870e 0x1040238027138e 0x1d2c00d8017003a 0x20f441f8aa70eee)) (q (w 0x8c0ee86d71066 0x1c21e83130006 0x5e0098c6b03be 0x5200dc6cd000d) (w 0x26743cc879f015e 0xd641ab835101d6 0x249407e893c802b 0x219c00b401d925a)))) (q (q (q (w 0x4c19780030036 0xd0419f818b1892 0x29425240178026 0x35b41c4401b8096) (w 0x2a9c3a5801d0162 0x1fa013c833107e 0x1b2c01b40418d96 0x30b41ee8028806f)) (q (w 0xd342998d811216 0x26bc4ed8a01143e 0x9c00e8037008f 0x2b8c5538177034a) (w 0xdc4e340559066 0xde4198aa700aa 0x542308bc11339 0x74023803b06a2))) (q (q (w 0x20d43c281a5004e 0x564198ae3154e 0x242c5598c2d0051 0x26d406d80b106ba) (w 0x271c49389b9132e 0xdc2f380151362 0x1044198aa715c6 0x5ac06b81770036)) (q (w 0xcbc18980030046 0x1c0098c6b087a 0x1c3668017034a 0x27d405e89a2802b) (w 0x1aa41d489311426 0xc4c0018023023a 0x31ac00a8011065e 0x1c36380170026))))) (q (q (q (q (w 0x26ba00ace55000f 0x225444889950012 0xbac4198aa700ba 0xcf40e889188013) (w 0x1b5c2cf8bef0d3e 0xfdc09e800900fe 0x113410c814b0a62 0x18a409380590796)) (q (w 0x8c0ad801b0952 0x28421e832f0626 0xc6bf8015035a 0x4c63580070172) (w 0x12cc05582468013 0x284c4fa89891346 0x1b5c5f786a905ca 0x212c3f78abb0f06))) (q (q (w 0x241d480b1109a 0x540d680a10046 0x1c05c80031afe 0x4c19782eb18d6) (w 0x52c3e685fe8013 0x18940e4821900ce 0x244121807e802f 0x246878183002e)) (q (w 0x6b4197802305d6 0x2e40018d7f002a 0x260098c6b000e 0x3a415681d50091) (w 0x4ac677803d171e 0x18a409380590432 0xcbc0ad801b0952 0x35fc05c80a10682)))) (q (q (q (w 0x10a400a801318d6 0x5e003800905b2 0x6e50f83511341 0x14c51a808113b5) (w 0xab4365819b0112 0x7602284b30156 0x745008c271339 0x2441a4801b008a)) (q (w 0x2a9c16c832f002e 0x24020883315c6 0x2e46bf8015035a 0xc0098c6b000e) (w 0x7ac59440158046 0x2421480150c4a 0x1c05c80a1065e 0x2608e801318d6))) (q (q (w 0x288c1ee80190009 0x1aa443f89cf144a 0x297c2998d8102ae 0x20ac55d8035087a) (w 0x201c4198ae31076 0x20fc3a58389107a 0x77c6bf81ad0dae 0xb46bf8d450172)) (q (w 0x266406f8160800b 0x14cc43489a912f6 0x1b0c6dc4015806a 0x1d5c1ee89ce802f) (w 0x5c13282690d52 0x297c0ae81571b02 0x20cc5718035087a 0x20fc3a58389070e)))))) (q (q (q (q (q (w 0x35fc72a81ad0dae 0x2e40048d6703be 0xc4c0018c6b000e 0x35fc6a280230026) (w 0x58200bc003000e 0xd2c432897f171a 0x2b8c01a8533002a 0x260c1a5899c802b)) (q (w 0x5c3b4802f002a 0xcbc18980050bce 0x1b5c41d8a891066 0x77c6bf8e55035a) (w 0x1c05c80091ace 0xc011801318d6 0x7941248222800b 0x133c09a83dd00ea))) (q (q (w 0x25f46c084851846 0x26c44e089b901b6 0x144368997136a 0xd4065843d065e) (w 0x20ec41588350f0a 0x201c4198ae314ea 0x39540d686d7107a 0x246b381df1afe)) (q (w 0x4c63580070172 0x2436380030046 0x14c4117400383de 0xe001803e800b) (w 0x376419d81fd0b71 0x322437886f50472 0x1e001872917ae 0x260f781d90005)))) (q (q (q (w 0xd2410c83251bb1 0x4e5968c9f0a62 0x2cb42c885310301 0xc39483d6802b) (w 0x384c009808e802f 0x6ac06481130c12 0x2dc07280651182 0x14bc1cc80e30216)) (q (w 0x20ac00182df0672 0x664198aa71076 0x2f9200dc2811341 0x3429a8061002a) (w 0x6444e808b0036 0x20cc40c882b154e 0xc1be88351076 0x360ef81c50012))) (q (q (w 0x343548e210dad 0x2140f781df0aa6 0x44034400d8006 0x3240a740118006) (w 0x7bc00ac0030022 0x360048025001a 0x80c2fd80d90e19 0xca437b800b043e)) (q (w 0x3452540198006 0xfc0268002801b 0x763648da88037 0x2a9c6698b2d1442) (w 0x1b5c41d88331512 0x1aa451181f712a2 0x3445c81e70012 0x6e2a98a570036))))) (q (q (q (q (w 0x2a9c510801d1125 0x1b5c1ad88330b52 0x1aa44c481f71346 0x3445c81e70012) (w 0xa006c5530036 0x7bc01f801b8206 0x7c33f400d801a 0x1ecc5d383a104c2)) (q (w 0xc16e832906c6 0x7e051800a803b 0xfa011c0030672 0xc5368339003e) (w 0x960f7800d003f 0x3c00e820f03f9 0x201c03482410bde 0x1fbc59c88191056))) (q (q (w 0x213c428803f0002 0x27d4596884d1096 0x1b2c09c86cd1b52 0x284c0fb85251446) (w 0xce400486a910fe 0xc0f782d514da 0x36a2007c025001a 0x20cc5538b2d0d9a)) (q (w 0x288c4a882d10dae 0x79c35481f71262 0x940068009001e 0x7bc19c800d010e) (w 0x361d485530006 0x7ba007cc890005 0x36001800d1046 0x5e01f84e5002d)))) (q (q (q (w 0xc01f80110109 0x324001401d83de 0x5b40ef8b68804b 0x7ba013c14102e2) (w 0x20642c84025804a 0x2c6c0288827083a 0x6740b8816d004e 0x44013c00d0282)) (q (w 0x13c01f80250272 0x3bc00e809b02fe 0x3419c8039002e 0xa008c00303de) (w 0x4400bc1ef1042 0x212c40c80ac8023 0xf0a014cb0f003b 0x84007819d0086))) (q (q (w 0x5c4001816d010a 0x3e006814d02d2 0x5407a82b302cd 0x59405a823d0032) (w 0x1bec0be81690346 0x440018c890086 0x5401981ee802b 0x5c40018641007e)) (q (w 0x504012800f029a 0x3ba007c011001a 0x34001800f07fe 0x3d400e820c801f) (w 0x1ca4003854317ae 0x340b8817d0006 0x1c014819c800f 0x5040088169007e))))))))) (q (q (q (q (w 0x940a6800f02fe 0xa003c00d02e2 0x560f7800f9046 0x1e006800701de) (w 0x7bc19c88c10015 0xc01f800705ba 0x5b4279819c8017 0x213c06b8d1f161e)) (q (w 0x206c40e818d1672 0x7bc2c884ef00d2 0xfc005817f0002 0x5a40b880030c82) (w 0x940a681410022 0x1c0538007001a 0x7ba000c017001a 0x2c3c0e54007803e))) (q (q (w 0x3bc003817f003a 0x340a0819d02e2 0x23040184007802a 0xfc00183390e4e) (w 0xc00381ef05aa 0xc57d800c800f 0x5c400e8b2c8017 0x6740778535002e)) (q (w 0x2e005817f0282 0x12c01584e702d1 0x5fc000819f01ea 0x440e780128023) (w 0x18ec170802702ca 0x5f404d817f01de 0x340b881e70dee 0x1c000800b002e)))) (q (q (w 0xfc00780030672 0x1b240b4400b83de 0xd6c0cf82bd1506 0x21343d4800100e2) (w 0x3d4003817d1126 0x2bec00680ef00be 0xfc00780030016 0x80409b400183de)) (q (w 0x1402880231d3e 0x59400080430a6a 0x340ce80ef0036 0xfc007800b15f6) (w 0x234004800303de 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h64 h110 h114 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1027 u5 5),Z4131,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1824,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3926 u114 114),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1212,Z2023,(R Z2883 u64 64)⟩,⟨⟨Z609,Z3999,Z609,Z609⟩,(R Z1452 u61 61),Z2267,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4066,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1598,(R Z2484 u110 110),Z3446⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3823,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1071 6),(R Z4147 u114 114),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1866,Z2782⟩,⟨⟨Z463,Z3948,Z463,Z463⟩,(R (R Z1345 u25 25) u59 59),Z2158,Z2909⟩,⟨⟨(R u6 Z653 6),Z4016,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1507,(R (R Z2326 u110 110) u125 125),Z3302⟩,⟨⟨Z903,Z4082,Z903,Z903⟩,Z1634,Z2648,Z3550⟩⟩,⟨⟨⟨Z164,Z3866,Z164,Z164⟩,⟨(R u7 Z1118 7),Z4163,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1912 6),Z2811⟩,⟨⟨Z503,Z3964,Z503,Z503⟩,Z1385,Z2224,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u71 Z717 71),Z4033,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1526,Z2392,Z3321⟩,⟨⟨Z949,Z4098,Z949,Z949⟩,Z1705,Z2664,Z3614⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3907,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1163,(R u7 Z1977 7),Z2844⟩,⟨⟨Z565,Z3980,Z565,Z565⟩,Z1413,Z2242,(R u123 Z3087 123)⟩,⟨⟨Z760,Z4050,Z760,Z760⟩,Z1553,Z2429,Z3382⟩,⟨⟨Z992,Z4115,Z992,Z992⟩,Z1754,(R Z2696 u114 114),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1039,Z4135,Z1039,Z1039⟩,Z1836,Z2753⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3932,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R Z1290 u25 25),Z2034,Z2890⟩,⟨⟨Z616,Z4003,Z616,Z616⟩,Z1468,Z2274,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z866,(R Z4070 u114 114),Z866,Z866⟩,(R Z1610 u64 64),(R u58 Z2556 58),Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3828,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1089 70),(R Z4151 u114 114),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1880,Z2793⟩,⟨⟨Z472,Z3952,Z472,Z472⟩,(R u123 Z1355 123),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u70 Z670 70),Z4020,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1511,Z2331,Z3306⟩,⟨⟨Z911,Z4086,Z911,Z911⟩,Z1638,Z2652,Z3575⟩⟩,⟨⟨⟨Z190,Z3881,Z190,Z190⟩,⟨(R u7 Z1129 7),Z4167,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1938 70),Z2817⟩,⟨⟨Z526,Z3968,Z526,Z526⟩,Z1390,Z2228,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u71 Z726 71),Z4037,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1534,Z2399,Z3337⟩,⟨⟨Z961,Z4102,Z961,Z961⟩,Z1721,Z2678,Z3618⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3911,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1178,(R u71 Z1994 71),Z2854⟩,⟨⟨Z574,Z3985,Z574,Z574⟩,Z1417,Z2252,Z3097⟩,⟨⟨Z777,Z4054,Z777,Z777⟩,Z1564,Z2434,Z3388⟩,⟨⟨Z998,Z4119,Z998,Z998⟩,Z1773,Z2703,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1048,Z4139,Z1048,Z1048⟩,Z1846,Z2757⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3937,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1318 u89 89) u122 122),Z2049,Z2900⟩,⟨⟨(R Z627 u69 69),Z4008,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1480 u89 89) u125 125),Z2291,(R u123 Z3256 123)⟩,⟨⟨Z882,Z4074,Z882,Z882⟩,Z1617,(R (R Z2615 u49 49) u59 59),Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1097 70),Z4155,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1889,(R Z2802 u114 114)⟩,⟨⟨Z480,Z3956,Z480,Z480⟩,Z1376,(R (R Z2193 u41 41) u59 59),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z686,(R Z4025 u114 114),Z686,Z686⟩,Z1516,Z2382,Z3310⟩,⟨⟨Z925,Z4090,Z925,Z925⟩,(R u1 Z1653 1),Z2656,Z3581⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3885,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1142 71),(R u70 Z1950 70),Z2824⟩,⟨⟨Z550,Z3972,Z550,Z550⟩,Z1395,Z2232,Z3052⟩,⟨⟨(R u71 Z732 71),(R Z4041 u114 114),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1538,Z2411,Z3352⟩,⟨⟨Z978,Z4107,Z978,Z978⟩,(R Z1743 u114 114),Z2682,Z3632⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3916,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1189,(R u71 Z2002 71),Z2859⟩,⟨⟨Z579,Z3990,Z579,Z579⟩,Z1421,Z2257,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z787,Z4058,Z787,Z787⟩,Z1576,(R Z2458 u64 64),Z3422⟩,⟨⟨Z1002,Z4123,Z1002,Z1002⟩,Z1778,(R (R Z2722 u49 49) u61 61),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3803,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1055 u69 69),Z4143,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1850,Z2764⟩,⟨⟨Z451,Z3943,Z451,Z451⟩,Z1322,Z2060,Z2905⟩,⟨⟨(R Z632 u69 69),Z4012,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1484,(R (R Z2302 u41 41) u61 61),Z3293⟩,⟨⟨(R Z897 u114 114),Z4078,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1625,(R u123 Z2625 123),Z3531⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R u70 Z1103 70),Z4159,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1903 u69 69),Z2807⟩,⟨⟨Z490,Z3960,Z490,Z490⟩,Z1381,Z2201,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u7 Z695 7),Z4029,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1520,Z2387,Z3317⟩,⟨⟨Z931,Z4094,Z931,Z931⟩,(R u65 Z1679 65),Z2660,Z3596⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3902,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1153 71),(R u7 Z1965 7),Z2836⟩,⟨⟨Z554,Z3976,Z554,Z554⟩,Z1404,Z2236,(R u123 Z3083 123)⟩,⟨⟨Z751,Z4046,Z751,Z751⟩,Z1544,Z2420,Z3375⟩,⟨⟨Z982,Z4111,Z982,Z982⟩,Z1747,Z2692,Z3652⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3920,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1202,Z2011,Z2872⟩,⟨⟨Z596,Z3995,Z596,Z596⟩,Z1428,Z2263,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u1 Z804 1),Z4062,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1585,Z2471,Z3439⟩,⟨⟨Z1013,Z4127,Z1013,Z1013⟩,Z1797,Z2730,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,Z4132,Z1032,Z1032⟩,Z1825,(R Z2750 u125 125)⟩,⟨⟨Z368,Z3927,Z368,Z368⟩,Z1213,Z2025,(R Z2884 u64 64)⟩,⟨⟨Z610,Z4000,Z610,Z610⟩,(R (R Z1454 u25 25) u61 61),Z2268,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z845,Z4067,Z845,Z845⟩,Z1601,(R Z2485 u110 110),Z3465⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3825,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1073 6),(R Z4148 u114 114),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1869,Z2783⟩,⟨⟨Z466,Z3949,Z466,Z466⟩,(R (R Z1346 u25 25) u59 59),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2910⟩,⟨⟨(R u70 Z661 70),Z4017,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1508,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3303⟩,⟨⟨Z905,(R Z4083 u114 114),Z905,Z905⟩,Z1635,Z2649,Z3563⟩⟩,⟨⟨⟨Z187,Z3868,Z187,Z187⟩,⟨(R u7 Z1120 7),Z4164,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1914 6),Z2812⟩,⟨⟨Z506,(R Z3965 u114 114),Z506,Z506⟩,Z1386,Z2225,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u71 Z720 71),Z4034,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1528,Z2394,Z3328⟩,⟨⟨Z950,Z4099,Z950,Z950⟩,Z1707,Z2665,Z3615⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3908,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1167,(R u7 Z1978 7),Z2846⟩,⟨⟨Z567,Z3981,Z567,Z567⟩,Z1414,Z2243,(R u123 Z3088 123)⟩,⟨⟨Z771,Z4051,Z771,Z771⟩,Z1561,Z2430,Z3384⟩,⟨⟨Z994,(R Z4116 u114 114),Z994,Z994⟩,Z1760,(R Z2697 u114 114),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1041,Z4136,Z1041,Z1041⟩,Z1837,Z2754⟩,⟨⟨(R u65 Z396 65),Z3933,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1307,Z2038,Z2891⟩,⟨⟨Z619,Z4004,Z619,Z619⟩,(R (R Z1476 u89 89) u125 125),Z2276,(R u123 Z3242 123)⟩,⟨⟨Z872,Z4071,Z872,Z872⟩,(R Z1611 u64 64),(R u58 Z2559 58),Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3829,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1091 70),(R Z4152 u114 114),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1883,Z2794⟩,⟨⟨Z474,Z3953,Z474,Z474⟩,Z1365,(R (R Z2169 u110 110) u122 122),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u70 Z673 70),Z4021,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1512,Z2332,Z3307⟩,⟨⟨Z913,Z4087,Z913,Z913⟩,Z1639,Z2653,Z3577⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3882,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1130 7),(R u70 Z1941 70),Z2820⟩,⟨⟨Z527,Z3969,Z527,Z527⟩,Z1392,Z2229,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u71 Z727 71),Z4038,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1535,Z2401,Z3339⟩,⟨⟨Z973,Z4103,Z973,Z973⟩,Z1724,Z2679,Z3619⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3912,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1181,(R u71 Z1997 71),Z2855⟩,⟨⟨Z575,Z3986,Z575,Z575⟩,Z1418,Z2253,(R Z3104 u122 122)⟩,⟨⟨Z778,Z4055,Z778,Z778⟩,Z1571,Z2435,Z3390⟩,⟨⟨Z999,Z4120,Z999,Z999⟩,Z1774,Z2710,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1051 u69 69),(R Z4140 u114 114),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1847,Z2758⟩,⟨⟨Z421,Z3938,Z421,Z421⟩,(R (R Z1319 u89 89) u122 122),Z2051,Z2902⟩,⟨⟨(R Z628 u69 69),Z4009,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1481,(R (R Z2297 u41 41) u61 61),Z3257⟩,⟨⟨(R Z894 u114 114),Z4075,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1618,(R (R Z2616 u49 49) u59 59),Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1099 70),Z4156,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1892,(R Z2804 u114 114)⟩,⟨⟨Z481,Z3957,Z481,Z481⟩,Z1378,(R (R Z2194 u41 41) u59 59),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u7 Z688 7),Z4026,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1517,Z2383,Z3313⟩,⟨⟨Z926,Z4091,Z926,Z926⟩,(R (R Z1661 u41 41) u49 49),Z2657,Z3591⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3886,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),(R Z1952 u110 110),Z2832⟩,⟨⟨Z551,Z3973,Z551,Z551⟩,Z1399,Z2233,(R u58 Z3066 58)⟩,⟨⟨Z739,Z4042,Z739,Z739⟩,Z1540,Z2412,Z3353⟩,⟨⟨Z979,Z4108,Z979,Z979⟩,(R Z1744 u114 114),Z2683,Z3641⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3917,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1190,(R u71 Z2003 71),Z2863⟩,⟨⟨Z580,Z3992,Z580,Z580⟩,Z1422,Z2260,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z789,Z4059,Z789,Z789⟩,Z1582,(R Z2460 u64 64),Z3432⟩,⟨⟨Z1003,Z4124,Z1003,Z1003⟩,Z1784,(R (R Z2725 u49 49) u61 61),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3805,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1057,Z4144,Z1057,Z1057⟩,Z1851,Z2765⟩,⟨⟨Z457,Z3944,Z457,Z457⟩,Z1328,Z2061,Z2906⟩,⟨⟨Z633,Z4013,Z633,Z633⟩,Z1485,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3294⟩,⟨⟨Z898,Z4079,Z898,Z898⟩,Z1627,(R u123 Z2629 123),Z3543⟩⟩,⟨⟨⟨Z161,Z3862,Z161,Z161⟩,⟨Z1105,Z4160,Z1105,Z1105⟩,(R Z1904 u69 69),Z2808⟩,⟨⟨Z493,Z3961,Z493,Z493⟩,Z1382,(R u123 Z2202 123),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u7 Z700 7),Z4030,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1522,Z2388,Z3318⟩,⟨⟨Z937,(R Z4095 u114 114),Z937,Z937⟩,(R (R Z1687 u105 105) u113 113),Z2661,Z3602⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3903,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1155 71),(R u7 Z1971 7),Z2838⟩,⟨⟨Z555,Z3977,Z555,Z555⟩,Z1405,Z2239,(R u123 Z3084 123)⟩,⟨⟨Z752,Z4047,Z752,Z752⟩,Z1547,Z2421,Z3376⟩,⟨⟨Z984,Z4112,Z984,Z984⟩,Z1748,Z2693,Z3656⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3922,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1204,Z2016,Z2878⟩,⟨⟨Z599,Z3996,Z599,Z599⟩,Z1436,Z2264,Z3211⟩,⟨⟨(R u65 Z821 65),Z4063,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1586,Z2480,Z3441⟩,⟨⟨Z1019,Z4128,Z1019,Z1019⟩,Z1798,Z2736,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1035,(R Z4133 u114 114),Z1035,Z1035⟩,Z1827,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3928,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1214,Z2028,(R Z2885 u64 64)⟩,⟨⟨Z612,(R Z4001 u114 114),Z612,Z612⟩,Z1457,Z2269,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z858,Z4068,Z858,Z858⟩,Z1604,Z2486,Z3467⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3826,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1079,(R Z4149 u114 114),Z1079,Z1079⟩,(R Z1874 u5 5),Z2787⟩,⟨⟨Z468,Z3950,Z468,Z468⟩,(R Z1347 u59 59),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2911⟩,⟨⟨(R u70 Z664 70),Z4018,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1509,(R (R Z2328 u105 105) u125 125),Z3304⟩,⟨⟨Z907,Z4084,Z907,Z907⟩,Z1636,Z2650,Z3572⟩⟩,⟨⟨⟨Z188,Z3875,Z188,Z188⟩,⟨(R u7 Z1122 7),Z4165,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1920 6),Z2813⟩,⟨⟨Z507,(R Z3966 u114 114),Z507,Z507⟩,Z1387,Z2226,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u71 Z721 71),Z4035,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1531,Z2395,Z3333⟩,⟨⟨Z951,Z4100,Z951,Z951⟩,Z1715,Z2666,Z3616⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3909,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1172,(R u71 Z1988 71),Z2847⟩,⟨⟨Z569,Z3982,Z569,Z569⟩,Z1415,Z2250,Z3095⟩,⟨⟨Z772,Z4052,Z772,Z772⟩,Z1562,Z2431,Z3385⟩,⟨⟨Z995,Z4117,Z995,Z995⟩,Z1763,(R Z2699 u114 114),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3778,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1043,Z4137,Z1043,Z1043⟩,Z1839,Z2755⟩,⟨⟨(R u65 Z399 65),Z3934,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1312,Z2042,Z2896⟩,⟨⟨Z622,Z4006,Z622,Z622⟩,(R (R Z1477 u89 89) u125 125),Z2278,(R u123 Z3243 123)⟩,⟨⟨Z873,Z4072,Z873,Z873⟩,(R Z1612 u64 64),(R Z2564 u49 49),Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1093 70),Z4153,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1884,(R Z2800 u114 114)⟩,⟨⟨Z477,Z3954,Z477,Z477⟩,(R Z1369 u89 89),Z2170,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u70 Z676 70),Z4022,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1513,Z2333,Z3308⟩,⟨⟨Z916,Z4088,Z916,Z916⟩,Z1640,Z2654,Z3578⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3883,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1132,(R u70 Z1944 70),Z2821⟩,⟨⟨Z533,Z3970,Z533,Z533⟩,Z1393,Z2230,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u71 Z729 71),Z4039,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1536,Z2409,Z3341⟩,⟨⟨Z976,Z4105,Z976,Z976⟩,Z1730,Z2680,Z3620⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3913,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1184,(R u71 Z1999 71),Z2857⟩,⟨⟨Z577,Z3987,Z577,Z577⟩,Z1419,Z2254,Z3158⟩,⟨⟨Z784,(R Z4056 u114 114),Z784,Z784⟩,Z1572,Z2446,Z3405⟩,⟨⟨Z1000,Z4121,Z1000,Z1000⟩,Z1775,Z2716,Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3791,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1053 u69 69),Z4141,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1848,Z2759⟩,⟨⟨Z447,Z3941,Z447,Z447⟩,(R (R Z1320 u89 89) u122 122),Z2054,Z2903⟩,⟨⟨(R Z630 u69 69),Z4010,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1482,(R (R Z2299 u41 41) u61 61),Z3291⟩,⟨⟨(R Z895 u114 114),Z4076,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1620,(R (R Z2618 u49 49) u59 59),Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1100 70),Z4157,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1895,(R Z2805 u114 114)⟩,⟨⟨Z484,Z3958,Z484,Z484⟩,Z1379,(R Z2195 u59 59),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u7 Z691 7),Z4027,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1518,Z2385,Z3314⟩,⟨⟨Z928,Z4092,Z928,Z928⟩,(R u65 Z1670 65),Z2658,Z3593⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3896,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),Z1958,Z2833⟩,⟨⟨Z552,Z3974,Z552,Z552⟩,Z1402,Z2234,(R u58 Z3068 58)⟩,⟨⟨Z745,Z4044,Z745,Z745⟩,Z1541,Z2413,Z3372⟩,⟨⟨Z980,Z4109,Z980,Z980⟩,(R Z1745 u114 114),Z2690,Z3642⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3918,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1194,(R u71 Z2004 71),Z2865⟩,⟨⟨Z584,Z3993,Z584,Z584⟩,Z1423,Z2261,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z790,Z4060,Z790,Z790⟩,Z1583,(R Z2461 u64 64),Z3434⟩,⟨⟨Z1004,(R Z4125 u114 114),Z1004,Z1004⟩,Z1786,(R (R Z2726 u49 49) u61 61),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3806,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1060 6),Z4145,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1852,Z2766⟩,⟨⟨Z459,Z3946,Z459,Z459⟩,Z1339,Z2062,Z2907⟩,⟨⟨(R u6 Z642 6),Z4014,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1494,(R (R Z2324 u105 105) u110 110),Z3295⟩,⟨⟨Z900,Z4080,Z900,Z900⟩,Z1628,(R Z2643 u113 113),Z3546⟩⟩,⟨⟨⟨Z162,Z3863,Z162,Z162⟩,⟨(R u7 Z1113 7),Z4161,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1905,Z2809⟩,⟨⟨Z495,Z3962,Z495,Z495⟩,Z1383,(R Z2218 u105 105),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z709,Z4031,Z709,Z709⟩,Z1523,Z2389,Z3319⟩,⟨⟨Z947,Z4096,Z947,Z947⟩,Z1693,Z2662,Z3603⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3904,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1156 71),(R u7 Z1973 7),Z2839⟩,⟨⟨Z556,Z3978,Z556,Z556⟩,Z1406,Z2240,(R u123 Z3085 123)⟩,⟨⟨Z755,Z4048,Z755,Z755⟩,Z1549,Z2422,Z3378⟩,⟨⟨Z987,Z4113,Z987,Z987⟩,Z1751,(R Z2694 u114 114),Z3658⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3924,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1207,Z2019,(R Z2880 u64 64)⟩,⟨⟨(R Z601 u5 5),Z3997,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1450 u25 25) u61 61),Z2265,Z3231⟩,⟨⟨(R u65 Z824 65),Z4064,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1587,(R Z2482 u110 110),Z3443⟩,⟨⟨Z1022,Z4129,Z1022,Z1022⟩,Z1799,Z2742,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1037,Z4134,Z1037,Z1037⟩,Z1828,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3930,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1269,Z2033,Z2887⟩,⟨⟨Z613,(R Z4002 u114 114),Z613,Z613⟩,Z1462,Z2271,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z860,Z4069,Z860,Z860⟩,(R Z1609 u64 64),(R Z2487 u110 110),Z3472⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3827,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1086 70),(R Z4150 u114 114),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1875 u5 5),Z2788⟩,⟨⟨Z469,Z3951,Z469,Z469⟩,(R (R Z1348 u25 25) u59 59),(R (R Z2167 u105 105) u122 122),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u70 Z667 70),Z4019,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1510,Z2330,Z3305⟩,⟨⟨Z909,Z4085,Z909,Z909⟩,Z1637,Z2651,Z3574⟩⟩,⟨⟨⟨Z189,Z3880,Z189,Z189⟩,⟨(R u7 Z1127 7),Z4166,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1935 70),Z2815⟩,⟨⟨Z521,Z3967,Z521,Z521⟩,Z1388,Z2227,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u71 Z723 71),Z4036,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1533,Z2398,Z3335⟩,⟨⟨Z954,Z4101,Z954,Z954⟩,Z1720,Z2667,Z3617⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3910,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1174,(R u71 Z1993 71),Z2853⟩,⟨⟨Z570,Z3984,Z570,Z570⟩,Z1416,Z2251,Z3096⟩,⟨⟨Z775,Z4053,Z775,Z775⟩,Z1563,Z2433,Z3386⟩,⟨⟨Z996,Z4118,Z996,Z996⟩,Z1768,Z2700,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1045,Z4138,Z1045,Z1045⟩,Z1841,Z2756⟩,⟨⟨(R u65 Z405 65),Z3936,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1317 u89 89) u122 122),Z2048,Z2899⟩,⟨⟨Z625,Z4007,Z625,Z625⟩,(R (R Z1479 u89 89) u125 125),Z2285,Z3247⟩,⟨⟨Z876,Z4073,Z876,Z876⟩,(R Z1613 u64 64),Z2594,Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3831,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1095 70),Z4154,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1886,(R Z2801 u114 114)⟩,⟨⟨Z478,Z3955,Z478,Z478⟩,Z1375,(R (R Z2191 u41 41) u59 59),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R Z682 u110 110),Z4024,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1514,Z2354,Z3309⟩,⟨⟨Z919,Z4089,Z919,Z919⟩,(R u1 Z1647 1),Z2655,Z3579⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3884,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1139 71),(R u70 Z1947 70),Z2823⟩,⟨⟨Z537,Z3971,Z537,Z537⟩,Z1394,Z2231,(R u123 Z3050 123)⟩,⟨⟨(R u71 Z730 71),Z4040,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1537,Z2410,Z3351⟩,⟨⟨Z977,(R Z4106 u114 114),Z977,Z977⟩,(R Z1742 u114 114),Z2681,Z3625⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3914,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1186,(R u71 Z2000 71),Z2858⟩,⟨⟨Z578,Z3989,Z578,Z578⟩,Z1420,Z2255,Z3199⟩,⟨⟨Z786,Z4057,Z786,Z786⟩,Z1575,(R Z2456 u64 64),Z3415⟩,⟨⟨Z1001,Z4122,Z1001,Z1001⟩,Z1777,(R (R Z2721 u49 49) u61 61),Z3719⟩⟩⟩,⟨⟨⟨⟨Z35,Z3792,Z35,Z35⟩,⟨(R Z1054 u69 69),Z4142,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1849,Z2760⟩,⟨⟨Z450,Z3942,Z450,Z450⟩,(R Z1321 u122 122),Z2059,Z2904⟩,⟨⟨(R Z631 u69 69),Z4011,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1483,(R Z2300 u61 61),Z3292⟩,⟨⟨(R Z896 u114 114),Z4077,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1621,(R (R Z2620 u49 49) u59 59),Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1102 70),Z4158,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1901 u69 69),Z2806⟩,⟨⟨Z487,Z3959,Z487,Z487⟩,Z1380,(R (R Z2196 u41 41) u59 59),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u7 Z694 7),Z4028,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1519,Z2386,Z3315⟩,⟨⟨Z929,Z4093,Z929,Z929⟩,(R u65 Z1673 65),Z2659,Z3595⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3901,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),(R u7 Z1962 7),Z2835⟩,⟨⟨Z553,Z3975,Z553,Z553⟩,Z1403,Z2235,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨Z749,Z4045,Z749,Z749⟩,Z1543,Z2419,Z3373⟩,⟨⟨Z981,Z4110,Z981,Z981⟩,Z1746,Z2691,Z3644⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3919,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1200,Z2005,Z2869⟩,⟨⟨Z590,Z3994,Z590,Z590⟩,Z1426,Z2262,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z792,Z4061,Z792,Z792⟩,Z1584,Z2467,Z3437⟩,⟨⟨Z1009,Z4126,Z1009,Z1009⟩,Z1794,Z2729,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3809,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1065 6),Z4146,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1860,Z2781⟩,⟨⟨Z460,Z3947,Z460,Z460⟩,(R (R Z1344 u25 25) u59 59),Z2117,Z2908⟩,⟨⟨(R u6 Z648 6),Z4015,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1506,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3301⟩,⟨⟨Z902,Z4081,Z902,Z902⟩,Z1629,Z2647,Z3547⟩⟩,⟨⟨⟨Z163,Z3864,Z163,Z163⟩,⟨(R u7 Z1116 7),Z4162,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1909 6),Z2810⟩,⟨⟨Z501,Z3963,Z501,Z501⟩,Z1384,Z2223,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u71 Z714 71),Z4032,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1525,Z2390,Z3320⟩,⟨⟨Z948,Z4097,Z948,Z948⟩,Z1696,Z2663,Z3613⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3906,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1158,(R u7 Z1974 7),Z2843⟩,⟨⟨Z557,Z3979,Z557,Z557⟩,Z1412,Z2241,(R u123 Z3086 123)⟩,⟨⟨Z758,Z4049,Z758,Z758⟩,Z1550,Z2424,Z3380⟩,⟨⟨Z990,Z4114,Z990,Z990⟩,Z1752,(R Z2695 u114 114),Z3661⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3925 u114 114),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1210,Z2022,(R Z2881 u64 64)⟩,⟨⟨(R Z602 u5 5),Z3998,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1451 u25 25) u61 61),Z2266,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4065,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1595,(R Z2483 u110 110),Z3445⟩,⟨⟨(R Z1025 u5 5),Z4130,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1820,(R (R Z2747 u113 113) u125 125),Z3756⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
