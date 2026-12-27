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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 128655343566906) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62126769446959) (lf 53332287234073) (lf 3326221)) (node (node (lf 139273) (lf 16643981412) (lf 139273) (lf 139273)) (lf 105016045559963) (lf 7047258149) (lf 3424615)) (node (lf 981871590655615122) (lf 9445602264933595480224) (lf 62129722662957) (lf 17046741118)) (node (lf 56628540137507) (lf 5436448843) (lf 2040039) (lf 116558433779736))) (node (node (node (lf 1122437) (lf 139650862661696) (lf 1122437) (lf 1122437)) (lf 103366442524820) (lf 1794139) (lf 3457321)) (node (node (lf 99516339626131) (lf 139654620758136) (lf 99516339626131) (lf 99516339626131)) (lf 103916399665325) (lf 66528037642343) (lf 3539313)) (node (lf 2080595991) (lf 918844288368394372) (lf 69826572574827) (lf 14630838362)) (node (lf 8560081976655523119240) (lf 5302214727) (lf 16711884985) (lf 116559507521576))) (node (node (node (lf 79791760605864921497911300) (lf 128657088397396) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 66524816023607) (lf 16980386005) (lf 3522881)) (node (lf 118207768879251) (lf 69823350956091) (lf 136905372803303) (lf 3408255)) (node (lf 53328528777241) (lf 44535120453701) (lf 140203773485287) (lf 12080783412)) (node (lf 1053937981860438178) (lf 101553901283135817486237712) (lf 141304358887615) (lf 117659824472116))) (node (node (node (lf 918828892453732484) (lf 126458467762266) (lf 918828892453732484) (lf 918828892453732484)) (lf 106115288703145) (lf 53332690001951) (lf 3539287)) (node (lf 101715631349897) (lf 9371810785588751548590) (lf 131407411765419) (lf 12885991488)) (node (lf 1351717) (lf 58829979623499) (lf 9445818464107210014896) (lf 15436226662)) (node (lf 3288719399) (lf 12617996333166656798742) (lf 9482770506746634698944) (lf 123157516910646)))) (node (node (node (node (lf 1204359) (lf 139650460008506) (lf 1204359) (lf 1204359)) (lf 132503030849709) (lf 136903762043093) (lf 3260687)) (node (node (lf 1187977) (lf 131956831289446) (lf 1187977) (lf 1187977)) (lf 103366643761306) (lf 61029942616103) (lf 3359083)) (node (lf 1946378261) (lf 5033730115) (lf 132507057873069) (lf 11275395112)) (node (lf 127004935774371) (lf 13758980293) (lf 2089175) (lf 10201366552))) (node (node (node (lf 73735) (lf 13422592072) (lf 73735) (lf 73735)) (lf 34638307581975) (lf 14967070923) (lf 3178801)) (node (lf 117110136348821) (lf 139100906021021) (lf 66527500754985) (lf 3424633)) (node (lf 12819112095) (lf 56630687899719) (lf 62129856897071) (lf 15435874311)) (node (lf 1400875) (lf 14027448519) (lf 1153058409375531192) (lf 11275108392))) (node (node (node (lf 7379454313395251101828) (lf 139652204838996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737953542185) (lf 16980287693) (lf 3227975)) (node (lf 7896026205551489900678) (lf 69823350956063) (lf 128108608430249) (lf 3539327)) (node (lf 106113677910169) (lf 99135754527523827993837576) (lf 62129722695729) (lf 12886089792)) (node (lf 11879686315) (lf 8855378520966094717072) (lf 141304359002353) (lf 126455917625396))) (node (node (node (lf 9961593105864873607174) (lf 138553095848026) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 136901614280873) (lf 9371954918371161194702) (lf 3490139)) (node (lf 7969822190145161576584) (lf 1581121) (lf 129758144315562) (lf 14362001413)) (node (lf 99517413499043) (lf 12175328513094859710530) (lf 9445818463007429755056) (lf 16643981329)) (node (lf 91277957943850287122169894) (lf 53332287348821) (lf 3195139) (lf 131953610063926)))) (node (node (node (node (lf 1597587) (lf 119859653066816) (lf 1597587) (lf 1597587)) (lf 132504104607917) (lf 136904298930389) (lf 3375385)) (node (node (lf 1204243) (lf 131957099724906) (lf 1204243) (lf 1204243)) (lf 35738222026797) (lf 1612349146650951718) (lf 3285391)) (node (lf 12684861595) (lf 111063963566275) (lf 139104396091565) (lf 12483354682)) (node (lf 8486322024707295297670) (lf 1712333) (lf 1761463) (lf 136349643374616))) (node (node (node (lf 1122439) (lf 136352864600136) (lf 1122439) (lf 1122439)) (lf 11437260579666835849238) (lf 16980386011) (lf 3473719)) (node (lf 47830433718291) (lf 139101174472877) (lf 62129454227497) (lf 3539321)) (node (lf 14966579355) (lf 113812943986883) (lf 69826438291535) (lf 16643981319)) (node (lf 102816082665643) (lf 14966972615) (lf 17249050813) (lf 136350717116456))) (node (node (node (lf 9887797121271134814212) (lf 126458199326806) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 66524816023593) (lf 1135030266031145116) (lf 3342667)) (node (lf 84628054252196339615170568) (lf 106115691405471) (lf 136904835670185) (lf 10201636888)) (node (lf 8264866511433774596240) (lf 128107132035269) (lf 13577312604388730732592) (lf 14362001425)) (node (lf 11879686309) (lf 14564368581) (lf 141304224751841) (lf 138550545711156))) (node (node (node (lf 1302663) (lf 128657893703776) (lf 1302663) (lf 1302663)) (lf 136902151184537) (lf 1843297) (lf 3408225)) (node (lf 50031738724379) (lf 11806208975238779568160) (lf 68727060930667) (lf 819205)) (node (lf 1368103) (lf 129206509461699) (lf 991285) (lf 17046683665)) (node (lf 11745452199) (lf 66526963769431) (lf 3547567) (lf 105565599039546)))) (node (node (node (node (lf 73733) (lf 128655746220096) (lf 73733) (lf 73733)) (lf 8855301943827497320592) (lf 136904298930377) (lf 3244315)) (node (node (lf 10403111059) (lf 136355548954736) (lf 10403111059) (lf 10403111059)) (lf 106115557187765) (lf 62129454243941) (lf 3441009)) (node (lf 12684861589) (lf 117111478853827) (lf 1135037413930401964) (lf 14228185172)) (node (lf 89464347826477860678565896) (lf 5436465227) (lf 17249018073) (lf 100066832859176))) (node (node (node (lf 1122313) (lf 119860995244116) (lf 1122313) (lf 1122313)) (lf 31339772813337) (lf 14698586269) (lf 3350935)) (node (lf 47832446984211) (lf 9298023808194401632412) (lf 66528037642313) (lf 3391869)) (node (lf 8191210140627843104918) (lf 127007486189767) (lf 140203907735787) (lf 17046683655)) (node (lf 129205167038635) (lf 1712209) (lf 210015244632126) (lf 102266661453876))) (node (node (node (lf 1286277) (lf 138552827412566) (lf 1286277) (lf 1286277)) (lf 101717107974313) (lf 53332690034775) (lf 3408215)) (node (lf 119309428007063) (lf 105015911309471) (lf 1925227) (lf 12214255621)) (node (lf 11208532131) (lf 8560262138234951729288) (lf 141303419314353) (lf 15033573472)) (node (lf 15906218149) (lf 1761367) (lf 141304224555201) (lf 109963377180726))) (node (node (node (lf 1695903) (lf 139653010145376) (lf 1695903) (lf 1695903)) (lf 1531963) (lf 12986944728738332016672) (lf 3391845)) (node (lf 120409073885339) (lf 141300197728417) (lf 59930565189709) (lf 16107217008)) (node (lf 56628003282983) (lf 1053955576194228418) (lf 827477) (lf 100065759117336)) (node (lf 16040452263) (lf 66526426882073) (lf 3227913) (lf 119859250413626))))) (node (node (node (node (node (lf 1204357) (lf 131953878499386) (lf 1204357) (lf 1204357)) (lf 62126769446957) (lf 66526963769369) (lf 3162383)) (node (node (lf 270353) (lf 16912449636) (lf 270353) (lf 270353)) (lf 105015911211163) (lf 6778560549) (lf 3457383)) (node (lf 981886983952629915) (lf 9445602264933327044768) (lf 110016824881924623227781164) (lf 1187847)) (node (lf 56628540203047) (lf 5167996997) (lf 2040023) (lf 117657945423896))) (node (node (node (lf 1220741) (lf 116561655005256) (lf 1220741) (lf 1220741)) (lf 101167217803412) (lf 190221820584010) (lf 3522857)) (node (node (lf 117110136283283) (lf 139654889193596) (lf 117110136283283) (lf 117110136283283)) (lf 103916399665309) (lf 62129454243913) (lf 3252619)) (node (lf 4228112407) (lf 954875284410613892) (lf 62129856929839) (lf 15033491552)) (node (lf 8560118005452542083208) (lf 7449731147) (lf 141303956185273) (lf 117659019165736))) (node (node (node (lf 110512261243017) (lf 131955623329876) (lf 110512261243017) (lf 110512261243017)) (lf 31339772715033) (lf 15101239453) (lf 3547567)) (node (lf 100615985504407) (lf 35738356211743) (lf 132506789404873) (lf 3441023)) (node (lf 53330676293661) (lf 48933703852103) (lf 9372026984762097385646) (lf 12215001142)) (node (lf 1417261) (lf 132505178595529) (lf 141304358756543) (lf 119858847760436))) (node (node (node (lf 253969) (lf 128657491050586) (lf 253969) (lf 253969)) (lf 106115288703129) (lf 69825364451415) (lf 3359067)) (node (lf 6789122479188201341064) (lf 9371810785588751548574) (lf 130857723322570) (lf 13422862408)) (node (lf 55528894308389) (lf 58829979639883) (lf 8892402629997261095088) (lf 15704662122)) (node (lf 4228259887) (lf 1540282755446259734) (lf 9482770504547611443392) (lf 12214632502)))) (node (node (node (node (lf 1335431) (lf 109964048269376) (lf 1335431) (lf 1335431)) (lf 106114751783081) (lf 119311441764505) (lf 3293455)) (node (node (lf 1319057) (lf 136354877866086) (lf 1319057) (lf 1319057)) (lf 104466155389082) (lf 1612349146718330950) (lf 3391851)) (node (lf 4093878299) (lf 5033746499) (lf 139104127639757) (lf 12080701492)) (node (lf 100617059377319) (lf 1679563) (lf 2089143) (lf 126454038577176))) (node (node (node (lf 188423) (lf 126457259802696) (lf 188423) (lf 188423)) (lf 1396149973103861798) (lf 122060489179290) (lf 3424565)) (node (lf 7822122132367603810436) (lf 106115557138605) (lf 57731273269289) (lf 3449251)) (node (lf 14966595743) (lf 56630687883331) (lf 69826438324327) (lf 15436144742)) (node (lf 58827831877675) (lf 14966989007) (lf 2072701) (lf 126455112319016))) (node (node (node (lf 237585) (lf 119861129461846) (lf 237585) (lf 237585)) (lf 35737953542169) (lf 16980287645) (lf 3375433)) (node (lf 7896026205551422750854) (lf 69823216705591) (lf 136905372803273) (lf 1187845)) (node (lf 106113677893785) (lf 99135754527527676485877768) (lf 13577312605488510992464) (lf 13422960712)) (node (lf 11611234469) (lf 8855446076609906966672) (lf 141304359002305) (lf 128654940913716))) (node (node (node (lf 1302673) (lf 139652607492186) (lf 1302673) (lf 1302673)) (lf 136901614280857) (lf 9371954918371161194654) (lf 3539291)) (node (lf 7969822190145161560200) (lf 35738356228129) (lf 130857655943338) (lf 14362386518)) (node (lf 99517413531813) (lf 129206375243971) (lf 1024121) (lf 16644186232)) (node (lf 11879702699) (lf 48934106603593) (lf 3219847) (lf 136351656640566)))) (node (node (node (node (lf 1597603) (lf 123158187999296) (lf 1597603) (lf 1597603)) (lf 132504104607913) (lf 136903762026697) (lf 3473689)) (node (node (lf 1812127763) (lf 136355146301546) (lf 1812127763) (lf 1812127763)) (lf 35738222026781) (lf 16040911015) (lf 3309935)) (node (lf 1286299) (lf 1613893) (lf 1135039063399416012) (lf 12886007872)) (node (lf 1384489) (lf 15906513101) (lf 2039929) (lf 138548666662936))) (node (node (node (lf 1237127) (lf 138551887888456) (lf 1237127) (lf 1237127)) (lf 105015642742935) (lf 15101288605) (lf 3506487)) (node (lf 30238650343447) (lf 139101174472861) (lf 66527500738633) (lf 3187075)) (node (lf 12819095703) (lf 118210990497987) (lf 69826438291503) (lf 16644104312)) (node (lf 129204361732267) (lf 16040714439) (lf 140754468831420) (lf 138549740404776))) (node (node (node (lf 1286289) (lf 128657222615126) (lf 1286289) (lf 1286289)) (lf 66524816023577) (lf 1135030266031079580) (lf 3178833)) (node (lf 84628054252200188107210760) (lf 140200686117051) (lf 1117024664621465800) (lf 11275378728)) (node (lf 8265006124671624773776) (lf 8560262142083443769540) (lf 132507192107185) (lf 14362484822)) (node (lf 12685025453) (lf 14564368533) (lf 141304224751809) (lf 139650057355316))) (node (node (node (lf 1433735) (lf 131956428636256) (lf 1433735) (lf 1433735)) (lf 136901614182553) (lf 1585320401457315920) (lf 3440993)) (node (lf 50031738740763) (lf 11806208975238511067168) (lf 62129722712141) (lf 1089636)) (node (lf 30239321546787) (lf 129207314800843) (lf 1024101) (lf 17046839422)) (node (lf 12819226795) (lf 53332287348761) (lf 3383707) (lf 109963645616186)))) (node (node (node (node (lf 172037) (lf 131954281152576) (lf 172037) (lf 172037)) (lf 1482805) (lf 136904298930329) (lf 3277089)) (node (node (lf 84672462880915) (lf 138554572243056) (lf 84672462880915) (lf 84672462880915)) (lf 106115557187757) (lf 66527500755045) (lf 3457393)) (node (lf 1286293) (lf 117111747289283) (lf 1135039063399170220) (lf 14362001415)) (node (lf 101716705222793) (lf 5436465223) (lf 17249018041) (lf 102265856147496))) (node (node (node (lf 40134926082057) (lf 123159530176596) (lf 40134926082057) (lf 40134926082057)) (lf 66524279136309) (lf 16980336845) (lf 3375425)) (node (lf 47832447049751) (lf 1564735) (lf 66528037642281) (lf 3416479)) (node (lf 1318945) (lf 8486466157489772093574) (lf 132507192090831) (lf 17046757502)) (node (lf 129205167055019) (lf 62128917192783) (lf 210015244501054) (lf 105565196386356))) (node (node (node (lf 1417373) (lf 139652339056726) (lf 1417373) (lf 1417373)) (lf 101717107974297) (lf 69825498701915) (lf 3424599)) (node (lf 101715631349909) (lf 140200551866551) (lf 61030211084363) (lf 12214902838)) (node (lf 11476967587) (lf 8560262142083443769480) (lf 132506789224625) (lf 819217)) (node (lf 15906349229) (lf 1540282755513507910) (lf 141303956250849) (lf 116560447045686))) (node (node (node (lf 1695919) (lf 15435874404) (lf 1695919) (lf 1695919)) (lf 34638710399019) (lf 1585320401054597152) (lf 3424613)) (node (lf 102815008776339) (lf 7121298999747529801888) (lf 59930565189677) (lf 16643981317)) (node (lf 56628540153895) (lf 1053962173398221003) (lf 827445) (lf 102264782405656)) (node (lf 16040583343) (lf 53332287332425) (lf 3178765) (lf 123157785346106))))) (node (node (node (node (node (lf 1335429) (lf 136351925076026) (lf 1335429) (lf 1335429)) (lf 62126769446953) (lf 66526426767385) (lf 3211535)) (node (node (lf 401425) (lf 17046683748) (lf 401425) (lf 401425)) (lf 104466222637226) (lf 13134568226422339960868) (lf 3506535)) (node (lf 981886983818403986) (lf 9445602263833815416992) (lf 139104396091627) (lf 1187975)) (node (lf 96218610196643) (lf 7315529805) (lf 2039991) (lf 119856968712216))) (node (node (node (lf 1351813) (lf 117661166649416) (lf 1351813) (lf 1351813)) (lf 103366241058964) (lf 190221820583962) (lf 3162411)) (node (lf 99516339658901) (lf 139100906021045) (lf 62129454243881) (lf 3375481)) (node (lf 10805829787) (lf 954875284611965060) (lf 69826572574823) (lf 819207)) (node (lf 8560118009301034123400) (lf 7449862223) (lf 141303956054201) (lf 119858042454056))) (node (node (node (lf 6198790635083801870468) (lf 136353669906516) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 66524279136297) (lf 16980385997) (lf 3178821)) (node (lf 118208171548823) (lf 69823350956087) (lf 132506789404841) (lf 3473791)) (node (lf 53330676293657) (lf 57729796874311) (lf 9372022478413690945710) (lf 12482723857)) (node (lf 3288703019) (lf 132506252353737) (lf 17114587327) (lf 123157382692916))) (node (node (node (lf 385041) (lf 131956025983066) (lf 385041) (lf 385041)) (lf 136902151184565) (lf 69825364451359) (lf 3391835)) (node (lf 7969714099905612644488) (lf 9371810785588483047582) (lf 130857723322538) (lf 14227767301)) (node (lf 88253503491431971867082756) (lf 58829979607107) (lf 9445818464107209818288) (lf 16107044881)) (node (lf 4228243495) (lf 999917878962077846) (lf 3162371) (lf 126456051843126)))) (node (node (node (node (lf 1597575) (lf 116561118134336) (lf 1597575) (lf 1597575)) (lf 106114751766697) (lf 136904298930391) (lf 3162391)) (node (node (lf 1450129) (lf 138553901154406) (lf 1450129) (lf 1450129)) (lf 1548349) (lf 1612349146718330918) (lf 3457387)) (node (lf 10805813403) (lf 13356277955) (lf 139104127639725) (lf 12214919222)) (node (lf 127005338443943) (lf 15906480331) (lf 1892567) (lf 128653061865496))) (node (node (node (lf 319495) (lf 128656283091016) (lf 319495) (lf 319495)) (lf 1396149973103861782) (lf 15101288661) (lf 3359031)) (node (lf 1237015) (lf 106115557138589) (lf 66528037642341) (lf 3473785)) (node (lf 10671579287) (lf 56630687948871) (lf 69826438324303) (lf 16107044871)) (node (lf 58827831861283) (lf 16040730831) (lf 208915598770236) (lf 128654135607336))) (node (node (node (lf 368657) (lf 123159664394326) (lf 368657) (lf 368657)) (lf 66524816023605) (lf 1135030266031145164) (lf 3457353)) (node (lf 1253401) (lf 69823216672799) (lf 136905372803241) (lf 1187973)) (node (lf 123708011454617) (lf 99135754527527676485861384) (lf 13577312605488510992432) (lf 14227767313)) (node (lf 12684992683) (lf 8855446076609772716176) (lf 141304358969585) (lf 131953475846196))) (node (node (node (lf 1433745) (lf 15033204832) (lf 1433745) (lf 1433745)) (lf 106115288604825) (lf 9371954918370892693662) (lf 3318163)) (node (lf 1269787) (lf 35738356162593) (lf 1941613) (lf 14630821978)) (node (lf 774711505958748292) (lf 129207314784459) (lf 991333) (lf 16912449553)) (node (lf 11879702695) (lf 48934106603545) (lf 3449251) (lf 138550679928886)))) (node (node (node (node (lf 873787397950718084) (lf 12885721152) (lf 873787397950718084) (lf 873787397950718084)) (lf 7084346957107568115856) (lf 119311307448473) (lf 3490073)) (node (node (lf 10134659219) (lf 138554169589866) (lf 10134659219) (lf 10134659219)) (lf 68723839311931) (lf 15503777959) (lf 3375473)) (node (lf 10805813397) (lf 97926090784102505085681668) (lf 1135039063399415980) (lf 13422878792)) (node (lf 89464347826477860678582308) (lf 1679557) (lf 1693419987324829752) (lf 139648178307096))) (node (node (node (lf 1368199) (lf 139651399532616) (lf 1368199) (lf 1368199)) (lf 1515577) (lf 14698586317) (lf 3522871)) (node (lf 47830836387863) (lf 139100905971885) (lf 66527500738601) (lf 3219847)) (node (lf 14966579351) (lf 127007083520195) (lf 110620845065368920025317422) (lf 16912449543)) (node (lf 102815948431523) (lf 16040845519) (lf 2089087) (lf 139649252048936))) (node (node (node (lf 1417361) (lf 131955757547606) (lf 1417361) (lf 1417361)) (lf 66524279021593) (lf 1135030265628426396) (lf 3211601)) (node (lf 84628054252200188107194376) (lf 140200686117047) (lf 1117024664621465768) (lf 12080021509)) (node (lf 8265006124671490523280) (lf 7969930299079227113608) (lf 132507192074417) (lf 14630469649)) (node (lf 15906250925) (lf 14295802005) (lf 141304224686305) (lf 102266795671606))) (node (node (node (lf 1695879) (lf 136354475212896) (lf 1695879) (lf 1695879)) (lf 9150449853405433594024) (lf 1585320401457315872) (lf 3490145)) (node (lf 50031738707987) (lf 11806208974138999439392) (lf 62129722712109) (lf 15435874309)) (node (lf 56627600613411) (lf 129207314768067) (lf 1024085) (lf 92369177608216)) (node (lf 16040452267) (lf 66526426882121) (lf 3178761) (lf 116560715481146)))) (node (node (node (node (lf 303109) (lf 136352327729216) (lf 303109) (lf 303109)) (lf 11363464596172608667668) (lf 136903761928345) (lf 3227941)) (node (node (lf 1220629) (lf 139654083887216) (lf 1220629) (lf 1220629)) (lf 106115557187741) (lf 57731273498697) (lf 3482023)) (node (lf 1548445) (lf 117111747322053) (lf 1957999) (lf 14362402902)) (node (lf 6789194545579406164104) (lf 6376005711) (lf 16712016089) (lf 105564391079976))) (node (node (node (lf 79790579942186610048679940) (lf 14227898452) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 35737953558569) (lf 16980336797) (lf 3440961)) (node (lf 84022336846697872777953286) (lf 35738356244535) (lf 62129453998121) (lf 3359103)) (node (lf 53328528793625) (lf 8486466157489704943750) (lf 132507192090799) (lf 10201735192)) (node (lf 129205167022243) (lf 62128917192781) (lf 1720444884026638398) (lf 109963242962996))) (node (node (node (lf 1679517) (lf 123159932829786) (lf 1679517) (lf 1679517)) (lf 136901614297269) (lf 53332690034719) (lf 3473751)) (node (lf 101715094446217) (lf 140200551866543) (lf 1630363545496281162) (lf 12482723845)) (node (lf 11476983971) (lf 8560262142083443753096) (lf 141303419117745) (lf 1187940)) (node (lf 8707709976289488486564) (lf 1540282755513507862) (lf 141303956250817) (lf 117659958689846))) (node (node (node (lf 927837191354318982) (lf 15704342628) (lf 927837191354318982) (lf 927837191354318982)) (lf 1414164371881812010) (lf 9445746397715736690848) (lf 3539301)) (node (lf 120409073868947) (lf 9445602264933595545776) (lf 68727060930661) (lf 16644087928)) (node (lf 30239724199971) (lf 1053962173263995074) (lf 696373) (lf 105563317338136)) (node (lf 1450033) (lf 53332287332377) (lf 3195149) (lf 12483067962))))) (node (node (node (node (node (lf 1597573) (lf 138550948364346) (lf 1597573) (lf 1597573)) (lf 91882494582086001678942224) (lf 119311441764553) (lf 3244303)) (node (node (lf 663569) (lf 128658296356966) (lf 663569) (lf 663569)) (lf 104466222637210) (lf 1892455) (lf 3539303)) (node (lf 2214830107) (lf 1597507) (lf 132507057873101) (lf 10201653272)) (node (lf 100616656707747) (lf 14027432139) (lf 2089191) (lf 123155503644696))) (node (node (node (lf 1613957) (lf 123158724870216) (lf 1613957) (lf 1613957)) (lf 846777897163456660) (lf 1558297154224209946) (lf 3522863)) (node (lf 117110136316053) (lf 139100906021037) (lf 66527500755017) (lf 3408249)) (node (lf 10805829783) (lf 1630279) (lf 62129856897103) (lf 1106020)) (node (lf 8560118009301034107016) (lf 14027448523) (lf 136904835801273) (lf 123156577386536))) (node (node (node (lf 7379382255801213173892) (lf 138552693194836) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 66524279136281) (lf 16980385949) (lf 3342661)) (node (lf 7896026202252887867526) (lf 69823350956079) (lf 136904835915945) (lf 3506559)) (node (lf 87045020344130017658339344) (lf 99135754527527676485877828) (lf 1974385) (lf 12483436602)) (node (lf 4094042157) (lf 8265082710607389065360) (lf 141304359002361) (lf 12080414772))) (node (node (node (lf 647185) (lf 136354072559706) (lf 647185) (lf 647185)) (lf 101716973658265) (lf 69825364418591) (lf 3440987)) (node (lf 7969822186296669536392) (lf 9371806279240076607646) (lf 1071986469458493610) (lf 14228168788)) (node (lf 99517145063587) (lf 12175256455500821782594) (lf 9445818464106941382832) (lf 16107315312)) (node (lf 7449600047) (lf 1777753) (lf 3187075) (lf 128655075131446)))) (node (node (node (node (lf 1335443) (lf 117660629778496) (lf 1335443) (lf 1335443)) (lf 132503030833321) (lf 136903762043081) (lf 3277079)) (node (node (lf 1712273) (lf 139653412798566) (lf 1712273) (lf 1712273)) (lf 35738222026805) (lf 1612345848116068390) (lf 3342701)) (node (lf 10537361557) (lf 13624713411) (lf 139104396091597) (lf 12482723847)) (node (lf 8486322024707362447494) (lf 14027432133) (lf 1892535) (lf 131951596797976))) (node (node (node (lf 581639) (lf 131954818023496) (lf 581639) (lf 581639)) (lf 1396146674501730326) (lf 15101288653) (lf 3424567)) (node (lf 30238247673875) (lf 139101174472885) (lf 62129454227529) (lf 3506553)) (node (lf 12819095707) (lf 98531217785703672605851654) (lf 69826438324271) (lf 16107233392)) (node (lf 10994520702001000833058) (lf 16040714443) (lf 17249050861) (lf 131952670539816))) (node (node (node (lf 630801) (lf 14362116182) (lf 630801) (lf 630801)) (lf 35737953443865) (lf 1008926177527169180) (lf 3162443)) (node (lf 84628054252200188107210772) (lf 106115691405487) (lf 132506789159081) (lf 10200743941)) (node (lf 7084274890716363292816) (lf 110514274869385) (lf 13577312605488242360368) (lf 14228267092)) (node (lf 15906218155) (lf 1744981) (lf 141304224751857) (lf 136351522422836))) (node (node (node (lf 1695889) (lf 126458870415456) (lf 1695889) (lf 1695889)) (lf 136902151184553) (lf 9371950412022486253726) (lf 3375457)) (node (lf 50029859676187) (lf 11806208975238779568176) (lf 62129722712165) (lf 15033475168)) (node (lf 810740302977712260) (lf 120410416439491) (lf 991317) (lf 16912621692)) (node (lf 12819243183) (lf 53332287348809) (lf 3482023) (lf 139650191573046)))) (node (node (node (node (lf 1089541) (lf 126456722931776) (lf 1089541) (lf 1089541)) (lf 8855234388183685070992) (lf 136903762026649) (lf 3522841)) (node (node (lf 10403094675) (lf 139653681234026) (lf 10403094675) (lf 10403094675)) (lf 35738221977629) (lf 1908841) (lf 3408241)) (node (lf 1319069) (lf 112713432342723) (lf 1080994218401956012) (lf 14227767303)) (node (lf 89464347826477860678582280) (lf 1941709) (lf 17249018089) (lf 98967321215016))) (node (node (node (lf 1630343) (lf 117661971955796) (lf 1630343) (lf 1630343)) (lf 35737953558581) (lf 16980336853) (lf 3391803)) (node (lf 47832447000599) (lf 139100905971869) (lf 57731139051561) (lf 3375485)) (node (lf 14966841503) (lf 118211393167559) (lf 132507192090855) (lf 16912539772)) (node (lf 129204227498147) (lf 8781650092566125297862) (lf 210015244632158) (lf 100067638165556))) (node (node (node (lf 1679505) (lf 136353804124246) (lf 1679505) (lf 1679505)) (lf 106115288719541) (lf 1826911) (lf 3359063)) (node (lf 88520954929301) (lf 105015911309487) (lf 1080992019110232232) (lf 12080685108)) (node (lf 2886000675) (lf 8560226109437932765320) (lf 141303419347177) (lf 14630920282)) (node (lf 12684992677) (lf 118761551593620) (lf 141304224686273) (lf 105565330604086))) (node (node (node (lf 1433759) (lf 138553498501216) (lf 1433759) (lf 1433759)) (lf 9150449853405433495704) (lf 1585320401457250336) (lf 3514795)) (node (lf 10404224882845128286226) (lf 141300197744825) (lf 68726792478821) (lf 15436128358)) (node (lf 30239724216359) (lf 981897982156300482) (lf 1024053) (lf 98966247473176)) (node (lf 12819226791) (lf 48934106505241) (lf 3211529) (lf 117660227125306)))) (node (node (node (node (lf 565253) (lf 138551351017536) (lf 565253) (lf 565253)) (lf 103366442524836) (lf 9150593986187843141784) (lf 3375401)) (node (node (lf 99516071190675) (lf 138555109113976) (lf 99516071190675) (lf 99516071190675)) (lf 139101174472891) (lf 57731273498665) (lf 3506545)) (node (lf 2214846491) (lf 7822338331541218279556) (lf 62129856929895) (lf 14630469639)) (node (lf 8560118009301034123428) (lf 7449747535) (lf 16712016057) (lf 109962437656616))) (node (node (node (lf 79791760533807327459983364) (lf 126458065109076) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 35737953558553) (lf 15101239501) (lf 3473729)) (node (lf 87421443301523) (lf 35738356244527) (lf 66527500509225) (lf 3383707)) (node (lf 53330676293663) (lf 1646665) (lf 140203907735783) (lf 11275477032)) (node (lf 837765199746654370) (lf 62128917192777) (lf 1720444884026638398) (lf 116560312827956))) (node (node (node (lf 1679533) (lf 14630551642) (lf 1679533) (lf 1679533)) (lf 136902151184567) (lf 69825498701911) (lf 3490135)) (node (lf 119309428007061) (lf 140200551866527) (lf 1630363545496281130) (lf 12483338298)) (node (lf 93469629776035) (lf 1663051) (lf 9445818464107210014928) (lf 15435874321)) (node (lf 3288719403) (lf 1540279456911376406) (lf 141303956119745) (lf 119858981978166))) (node (node (node (lf 1187857) (lf 16107044964) (lf 1187857) (lf 1187857)) (lf 105016045559979) (lf 7315726437) (lf 3359079)) (node (lf 837756402579759250) (lf 9445602264933595545760) (lf 62129722662989) (lf 16912523388)) (node (lf 56628003266595) (lf 1679437) (lf 2089209) (lf 109961363914776)) (node (lf 35737416622121) (lf 66526963769417) (lf 3244301) (lf 126456320278586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22962b6856f1079 0x229e42783f110d9 0x22a624d84ad1111 0x22a443d84a110fd) (w 0x222c24c88989153 0x1eea454c8a91102 0x209a11dc23b0482 0x20921fac3f107ea)) (q (w 0xfd61fa884d07fe 0x1f5c455c2510f31 0x93612687d6915b 0x2052457c56d0fc5) (w 0x29c1eb48b18ada 0x22d62b6886c9167 0x1a245bc30f09c5 0x1ad430248b98c0a))) (q (q (w 0x17a600080690bd2 0x16e20c0c1810306 0xa6414346b58596 0x143428580609177) (w 0x22fe35f862c917b 0x17ea460c22b0d4a 0x402885e50d66 0x23161ba84e89187)) (q (w 0x1232000c5e50001 0x17ac2fe45e58a3e 0x17f630285eb80a2 0x13ac0ed838d00c1) (w 0x10ec030438d89ca 0x231e0bd822a8c0b 0x1a0a464c0b70459 0x233631888cb8d3a)))) (q (q (q (w 0x2e605d80b90301 0x65433f86bf0c3d 0x187e35f86888177 0x137a344c53709d5) (w 0x1acc32248cf89de 0x77c0d7464f8c9e 0x77e1558060835f 0x474468c39500c1)) (q (w 0x16ca469c3d70442 0x235e2e588d5855e 0x159a46cc2af0609 0x15ec37848db8a7e) (w 0x161437d46d58daa 0x237e2b686f091bb 0x192236cc6d911ba 0x1aac36146498d46))) (q (q (w 0x1652470c65b11bb 0x1bea471c5f30d4a 0x1afc35e48e58b06 0x16e4474c6a511cf) (w 0x2392475c5250b2a 0x182374c6e911be 0x2dc36c48df8562 0x116c2dd46d98dd2)) (q (w 0x1b942bc86f08dd3 0x1ae635d86b891cb 0xa1a310c5ef0c41 0xb1411548ed854a) (w 0x16ec1d285b891df 0x23c62f686a8874b 0x23ce31686bf0c75 0x1b0c2f6862f0455))))) (q (q (q (q (w 0x237646e85b891eb 0x18230ac6770c29 0x1aec33c48f78a22 0xe7e1cf85b691f3) (w 0x1f247dc5ed0ce5 0x239c33741f783ee 0x16ea47fc5b711fb 0xca41ed490188be)) (q (w 0x149424c848c9207 0x241e292848a920b 0x188a47bc50f11ed 0x116421246238be2) (w 0x19fc35f864a9213 0x24361df84789217 0xe7a487c299043d 0xca4245439d873a))) (q (q (w 0x24460eb8222873f 0x5c05388d30442 0x1afc32b40178d96 0x5e00b88e491a7) (w 0x5a472c41711c9 0x1aac32d401784d6 0x245647083da9227 0x245e194845f1202)) (q (w 0x1b6436788e5002d 0x239616285ba802f 0x5c36a491988be 0xb2c48040178df6) (w 0x246e34e864c8dab 0x69248ec1850345 0xf541ae41f983f2 0x248608b88f6923f)))) (q (q (q (w 0x1812491c2af0441 0x127c3cf4605887a 0x12dc3d54925893a 0x1eba492c9251056) (w 0x1812493c82f096e 0x21fa494c5b30562 0x12dc4424927924e 0x1264428492b906a)) (q (w 0x12bc3d4492d909e 0x12c441444bd897a 0x12f649384bd0f3e 0xc7a493c3950645) (w 0xacc46f431f872a 0x16cc22588f68567 0x237c22482b291bf 0xe24191492f8bae))) (q (q (w 0xd844614931861e 0x108c07880f506ca 0x6b60d581ad084a 0x14d4305866d0d25) (w 0xc143a4453580d2 0x62f380008c17 0x236a2f3c5fb00a1 0x17ee047808d0b92)) (q (w 0x69a336c28f05e1 0x1dac3a084cd04d2 0x234044856d0af6 0x4fc16182f28d27) (w 0x1a4e0b0869291b7 0xefc246890b068d 0x1d4c3ac81710652 0x1024208819d0e96)))))) (q (q (q (q (q (w 0x1d043a782690826 0x15ec2bc84830ed6 0xf9c04680890ada 0x1d9c28f849902c2) (w 0x8ba0cec7630d26 0x14642b14347816e 0x15c02a853f0bf6 0x1a202ac08f011a)) (q (w 0x14fe0a185198bfa 0x17f611588dd0c5d 0x9a4349c57b0e81 0x15b43b584c7034e) (w 0x234044819d0ec2 0x1543b3419d82c2 0xca41df87730ec2 0xf741ef834d08be))) (q (q (w 0x17cc2f786570c9a 0x51406986110c26 0x1d2c3ac84b70076 0x15e43a784130822) (w 0x169c11a83e7016e 0x9943a4825d0e86 0x1d4a02ac26b0e7a 0x15e402a874f0812)) (q (w 0x18b435f861080ab 0xca42c08760869b 0x184c2f7864d0692 0x1d24127814501aa) (w 0x88c04e821f055e 0x12dc01d85730ede 0x105c3a587590e7a 0x15e43a784130822)))) (q (q (q (w 0x15e43a740d587ce 0x3543a984090693 0x1d040b0848300aa 0x1560ce873f02c6) (w 0x35605b82bd0459 0x1540cec56d0ed5 0x120e12a859480ab 0x1542263c52b0919)) (q (w 0xefc2a545a7877e 0x184622f85b68bdf 0xca4309c52b0915 0x19362c287428c5b) (w 0x190246ec3dd016e 0xb0437445f18be2 0x14c1e9844e8c83 0x18b43b0490b80ae))) (q (q (w 0x16da499c4970982 0xaec2dd49358a3a 0x24e629085b6926f 0x153249dc45908e5) (w 0x14142b2493d840a 0x14e6047808d0a72 0x1d7249fc0b707b9 0x1a924a0c74f0af2)) (q (w 0x51423a494391a6 0x17cc3378474928b 0x2dc0a283dd0cae 0x58e0b1821c8be7) (w 0x1d7210ec8fb0d51 0x19dc31948fb8ada 0x14142a249478cbe 0x252e16585be9293))))) (q (q (q (q (w 0x1b0c4a6c6ab0d01 0x18be355862e929f 0x23d447249518d86 0xefc23948f5858a) (w 0x25560bd848c92a7 0x125c26889578e7e 0x17b436185b692b3 0x14942db45ed8d02)) (q (w 0x173c260856692b7 0x158a4aec08f011a 0x23c04685670b5e 0x2586143874692bf) (w 0x1cf24b1c8fb0ed5 0x29c13b4965828a 0x28c112427584ea 0xefc1ff847292cf))) (q (q (w 0x25ae28f848a92d3 0x25b63b785730eb9 0x1af44b7c6bf0d29 0x19ba4b9c54b12e3) (w 0x97c181497591a6 0x25de2b8874084bf 0x258a4bcc6770ce9 0x18cc11649638812)) (q (w 0x1dac32f82410cee 0x32422c841707ba 0x1d243a189630ea6 0x1c1415d82d305b6) (w 0xb4e05683e700d6 0x32c04c88ed12ed 0x15fc2c585890ed6 0xb4e035870505a6)))) (q (q (q (w 0xaec15e83030e91 0x182a16dc08d0116 0x9f4116828d0482 0x14e43b181ad05b6) (w 0x18cc4b487670b92 0x19dc31b86650cde 0x195c32f86bb0d7e 0xf743a5876b0cb2)) (q (w 0x32420a841701b2 0x1ac38286cb0e86 0x1c0c046808b00fe 0x1d4c22c80ad07ce) (w 0x17ec3b340d98b16 0x125c25384b90ec2 0x87610e859485b7 0x36229cc14508ea))) (q (q (w 0x366169874712c6 0xbea169c8fd08e9 0x1d043a482af04ae 0x11d42b882bb028a) (w 0x17ee046808b1202 0x5143a485d304bd 0x22c48084750576 0x1b1c2fd876b011a)) (q (w 0x197c35f86770cde 0x1d4c06483dd0cae 0x1ac382873d12c6 0x1dcc22d80ad07ce) (w 0x186c0a3406b81b2 0x18242ca869105d6 0x79c4af8069092e 0x41c08f839d0a3a))))))) (q (q (q (q (q (q (w 0x11cc48085b70ece 0x1b1c212896908ea 0x19dc332866f0d4a 0x195c32f86bb0d7e) (w 0x1d2c3b583dd0cb2 0x102c20a84170ea6 0xf9c381807f019a 0x1dcc035810788b6)) (q (w 0x122a035c0ad01b2 0x197406cc69d0d06 0x51e194811f87b6 0x19cc355865b11b9) (w 0x11643b383bf08e6 0xbae49a877284bf 0x159428289330ec5 0x1a0c36382eb12be))) (q (q (w 0x197432f869d0cee 0x2343b0832907b6 0x173c3b983e7011e 0x11642bf825f0b02) (w 0x104c204874b0ea6 0xf9c39e88fb0ed6 0x238c35e425f8eb2 0x14743ae85b70966)) (q (w 0xbae047808d0ace 0x13b428280550909 0xf6c1a0851d0aca 0x1b0c32b84730b6e) (w 0x1aac35f86790ce6 0x1a9c35486a50d76 0xbac24b85950eba 0x1561f3808f011a)))) (q (q (q (w 0xf6c2ca834508e5 0x1afc32d86a90cde 0xbae36186bd0d56 0x183c3a488e50179) (w 0x182402a86910bae 0xf6c1d0809300d2 0x199432b8423084a 0x1a9c35286bb0d7e)) (q (w 0x1fc4af84970b2a 0x16dc0f3851d0e06 0x116417589010246 0x8744b4405587ce) (w 0x41c02a87670972 0x10543a580cd07ce 0x1dac205875308b2 0x161c3b04055882e))) (q (q (w 0x1afc32b83db0652 0x1dcc16d85950d4a 0x1d2c3b5845900aa 0x105420b82350ea6) (w 0x1ac12f80e30816 0x1d6422784531216 0x22c044805300ae 0x1d3a029c3e70eae)) (q (w 0x15ac2b7876f0882 0x15e303806880ab 0x236202ac05500a5 0x1ae046808b04ca) (w 0x24fc16289470459 0x16da03fc0b7047e 0x38e2928329122a 0x1543b584111281))))) (q (q (q (q (w 0xb042dc405380a6 0x41e34e869a80ab 0x1652091c9731271 0xb044b0421d9286) (w 0x17b4483425f8576 0x16043b084990a4a 0x1cf216dc75d064e 0x1344075873f049e)) (q (w 0x2241aa835b07aa 0xbae11a808f0116 0x109448080ed04bd 0x1aec33b86650d8e) (w 0x11cc1a0c6710cea 0xbac3a583ef077e 0x14c2c1875305b6 0x1d242e787670b62))) (q (q (w 0x171c3b9845b0ba6 0x25b422087590eae 0xbae22d834085b7 0x254a1a0c9190c99) (w 0x3ac4b2434587de 0x1cfc10282f30b46 0xd541ad83d509a2 0xe76047808b0112)) (q (w 0x3a407285a3123d 0xf6c05683f30e7a 0x1d2c1ce832707c6 0x1094076825f068a) (w 0x1afc32d86650c76 0x1b0435e86ab0d76 0x22417583410d86 0x16c4029808f0116)))) (q (q (q (w 0x174c3a485cf0ece 0x1d5c2e3877308b6 0xb6c4b684410eb2 0x241c4a785ba84bf) (w 0x160c3a942db8932 0x13441ad425f84be 0xefc102874b0e7e 0x1a7434d854b0a9a)) (q (w 0xb6c2dd83270d8a 0x16043b084990a4a 0x1932175c08f0112 0x16cc27682eb058a) (w 0xbae3ab845b0eba 0x81439e82730e7d 0x8d417882ef028a 0x14944ac874a8683))) (q (q (w 0x16043a98761068a 0x18ec1a085a90b06 0x1aac35f86810cde 0xb1447286c30d7a) (w 0xbac14685850e86 0x1a4a175c75708b6 0x1d74175874900d6 0x1d84295876280d7)) (q (w 0x14742b2895d0a0a 0x255a175c08f011a 0x15a21a0c497099a 0x1b4037895f1292) (w 0x1932036c08f011a 0x1aac340806d0682 0x16043b085b70d86 0x14c035876705d6)))))) (q (q (q (q (q (w 0x1d5c22d85b504be 0x14e4b684410eb2 0x18fa035c1ad09bd 0x15fc3b9406d820e) (w 0x23a42db405380a6 0x97e465865c80df 0xd243ae80530339 0x190c31a40538eba)) (q (w 0x36606c86c4833b 0x14c4b684371281 0x19dc36385b680a7 0x1aac33d42eb8cbe) (w 0xd2610285508683 0x180a1bcc30f06f1 0x162442b439d8d66 0x15ec41e45518afe))) (q (q (w 0x9c1eb45fb8afa 0xd40fb46038046 0x181e15e822a83ef 0xe4c1e34609847a) (w 0x111422380608727 0x112c22480608c17 0x36606c85b88c1f 0x186e05b83f707bd)) (q (w 0xb82319c4670b75 0x145a170c2e300ee 0x1f5a171c05d00b6 0x1ad42dc86358582) (w 0x18fe258893c8c77 0x193635586810919 0x144e289805f0a29 0xa2c14281110719)))) (q (q (q (w 0x195e2b6883c8a2b 0x1b0c29284990c99 0x196e4b7867e8c9b 0x126441e46758a96) (w 0x19ee1dc83548cf3 0x19ea32bc6571089 0x14ac2db467b864e 0x1a060e582848cff)) (q (w 0x1e02341c8e1127d 0x10740744691816e 0x25c42a646938086 0xee4193835a8d37) (w 0x1af627788408d53 0x1344365c41d0b51 0x211c2b9883c8e07 0xefc4b986108e7f))) (q (q (w 0x1d2623183da8e8f 0x1a23a5c1cf0381 0x6e41424069873a 0x141c2848060873b) (w 0x1d3e49085b28a0f 0xbfa3a9c131050d 0x1aec345410d821a 0x18ae355862a8d17)) (q (w 0x3aa33cc679107d 0x1a7434646ab8086 0x8e611c88c88d1b 0x1a762b083ad0ad1) (w 0x3a23aec9710b71 0x92c17847618086 0x10743c0424b828a 0x1d9e01389308ec7))))) (q (q (q (q (w 0x5ba1bcc38906f1 0x940b6416f804a 0xc96013832482db 0xc8a190c0270641) (w 0xd40c84323804e 0x54e04581528323 0x32a10cc08d0431 0xd40c740cb8066)) (q (w 0x31e01980c6831f 0x542064c0330191 0x7140d741518116 0x11e0188046835f) (w 0x1120aac08b02a9 0x22c0a740458062 0x7160468214829f 0x2aa046c08d042d))) (q (q (w 0x23c1e440ab8046 0x85e04783ca842b 0xf321e3c08f078d 0xc402443c9811e) (w 0xcee01b833a8093 0x249a19ec0370679 0x9c18f43cb804e 0x23e0478392804f)) (q (w 0x10218fc265121d 0x21c1e040418032 0xf600c803c8727 0xc5201fc019007d) (w 0xbc197401f803e 0x2f601580bc862b 0x81a00ec01d02c9 0x9cc3494165810a)))) (q (q (q (w 0xcbe1398702840f 0x602045c08b0e9d 0xac05c4181805a 0xf061cb80608173) (w 0x1421e6c5ff00a1 0x189c0f440518c02 0x17fe33b865e83d3 0x185a300c6770cd1)) (q (w 0x190c0f446178c86 0x189e35f866283d3 0x199231bc6bb0c6d 0x1acc30646438d76) (w 0x189635986248c1b 0x18722fcc6a30bf1 0x18e4028461d8d46 0xce019801480a3))) (q (q (w 0x5203ac0750029 0xd400a40318062 0xde01b8014806b 0x52038c0710029) (w 0x1c1400a407380e6 0x197e39080148c73 0x52331c7110029 0x1c9c00a46658e12)) (q (w 0x19de39580148cd3 0x52349c7070029 0x1c5400a46a38e16 0x1aee39d80148d67) (w 0x5235fc7330029 0x1cdc00a47038e46 0x1c1e38680148e0b 0x52384c7130029)))))))) (q (q (q (q (q (q (q (w 0x1c7400a470b8e32 0x5639780148e1b 0x1f2004c00900f9 0x3403e400b8016) (w 0x1060148040801b 0xfa01ec0290079 0x20402040298052 0xf6040803c807f)) (q (w 0x11a014c0810051 0x8402240418042 0x11e0108048808b 0x18e2018c0210061) (w 0x1bb432f40498d9a 0x20636f866280fb 0x19a231cc6d30cc9 0x1bdc33b465f8de6))) (q (q (w 0x199636886928cc7 0x1aca334c6d70d45 0x1c0435d46778dc6 0x1a8e37e86be8d27) (w 0x1c12359c6ef0e05 0x1b6c38346bb8dfe 0x1b3637087088d7f 0x1c32369c6e70e15)) (q (w 0x1be400a46df8dd6 0x1b8e24c8906802b 0xbba250c4a111d5 0x8f40bd822b11e6) (w 0x73c27546ed857a 0xdd418844eb89c6 0x8840eb816c8def 0x1bf605186f98446)))) (q (q (q (w 0x21d442b83f30f21 0x1bf600786fc8dff 0x1c0e1f884030f05 0x1c0c42683f90f0d) (w 0x21b420187888e07 0x13c427e887c8e0b 0x93c11e877889e3 0x1e6411f877489fb)) (q (w 0x22402344fd89fa 0x12c425d8880808f 0x1bfe38186fe8113 0x20c2381c31906a9) (w 0x1c1e43a87910802 0x1c2641384030efd 0x1c241ff84050f0d 0x1c423644058e0e))) (q (q (w 0x1e4234470780ea 0x8c111446988d6 0x1dc236446b804a 0xd2a384c3b50a86) (w 0x16ea385c3bf0076 0x13dc43f470d8596 0x1f52278c4f11122 0x1372388c7f111ca)) (q (w 0x13dc44247138a3e 0x1c3431a4715912e 0xb2c3eb46358b76 0x18d438847198582) (w 0x1c760a284768e23 0x138a390c4b50a71 0x13dc3f145078a0e 0x9143ba47238fce))))) (q (q (q (q (w 0x9543bc4727848e 0xf82393c7270f32 0xab4110472b816e 0xeec28c472f8152) (w 0x6f428a4733877a 0xeac1d8835a8e6f 0x216c22c886a8763 0x117c425473b90f2)) (q (w 0x118c426474f88b6 0x1cee39d874f10ba 0x1ae313861f00d5 0x1f230fc2050dd9) (w 0x1d5c00680090016 0x213c22c885e8ddb 0xacc2d9474f90da 0x1d5e2258449117a))) (q (q (w 0x20e043808308f1 0x8b23b5c0f51185 0x9c42d4476f8596 0x81412482ee8ee7) (w 0x212e2f886c885df 0x230e1f483ef1045 0x230c41d83eb104d 0x23664bc84729187)) (q (w 0x20a246ec17b098d 0x146225fc4b5097e 0x21ca3afc75f0e52 0x16ca471c86f0a4a) (w 0xef42a548e9917a 0x2401a44ff89fe 0xb0440a4035801a 0x21fc290887c91d7)))) (q (q (q (w 0x23ee292881691e7 0x23f641082bd0fdd 0x241e21e88bd1251 0x242e439852110e1) (w 0xf7248ac52b10e1 0x14943e4491f88be 0x24c1ee49218f9a 0x6436c80d08127)) (q (w 0x14ac44540198036 0x249e00586a28037 0x3aa498c00b0c71 0x2c3344933822e) (w 0x1d063a08009001a 0xa5614a814505e1 0xa5249ac387078d 0xf41a542958582))) (q (q (w 0xd2e25687a8807b 0x92a4a0c0f10849 0x85a125c2c1051e 0xb042dd43a98752) (w 0xa3e14782ee9287 0x1f92177c6270cdd 0x1cca4a4c5810b0a 0xe241904733810e)) (q (w 0x5d42464389861e 0x254e280854c82eb 0x255e127814505e5 0x182a14ac24f0529) (w 0x1b9a158c8e90562 0x111c15849598882 0x24e429288868563 0x25341cf495d8b6e)))))) (q (q (q (q (q (w 0x258630b866092bf 0x213a4b1c2110ac9 0x34019496588c6 0x1cbc0ef496d8016) (w 0x8b40f2822e83bf 0x2c00486b283cb 0xe0c00f46b38eb2 0x7941618068803f)) (q (w 0x7cc3a541e5845a 0xa2a161c2870512 0x2212145c287039a 0xc3419e474b8af6) (w 0x25be1e2835a8eb3 0x16cc15a82b711a1 0xad415b806091a3 0x25de265835c856f))) (q (q (w 0x65c06982ed0461 0x19843108617033a 0x12ac01d861b0cba 0x8c60bd80b70652) (w 0xf7c176c25f091d 0x25ee053822087bf 0x7641e0497d84d6 0x88410f85b3014a)) (q (w 0x1b9c2bc86f28783 0x260609d847492ff 0x260e334857b0de5 0xd72373c57d0dcd) (w 0x19a21d4c3590752 0x141427146698af6 0x39c0938152930b 0xca44b5498781d6)))) (q (q (q (w 0x26262bb86ba92d7 0x652068c96101a1 0x15ac35d4961840a 0x26362b686a29317) (w 0xd124c7c5710d45 0x15cc35d499188b2 0x265613282229327 0x8c01282af0449)) (q (w 0x8c0128994932f 0x1400180071306 0x14001898f1307 0x265c4c54995800e) (w 0x1a8c00380050006 0x1c00280031306 0x8ba4c1c9950dae 0xc241b3422f833a))) (q (q (w 0x25662be895886cf 0x180a373c4170dcd 0x1b7c2be86d30812 0xaec07682868813) (w 0x116c2dd898b884a 0xb34059822c932b 0xb3629680688167 0x14b62ee84cb0b51)) (q (w 0x1400389591311 0x15fc38049598006 0x10dc03e845900fe 0xc1f9857d0da6) (w 0x1bbc36d8007000a 0x10244c186e112b2 0x262400380050006 0x263c0018005000e))))) (q (q (q (q (w 0x102600380050006 0x16e2093c1270195 0xaf433649898a42 0x7ec172466d846e) (w 0x26661438080932f 0x15f4369840b0c05 0x1b4400380050006 0x102c1eb499b8812)) (q (w 0x19b414689988817 0x1c002800305e2 0x260c37086db046e 0x142bf898e8cdb) (w 0x19b24ccc003000e 0x4ec0a98129024a 0x8411680ad01ca 0x1b8411b80590046))) (q (q (w 0x256420486d11306 0x1b0c48c40218db6 0x1b9c36840598c5e 0x14001898f0812) (w 0x16436d4409800e 0x266438089830dc2 0x266c37589590dde 0x256448c86ee80b3)) (q (w 0x260c37089990e02 0x19b636d899b0dd6 0x19b436485f10041 0x1c04162840900b2) (w 0x260c37086db1332 0x166301897e8043 0x88a204c2a50449 0x1b5c01180250b42)))) (q (q (q (w 0xc4c680590042 0x863798007000a 0x19a2011c3b509c5 0x14001800708d6) (w 0x11641ee40258de6 0x11ae23185ba80b3 0x68a301c46307b9 0x9744c6466d82e2)) (q (w 0x1401286f30042 0x1bcc3348003000e 0xe0018007000a 0x16a2002c45907b5) (w 0x2dc0674007899a 0x962ec82b08043 0x92067c45f08e5 0x15b432f40258006))) (q (q (w 0x19a608d82208563 0x1b4622f83e900fd 0x884112826902d9 0xac615886a28daf) (w 0xc1236dc56f0da5 0xc2eb82af0116 0x8440b6821e8117 0x22e157808b0426)) (q (w 0x40236dc60f0db5 0x99415846e18226 0x542045c08b0dcf 0x1b6c35146eb822e) (w 0x16c08b830504ca 0x1a8e00182af0092 0x145c36dc1d9043d 0x22c28bc5b3072e))))))) (q (q (q (q (q (q (w 0x1b9c02486a311d2 0x2aa351c003055e 0x74408d860f0782 0xc024821f0442) (w 0x16ca024c6a3055e 0x124130808d03aa 0x22c15780730d46 0x174c15840498006)) (q (w 0x72c0df40498092 0x2362bd865e8117 0x16da0dfc41501c9 0xc45e42b188c6) (w 0xe36001838c8783 0x1812030c00300c1 0xc15946058006 0x1a8e001892e8567))) (q (q (w 0x237a373c00311ed 0xc28a46ef8006 0x182e001860a8a2b 0xda307c0030c1d) (w 0xc03a40378006 0xce001803280eb 0x141a038c00300e1 0xc38345078006)) (q (w 0x1ce00180728de7 0xd2380c0030e6d 0xc49440358006 0x1cde00189068e0f) (w 0x23a23abc0030ead 0xc4b648bd8006 0xade00182b691bf 0x23420efc00303bd)))) (q (q (q (w 0x80c28c40038006 0x23a6463885091a3 0x11d2307c0530c1d 0x8dc11548f78286) (w 0x340048664920f 0x1afa332c73d0016 0x1d0c0058009001a 0x13cc1b084dc8d7f)) (q (w 0x1b9c15385b289e7 0x18239ec4470c16 0x51a3a1c397023a 0x1804363414787ee) (w 0x9a413580448c03 0x24be0ed80609253 0xa8e15082a300c1 0x4644974959843e))) (q (q (w 0x2aa08cc223043e 0x9e08d80270022 0x1f5440488dd1001 0x25b627784dc925f) (w 0xd724bfc2a50509 0x32a4c1c35b0eb2 0x263607580e9012a 0x51a4c7c5770e81)) (q (w 0x15ec3a041478946 0xb4e0a282d29333 0xa224cdc6550725 0xb14464499d81fa) (w 0x2d423383dc933f 0x234610088d088cf 0x1b0a4d0c4631205 0x251c395495f92be))))) (q (q (q (q (w 0x268e22f83f31192 0x18fa4d2c45b11c9 0x23ba3aec5210eba 0x5ec2468687033a) (w 0x247a4d3c23d093e 0x116c2db491f87d2 0x17de2fb80289353 0x5924d5c94f0b79)) (q (w 0x78e17882f503c6 0x99c20a80a70d55 0x26be0538224935b 0x1624d8c15b02d9) (w 0x17743b949b387e2 0x8be1178686936b 0x88a483c2c5120d 0x24e24dbc0a704ce))) (q (q (w 0x4fc29f49b988be 0xd600580348a7f 0x1b320fbc05303ed 0x14c0058009001a) (w 0x2400686628d9b 0x22a331c0530016 0x15fc3a5408b82b6 0x7e184801e9377)) (q (w 0x25aa184c52b0b71 0x94c29c496b8946 0x1bd637a875e8a73 0x8c2390c4030e41) (w 0x1742284231847a 0x43c030405d889a 0x100c29c444d80a6 0x114611f899e8807)))) (q (q (q (w 0x8c229cc2510e41 0x14c01a423187ee 0x1c8602181a4806b 0xc8a3afc043034d) (w 0x26f61ac835b071e 0x2435d49bf867a 0x2706029800b001a 0x10ac089839508a9)) (q (w 0xe1c10b49c38ece 0x7f40cf49c5874e 0x12643d741fd82e2 0x237a4e3c48b093e) (w 0x20ba46fc0530012 0x3fa4e4c49d0932 0x9243cc49cb8132 0xfa449d4799846e))) (q (q (w 0x79c1d185349277 0x189c2dd85b70846 0x14ac4d343a391ce 0x6260c481a28a6b) (w 0x24d2313c327023d 0x9cc35543a7874e 0x14c0cd8044926b 0x27362b687c68337)) (q (w 0x273e3e385730fa1 0xa224e8c4cf0e41 0x4b44e549d381f2 0x97e12f83e09397) (w 0x1e13785dd000d 0xf860bd84ab091d 0x17fc1f7845f1205 0x174c39b448f8d0a)))))) (q (q (q (q (q (w 0xadc45e473780a6 0x2756029843b087a 0x24124ebc2c50b79 0x12324d5c5251356) (w 0x276e2de89d9929e 0x211a4eec3ef1205 0x110c03048478af2 0x1d4a221c053087e)) (q (w 0x344984753826e 0xf04272493180a6 0x76411349df80a6 0x47415c49e183b6) (w 0x25ec11181df03ae 0x14c15141df80a6 0x11f41c882148547 0x149425180d8842b))) (q (q (w 0x8b6162822c81b3 0x278e44e82c51035 0x249e029800d124d 0x16cc4f2c1d90449) (w 0x77a4f3c053056e 0xfe42ca41df814e 0x116448143f984a6 0x10e421a806093d3)) (q (w 0x141427349eb80a6 0xa1409786e093db 0x14c1e046e18512 0xe36029838c8783) (w 0x102030c05300c1 0x14c022404180a6 0x18160298604808b 0x1a8a159c0530565)))) (q (q (q (w 0x14c37346a380a6 0x1bbe02986ee8dcf 0x182a28ac0530a29 0x14c006460b80a6) (w 0x260298008801b 0x141a005c0530015 0x14c380450780a6 0x1c1e02987068e03)) (q (w 0x22f23abc0530ead 0x14c15b48bd80a6 0xe0298002856f 0x1cf2012c0530049) (w 0x14c4ac473d80a6 0x466029811892b3 0x1d0a494c0531251 0x12d43d5405380a6))) (q (q (w 0x12a443d47438936 0x1f1a3a1c7430f52 0xa124f7c5730aee 0x18409782a7036a) (w 0x16042a149f18202 0x8f40b988ee93e7 0x1cf62ea873c93eb 0x9d610f82750449)) (q (w 0x1824fbc3610a31 0x182154c2a9054e 0x40214ec29d0536 0x213a4fcc289025e) (w 0x15cc42749fb8ada 0x1f042bd884e93fb 0x27f64fe885893ff 0x87a287c50f056d))))) (q (q (q (q (w 0x8144ab4a0182ce 0x28162e987569407 0x131e29585ed098d 0x145a4ecc9d90b6d) (w 0x112415b4517855e 0x143c504c5b3140f 0x91c3eb450f8dde 0x9043bc424784a6)) (q (w 0xe72123c2470efa 0xaac030439d854e 0x155c0ee42ab855a 0x14bc16645578ab2) (w 0x14be0e78284859b 0x8622acc8ff08ed 0x8660d281a303a2 0x1b7a01fc5f5007d))) (q (q (w 0x17d600680090016 0xf3236fc4b30f51 0x7540e243cd8c3a 0x1a4a0e2c5670abe) (w 0x212230ec009001a 0x7bc2b246938af2 0x23fe2b6888483df 0x21ea505c4b310f5)) (q (w 0x2343a04a0d8ae6 0x12fc36f879e811b 0x1b7e2e4850e897f 0x102a078c0f10ed5) (w 0x5ac113476b814e 0xe5430782b7141f 0xf6a508c76b014e 0xaaa509c45907e2)))) (q (q (q (w 0x59c0c44a15872a 0xd5c1c383108313 0x14442d94357862e 0x2c30e4387856a) (w 0x285e2b688828c3b 0x26609680990195 0x138a096c2a313a5 0x15cc32f49d3872e)) (q (w 0x227a50dc9c11433 0x273250ec8810ae6 0xff43c145718ae2 0x1e1a4e6c84d106e) (w 0x20ea50fc3e907da 0x273450f878107e6 0x15cc2ba883c939b 0x15d442388828aeb))) (q (q (w 0x89413380aa8aeb 0x117c4364847843e 0x28864538880943f 0x288e42b845f10e9) (w 0x2214512c57b0fa5 0x28a6295811e944f 0x21dc446848f12d5 0x28ae4518859112a)) (q (w 0x1e2c4dc884b1405 0x21bc42887ab110e 0x21ca516c88f102e 0x28be44e885508be) (w 0x28c6437845f10a1 0x21da50fca1f109d 0x28ce451885908be 0x1f4251ac17b13b5))))))))) (q (q (q (q (q (q (q (q (w 0x28de44187d18af6 0x221251cc57310fd 0x9a410f4a3b8ae6 0x20cc515889a947b) (w 0x28061348a009457 0x21ea51fc8ff1141 0x224a520c87d0a56 0x27bc51b401b8036)) (q (w 0x290e131897a946f 0x287450bc56b142d 0x21ec3168828943b 0x228a316c87d109e) (w 0x95c10f4a3b9476 0x1f22523c2ab148b 0x1eac3ff8817051e 0x1f2c4b587bc851f))) (q (q (w 0x21d23e5c7c90f82 0xfd4418885707de 0x1ef424787ca87eb 0x1f043e287d30f9a) (w 0x5a403047cb8f92 0x1392523ca470152 0x1fd2524c1fb03e6 0x14945184a4b8afa)) (q (w 0x29362dd85b9145e 0x20fc3d08521134d 0x1f6c406883d1086 0x253c46e4a4f9082) (w 0x21f43f1830914a3 0x226a529c7a910f6 0x228a52ac89509de 0x29544414a578ae6)))) (q (q (q (w 0x212c14a4a5589e2 0x15ec2bb8882852b 0x296610288149097 0x195c2bc856f1101) (w 0x8ee11d824c8caf 0x8ec3f582371039 0x9360bd85e48477 0x521fdc3fb1099)) (q (w 0xe3c1e34a5b8012 0x99c110435186a2 0x2254295888c94bb 0x1e2414a894294bf) (w 0x205444287a910da 0x287214ac5730ffa 0x87c51b4a618b0a 0x29960b58a3694c7))) (q (q (w 0x135c4f7816b1479 0x16042cb89631456 0xeac18c831b00c2 0xeae23686f3076a) (w 0x1e8a00cc0190d9d 0x200a367c7dd11d2 0x1e6a379c7ff0a4a 0x1eca474c7ff125e)) (q (w 0x22543f6888d11ba 0xc264a78308925f 0x299e440857b0f9d 0x264c32f4a698ae2) (w 0x29ae15182249327 0x29b6089812f01fd 0x11b403d858505cd 0x4dc2e286570b06))))) (q (q (q (q (w 0x29b42ba84310856 0xb9e3b383cb0022 0xb9c21b857f1439 0x4bc1bc842a8b8b) (w 0x2c50c437980f2 0x3400489c11433 0x258e2ee896294db 0xb9c537c4371439)) (q (w 0x29ce2c282e094e3 0x99453ac2ab0441 0xe545388a3714e6 0x1714173843707aa) (w 0x7be0fd81ee85cf 0x88a0fdc3b50019 0x2dc3bd45c584b6 0x4741124a718fee))) (q (q (w 0xca406c4a738236 0x10ce219806094ef 0x150a53cc6110fed 0x10a621484e3076a) (w 0x1f243de8a770f81 0x150a53bc7d30f9a 0xdcc2a14a7b80ea 0x6e427284e914fb)) (q (w 0xd440f74a7f9492 0x4dc1bc4a8180f6 0x15541db800c86f3 0x7be2ab81dd03de) (w 0x7ea2abc1b909d1 0x22dc141842b026e 0x4de18784e91492 0x7ba0fdca6f0cad)))) (q (q (q (w 0xa0c14081dd0ab6 0x132c19041ef8856 0xa8c2cf82208503 0xc8c1ea8437146e) (w 0xa0e1ca81fb05ce 0x16ca524c6050ae9 0x15d4153c2a70b2e 0x292617381fb1492)) (q (w 0x7ba540c5971501 0x10e400980110756 0xb9414d8583086e 0xc342bf842d1502) (w 0x161409b8379061e 0x27ac17381fb0506 0x99411041ef9492 0xa6c0f7816f061b))) (q (q (w 0x13342bf8a8105ca 0x10b409b83790026 0x29242c289eb07aa 0x4de17381fb0506) (w 0x135c5328a6b146d 0x27ac18c81370b02 0xe5452483d5086e 0x4de173828303f6)) (q (w 0x5be444852b1121 0x5bc2928521110d 0x7be15e881482df 0x2062141c4370795) (w 0x152173c8010582 0xe5419043798a56 0xf2e47587fc8757 0x22543f6852b0d69)))))) (q (q (q (q (q (w 0x39a475c807111a 0x3ae07586fd024e 0x49e40382cb0fd9 0x240237ec2cb0fb5) (w 0x2926429887105ce 0x208440786111025 0x2a060db84e894cb 0x2a0e3f882c50fa9)) (q (w 0x87a542c5730fc5 0x6140af4a8782d6 0x1f920c2c1b300e6 0x200a544c7ff0e1a) (w 0x2a2429287e90e1a 0x138c0fa84e89513 0x1be613b86f883eb 0xca545c2bd1019))) (q (q (w 0x15ec4404095812a 0x2a3e1418a1c951b 0x1f6a52cca590f51 0xf3400e4a8b9516) (w 0xf3652587b8803b 0x20dc41d89dd1045 0x240c3f24a4b907e 0xaf43674a918fb2)) (q (w 0xaf63fb87dd101e 0x1e2a086c1110219 0x87a088c851127e 0x23ec40d46cf84b2) (w 0x1fec22f87f691f7 0xdcc0114a938582 0x15453c87fa8047 0x2a242db4a6594ca)))) (q (q (q (w 0x2a5630887fa94f3 0x205a511ca231141 0x202254bc7ff0582 0x14ac54b48fd91fa) (w 0xc0a173c5bb05ce 0xde440943038ab6 0x23aa1bcc86f0ff6 0x16da2adc92f129e)) (q (w 0x1822475c94311f6 0x9ac055460982f6 0x20da54bc225043e 0xfee461882507f6) (w 0x230e3fe85790fe9 0x1f2254cc5730ff9 0x2a7643d8a9b8af6 0x268a54fc265146d))) (q (q (w 0x18243db49a38486 0x1f4a550c7970f76 0x25543db4aa38aee 0x167c1114aa58f2e) (w 0x208430f87ee954f 0x2024447889d0f6a 0x1f8c1658a529553 0x156c4a688e90ae6)) (q (w 0x10b42ba455b8d86 0x2a9c0eb82209557 0x14944d34aa78b3e 0x1ecc40f87ed155b) (w 0x2abe44688831136 0xf54558caa713d5 0x2a3e51b8a8f0aea 0x28c2559c57310d9))))) (q (q (q (q (w 0x299452487110a56 0x1a4c442455b8ab6 0x2ad61e58a529493 0x150a141c283151d) (w 0x1f6a547c4e303ea 0x1e8440688410a6a 0x14d43ee4ab7907e 0x21443d1880f10a6)) (q (w 0x89406f821e9573 0x205427b881881bf 0x2af614c8a429577 0x1f8c40a82c514a5) (w 0xa8c3408a6a94a7 0x2afe0a2878a8d03 0x2b0640b82c50fc9 0x1e52561c9e30fd1))) (q (q (w 0x216c3f788210462 0x2b1644787b5106a 0x223c4448ac11459 0x24e4290869a945b) (w 0x1f9c16288188d37 0x2b260b785b6958f 0x21b2565c48f073d 0x20a4442862d091e)) (q (w 0x23943f3462d909e 0x9143ce48199032 0x1f8a456c8ad0482 0x2072566c81511ca) (w 0x2b0a567c7eb058a 0x2b462dd88191272 0x1ff2173c2e70b6d 0xd1c3c041ef83de)))) (q (q (q (w 0x14ac40c43478fb6 0x7ac17e48198b6e 0x15cc41441eb850a 0x11d455f881695a7) (w 0x202a55fc3ef073e 0x1e7c41587d90c12 0x2acc43b4ad58fe6 0xaf456a8abf1567)) (q (w 0x1b1c317894d12f2 0x28da532ca650d86 0x10dc4f583d5154e 0x7ec1ca84cb064a) (w 0x2b5e45b8282957f 0x2b662b9862d10f5 0x1c2456b8adb9456 0xa0c18c8abf092e))) (q (q (w 0x168c17d47099556 0x16043844aab8602 0x1c1a384c57503f6 0x15e43e347078ba6) (w 0xa55fc5fb0f7e 0x1c2421b8abf0b2e 0x15fc0fd400383f6 0x97a001c0030e13)) (q (w 0x21fa12fc39f0652 0x2b764218ad78af2 0x226a56fc57b0f81 0x23343044ae19472) (w 0x20843f78809049a 0x2b8e44787b5112e 0xe0fd85830005 0x2052572c4cb0649))))))) (q (q (q (q (q (q (w 0x117c5324ae789ee 0x299643b88591146 0xa542b98a1f1589 0x1614113823514ca) (w 0x49455580e5146e 0x7340e5800d1396 0x155c28e853b0aaa 0x125c45b88c503ea)) (q (w 0xf5421c83d1026e 0xa04216843713d6 0xe542c184cd008e 0x132c1c480030856) (w 0x1a0451b422794de 0x28ec2c2855a852b 0x1dc1a8854512c6 0x89c14a80ff00f2))) (q (q (w 0x10e409b84970856 0x10b421b89eb07aa 0x4426584cd0712 0xc1ca85830502) (w 0x4dc14a422794de 0xe5421b89eb07aa 0x1e45478ada826f 0xc3c18c842b01fe)) (q (w 0x125c09b82830022 0x10b411384370872 0x4de53780030b06 0x4da113c16b0445) (w 0x1f6a09bca6f0afe 0x208a140c7a102f6 0x37a141c83b077e 0x1c6447e40df856e)))) (q (q (q (w 0x16742cb8214852b 0xc3e09b8574842b 0x18121a8c1370cad 0xa9e1a8830f054e) (w 0x21221e8cab51109 0x16141e88579156e 0xa9c07f8079151e 0x10ac21e8011092e)) (q (w 0xc8c2688ae50ece 0xc09b8395064a 0x15fc18783510e0e 0x16040fd400386a2) (w 0x75c4f540038006 0xa9e2178432826f 0x1152187c009124d 0x27ac153811d0716))) (q (q (w 0x3f414582870856 0x138c1d98a8e8517 0x2162153c3750622 0x2282191c8330652) (w 0xa6c2974325959e 0x2b0c2928ac08537 0xf21a8c5bb0b6e 0x1054459403d8bf2)) (q (w 0x10ce34686c4885f 0x10e640186b50fd1 0x10f612882530ee9 0x18222ac1cb1361) (w 0x14cc246452f8372 0x3e4297417982f2 0x24c2297c287050a 0x4fc23b45338012))))) (q (q (q (q (w 0x122a23bc8b90726 0x11da298c531065a 0x5ac0ee44778caa 0x1556150820f0372) (w 0x13a2096c12d00c1 0x182096c12d06da 0xa84543455b8236 0x155628485548cab)) (q (w 0x1aca14ec29d0a5d 0x6c4142452f801a 0x7ce0f982868363 0x1a360b6815b0259) (w 0x1ace3b58a151485 0x1812383c65513d5 0x1d9e13082af150e 0x5760f8815d0321))) (q (q (w 0x271410b83ad09c5 0x1b0c317845083e3 0x12340f0854c9167 0x78646581070a52) (w 0x2972060c0c10065 0x16c4f548b7814a 0x24c60a28020924f 0x1ea440a86090fc5)) (q (w 0x20dc1cf882292c7 0x24c43c449b1907e 0x2054436884f0fc6 0x2c006865e9263) (w 0x272e30487ea938b 0x2996140822b0fb5 0x29be30488cd07c1 0x272c4454aab8652)))) (q (q (q (w 0x2ad610682fa9397 0x29d24e9c36d13a5 0x73415c4a7584c2 0xcac05c42b9871a) (w 0xe360b586ce8173 0x441b780ff0855 0x18243d740ff80f2 0x22241b7c81b0fd2)) (q (w 0x2ade2c587ea8d9f 0x2b0e43d85731119 0x2b16420852b1091 0x20d2520ca411109) (w 0x1fd2295c82d0a56 0x1b1454a46fd8dfa 0x47a54ac39f1196 0xf82567c32907de))) (q (q (w 0xc0a56dc6d5129e 0x3a423e898d0266 0x11c138814d0836 0xc0e2ed84cb099a) (w 0x1ee2558c0a71561 0xb2c4d14ae58af6 0x161455887e30f12 0x21b44278329146e)) (q (w 0x15cc41487fd0f52 0x15d42c1842d099a 0x3aa4d1c1fb0996 0x3ae053826b082e) (w 0x1ecc2c28adb0fd9 0x160c42c832910ee 0x201c4198575085a 0x7ec26684cb1346)))))) (q (q (q (q (q (w 0x2b0c0fd857f1476 0x271600489c49347 0x20da558c58303f5 0x26a56dc94d073e) (w 0x294421c40c98192 0x10e644887af0fd2 0x7ea448c00b14b5 0xa9c4c94a518b0a)) (q (w 0xcf252dc1d902d2 0xa9c274835506e6 0x87c08c81cd03e2 0x27ac051859f14b6) (w 0x10bc1eb8045086a 0x7ec26b8413085a 0x4620f8c9a31562 0xc7428d81d90b3e))) (q (q (w 0x135c0fd81f10006 0x147c44b41f19346 0x15cc557433d82de 0x5421b9ca3b07a2) (w 0x74417e83050252 0x9941558597043e 0x10bc21a89eb06e6 0x144c0018927085a)) (q (w 0x135c528849703e2 0x15fc2ba81fb1346 0x3fc19d415183f6 0x89c4f540ff8dee) (w 0x29f415c41f18146 0xaac08c81851502 0x59c500843513d6 0x249c07f81f11326)))) (q (q (q (w 0x13442c182691346 0xf544f040ff83f6 0xeac001831b0a36 0x9a426889a301fe) (w 0x15cc515400383f6 0xc21685830c5a 0x13442ba89a3092e 0x7ec2bf81fb02a2)) (q (w 0x3fe1cb851a8007 0x46643f85251109 0x54644d85251145 0xe5618003146d) (w 0x6162e783870c09 0x23ec38c845f1469 0x208440787d70f3a 0x5ec11e88f483e3))) (q (q (w 0x89e4428a1f0fc6 0x1e9c3f08aad1025 0x1f6a15cc86d10f2 0x89c2bc8849155a) (w 0x1e842bc87a88637 0xae424b81f10636 0x1f5455687f083e3 0x7c440487fd0f36)) (q (w 0x174456e858503e3 0x61455889d50e6e 0x203215cc1fb0006 0xdce40a831b8af2) (w 0x10e21d5c4ef0eb9 0x10e644e83d182de 0x174c26bc2650a2d 0x160c0f84513830a))))) (q (q (q (q (w 0x294421c85130862 0xc0c284970572 0x15e442141f183f6 0x21fc0fd8003030a) (w 0xae60fd8003030a 0x1b0c4a685791361 0x146e0c28adc8873 0x10e629284390c75)) (q (w 0x10e43fb8a950fe5 0x213a38cc6930a4a 0x20a44428a1f01c6 0x1cdc2e883fb0e32) (w 0x18b228dc51b13aa 0x15e443d462d8e32 0x7c43aec83f0e33 0x146c3b3862c83e3))) (q (q (w 0x1344558875d0a37 0x10c452882b903e2 0x2afc00181fb092e 0x20ec24789b083e3) (w 0x16ca15cc823106e 0x10ec30282b703b2 0x7ec2bf81f0891f 0x242be86d283e3)) (q (w 0x21fc2bd87cc8c5b 0xc21b81f08ecf 0x7c625587a88007 0x1f8a156c2ad0cd1) (w 0x14d43f046698af2 0x21e43d3881310e2 0x43c055453590da 0x14242a248f5812e)))) (q (q (q (w 0x352493c5690ace 0x106c3b940d5847e 0x3543c347738bbe 0x7d404584e89347) (w 0x294613985a88117 0x296e20d826b0b51 0x24d253ec41b14a1 0x128c56d4935883a)) (q (w 0x1a4441b4a958a4a 0x15d40c28abe8d23 0x1dec36887d4955f 0x1fec3fb87f11012) (w 0x1a741e34ab18fea 0x293c424469d8ad2 0x221424c8ae295b7 0x205411387a895c7))) (q (q (w 0x2b6c51682278af2 0x22741e88888945b 0x144c2c18a2c87a3 0x2afc24782b7147a) (w 0x15d421d8aaf0afe 0x20f44e482b8945b 0xae641f8849158a 0x16a2574c5791109)) (q (w 0x2afc135848f01be 0x15d421d8003145a 0x37e2ba84310b0a 0x20343df879914c9) (w 0x10ec2be8aa08877 0x1b2431785f1051e 0xf3414a863b0d86 0x28bc1698054851f)))))))) (q (q (q (q (q (q (q (w 0xf36439881b0f1e 0x210422f82d31371 0x20ec41b880d0f02 0x2e4246443b939a) (w 0x1e2c3bc87890932 0x51449f87d68173 0xf6c00b83bb0172 0x247c067808308ea)) (q (w 0x268c3f0457d88be 0x18bc2be88130f33 0x25e4361894d1226 0x213a2bec63b0d8e) (w 0x10ec2be89a38af2 0x2ac40b789cd079a 0x174c2c98a490b0a 0x15e43c443cd8ba2))) (q (q (w 0x15fc2c183cc8877 0xf3606f8575155e 0x24140b580430cd9 0x20fc41e82b9149e) (w 0x87c0b582268573 0x18ec361894d0572 0x9ac5248add02de 0x1b0c4a682b90e32)) (q (w 0x292456e816f0c76 0x16142c188c304d6 0x18142d88abf079a 0x174c557857f0006) (w 0x37e2ba80df0ba2 0x20343c080d50fb5 0x4443f242b9906e 0x2dc48f8812879b)))) (q (q (q (w 0x2b8c447457d81aa 0x1c662bf8a488cdb 0xcb405c80d50cd1 0x247c04183db002e) (w 0x2534317852508be 0x5e31787991226 0x5c3be857d0fad 0x25e436189130c5e)) (q (w 0x268c292863b0d8e 0x18ec361862f0572 0x44200bc525139a 0x28c43f286c31226) (w 0x273414a8017149a 0x117c34189d68107 0x1fc43bd87d50a4a 0x20c3ff87fb0fee))) (q (q (w 0x164c4e68add0b0a 0x1c642bf8737155e 0x29ea05cc57501be 0x5a446284e500e6) (w 0x88410f809f0396 0x9ac30285b10b5e 0x15d455f89d50172 0x2e606f8aaf0afe)) (q (w 0x37e41489c90871 0x15d421885830171 0x14a40bf848c8173 0x118409f84748223) (w 0xcb6136875e8573 0x179c45c81110001 0x76c02941118bd6 0x9e1ea802680a7))))) (q (q (q (q (w 0x248a1b3c38306cd 0x86c11d438384ae 0xa5613c82948477 0xcf221cc3ef13d1) (w 0xfac481433d890e 0x15f602f868088c3 0x279a0bcc49f02f1 0xb3c0f5468180be)) (q (w 0xb3e181877283d7 0x4120f0c49903c1 0xfbc48b430393e2 0x1d7e2da8ad08e33) (w 0xe1e2ea83870c15 0x284219ec5470679 0x129412645d584ce 0x1e6624e839e849b))) (q (q (w 0x2932181c00f0605 0x147c42048b98b6a 0x245e00586d2918b 0x24006800b0ced) (w 0x4d409582068cef 0x10c26883b108da 0x3448b412b883a 0x107429642078012)) (q (w 0x2a64403491784e2 0x27262bb89c0923f 0x23e2b3808f0ac1 0x260a2b3c9470471) (w 0x133452849d7808a 0x27a626885a893cf 0x196c4aa49f184de 0xa0232dc4990c7e)))) (q (q (q (w 0x2a5441180830256 0x115c4d589430d86 0x203442482c11086 0x1cfc0c2883d0b0a) (w 0x2e42fd87bf0afe 0x24fc4a380d48583 0x1efe3c487e30e7f 0x1ef43bb812b051d)) (q (w 0x1edc38c83e900fe 0x1f143dd89210f9a 0x1fe14a84570fa6 0x5e095801715d1) (w 0x146c25180df1069 0x1fc2ba8ad7002e 0x2e41608aaf0afe 0x15fc11340178bf6))) (q (q (w 0x146a00bc0170582 0x1e8c49680830256 0xd44361862f0c12 0x216c40788550fba) (w 0x115c2ba80170f82 0x17ec557857f0172 0x5e3ae88c30b0a 0x1fe2ba87370a25)) (q (w 0x8200bc017157e 0x51411f80d5069a 0x5e00b86568043 0x69c0d181ed0321) (w 0x2e654287ec8107 0x15d206fc5731029 0x8f4477412b8862 0x89e20d898c83db)))))) (q (q (q (q (q (w 0xa3e004800d1431 0x16dc15d851d0e01 0x8042a642c18b76 0x25ac25186748403) (w 0x11d21a6c51f077e 0x1b417a41418282 0xfc069406d8a9a 0x34e194870a807f)) (q (w 0x5c420dc0770431 0xcae195848a8863 0xf648d803d00ad 0xf82289c26b0d95) (w 0x5ac302451b8652 0x76453f839c8bf7 0x87a33ac5fb02da 0x275433a86cb8b36))) (q (q (w 0x10a44e14675854a 0x3fc1ba82a703ea 0xdb42ad822083eb 0x3f4145842b04fe) (w 0x1d4c1b682a284ff 0x9fc011846d151e 0x7d44c980ff025a 0x164c00b826902d6)) (q (w 0x75c53f8284825b 0x4b40b6845503b2 0x2a3a096c593002e 0x3f407f842b0046) (w 0xa841b681f51326 0x274c03040238546 0x1e403885430142 0x6e40dd82e503ea)))) (q (q (q (w 0x9ac47a8289050e 0x4b4011821f044a 0x5c55f85850cea 0x29fc34640238b26) (w 0xa2407c83c1152e 0x3c152897f1402 0x2afc0118575037a 0x2752011c593002e)) (q (w 0x134410c40a18b8e 0x2842ba40f984d2 0x1e52011cabf0046 0x15d2050c821028a) (w 0x2afc01180ff830a 0xa942fd8a3c8047 0x16f2096c593002e 0x1294529416d82de))) (q (q (w 0x21ec43f88850f52 0x161456d85790377 0x4b655f8023025a 0x21cc43883ab0f4d) (w 0x4b42ba41bd90da 0x73c4ce8a96825b 0x16cc1718605091e 0x4b42ba82a50b8e)) (q (w 0x8c2c98017157e 0x20da00bcabf01fe 0xa0426340239346 0x221408c861081ff) (w 0x2afc03f80168233 0x19fc56340178b06 0x1fe0b68ac102da 0x1e5a096c57b0f6d))))) (q (q (q (q (w 0x18fa0b6c237047a 0x7d644487ab09de 0x221a11bc3090c25 0x41c4e3881703ea) (w 0x1fc36186c5129a 0xd410c407f82de 0x18d454185bc83eb 0x269c3ea427f9512)) (q (w 0xa2e3f8879b0ffa 0x85a184c6cf1005 0xdb61ad8359071e 0x10a640c8ac10b75) (w 0x207a215c5730f11 0xb4c2dd40df81be 0x7ce0f9828885a7 0x204c3f086090f4d))) (q (q (w 0x62c0d2446d8ff6 0x1c943ad85188317 0x49c51a448f8de2 0x228c3d987ed02a2) (w 0x8c43f64127911a 0x223441987930f66 0x4ac00b423190b2 0x9c40a682268257)) (q (w 0x14662b98806844f 0x2b9a2a1c9bb0fa5 0x156e3918ac7058a 0x1ea20f8c1f110f5) (w 0x20a443d87e30a36 0x7c4414451b909e 0x129449e41f1924a 0x17ee21587928b7b)))) (q (q (q (w 0x10644f8877313ad 0x133453e46058bbe 0x14ac41546138bb6 0x134413987208a57) (w 0x18fe2bc89c48c6b 0x19d63e2857b10d9 0x4aa346c90b10f1 0x10cc2dc46cf8b02)) (q (w 0x6d4144443389ba 0x13764798884836b 0x1c060dc850909c9 0x1e221a3c347106d) (w 0x8e642787e30472 0x18fc103470b8f8e 0x201c2bb87b8840f 0x2dc11783e08c7f))) (q (q (w 0x8be194817b0486 0x34e1f984a501a5 0x1f8c3fe8021109d 0x2712010c86d0f12) (w 0x9a432a47218af6 0x1ef42bd88288cab 0x1d4e08b81528e6f 0x26323aec75906d9)) (q (w 0x5143c447a78ea6 0x202c25785ee8f73 0xa223e2c813102a 0xa8653582a10396) (w 0x207240cc269146d 0x13dc44f48b19162 0xc3a44fc8931102 0xa82187c9c50ada))))))) (q (q (q (q (q (q (w 0x181c40948f38146 0x12bc44048f58fc2 0x12e625c8828895f 0x129e24d84a71051) (w 0x83e107816b034d 0x1d5a485c16b0341 0x1e643fe491b8b96 0x1e6443649258fee)) (q (w 0x24943f9492d909a 0x18542b68930924b 0x8e2498c5950d5e 0xc4211cc7e303de) (w 0x193c1b3493d866a 0x4f43994367803e 0x6c616e81b0827b 0x2052327c26d0ec1))) (q (q (w 0x1c4c44640218042 0x2232389c8951136 0x14c4f247618916 0x8e611c87c6931b) (w 0x21ea25ac4b50f5d 0x36c17e47af92c6 0x118442640db8602 0xc06437883b104e)) (q (w 0x1fea141c2831085 0x15ec40a446191ea 0x1f8a4cec7bb11eb 0x282c41549a3825a) (w 0x90445544a7894e 0x12b625684b89157 0x12b625684af1061 0x226443f84b3105d)))) (q (q (q (w 0xd2c3d844ad895a 0x12d443f40898112 0x1dfa1a5c0891132 0x7bc3f144af828a) (w 0x80c27a854c83df 0x12d60e581c08407 0x20fa0acc1590321 0x11b443744b98916)) (q (w 0x20be5398a9688db 0x26ae3ce82550ef9 0x1e42448c00d1121 0x15b443f49bb847e) (w 0xd9e1b387129387 0x11c41ec873b0be5 0x16cc22282b68e27 0x174c2d944458ba2))) (q (q (w 0x2ec4aa49c7855e 0x11f205dc23d02f6 0x255a1d6c3ad076a 0x195a0ffc1ff057e) (w 0x287215fc935135a 0x88417c8923065e 0x68a15fc2bf04da 0xcc0658167030e)) (q (w 0xaac50780608067 0xd6c1ac814b071e 0x61e13680430d56 0x82c0d281f705f5) (w 0x6420d1c07b00ee 0x68c0d282fb0466 0x107420a86568347 0x63410581a48467))))) (q (q (q (q (w 0xaac55a8060831b 0x2941ad8359071e 0x52403886ab066a 0x62411980bf0266) (w 0x2fe264826d0086 0x27c2c7858d0195 0x2fc46f8339030e 0x9b402184c9031a)) (q (w 0x8340d140bf8466 0x25418b82ab00c2 0xcc19b89bc8267 0x4c0b3891d0016) (w 0x32c105818a8067 0xd64198833311be 0x35c01980950266 0x10c053809f014a))) (q (q (w 0xafc05f823304da 0x5ac1c880608067 0x10c03c89830106 0x29406280bf0186) (w 0x9b401981490d56 0x4c4df40958466 0x3140a489ad012a 0x8cc021803300f2)) (q (w 0xabc4234033817e 0x134432b409582ce 0x29d2019c033017f 0xcc05383d7072a) (w 0x179444940338466 0x1aaa061c8991116 0x31613680a50296 0xd52065c397089d)))) (q (q (q (w 0xcb206bc3170722 0x1840b5820d017e 0x31404a804901ae 0xcc073809f014e) (w 0x195a05fc04304da 0x82c15780db0ba6 0x193c0a48331001a 0x29c06280950092)) (q (w 0x9b401980e7013e 0x18d432b40d78086 0x3410580d703ee 0x12432781490662) (w 0x27c05380c5012a 0xcc021826d01ce 0x39c0538575017e 0x8cc019804304da))) (q (q (w 0x2562d8897c8067 0x25ec05fc0531411 0x21bc4ad8878818b 0x234c21c40d790e6) (w 0xfcc02c40db8c96 0x2a1c0304059816e 0x1f5c12587d48267 0x16e20a4c7b70ef2)) (q (w 0x1f820a5c63b1506 0x1b8c3ff41498292 0x203a0b3c8030ffa 0x61e3c1884d128a) (w 0x217c43484f710c5 0x62e38a88a28313 0x2a0a0c6c7230fd9 0x265a0d1c8fd052a)))))) (q (q (q (q (q (w 0x7de1448285025e 0x24fc48986c308d5 0x83645988e48417 0x8ce48c895101a9) (w 0x832125c8b31231 0x207c3f688a31466 0x1e1c06a87fa841b 0x1f8a136c8130fc2)) (q (w 0x15cc1ee8789016e 0x8361068792852b 0xafe0c587090311 0x3a217cc39508a5) (w 0x118c0714135826a 0x34e06d80d281c7 0x1b1a06dc5251351 0xffc2ca42fb91b2))) (q (q (w 0x42c17a43179156 0x45c0a742f58286 0x260c03c83b108fa 0x89c03c8214829f) (w 0x16143b9814d059e 0xf5422742158b06 0xb3e1ca822514e6 0xf5a196c57310d1)) (q (w 0x83442c4337942a 0x5660ac81a6841b 0x1dc4c1855d13a2 0xcbc13987a700f2) (w 0x25ba0d3c4170086 0x2ab430e43398996 0xc426881f486ab 0x7d6006800b0012)))) (q (q (q (w 0x16142bf83550d7d 0x151c17481f50a66 0xc3c32f85810cc6 0x7d6006800b0012) (w 0xba653680491331 0x2432f81f50d9a 0x29b20fac00d0016 0xc42cf836d0882)) (q (w 0x2c0068009006e 0x7d4103830f07ce 0x9ac04641f58a8e 0x1b3416280d886ab) (w 0xfdc2978665044e 0x18742fa832907de 0x15fc2c186bf0cc6 0x2401885850b02))) (q (q (w 0x19dc187800d0016 0x29c4c740d983ea 0x2401888df01ce 0x81c1f3800d0016) (w 0x19dc19c852e83eb 0xdc01883f707e6 0xf9c18785830bea 0x2244004800b001a)) (q (w 0x11040a9435b81b2 0x39c0fa81150d76 0x2401888df01d2 0x81c1f3800d0016) (w 0x19941aa835b0cca 0x2c006830f06b6 0xfbc29740e78012 0xc448b82270cee))))) (q (q (q (q (w 0x3418785830bea 0x36444880090016 0x1614073835b0cca 0x106419c40d9861e) (w 0x2c006862c81cf 0x7d435189c883eb 0x1d040248a1a83eb 0x34005800903ea)) (q (w 0x1aec287808c8093 0x2c00485cd051e 0x2662046c207001a 0x161401889e701d6) (w 0x3410384170b06 0x263a0fac0090016 0x160c2c2803101d6 0x24005800d040e))) (q (q (w 0xa3c13987a6851f 0x7d42e785db1382 0x2401884170b06 0x1242c2800d0016) (w 0x9a44c741f5840e 0x14bc2ed84110b52 0x1b342c286bf0496 0x23430e82070092)) (q (w 0x2694297428f899a 0x244c04086c30e7a 0x1bb423186030e7e 0x2dc14786bb086e) (w 0x364006800b0012 0x12436685850d7e 0x206046861d040e 0x14cc11785810cc5)))) (q (q (q (w 0x1afc0fa86650102 0x27142c185f50b0a 0x132c2c081a68103 0x19dc26589bc811b) (w 0x2401b80310102 0x17ca0d3c00b001a 0x1c2437681f588b2 0x107433286d10c3a)) (q (w 0x14bc06c86d3034e 0x19dc07380490d9a 0x2401b80310102 0x1afc2fa800b001a) (w 0x92c33241a78b0a 0xc446f83d5037e 0x1d4c006800b0012 0x104c2bf83590c3a))) (q (q (w 0x161435f85f5034e 0x14bc26580490d9a 0xc4040867701ce 0x2c0068009006e) (w 0x38c37640378b06 0xdc00a80d90256 0x17d40058009001a 0x264a024c6630b06)) (q (w 0x124071807d086e 0x3401b801501b2 0x160c2fa800b0012 0x197a024c6630c3a) (w 0x2c004800d05d2 0x180c23182ea80fb 0x3660bd85fc8103 0x18e407c80490ced)))))))))) (q (q (q (q (q (w 0xd43318525134e 0x1b3401b80150062 0x1afc2bf861d00fa 0x197c39087410b0a) (w 0x1604006800b0012 0x1232005c30f0013 0x5ec35688cb0952 0x5628f85bc801b)) (q (w 0x11ea018c6bd1079 0x1f5a01ac1450802 0x1b0c48980590b0a 0x16dc2c088fa806f) (w 0x174c2e388210b9e 0xdc2c1880e8093 0x20843be845b0092 0x174c2e888130b8e))) (q (q (w 0x174c21b8372806f 0x1f64fc897e8093 0x174c02480371021 0x9ac4bd831a806f) (w 0x174c1528815006e 0x126152807c806f 0x1d403980710011 0x7cc17282868013)) (q (w 0x27cc271407d8202 0x18403c85cf06d6 0x1dc0e083c10012 0x174c2e3858500fa) (w 0x12410f815b0396 0x2944bd86cf013e 0x1f6152826b0442 0x1f407cc3970b65)))) (q (q (q (w 0x27c02481cb00c2 0x87c11086cf014a 0x1f6152826b12f6 0x20bc08d815b0dad) (w 0x1b840e7860f00c2 0x27e15285b3072e 0x16e02d811b0dad 0x18416180970d01)) (q (w 0xe5c007805b117a 0x1b3a0d3c2a50b66 0x69c04f81bf886e 0x16c05586d6813f) (w 0x16e417815b0396 0x16c30781cb0d95 0x1f415281bf0dc2 0x1b44437405b813e))) (q (q (w 0x223c428883f0fca 0x1b4421d40ab8f16 0x149404041a78cd2 0x20e442187db0d22) (w 0x1f8434180d683e7 0x69c0f942078f0e 0x1fbc2f98794834f 0x1cec4e68207034e)) (q (w 0x2ae2c180230156 0x1e3c32489910629 0x3dc18581450c32 0x109421184750736) (w 0x3de47b893b0572 0x1a4441f858f0fb5 0x25e41ed83dd01ee 0x1b0436389130c86))))) (q (q (q (w 0x17ca07bc46b0d86 0x1e343f381a787e6 0xeac5018788840f 0xa3c21287a4851f) (w 0x1b0436486430be2 0x69c3f4428f9372 0x6f4103828f0f1e 0xb9403d837709ce)) (q (w 0xa840fb80ed01f6 0x97402f81d90396 0x259c11086d704d2 0x69e008800f0146) (w 0x1e1441c86d10fbd 0x82c3f040f781ee 0x273407b885d0f0e 0x24413c81a70b0a))) (q (q (w 0x15f436b40f78e76 0x3c15288ed012e 0x17cc3f741a780b6 0xfcc051822104ba) (w 0x21e43ca88850d26 0xdc0d382bb01ee 0x173c2e9807d054a 0x171c0df873b00b6)) (w 0x7bc09f0ba2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14351864145614343290884),(1,1049465171914481850),(2,12618009845614873600070),(3,1121528812863496361),(4,136902218104978),(5,13825851550),(6,13909390027611965939753),(10,111225344855154132972478505),(11,1121522766086627540),(12,1261091464453488645),(13,9150639029325103300719),(14,1541591888941272553707278082113540),(15,1459212463790161989),(16,4543789647590090667758163229081620),(17,14363033686),(18,139103993340097),(19,109964384469141),(20,145140366901257),(24,1053958868621434964),(25,905329640121639065),(26,12986944721040743866393),(27,9482766001494182764608),(30,38822297000145119375525636012678427770286321565702),(31,7870268199237872552337504540499990),(32,13423018121),(34,11275534473),(35,13423149193),(36,76472601713314080195051666),(40,15089778950057228369924),(41,1941693),(42,1720444884026400827),(43,14610172612439680614406),(44,12618009845614806229017),(45,1139547607473234066),(46,138553499271380),(48,13691617436),(52,14351918195407746891782),(53,68623626614880074342120250253401702404),(54,2292184664666115886695801392857120),(55,207266465562718),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,1139547607473234073),(63,39881586526905183903981361512636465222),(64,4685968440714922221590),(65,574473698252265855907775398024),(68,136350717059177),(69,1062978718233215141),(70,41377109984181809587121216345142010009),(71,633898146676441619514552549552),(73,12617996333166656446483),(74,9482766001495927595161),(76,117659959255191),(79,1153060609539399861),(80,9371810764144247578657),(85,42208039780443128587365056459689885761),(89,11437553313642614874137),(92,16912924726),(93,272378244514415684236087730212),(94,10256632915856673923090),(95,1153060607123497141),(96,968380583385440407),(97,886440030384639507981885308966),(98,9445872493555353034905),(99,963870386017198226),(100,64684246675878904845205651),(101,1067476271620587676),(103,12987079838376420630608),(104,103668635911126749116792840),(105,279805582297429244527849578521),(106,11437373174605591011353),(107,115461787800176900075946078),(108,38387453520365542636445737),(109,14093884491596093464667),(111,16913006656),(113,38387564200845929960104009),(115,9187564039926101622920),(117,616558824954601489610138919048),(120,15121510078609214046209153087049875460),(123,76473745533047139398893655),(124,140754468577468),(127,4300321496928024387048369763893332),(131,3481969),(134,9445602264933326889115),(136,267897727131297790417200844082690896016707963490189316),(140,115461787800107072766091351),(143,33249297426092078463115334),(145,314470926191660846905272549456),(147,42208100627671938140261624919783964766),(149,136904634491092),(150,100067638550582),(153,7527118359970660556956),(154,67405584265705722054123656),(155,120410818977957),(158,18777313034753681551416683047986184196),(160,12986944728738331598873),(163,34156213151731934791540761),(164,6490925728341436736077993987792950),(165,14094177265709348806766),(167,348487696004430096294262829559210600235144),(168,9372081028500267327591),(169,1008911880453079196),(170,1008911880453062808),(172,4706088536082561923127191480361096),(174,126456052408487),(177,93091014622876103306715156),(178,11216124826914795126824),(179,108207716328594869120974906),(182,810740296265965623),(183,1080992568865448047),(186,13208364209916566904867),(188,13208440770560342220841),(192,2089281327771555914135819929124868),(194,1139547611097424053),(195,871577495398877371008102891606),(196,1135035763588440154),(197,1144052859521712237),(198,1135035761172521014),(199,1035927981531660455),(200,1035927981531652258),(205,101716705083529),(206,3547447),(209,1144019870952112191),(211,1139547607674609845),(214,7017978670444999372165796690182148),(215,1342104578082299938),(216,1148521271623278765),(218,846779545894019226),(221,628946084140262217374934302820),(223,16980582619),(226,633898146676441610717519790248),(239,76170185867533629189955737),(240,15680241428791552679983),(241,6491123774564741343056225133461536),(242,7890624882221308542132586534797318),(244,130870278536229392593797158),(245,9445602263834016809135),(246,11437553318590417281062),(247,864793395251150911),(248,126457260343401),(249,326707298047946660652223898515977710264404),(250,29319808829440772951957529),(252,72241877839983394625495176),(253,2031835),(254,8560118005452406923303),(255,96717644530287048156061721),(256,111225344864161882050142255),(257,111225344864161332294328365),(262,628949710548714122194229330044),(263,72846340749793457857699976),(266,75263934305752916815978632),(267,1080987069898670284),(268,594281343638898662748470952072),(270,1544801199621603384),(275,616562149537548458132774264968),(278,11437553318590484504598),(279,3800421132487614603289),(280,5111736737223203088520806948372545),(281,38386973832963681618944025),(283,4685954937063872184382),(284,767587508972672647001101500516),(285,1116998272918429749),(291,864791194214801465),(293,4685909891719199383577),(294,13208377722364716572713),(303,272378244514546306769840840726),(310,767590531287221683572158758999),(314,614082641869839596455638401188),(319,945858734049574475075058393182),(320,7822239234750920949799),(321,8855446078258770772049),(325,475425196851569623211933753402),(330,103369872876509493860171863),(333,1067459227311104173),(334,8670956115125022998715),(336,7527113854721228750996),(337,112162871140533),(339,628946084214071732561113546947),(340,139101912670395),(341,112163139592373),(342,106115221594269),(344,1720444884026613847),(345,139101912703165),(347,139101912670389),(348,12986944725439729901599),(350,6288116494234704843226664334442552),(351,1135035757414424666),(352,14094370921041806483550),(358,117572721930475793989894150),(359,8265123238055159177380),(361,38386973864501523796967449),(365,38387564200851427920756798),(368,1144019871287689398),(369,131957302050973),(371,115461049885357062149365854),(374,1544791853705510950),(375,2892123),(378,96717644530285398955630619),(380,1135030266031022236),(381,1724931989905801296),(384,846820508370933181112338088030),(385,9335034398176925941915),(388,767595368392479715489584840816),(390,1121502422705283220),(394,12027736546106405347394),(395,930985921866049433854026522689),(399,1121502422638174372),(400,112163609419970),(401,9298122893429356421191),(402,9372062987717371166783),(405,13208364209916567281731),(406,138553095659610),(407,1153058407294771353),(411,7969952812678713352340),(413,1035945575865450695),(414,1144042955796766823),(416,3449189),(418,12987016787982040096841),(419,767587509710524379051856429094),(420,111225344855152482161532969),(421,136355549347945),(422,34156139382774986936344649),(424,945862965659049147835735859294),(427,8560212598639050645640),(435,4036777925441485621473765523532130150613844037),(439,767595366990482119991082410043),(444,945855711513664509613915856992),(449,1139516820879220884),(451,139104395993269),(452,13624737989),(454,846777347407716521),(457,12396716465226540220488),(462,1139539911093215405),(463,13208364209916567281737),(465,68623971425746554798507029469933469702),(466,210015244378174),(467,123159329726664),(468,594281344819634415148780257416),(470,9445809449759787311264),(480,139104127639708),(483,1008921229322191048),(484,1080987069898653896),(485,864793391560163391),(486,846820508001854151458145681496),(488,5152326321277028057713864044576872),(495,31435871735624143372337174),(496,13208332667674530603049),(506,1117015867253129305),(508,13872496536164938293273),(509,1008923978503880793),(513,4464580493531580735513),(514,1117015866313211993),(516,1139513522209980564),(517,968391031027605652),(525,594281343638898659999490498696),(532,115461049885357061880930398),(533,10201571352),(535,959377234703327385),(536,594281343638898659999020548135),(537,4685968450062046019646),(540,12618036870511374032969),(542,756688308402659385),(545,15101239468),(546,1139547610761928885),(550,112161730027669),(552,11437553330685716389913),(554,11476992165),(560,767590531287221683568400334886),(563,12618144951954359705625),(564,1144037465621479638),(565,1720444882751512638),(566,767592345856569750032133455968),(571,4371425195095786384574237888934135576293146630),(577,13872496536165005205529),(583,30226023524740091458338844),(592,38387859393793702656196664),(595,126457259958377),(598,136355549610089),(599,7379382229958327279649),(602,1053937981793280162),(604,108207347312606818652028998),(606,131954818482281),(607,109962438058089),(611,4685954937063872380966),(619,77380587629365828529954997),(622,1144046262451822692),(629,130857655943341),(632,131957099831405),(633,13355951676603929157709),(638,819747501359243321),(639,111225344864159682825822285),(643,1085498367852232860),(647,1153060609002741941),(649,9445854489603344867481),(650,1071985916682657962),(651,77380587588830130597200053),(652,138550948175930),(653,108207347321663501165199460),(661,9371999958214516793416),(662,9187564034978299257016),(664,13208440771110232580175),(666,628944270382426771672642936928),(668,36573732722546267128143897),(671,16118471665027722502496899308154044420),(673,139654688309374),(680,17113743446),(682,8892389092256921264297),(683,1062978718233223341),(684,4685968444013859700768),(685,70729244816905070747426879),(691,12654858281820885524505),(696,1474681),(698,2064596),(702,855786745685713044),(723,111225344855152483302449200),(738,824258248618221716),(746,9335020892327054221465),(755,14315015698961427202052),(756,1582191371073917402547305542893572),(757,14499483139698522718212),(758,197370860912734),(759,111225344864161882050404425),(760,3547457),(761,29319919509905215209267225),(763,215509111078921),(764,3252489),(765,16912678936),(767,3514711),(768,3137883),(769,12618144953603694714902),(770,5050894465009030978569448900337857),(771,11437274092115052650534),(772,11437445232199628939305),(773,16980385964),(774,3186967),(775,16980287660),(776,1720444884026662999),(777,1121528813467279513),(778,3514649),(779,3547417),(781,12617964799721787023385),(783,34155954726159423440871465),(784,3481897),(785,3547433),(786,3186987),(787,60148118277955009947304023),(789,3449141),(791,3449143),(793,1720444882482872351),(795,3416379),(799,138550948823098),(800,14093884482799194873915),(801,3416411),(804,3252551),(806,14130777979743512600614),(810,1121499123700572329),(811,2031828),(813,279807698323495990642088534057),(822,5152311464786228860986334154571889),(826,15033860192),(828,1035944470111920212),(829,7969898771128894758983),(831,1720444883825385566),(832,1153060604975882388),(833,14130629347210839908377),(836,1085496718316355754),(837,3416427),(838,9372026982012914884704),(845,38387564223372725263777840),(846,633898146602654643219580125360),(849,139104395894977),(852,8560262138230790037575),(857,968391030826508441),(858,1720444884026351671),(860,3416445),(871,16711901396),(874,14093884482798926389303),(875,9187325324954648723604),(876,1677910021),(877,1067456478129332397),(879,1148557009375371445),(881,13208440776058035019846),(883,139104396091548),(884,1720444883154198590),(885,123156108132504),(887,1153060609002741948),(889,8855473085557985108026),(890,569483248557709473859642834972),(891,1058466322244468931),(892,614076294640320205283031974036),(894,7822257256847622438975),(895,1117015867252736089),(896,1085498367852109997),(897,65289853509024612403929224),(898,1008889887535693913),(899,8080633273822100234409),(900,2089179),(901,93699647046351407157116990),(902,1720444882952609847),(904,14094177265709348806750),(905,628939429993206891838756544537),(908,4685936918815998287934),(910,12986944728737795022873),(915,819747501359702073),(917,103366625961301252495564825),(919,959372835851509917),(921,2292152470062705267505270049783812),(923,13423247432),(925,1144037465285902431),(926,139104395993275),(929,126455112474729),(931,314470926191660845255535288393),(932,12618144953603694714950),(933,17046683701),(935,1008926177660534879),(939,1153060608600088769),(940,1035945575865442501),(942,39881545962095649261783236684061122696),(943,115461271264300344905031774),(944,108208159050418552149180486),(945,9187455946388218216472),(947,16107602032),(949,968391031027835033),(951,11437553315291949621270),(972,13208364209366677250121),(979,4543794605999561187112303623086216),(983,93700237387198862721843259),(988,684602125451796513),(991,450656117170795977463153827899),(994,911191576139500684301604585536),(997,5152326321277028228868244218740788),(1000,138550545711205),(1036,138555176722601),(1061,2064437),(1103,1135043461243666541),(1106,1736825),(1107,1008923972396154969),(1108,136355549855849),(1109,819747499278868537),(1110,864791195288543289),(1111,12214804534),(1112,16644571200),(1114,15033376864),(1115,846776247090651289),(1116,115461271246303540729077822),(1117,869299194237984922),(1118,1153060608599883932),(1119,3383607),(1120,1697891148137685030),(1121,14228602938),(1122,8634031051746929598548),(1123,11437445230550160171049),(1124,11437373172956122243097),(1125,3481959),(1126,2941239),(1127,13355951676603929239594),(1128,18776927656597554358921924727409786884),(1129,3383639),(1130,1153060608667033781),(1131,1148557009039663285),(1133,96717644530285399425548319),(1134,108203546810446375008264233),(1136,3137879),(1137,8855473106448706035808),(1138,1720444882952658999),(1139,3383679),(1140,7261731582377901772452075353735226),(1141,115461271246285942704291899),(1142,1139515171880214682),(1143,11437553318590484504614),(1144,3449209),(1145,64382827008333724781854867),(1146,12885426229),(1148,3416421),(1151,17046683769),(1152,1720444883154165822),(1153,12618036868861905264713),(1154,13208440776058035019814),(1155,11437553318590417379366),(1156,1558298803491758106),(1157,70124376051731828506411144),(1158,106389641527148872540430368),(1159,869297544769216676),(1160,851281496790900884),(1161,3449175),(1162,8634085102639039438944),(1163,1121528811856863385),(1164,14093884482798926438455),(1165,1148557008972718273),(1167,16912957498),(1168,8855473082259450224692),(1169,1139516820946329748),(1170,108206756962795046262595642),(1171,42540448193913860576739585414705561773),(1172,136901614280841),(1173,1144024264971460649),(1174,108207125960685133325140041),(1175,7261726630617744612908877915062376),(1176,37222724793056812717511004731463893012),(1177,7969822188495894118536),(1179,210019539738718),(1180,1720444884228071518),(1181,12986944727088997507152),(1182,1040442578087477443),(1183,12617996333166656675865),(1184,1558297154224087069),(1185,1720444882952659003),(1186,12986944728738331893785),(1187,2810167),(1188,16710942774),(1189,14093884489946221731895),(1190,3449191),(1191,3137895),(1192,3137847),(1193,111225344864159682825420845),(1194,13208364209916567019561),(1196,918837140670292132),(1197,1720444884228038750),(1198,14094366441079263076446),(1199,14130701413602044862537),(1200,732894659248564768110910160932),(1201,93698835389605563578744891),(1202,963840145957314651),(1204,12987052825575353466953),(1205,13208377722364716834889),(1206,13355951676603929239626),(1208,3137905),(1209,14130714927699797540944),(1210,2892119),(1211,75264524574546076341141640),(1212,3514721),(1213,959370087072440473),(1214,1121513417821560985),(1215,1139515171880214698),(1216,1585355586030780504),(1217,574473699433001613256558190728),(1218,1139543212849717450),(1219,554662426678488025538321612936),(1220,1720444884228071486),(1221,12765993678547601547327),(1222,130304276013204),(1224,12987016787981838770249),(1226,115465181766875636000628827),(1229,14462751801482010001480),(1230,12886376512),(1231,93696436884977388733521945),(1232,103367843513966311968006217),(1233,12215287862),(1234,14093884482799194873911),(1237,7084306412612870471737),(1238,7859218298442515480729),(1239,959370086870974617),(1240,886434589259121454632554790996),(1241,12618117935304666701846),(1242,9187564043775398912153),(1243,959366237774971033),(1244,14093884491596361900119),(1245,9150269673678358126647),(1246,70125667485961969869537416),(1249,16107118704),(1251,1139547610761666741),(1253,767597786244073872459924201513),(1254,1008923978503487577),(1255,16912908340),(1258,1153060608600137909),(1260,4685968447862754492454),(1261,38387453524891684802379814),(1262,12618036870511575359561),(1263,1139541563380416668),(1264,1067454278904684692),(1265,9372026958915654115383),(1268,9445854480807251869865),(1269,14698586284),(1270,9335137999664885350570),(1271,1474685),(1272,9445854480807251943593),(1274,11437553318590417281059),(1275,145655974592827369775372087065332959723524),(1277,14362288214),(1278,16913186902),(1279,14362771542),(1280,1121499673456353443),(1281,96718234970215894479085593),(1282,1139547610694721729),(1283,139102516650165),(1284,1153060608667197621),(1286,15436062822),(1287,6936804533563641110676),(1289,12618117935304666701894),(1291,2064505),(1294,2064632),(1295,1008923972798808159),(1296,1117015867252310105),(1297,9372063005311704694879),(1298,139650057355365),(1299,17047126142),(1300,314469112581547970930959638598),(1301,5152356033651507408396471498244220),(1304,8486511197879192567903),(1305,9372081019710214209631),(1307,2064564),(1308,16107151472),(1309,17047715966),(1311,17047683198),(1312,1144042963648503908),(1313,959372836119945369),(1314,869298094457921700),(1315,64382827035356422594650261),(1316,17047388286),(1317,846820508370933181112338071636),(1321,579425458704555281634485403748),(1322,138554573144173),(1323,139654889193573),(1324,864783495015989297),(1325,9445854489604955480217),(1326,846776247090618516),(1327,9298212981914779746415),(1328,2064567),(1329,138551083073700),(1331,16644472952),(1332,2031796),(1333,918837140468826260),(1335,31132533394999174846930985),(1336,7896044216645155479575),(1339,628946083992616211589131386932),(1340,115461271246282647860666462),(1344,1062978718233108643),(1347,846777897163530409),(1349,7822284278442500808763),(1350,16643981365),(1352,846820507485345285507501449270),(1353,67707741942622137526788159),(1356,12483272762),(1357,126455917625445),(1358,15436513382),(1359,138555176788153),(1361,139650057355389),(1362,886420080894709274208178593844),(1363,1121524412468011156),(1364,5152326320066700285549632944062524),(1365,31133049917344037596487721),(1369,16913268832),(1371,140204376522806),(1372,4746653364357177872984575394488406),(1373,1053947874310463552),(1374,959372836052836505),(1375,1736884),(1376,8486367065098930667583),(1377,16913317990),(1378,9371999948312939389012),(1380,14094393464882962882654),(1381,38387453524891685003911241),(1382,14094177263506634342494),(1383,33249297426093728133210185),(1385,13422796872),(1386,767592344971126034494074978376),(1388,628944270603931833339567120488),(1390,16107864176),(1391,117659824595030),(1392,16913399920),(1394,102266661806138),(1396,17046683733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2223197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x160c07b858110a1 0x1f42c280aa81ef 0x6fc2e785c70ba2 0x27c01b80f7090e) (w 0x1f603d82e4806f 0x23cc19080fb0eba 0x168c2d2805f07ae 0x88436b825d1252)) (q (w 0x69c01b80a30b06 0x3c00880f7090e 0x174c2e385cf00b6 0x3e152809f0ba2) (w 0x1d7403c81030191 0x1a040b485a30012 0x24a4307844b0632 0x884112843707ae))) (q (q (w 0x52a01bc97d001e 0xf4419e866d12e6 0xee42d988bd09da 0xd6438184970b46) (w 0x3c13282691252 0xd6202dc319090e 0x76402285b30b2e 0x183c02d821f150e)) (q (w 0x2a44be83190662 0x152a02dc487006e 0x18bc083836f0932 0x5bc36186c50516) (w 0x227204fc48704fe 0x19ec04f40ab8cda 0x14340dd80ab00fe 0x16ca03fc48709da)))) (q (q (q (w 0xf5439d807f0b36 0x5a410f8265086e 0x16c0048a01008a 0x183c051897d001e) (w 0x260a004c487006e 0x17c10b89290b3e 0x260a01bc4870c1e 0x76402285b30b2e)) (q (w 0x85c01b821f150e 0x121c307805f12fa 0x1ff2004c57f0012 0xde42788150f7e) (w 0x2afa02dc8c51085 0x15ec42f407f870e 0x2ae22388bc813f 0x296c0538aa70885))) (q (q (w 0x9942ef85a88193 0x3ee2318a2881ef 0x16ea0d3c3f108e9 0x20420dec5b703ce) (w 0x180a0dfc8210e12 0x1eca0f3c46b11c2 0x3543c541f78962 0x81e3ff88170fca)) (q (w 0xdc3c483ed109d 0x82e2318868806f 0x161402081590349 0x1c320acc4cd082e) (w 0x201442b84630d06 0x22843c888670fd6 0x1d4039800a834b 0x1cbc155813280e7))))) (q (q (q (q (w 0x1c4039407584c2 0x1ce2b6885e80e3 0x1d2099c5211131 0x160432b4217872e) (w 0x2044334217842e 0xa1213cc8a110ae 0x116c42f427f85a2 0xd4a147c88510da)) (q (w 0xb4619a82c38632 0xba63f0870d0ff5 0x1fbc3da86091011 0x182175c88f1042) (w 0x44e143829b0226 0x17ca01ac3bf0069 0x3c55f429b939a 0x2a02ec6cf00ba))) (q (q (w 0xac216ec2df05ba 0x4bc172430f8a4a 0x217a097c289050a 0x2b4c41942e5865a) (w 0x20ec22d88488637 0x22198c5d10b8e 0x1614209888f0b62 0x173c57488490b02)) (q (w 0x292219ac5830ba2 0x9a419a85a90826 0xaa219ac54309a2 0x12c40ca43398892) (w 0xe541eb4353840a 0x1f603c807c86ab 0xd6e29d853d0015 0xac21b6c3f30e25)))) (q (q (q (w 0x20ea1b7c39f129e 0x7b440643738872 0xf9c05680e9029a 0x6744d083e31496) (w 0x1a14343826b0bfe 0x118c11783e10f02 0x20dc3ed82810652 0x15fc2c185851092)) (q (w 0x1e840958839107e 0x17da074c0471046 0x18f42f581971406 0x18bc14882930c42) (w 0x182411e861f0c62 0x1d343ed82811516 0x20343d082050dca 0x134426588430b0a))) (q (q (w 0xcfc41f837f092e 0x20ec00787f5138e 0x26f20cbc50b088a 0x210c16d832706ae) (w 0x16a43d085cf0086 0x18bc20e826b0c12 0x1c4411986c30f02 0x8c39d87db1516)) (q (w 0x15fc2c185851092 0x1fd4406883b032e 0x2afc00789c7088a 0x160441f812b107a) (w 0x9f20cbc5750a16 0x1bf40d486590c6e 0x13a41468a4b0fea 0xe2c2d9860b00ba)))))) (q (q (q (q (q (w 0x65c2ba850b00be 0x160c41b84630b0a 0x21242c0812b1072 0xfec071405d8afe) (w 0x1742e785d11086 0x15fc2c18849106e 0x20e42ba81971046 0x1762c0812b107e)) (q (w 0x160445b812b089d 0x160c41b80cf139a 0x25e42a782050f42 0x15436286c7020e) (w 0x20ec00782b70fea 0x21242e8805d157e 0x20342e788430b8e 0xcc421140cf8ba6))) (q (q (w 0x23444a98110832f 0x65c07a80f30616 0x20e41988941084a 0x1604095883f0972) (w 0x25343218107107a 0x15436186c10d8a 0xef455f800f0fea 0x1d3438b80cf0776)) (q (w 0x210c2e388490dca 0x20ec2e9880d0b9e 0x160433c40cf8ba2 0x33e06785cf1086) (w 0x33c2928581107d 0x171c2e788491086 0x1f6c14d8780819f 0x1164110825d04d6)))) (q (q (q (w 0x20ec41c8abf106e 0xab20cbc80d0b06 0x2afc0cb81ed84ca 0x275445e80ab0236) (w 0x33c02e8abf056e 0xd1c4a3805880bb 0x90c3ed8781106e 0x15d2067c2810fb6)) (q (w 0x6b4467405d80ba 0x23ac36086430d16 0x171c2e983311092 0x2104372874d0e2e) (w 0x3c3fa812b1072 0x17402d8575157e 0x65e41f883d1086 0x20ec141845b0245))) (q (q (w 0x21041b78837081a 0x16c421812b1072 0x48e411805d107e 0x16a42c184d11361) (w 0x253441e88430932 0x212413486b50d86 0x3c3fa81970afe 0x16143ed8575157e)) (q (w 0x16e02e883f00b6 0x160c20e81f3106d 0x212402d83e70246 0x210c01884990afe) (w 0x20f441f812b00ba 0x1643b1405b8b0a 0x16fc36189131496 0xe1c41b873b1076))))) (q (q (q (q (w 0x212456285830dfa 0x13342e7857f0b52 0x3c2c287db00b6 0x1742ba8abf04d2) (w 0x16e0958839107e 0x16143c080cf0f41 0x106420e840f1076 0x16c0958839107e)) (q (w 0x3ec2bf8848819f 0x33c41184ab0652 0x20dc02d87a1107e 0x2104095883907ce) (w 0x16fa067c58300ba 0x15fc4248ac508c6 0x2a2c303862f0d86 0x20e402e800f0fea))) (q (q (w 0xa042c188370256 0x1e843ed823d107e 0x3ee55f880d00b6 0x2afc132852d01d1) (w 0x33c2c2805b01f6 0xc400a40cf8aea 0x2112018c8431082 0xc441f40e98b0a)) (q (w 0x9344a68699101a 0x17442080e90fb6 0x210c02d87a1107e 0x135a018c845019e) (w 0x1742ba80e98bbe 0x3fa07dcabf019e 0x160c2c288490e76 0x3ec3d084a50afe)))) (q (q (q (w 0x16c06788430062 0x174420812b107e 0xc64228581108a 0xd9426f84f50221) (w 0x6b407980f50742 0x13cc24584250846 0x13d40d584de80b7 0x33e452803080bb)) (q (w 0x1c6203fc07f0ae9 0x160c44280230596 0x16043f1887b0afe 0x220400787fd0b0a) (w 0x20a42ba8abf0ade 0x33c2bc807f10da 0x20541e582d281eb 0x3fe28289c681f7))) (q (q (w 0x1b0c4428a411295 0x244c2bf80ff0b02 0x217c0668059006e 0x1f8c00787fd030a) (w 0x15e42b788810b0a 0xdc2898788806f 0x132c2c180230e9e 0x173c03f886d01ea)) (q (w 0x22042ba8abf030a 0x21fc06785790ade 0x202a01bc0cf0af2 0x1804211407f895e) (w 0x109207ac45b05ce 0x29449940ff8c02 0x44617d8942814b 0x2ae05580530889))))))) (q (q (q (q (q (q (w 0x217c071858110f5 0xfac2bc80370d9e 0x38e06785830046 0x15e4071857f1109) (w 0x151c28b40e3819e 0x15d42e98265006e 0x7b445e4123957e 0x48c0c2c5d3055e)) (q (w 0x16ca091cabf0aea 0x5fc0f440cb8196 0x3cc07880690a92 0xd941b1805b09be) (w 0x25040d684250bce 0x217c14784f301ea 0x1c94378887b0256 0x253436483cb0eb6))) (q (q (w 0x1a2c02e86430d86 0x205444280550d82 0x3c3fe887d0246 0x15fc26e8abf0aea) (w 0x15e443680370a8e 0x27a202ac581019e 0x10642c081bb04d2 0x2afc2a380550b0a)) (q (w 0x48c2bf80e31052 0xde01b80cf0af2 0x15d401b85d100a9 0x15e41fe80fa806f) (w 0x1d24354893a80ab 0x160c021802307d2 0x10742c2896309a2 0x244c4bc80550f12)))) (q (q (q (w 0x190436186c70c5e 0x217c2bf8885051e 0x21b42c0887b0256 0x2afc2ba800f0ffa) (w 0x48c40a80e31052 0x2aa011c0cf0af2 0x2afc01b80230ba2 0x11ca011c6570aea)) (q (w 0x280a01bc475027a 0x1a2c2f884df04f6 0x5403686970d42 0x5610281450a3e) (w 0x44a02ac5730f51 0x1ea202dc39700a6 0x12202ec7ad09ee 0x10241448097021e))) (q (q (w 0x10dc00b406d854a 0x15ec3f140178b02 0x1e5c2bd87a8819f 0x38e54e89a3118e) (w 0x1ddc3dd84510f81 0x23411c81490af6 0x1b2431785f101c6 0x8d42a185bf0d86)) (q (w 0x113c39d84130b52 0x160c2c0869d002e 0x14742c2857f0346 0x217a00bc5cf0ac2) (w 0x110401140e392ca 0xaa40e9801701eb 0x47403082b70566 0x8a00bc5cf0b66))))) (q (q (q (q (w 0x8a00bc0170892 0x5c28880fb8c1e 0x43e2098022802f 0x232204dc09b00e1) (w 0xce437741138596 0x10dc09541238b9e 0x52600b84c1027b 0x11b20bfc57b0f79)) (q (w 0x1a142ff89dd0882 0x1f0a0cbc687033a 0x15ec3cb409f813e 0x65c19483e10357) (w 0x133426080230246 0x130454e812d002e 0x21ea0cbcadf002e 0x213c3f188151556))) (q (q (w 0x13340cb87a90ffa 0x8c09180170982 0x160c00b84cb0e6e 0x15ec28787c08247) (w 0xf3c0114197909e 0x160c117884e8377 0x20a443d87e30f12 0x132c26084cd0f52)) (q (w 0x7ce2bd81e9802e 0x7cc3bb822f0f81 0x132c0f4817f0b06 0x7a426681ab002e) (w 0x2a6c0f4812d002e 0x4b60f480170982 0x4b42e7850f0045 0x160c0758a9a825b)))) (q (q (q (w 0x21ec09684cd008e 0x5c260883f0996 0x1a8c011417f8376 0x17fc39e83728357) (w 0xf8453786850fea 0x160c41b41e98652 0x1e843ed880d03d2 0x132c26688231072)) (q (w 0x5fc0dd8149002e 0x118c04f417f8356 0x173c0cb857f144e 0x160c07581230292) (w 0x13342658047025a 0x16140d5817f002e 0x27e1b189f6802f 0x21ca091c45b0cfd))) (q (q (w 0x4b6436887109de 0x248406cc2c501b1 0x121c3dd87970fa6 0x11e44ba893e8293) (w 0x20d41a6888e82ff 0x7a621b8022832f 0xc1417e81290dd5 0x1eec16287d28253)) (q (w 0x8ce0f48a3683e7 0x1a2c242853106cd 0x1b0c3608341129a 0x28ac4fe833f1372) (w 0x22544518ab314aa 0x226c441888d0932 0xf3c21085830473 0x7a42c087090046)))))) (q (q (q (q (q (w 0x131c0fe869a84bb 0x160c5158a3309a2 0x9740b08a3704d2 0x220c44d888d0932) (w 0x160452a88a3112a 0x16b20fec1e90e12 0x21ec08c86c10d72 0x29542c189fd0ae6)) (q (w 0x1c242c08ab3051a 0x8c21681fd03d2 0x7f621680228233 0x27aa12ec43500e9) (w 0x20e020808302d6 0x8c0fe825d0bc1 0x20a12ec70903d2 0x16a42c284170826))) (q (q (w 0x8c08c8a0104ba 0x65c44e40838b02 0x20c51b4119912e 0x20e0f4881903d2) (w 0xc6c56587471111 0x46652a811902de 0x257422b87070005 0xc6c2f7869511ce)) (q (w 0x28dc1348a3b02de 0x13442168ab315c2 0x1c2452a8083092e 0xe2c0802303d2) (w 0x20e52f85731481 0x29c52e81370445 0x7a4041413784d2 0x23a0cbc7090b02)))) (q (q (q (w 0x84c209815900f6 0x133413780070bba 0x21bc48a8878811f 0x1c240f48a3a8447) (w 0x7a40cb8a5684bb 0x65e24387091482 0x250213dc0a7130d 0x1a402881af08ba)) (q (w 0x6be32286470c4a 0x2b72140c44b1179 0x2b72141c26b018a 0x226c3b38283012a) (w 0xa4636085ba8507 0x145a141ca390505 0x29c2e2429b830a 0x11c2c180ea854b))) (q (q (w 0x89c09a821485a7 0x4d62c18271029a 0x28240a6c9e10c1d 0x16ca10ac0a704c6) (w 0x182113c2af042e 0xbfc17e811703aa 0x72c0244117872e 0x46c30784370146)) (q (w 0x1e7412187d68093 0x1dfa08dc4fd0efa 0x2a441ee8903016e 0xfcc0fa42db879a) (w 0x8c6118881e83eb 0x1bca141c2830f1d 0x258217dc5b711d6 0x4406342fd849e))))) (q (q (q (q (w 0x4060088100818f 0x1c2008c0110209 0x25c03840918122 0x3f607e8070812f) (w 0x138a038c0a300e1 0x1c2415340a38a82 0x236309808c820b 0xb6a0bfc3f302fd)) (q (w 0x16d41a842a787b2 0xa6e00b829a85b7 0xbea182c2c90c65 0x92406c42fb88b6) (w 0x92609b812a81b3 0xcc612481e90c7d 0xcbc361894d1249 0x16142e8814b0b06))) (q (q (w 0x20242928a99100e 0x1ffc30988030afe 0x1d7403d8218865f 0x10c20e84d106b2) (w 0xcbc13987ff124a 0x241419381710b06 0x200c29287fd02ce 0x5c17d86c3129a)) (q (w 0xcc43fc832f0ff6 0x15fc0b3c7ff1012 0x5c28c4219923e 0x14040bc87328663) (w 0x23440b3854d0f36 0x50c09f83bb0ef6 0x1c3c23a8473028a 0x126427f86dd0e8a)))) (q (q (q (w 0x1fc43ff88090a4a 0x1b1408386c712f2 0x14942db86c3129a 0x2a64403880908b6) (w 0x59e3fe88030ffe 0x104c2c289f111d1 0x200427785ef0fe6 0x41c0b385d30eae)) (q (w 0x16dc36186c5129a 0x1ff424c88c308b6 0x2a6440388030a4a 0x2b920b3c8090ffe) (w 0x3a63fe802501d2 0x1ffc2c2832f0515 0x1fdc5388080865f 0xcbc2c285830faa))) (q (q (w 0x14940b387fb01d2 0x1ffc54c88071006 0x110446140e99012 0x86402c877a82cf) (w 0x160c3ea828b0fee 0x244c40185250b0a 0x1fec3ff82fb0d86 0x202454c880702ce)) (q (w 0x17bc4f887f28433 0x253408384ef11d2 0x1d5c36186c51002 0x8642db85d30b0a) (w 0xf9c0b387fb08b6 0x1ff424c88c301d2 0x201c40488030a4a 0x230a074c7ff1532)))))))) (q (q (q (q (q (q (q (w 0x201c07487f9086e 0x3a63fe83311532 0x1c48b80470269 0x2fc14041358822) (w 0x3a62bf80e8817f 0x3620b3c4171369 0x160407440d98a4a 0x119416485ba81d3)) (q (w 0x11d41c2853e8433 0x13dc3c4428188e6 0x174121828b8f1a 0x1ecc121879285f7) (w 0x161444f42fb85f6 0x1ecc3c9832f84aa 0x172198c2fb031a 0x634198828b065e))) (q (q (w 0x16140c642fb85f6 0x946128823d113e 0xcbe02e8573102a 0xcbc3d98251103d) (w 0xcbe169802284a3 0x634122889f122e 0x94417d8a5514c2 0x20a2122ca370f66)) (q (w 0x912198c82d09ee 0x1614197424593de 0x94417d8a55122e 0x13dc4274245848a) (w 0x13dc438425190a6 0x9161228a1c85f7 0x205217dc2fb10d9 0x146c0bd852d11de)))) (q (q (q (w 0x21ec278824500ba 0xcc2122c5ab031a 0x1c046855b0e32 0x1b0c317894d048a) (w 0x21ec20b82fb0c22 0x29042d5818b0b0a 0x94427885810afe 0x125c529408d8b06)) (q (w 0x176c30981350b52 0x16142bf818b011a 0x13c42d584170b02 0x2362d5889f0046) (w 0x227c046826b13dd 0x157a046c5930b56 0xf1407386050766 0x94411783310996))) (q (q (w 0x21ec2ee84ed0b06 0x1742c2818d0516 0x13c42088007008a 0x160401185ab011a) (w 0x20628e8080826b 0x221a122c017146d 0x23a197c87b09ee 0x227a19cc02303fa)) (q (w 0xd1e2d5856b0b02 0x15cc09a432f865e 0x15ac2bf889e826b 0x160c128434d8b56) (w 0xd340c5845f06af 0xd362d5856b113e 0x227c1a6813505f5 0xcba09ac5ab0ad6))))) (q (q (q (q (w 0x160c12881351206 0xd362d5856b113e 0x16140b384cd05a5 0x62c04185b686cf) (w 0xd3448986c30afe 0x15ac44f8135068e 0xd9c14583f70b56 0x8c2c18251067e)) (q (w 0x13c42d5856b113e 0xcc4209852c8107 0x227c27882650106 0x27bc01185ab0ad6) (w 0x117c22c82be8107 0xafe2bf818a826b 0x1448986c311ca 0x20c55d83ef026a))) (q (q (w 0x16140c6832f0652 0x156c23540058b56 0x244c36182bf0106 0x13c4309828b0c36) (w 0x16140c6832f0652 0x1600282fb0b56 0x4d614585730119 0xcbc002805d045e)) (q (w 0x162d58585031a 0x4ac48c842d05f5 0x16ac384818b068e 0x23202ec0831576) (w 0x92c0cb828b0f32 0x1b0c4a681fd05f6 0x624384818b00ba 0x16ac2c2818d000a)))) (q (q (q (w 0xd5c0418abb065e 0x17612d897a800b 0x162d580051439 0x9ea046c3330585) (w 0x66c0a7418984ce 0xf1420c85690b52 0x92c0c6419b8996 0x94417d818d8b0a)) (q (w 0xd1c27685830336 0x62c06680831576 0x13c400283310afe 0x162d5856b113e) (w 0x2aec0c5818d04a1 0x142ed82fb0106 0x15ac44f84f10afe 0x15ac44f85830b56))) (q (q (w 0x15ac44f81350b56 0x10442d440058b56 0x25c415840838bb6 0x21f44b5887e826b) (w 0x1edc0b681488317 0x5262da87bb0f92 0x202a0b6c8cd118d 0xfdc395418d8652)) (q (w 0x1934187419b8652 0x116422f81be83fb 0x46625e8118837f 0x2232128c52112d9) (w 0xcf4447415182a2 0x9ee02a87b284b7 0x2dc145c3f703cd 0x22742c0825a857f)))))) (q (q (q (q (q (w 0x21f428f887e84b7 0x15fc12d42c390f6 0x14c0ea812884b7 0x159c02c40538c1e) (w 0x21cc42a87cd0fd2 0x5ba17dc28310ca 0x119a0b7c25b0b02 0x17a212dc30511c2)) (q (w 0x51a058c0b50162 0x160c41a885b0e76 0x13bc00a40b5866a 0x225c410824f110a) (w 0x1e5443c889d094a 0xabc004401581d2 0x1f4c00780150b0a 0x34c41a84130e96))) (q (q (w 0x1ed4435887907b2 0x22740f48795016a 0x160c42d401582de 0x21242c0888f002a) (w 0x196c2c287ee802b 0x2274410888509de 0x9c414d8a26816b 0x225c0b780b50ba6)) (q (w 0x128c56740b5911e 0x160c41a885b0e76 0x5405a87b5066a 0x5bc0f48581111e) (w 0x6ec51d8879113a 0x6ec2208848802b 0x53a00aca3b002a 0x106402285810b06)))) (q (q (q (w 0x2d61e285db0996 0x1d6403d83b30389 0x154c0e484e881a7 0xeb41bb89270a8a) (w 0x1dc2374147838a 0x110c23e814700f6 0x34c07380e1085a 0xf142bf8319063a)) (q (w 0x160405a84190b52 0x1ee2ed84cb0b06 0x1ec1eb80dd12ed 0x132c2ed85a9078a) (w 0x1ee01180b50832 0xa1416c82d70015 0x34e09a854e816b 0x139427483af06ed))) (q (q (w 0x17440558a2481bb 0x151c00a85731146 0xca40bd83de8157 0xfdc42d87ef016e) (w 0x2ac44240e190b6 0x227400b8a3a8157 0x243444e40ab8156 0xb4c51340e790f2)) (q (w 0x38209ac5850046 0x24ac2c0888f0b0a 0x20d42c181350f2a 0x61451d40e18f6a) (w 0x8c209852d002a 0x21e209ac26501c2 0x216c3f7882106da 0xa3455441478f2a))))) (q (q (q (q (w 0x2ac00b800f0012 0x104c2c28135111e 0x24444bd40ab81c2 0x9ac09589eb014e) (w 0xf5c18e82a281c3 0x8a09ac0a712f6 0x16042c18a3b0156 0x53e19383588157)) (q (w 0x2ae44280ab1449 0x21520c2c34f01c9 0x1e3c40d87e901aa 0x38c231832c81ab) (w 0x4c06e40e393fa 0x716060809a81bb 0x4161ba893d0209 0x133409b8041041d))) (q (q (w 0x542cc80be841f 0xa6e0118a3b002e 0x1cec21c897501cd 0x289a073c87910d6) (w 0x16140a3429b8536 0x2ac14d80070b06 0x51c0538aa2828f 0x1f4a151c0171146)) (q (w 0x114c08e85770442 0x228c13983d7072a 0xa8c00b80ab0536 0x51e12e814704ba) (w 0x4dc1eb811d05f1 0x4de13980a712f6 0xf20a3c1470045 0x51432e85290a4e)))) (q (q (q (w 0x39c21c811f027e 0x1ce43b8886b0e76 0x21e41df83ef1042 0x97442d8329113a) (w 0x28ec19a8a05106a 0x227405581930932 0x223c0118147002a 0x562c088850b06)) (q (w 0x8c00a84411475 0x1da201eca3f002b 0x12c24785810ada 0x13c031806500ce) (w 0x15b424740ab809a 0x18c03280670096 0x1db2073c04d009e 0x19c025848f0ae6))) (q (q (w 0x134027806300ca 0x51e29b84e4823f 0x34a12ec45b0d35 0xabc52240d38a4a) (w 0x26dc0b584428537 0xa7c02d85b28547 0x39c2c1876880b7 0x21404380d2853f)) (q (w 0x12c02780ab0dea 0x18c032804d00ce 0x1da2042c29f0ea2 0x1d6a043c0e70afe) (w 0x21c3b880850932 0x12c02780ab0dea 0x18c032804d00ce 0x39c3b480170eca))))))) (q (q (q (q (q (q (w 0x12c0f487548097 0x19441b4404b823e 0x13e1058858809b 0x175c031c7570045) (w 0x1e405a812e80cb 0x6e407d406780ee 0x1c92042c2df050a 0x15cc39240878ada)) (q (w 0x149424840ab8e6a 0x2aa05ac02d005e 0x1c92069c487027a 0x21c39840e78936) (w 0x52069c0d301f7 0xf8a08fc4630afe 0x21c398811f05da 0x1c7c016802b005e))) (q (q (w 0x5c055402d81a6 0x197446580b50e5a 0x1c7c015846307c6 0x1cc2015c02f01a6) (w 0xb4015802f81ce 0xb6017802c8057 0xb4015857f0e71 0xac2c1871a8057)) (q (w 0x1604394402b81f6 0x172c113402b8056 0xae01580fa805b 0x276a017c29903d5) (w 0x1fac292817b0596 0x226444587b11142 0x10b409540879152 0x16ac2c280b88157)))) (q (q (q (w 0x14f42098158816b 0x23c003826f0426 0x1fb400789a2811f 0x2205cc585016a) (w 0x160c004ca070826 0x2d43f680171292 0x33c3db80230b0a 0x252423884390fb2)) (q (w 0x2e453c86c31226 0x543ef84630b02 0x5c2c187dd0afe 0x2e62c280b50fda) (w 0x1fb405c80f50fc1 0x1fb40f48585016a 0xa0a05ac585016a 0x25e41a288890336))) (q (q (w 0x2e636186c71226 0x3a41a889370539 0x161421a80b90daa 0x117c2c0812b016a) (w 0x27f418d857f002a 0x2e60f48ab30b06 0x2acc05c80030231 0x15fc2c1858113fa)) (q (w 0x1040fc40b983d2 0x9bc109816702b2 0x1e26680070672 0x15fc2c0858315b1) (w 0x1cac0c68816819f 0x1e22069c45f0496 0x1e22073c78b093a 0x2534489819b0f32))))) (q (q (q (q (w 0x202c125877e81f7 0xfbc06980e68233 0x92451b40d38232 0x10a4361891301a6) (w 0x161406781f1000e 0x2e40f4812b016a 0x15fc00a845f0b02 0x131c1148236800f)) (q (w 0xc8c1f7849d04be 0x220c4198a5f112a 0x160422f8007111a 0x2d42bf80150b06) (w 0x7a44fe400783d2 0x1c55940cf8b06 0x158a003c1e9019e 0xe9c0e485650b2e))) (q (q (w 0x27ac28484eb09ca 0x1c05c85810256 0x16044f5812a819f 0x7440e98a6281a7) (w 0x16642ce85a10ad2 0x63c134820e81cf 0x1614038816902be 0xf5c51b85810256)) (q (w 0x7a42c0812b01ce 0x17c1e385090a7a 0xdd405c853b01a6 0x1c06784e10712) (w 0x15a42cd819e81cf 0x1bdc038411f899a 0x28dc0758225004e 0x7340e4811f008e)))) (q (q (q (w 0x13a4540808b02ba 0x14241e380e70aae 0x14ec19d80d300be 0x7a405c8007019e) (w 0x160c2c0812b0b0a 0x17ec1f98294800f 0x1b0c489858501c2 0x7a44fe845f1592)) (q (w 0x15fc00a85810b06 0x11e0f48ab3146e 0x220c11c8481125d 0x2b24361894d008e) (w 0x27f4559800308be 0x10842bf80150b0a 0x160c2c0812b079e 0x994296400383d2))) (q (q (w 0x1f44070820d008f 0x104c2bf85851106 0x7a42c185810256 0x203a05cc0070006) (w 0x2ae2067c813037e 0x287c06785351232 0x1e22069c4291462 0x15cc4fe8815133e)) (q (w 0x46c06986c30c5e 0x52c0cb8a3081a7 0x16b435b88e70852 0x9a432a8a87051a) (w 0x15fc00a858501a6 0x144f581e9016a 0x3842c1812b0172 0x8cc02385810466)))))) (q (q (q (q (q (w 0x4ac00384130006 0x115428a40038b02 0x184415d831f0a3a 0x16142c088b914f2) (w 0x15fc00a845f0b06 0x5a408280fc800b 0x27ac1ea828903b2 0xa6418f830d08aa)) (q (w 0x4ac20982650a5a 0x90c02a40478b02 0x14361862f0226 0x1605a857f002a) (w 0x49c44181f71135 0x161402380e9000a 0x117c07085fb0006 0x99429689fd1566))) (q (q (w 0x160c09580070826 0x15fc00a81e90b02 0x1604095843500ea 0x92c2fd40038466) (w 0x10dc55980df13fa 0x4ac001823301c2 0x16042c1857f002a 0xe2c080ab016a)) (q (w 0x6b2002c04b0301 0x179a003c02b0096 0x12c2f540478096 0x146025805080ab) (w 0x1a6025802b00d1 0x15e015804b00ad 0x1cca000c02b0001 0xac0f240ab8056)))) (q (q (q (w 0x12c03540b98096 0x12c1d1406b8056 0x12c16640d38056 0x12c07840e18056) (w 0x12c23b40e78056 0x12c00e40eb8056 0xde0158036803b 0x27e025802b013d)) (q (w 0x3c6015804b035d 0x3f6015804b0501 0xae015804b0161 0x54419185ed0ec1) (w 0x16da025c88d009e 0x160c4fe849712be 0x27c422085a90636 0x15fc00a84110bbe))) (q (q (w 0x2c62928ae0809f 0x15fc00a8441009e 0x27c402580e3141a 0x110400a85830b02) (w 0x16a424b857f0006 0x110413d84110bbe 0x16042208ac28097 0x38c24b89d8809f)) (q (w 0x2d40bd80150006 0x2c422085830afe 0x13c2bf80150882 0x12c20885df0b52) (w 0x12c2208a9e8097 0x13e22885fa8097 0x9ac169813503bd 0x10fc20885850546))))) (q (q (q (q (w 0x37c4fe80b5009e 0x38c1a886c30c5e 0x542c285830006 0x12c2bf84410b02) (w 0x914025c441146e 0x160c2b98230809f 0x176c02780c9002e 0x1604025807b0b0a)) (q (w 0x1e2411788288163 0x2d42c180b1109e 0x1ec2ed804f0192 0xb1415f40b18096) (w 0x1e8c3d2879f0eea 0x160c03d80b10f3a 0xc05a857f002a 0x12c2ed804f0192))) (q (q (w 0x133413480828163 0x20c00b827a8107 0xf7a06fc04b009e 0xca40bd80b707ee) (w 0xaaa071c0b50bf6 0x38c4fe4105887e 0x176c06480170b06 0x37c20880f7092e)) (q (w 0x12c02780830162 0x2c407b84cb0636 0x13c04180170822 0x34430140b18096) (w 0x20ac04e83f70076 0x3dc08284cb061a 0x2184208857f002a 0x160c42880b70006)))) (q (q (q (w 0x176c064878b0486 0x20c05887ab016a 0xee2c0804b009e 0x1ec560828b1055) (w 0x21843c580b70076 0x32404180b110a2 0x160c2c28581009e 0xc05a857f002a)) (q (w 0x1f1a01dc04b0bb6 0x21ec40a87a901b2 0x13e03480468097 0x8a03dc001008d) (w 0x16c074403b8076 0x15fc00a82bb0596 0x1ea202dc5d3016a 0x93441485a909a2))) (q (q (w 0x21f40c5841704e2 0x2a92041c87b0e16 0x1f2420989f10932 0x27fc041857b0f96) (w 0x135a041c16f0046 0x2c62e98a05002e 0x2534058808305f5 0x5bc2df86c30c5e)) (q (w 0x16142c08023140a 0xec39d80b5002a 0x5c2bf85830006 0x27fa02dc05b0ba6) (w 0x15ec53b40838b06 0x106c3d340b19052 0x5c4139804309a2 0x15ec483804b0e16))))))))) (q (q (q (q (q (q (q (q (w 0x2d42bf80150b02 0x160c001803b05f6 0x1e9a025c4130b0a 0x10c26881fd0862) (w 0x1f0c3bb87c704e6 0x2c4209804b0292 0x114417d891313ba 0x160416d86c30c5e)) (q (w 0x160c001803b0e76 0x16c0418585002e 0x2a742bf8015016a 0x19d402d899d0b02) (w 0x23d40f9404b8076 0x5405a804b058a 0x312025c05b0afe 0x1df4041c09504d6))) (q (q (w 0x160c407881100b2 0x2204ac003016a 0x5c01d85830b0a 0x2c608c88248013) (w 0x3ec062c0350f05 0x2c436389790d86 0x2d400a80090a4a 0x15fc01d80030e76)) (q (w 0x16142c1808301aa 0x5c317800f01d2 0x263618913012a 0x213204ac20710a1) (w 0x25400480b184da 0x18bc025800f0106 0x542c082db0d86 0x160c001803b0e76)))) (q (q (q (w 0x161400b805b0afe 0x3e4e780098046 0x72c0e0835f0a0d 0x434142842702b6) (w 0xbc487829901da 0xb2c32180e91176 0x277438c86590576 0xec39d80b5002a)) (q (w 0x9942bf80030b06 0x7b428340178bba 0x1cec321842306be 0x15fc00185830076) (w 0xbfc1fd8980805f 0x3a415d8abd0532 0x16436a89010efe 0xbc32c86710d82))) (q (q (w 0x160428e80170a56 0xec39d80b5002a 0x9942bf80030b06 0xd9c01140178bba) (w 0x244c4ee80590efe 0x5400b85b70d86 0x160c01d873b016a 0x2b0a00bc57f0006)) (q (w 0x5e00b85810012 0xc043c3808f05a5 0xbe413886f0336 0x113404b836b0a0d) (w 0xc3414382ff022a 0xa6438082c10576 0x244c36182e90b76 0x160428e8223005e))))) (q (q (q (q (w 0x1cec05a80150b0a 0x15fc00185830076 0x1e1a017c5dd04ca 0x244c0cd830106ce) (w 0x209c01785b70d86 0x542c0801710de 0x160c01d873b016a 0x14b200bc57f0006)) (q (w 0x5e1328017021e 0xec39d893f0855 0x2d42bf85830006 0x12e028804c805f) (w 0x25f40538417066d 0x1b0c489802f0046 0xec2c1873b0b6e 0xbe2bf8003002a))) (q (q (w 0x2af4053835503bd 0x24132842b009b 0x16c02c8ab280b7 0x2d401783e70046) (w 0x1cec2db86c31226 0x2400a803b0b06 0x8a017c57f0006 0x20cc3c9841d009a)) (q (w 0x223443b89dd00b2 0x16dc3618913005e 0x1cec05a80150b02 0x15fc13280030b06) (w 0x2652017c03b0012 0x1b0c53c80d70532 0x160432c89130c86 0x160c39d80150b0a)))) (q (q (q (w 0x13601d857f0006 0x16c29284170f15 0x13447180590506 0x5c01781510046) (w 0x15fc00a8581001e 0x3e004803b016a 0x3c004800305c9 0x27f2007c0091096)) (q (w 0x160c00780178012 0x5e2c18016801f 0xbe40a824b10d9 0xec00780150ae6) (w 0x5e00b857f016a 0x160c004842b0419 0x161401d857f001e 0x160c004820d002e))) (q (q (w 0x161401d857f001e 0xb4c18e8452801f 0x29c09b811d07ae 0xec001858512fa) (w 0x28dc00784170012 0x27a001c0230012 0x1c2443340099282 0x21d442b8a2308b2)) (q (w 0x5e0998892801f 0x12fa01dc0031439 0x5a026c4971216 0x7a442f401782de) (w 0x22a202dca170ada 0x164c47885950b1e 0x16c003827c8107 0x190c31b83cb0de2)))))) (q (q (q (q (q (w 0x1ff440a89430d82 0xe0c3f1408f8ada 0x1ff42dd870d0796 0x25e2c688a8812b) (w 0x27e07980e109bd 0x1a3c21280070a06 0x11c02886430d16 0x23c4a182930d82)) (q (w 0x2054378856b0ffa 0x14602d83610ada 0x23e3c487051289 0x109407682a1014e) (w 0x1b04363864312f2 0x15b443685710046 0x1c143388140816b 0x174321848f0f12))) (q (q (w 0x2b340de89950432 0xd8c1b08051016a 0x70c2b8805b0046 0x1462b6881510da) (w 0x2d605a89370739 0x21ea047c08f10d9 0x8944b181cb0d12 0x29c3fe859114ba)) (q (w 0x18bc4bc808f0046 0x1ff44a186c30d8e 0x2054028887d016a 0x1b7c442828f0356) (w 0x16c210835f0a8e 0x15c422482b70c1e 0x3262b680230882 0xc6411281690389)))) (q (q (q (w 0x3b441480a70816 0x25e42128969011e 0x15c436086c70c86 0x3462b6886d0046) (w 0x24e42f180bf10f9 0x15c42c980230b6a 0x28fa06bc56d10fe 0x164c06880d70b12)) (q (w 0x3462b6881510fe 0x34406cc589051d 0x112415b805b0842 0x8c220860f0ae2) (w 0x36206fc56d0192 0xb0c03540d98882 0x1ff42ca86a50b1a 0x1c14094806d046a))) (q (q (w 0x13b40ea81cf03b2 0x25c46a821510fa 0x1bc42c985cb1236 0x110422482b70c1e) (w 0x15b4210857101b2 0x50401b406b8046 0x1abc4738979037a 0x22424140378d4a)) (q (w 0xde01b80750f52 0x164c01187890e0a 0x21b443f86f10ae2 0x1ac44286b30ada) (w 0x108406480df01b2 0x70c224857100b6 0x15b401184410c1e 0x112415b8a4280d7))))) (q (q (q (q (w 0x36601185710193 0x1f8c044821d00b1 0x4a414d823504c2 0x172c46a81d503b2) (w 0x37e3c4886d0b26 0x1e2406f80371109 0x164c0d5887f01b2 0x15c422482b70de2)) (q (w 0x213c436860f0386 0x229c02d84210e9e 0x8c220856d00d6 0x265432087fc806f) (w 0x239c04186df110a 0x19c433787e30c86 0x23c12981f50ce6 0x15c422482b70f12))) (q (q (w 0x16c210874f109e 0xdc40a806b114e 0x15b4011844110da 0x2504185804a8107) (w 0xe64489864307b6 0x44436186c10702 0x21f405a87fd012a 0x151c36f888500a2)) (q (w 0x70c22482b70de2 0x10843a7884f0c1e 0x205403588a700b6 0x15b4220886d006e) (w 0x15c40118083014e 0x44fa87e28097 0x26b4023805d0f52 0x24c414813b0286)))) (q (q (q (w 0xd842128345034e 0x1b1c43e864312f2 0x178c06b80bf0d82 0xadc3788593110a) (w 0x183c0e185710892 0x20c4368037102a 0xc2c317804b10fe 0x1d3c453891307b6)) (q (w 0x16c21080230882 0x62b6806b109e 0x2f4120817d0c0d 0x39c24780470c1a) (w 0x1eba028c1210de2 0xf040518a5d00ba 0x2504028836110fa 0x3b404982a10ffa))) (q (q (w 0xadc225835f084a 0x205430781c30892 0x20c05380cd006e 0xc2c1d0862f0ae2) (w 0x1d3c48983dd07b6 0x1104453805b0842 0x15b4035884f0046 0x22ac2ca40018002)) (q (w 0x4ec4d6805d0112 0x19c41a281a71052 0x164c47880010c86 0x213c2b88449056e) (w 0x229c02d84210e9e 0x21b401b881500d6 0x21fc04180230882 0x2302000c56d0096))))))) (q (q (q (q (q (q (w 0x1f8c0bb859503de 0x1ea404488ab0542 0x50c05589ad00ba 0x11cc07688290276) (w 0x10941a281a70572 0x21fc00086670ce6 0x205404180a70096 0x213c3a788a7006e)) (q (w 0xadc0e1886d00d6 0x1bc4224860f0882 0x15b42c980230ae2 0xaca000c05b0842) (w 0x8c2e585b30892 0x15b40008882806f 0x254447740018ad6 0x154075404b934a))) (q (q (w 0x11d41c083990802 0x1f8a028c1450e3a 0x151c04b402f805e 0x5ac112405b8006) (w 0x1ae011860f0b62 0x20e028810b05e1 0x21d422d843710cd 0x1a41cc8558811f)) (q (w 0x60c0e381650c52 0x8ac17982f10912 0x1b2431785f10166 0x8fc47281450d86) (w 0x1a8c3f58325103a 0xe1c43a808f0b22 0x17543c8858d1116 0x444c86df0326)))) (q (q (q (w 0x222a049c0230076 0x24c3d8849f0b1a 0x226436f8a3f1102 0xc011800100b6) (w 0x1a8c256405b8076 0x89c35188a88127 0x1faa04ac0030046 0x1bfc2c78279016e)) (q (w 0x175c2ec88a9002e 0x215c0198791012a 0x8c00180930b6a 0x183c1088128812b) (w 0x2243518898812f 0x8c0018421012a 0x138c05b8080812b 0x85c3f587910dfe))) (q (q (w 0x22a4044858f0066 0x25403280251132 0x8c04981e910ce 0x402d885706be) (w 0x2972012c03b0006 0x2060118065814e 0x183a049c5110c1d 0x1fac04ac259150e)) (q (w 0x8c22088750496 0xec3c880a38002 0x8c032800110ae 0xc012881d00b6) (w 0xec0118a070002 0x1c04f80468157 0x190c3458941084a 0x2402003c9430d82))))) (q (q (q (q (w 0xa8415d80ed01fe 0xd84003880512fe 0xb3c22a81471126 0x215c23f86fb07aa) (w 0xadc24f888b103a 0x219c44087b10892 0x226422586e7086e 0x183c0e180ab0112)) (q (w 0x1104007802510ea 0x401d80030046 0x24f4038400780b6 0x27e01181b50542) (w 0x1b0448c858f0fd5 0x27c07684250c86 0x443382b706be 0x1460ff8050813f))) (q (q (w 0x2504028842f0f21 0x1b2432189790be2 0x20144a186c10d8e 0x21d40078007013e) (w 0x183c22088670386 0x222c4188449086e 0x1ec4044849f096e 0x8c012881d0156)) (q (w 0x16c42b88810df6 0x1e01d80030002 0x2043f581f50f21 0x110415b88750b1e) (w 0x9640e80230892 0x185c0ce80b9007d 0x1640bf86610732 0x21d400786ff028a)))) (q (q (q (w 0x1e4405b881d047e 0x92007c00110ae 0x22644548089005a 0x228438486df10ce) (w 0xc02d8857000e 0x1e01d80010046 0x4003800314cd 0x8c4c6860e800f)) (q (w 0xaec1ce8016804b 0x2dc0d281e704f2 0x1a8c52187910dfe 0x1fac42b88a10046) (w 0x24402402d90ce 0x48427482a11126 0x1154116817701da 0x8d447784250f62))) (q (q (w 0x190c52e8025044a 0x1b04053897b0c5e 0x92c4d287910d86 0x21d4047802d103a) (w 0x110415b88670386 0x299c22484370c1e 0x228437d835f0046 0x1fac2c688570b0e)) (q (w 0x287400080030b1e 0x77430740098006 0xfe1338a0e805b 0x237428e84eb1125) (w 0x256c44c405192aa 0x232c40e86c50d46 0x8c22d80510096 0x7ec433800706be)))))) (q (q (q (q (q (w 0x4004888b02f6 0x17fc02c885680a3 0x246c06186850b12 0x7ec4338009000e) (w 0x4053879110ea 0x16e0118a1d0dbe 0x272c0b089591009 0x5ec311819d05fa)) (q (w 0x13aa044c88b0fd6 0x27e4aa80c30a3a 0x207413b80890d0e 0x228436f889900b6) (w 0x29c3c8824300a2 0x5ec003835f0046 0x1fac07a887500be 0x244458a1d0f62))) (q (q (w 0xd7c04f40518002 0x24445817b000e 0x1024402405b8002 0x6741a989cb02c2) (w 0x226402d86870c46 0x8f402588a10dbe 0x5ec0fd88670046 0x22043f580f510ea)) (q (w 0x4004888b143a 0x9601280368113 0x1b1401280db1141 0x1a8c44c805b1196) (w 0x21d40288089103a 0x24445802301ea 0x1ec450e81fb10ce 0x8c30780010fd6)))) (q (q (q (w 0x189c1884025943a 0x22641ea80710a4a 0xd7c3518383148e 0x118c004888b000e) (w 0x22840fd886710ae 0x17437f80010b16 0x28742208449056e 0x2012028c5910046)) (q (w 0x190c47389951286 0x11d402dc6710cde 0x1bfc028881d028a 0xadc43a805d0f22) (w 0x215c23184490882 0x942c588a10b22 0x28740fd88670046 0x3d450e40258002))) (q (q (w 0x22610a805280a3 0x8c03ac44900e9 0x201204fca1d004a 0x58400e806d1282) (w 0x55c078801f090a 0x80c2f781e10352 0x224c276869b119e 0x20742f180bf1412)) (q (w 0x1b8c27f83a1013e 0x190c3458107120a 0x1b043628341129a 0x21d422d85b70d86) (w 0x1bec0038023079e 0x287410d81fb10ce 0x151c01281931102 0x2444588a10a4a))))) (q (q (q (q (w 0x287401184410002 0x244c21c8550800f 0x222c41880350ce6 0x1c0fd88670012) (w 0x43c8805110ea 0x64c0078ab6803b 0x7ec43385890002 0xcfc0288007004a)) (q (w 0x3e000881d003a 0x3c05382670299 0x3e0128a1d0046 0x3c13085cb0111) (w 0x1c0128a1d0046 0x16c401f400f80a2 0x9400ec0a70c1e 0x8c50e800f1412))) (q (q (w 0x2260fa8550803f 0x183c2d8838d0fd6 0xdc40e801f0f22 0x14443a800f1412) (w 0x7ec4338023000e 0x1e0128a1d0002 0x1092007c0950045 0x190c2f881830106)) (q (w 0x1b2402581c300b6 0x269411f80610d82 0x1ac3f583250152 0x28c0a288570b22) (w 0x112415b80810f22 0x228443a881d08b6 0x1b7c1c3850f0d46 0x287401280071132)))) (q (q (q (w 0x2444586fb0046 0x299c00081fb10ce 0x5b412640018002 0x261f982a6800f) (w 0x15a000c0030001 0xfbc3bf401f8c92 0x18a004c009054e 0x1642a840258b96)) (q (w 0x12944aa86850bfe 0x9843c887eb0f62 0x2a343e7826304ae 0x147c384886710ea) (w 0x45c44988991116 0x299a01bc0f50b96 0x8d400387b104c2 0x226417180cb00a6))) (q (q (w 0xaec449888b0e12 0xdc07a82d50fd6 0x1e2e585b3004a 0xb8c065821514cd) (w 0x9407a8709000e 0x1e2c385cb0b66 0x622012c5f900ad 0xde0218267014a)) (q (w 0x10e4fd83f11169 0x183c21b81b701b9 0xc0c0da404b8892 0x112430784370552) (w 0x15e5028a6880a3 0x1b417b80491245 0x10dc30781b9073a 0x21c40240598eae)))))))) (q (q (q (q (q (w 0x209c496886e80b7 0x1ae2b6882880c7 0x2092036c0010865 0x41284081818a) (w 0x21e21e89aa8107 0x108a04ac50f14cd 0x1cc433409f8002 0x105401b40738006)) (q (w 0x2bc00240338066 0x15a002c76f0166 0x112c028403780b2 0x7e00f831480a3) (w 0x158a02bc52500dd 0x12ec0cc406f874e 0x15602a899a8147 0x1ea052c5230401))) (q (q (w 0x228203dc36506c2 0x3a44024015802a 0xb143e289e28157 0x2ce1af8422815f) (w 0x11cc23a83bf00fd 0x2d6321809e80ff 0x56c25a40b78d82 0x2f605b85be8173)) (q (w 0x1ca061c7b91029 0xc45840c58e12 0x1fac4dd881c8197 0x22a206bc003048e) (w 0xc26a40d98006 0x376001888081b7 0x222a06fc00309a5 0xc3c840e38006)))) (q (q (q (w 0x3a600187ce81cf 0x107a075c00310ad 0xc41840f18006 0x3de001889881e7) (w 0x224a07dc0030fd5 0xc2f140ff8006 0x42e001881c820b 0x21d2086c0030df5)) (q (w 0xc3d8410f8006 0x45600186fe8227 0xfd208bc0030809 0xc13a41198006) (w 0x476001823a8237 0xc9208fc0031441 0xc44f41218006 0x4a600184ac824f))) (q (q (w 0x1be202dc00300b5 0xc003412b8006 0x23e001808e800f 0x29a2099c0030695) (w 0xc04a41358006 0xe001801a812b 0x85200dc70501b9 0xabc07c41378b96)) (q (w 0x236203808c81f3 0xaa02fc05f0541 0x9fc033402b8db2 0x4ee0ed86da80cf) (w 0x82029c5af00a5 0x10dc0394021823e 0x47e210846880e7 0xdda081c4210205))))) (q (q (q (q (w 0x10841bd413d8842 0x526210837c8283 0x42080c4210201 0x172c07c40118842) (w 0x14e220805281f3 0x44a0a6c115030d 0x54645580fb047a 0x3fc07b84ef01b9)) (q (w 0x56602e88a482af 0x17240dd80950061 0x190204ac157024e 0x190c211415b8d82) (w 0x54087815f88b6 0x42c0ad8001012a 0x56e0878095002a 0x476074858f0239))) (q (q (w 0x116c2dd815f0d81 0x78a0afc10f002a 0x19ac31585f102c6 0xa5c08484230cce) (w 0x47431480470286 0xb2447680e101d2 0x434076815f0576 0x42c27d84f909de)) (q (w 0x56c055810f08b6 0x25400a8003024e 0x482023c0ff09b6 0x190c14840e18b1e) (w 0x384213810f08b6 0x3fc00184db008e 0x43c04a801508b6 0x5422d80bc8007)))) (q (q (q (w 0x11e04a80e1021e 0x38624e83430915 0x13e0a1813f009d 0x194c03480ef0849) (w 0x156407080550726 0x190c4bc80fd009e 0x1b0c36086c7129a 0x43402380e30cfe)) (q (w 0x3fc27d84f909de 0x25400a845b0216 0x108a023c003021e 0x16dc360864306c6) (w 0x5402380ff08b6 0x11e001810f012a 0x116c08582c70179 0x43c0018047002a))) (q (q (w 0x49c0188073012a 0x11e09881028007 0x55c01886a30005 0x19a001c1bb024e) (w 0x372018c0770172 0xbbc23a40038006 0x1104093404f8846 0x4ba001c0230006)) (w 0x2ac1c90412 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,75),(1,15704457325),(2,421971238565678108005770425815823108218884),(3,9408979020251944943736),(4,846820507485345317393942691927),(5,13825851550),(6,13909390027611965939753),(7,1139514072100151465),(8,878304192388882523),(10,17046683768),(11,1080992561953177711),(12,1261091464453488645),(13,123155503677529),(14,9482765981702570713241),(15,30830486416546752908083230),(16,554661822215587239716572659732),(17,212),(18,145690525548574),(19,109964384469141),(20,145140366901257),(21,26297014565956549695709207),(22,76473265913198172744007844),(23,67706930267868496132759577),(24,9371999935123900637343),(25,8265100722255575720089),(26,12987016787980630630425),(27,1139539912636768443),(29,252),(30,2080894),(31,6936791018366443921556),(32,13423018121),(33,123159664599129),(34,11275534473),(35,1004404981955256411),(36,9335011870834148286613),(37,1139540463869141155),(38,495230726101522799879695310953),(39,3579091738698311090208),(40,139102516633763),(41,9335119971519661801624),(42,628946384822001464907497087149),(43,1697926886091186270),(44,9335110964320407085237),(45,628946083992490100903155531870),(46,959370087005331609),(47,842272647731691668),(48,13691617436),(49,108207347366707195227783264),(50,959370086871015577),(51,1144017671995867295),(53,13422764104),(54,572017633064214590),(55,596759038729728524000658260144),(56,959373385405841557),(57,16980287578),(58,1139527816666587305),(61,264946674236677399775751061508),(62,1144028117692047542),(63,871570241032122778564464197720),(64,871574472567639334945928429633),(65,1630372891680661605),(66,9408979017502830321823),(67,864783497633407033),(68,77073448655909496176435225),(69,1062978718233215141),(70,8560257641233065255107),(71,9335061424720076275807),(72,13020446739),(73,139104396091605),(75,5192923329040751763448861061218456),(76,117659959255191),(77,873787398487720084),(79,23220437083),(80,9371810764144247578657),(81,732897077432204853901338640392),(82,111225344855154133039587375),(85,12483231802),(87,500937851964820551764427972597618091483191),(88,767590532098905446614180233312),(89,190229135474779),(90,27985166427),(91,25703465051),(93,272378244514415684236087730212),(95,1153060608600088757),(96,968380583385440407),(97,864774698050527265),(98,2089050),(99,963877534856052887),(100,1139527816666587289),(101,1572928),(103,1008923977160843328),(104,42041703699664965328535791244912869467),(105,1022576859977044981695816359966),(106,767595367802183902929842208827),(107,105565331324985),(108,16108011625),(109,131957033582760),(110,983140),(111,131957033582792),(113,15436021862),(115,10201530392),(117,14362280022),(120,1008925627905540248),(121,13422755912),(122,2072801),(123,16107110512),(124,1148557006959288501),(125,12214796342),(127,15704457322),(128,878288799226093659),(129,837756402579759195),(130,1157564758318907584),(131,3481969),(133,12885884992),(135,15033368672),(136,38386973864501524803625019),(137,11275272232),(138,123159664853081),(139,123158725328985),(140,123159665246297),(141,64382384290980105672786084),(143,1144037465621446747),(145,14093884488297558581339),(148,16107765865),(149,58035154771588933066358932),(150,1080992568462647392),(153,16107503721),(154,180),(155,9408979005408537911449),(157,130304477405357),(158,927853687049044059),(160,1053955576194228315),(163,1085497268340842666),(164,1053954476615417947),(165,14094177265709348806766),(166,106393737231308272828137558),(167,8560262138234817019975),(168,100066832949305),(169,1008911880453079196),(170,1008911880453062808),(172,846777347407552633),(174,126456052408487),(186,13208364209916566904867),(188,13208440770560342220841),(194,534850852836411352306643288212),(200,1035927981531652258),(209,1144019870952112191),(216,1148521271623278765),(222,210015244501039),(273,9371999958216127406176),(294,13208377722364716572713),(301,4685869359322552852505),(302,314470926117869365361069744176),(338,959367338091905177),(342,106115221594269),(344,1720444884026613847),(347,139101912670389),(350,6288116494234704843226664334442552),(353,1080992568865316964),(360,70126220906305177406480579),(366,140201558532283),(368,1144019871287689398),(371,115461049885357062149365854),(373,767599599632848366691696312446),(378,96717644530285398955630619),(388,767595368392479715489584840816),(395,930985921866049433854026522689),(400,112163609419970),(405,13208364209916567281731),(413,1035945575865450695),(420,111225344855152482161532969),(429,132507192090782),(444,945855711513664509613915856992),(451,139104395993269),(452,13624737989),(454,846777347407716521),(462,1139539911093215405),(466,210015244378174),(468,594281344819634415148780257416),(484,1080987069898653896),(508,13872496536164938293273),(513,4464580493531580735513),(532,115461049885357061880930398),(540,12618036870511374032969),(554,11476992165),(560,767590531287221683568400334886),(565,1720444882751512638),(566,767592345856569750032133455968),(592,38387859393793702656196664),(595,126457259958377),(607,109962438058089),(643,1085498367852232860),(653,108207347321663501165199460),(664,13208440771110232580175),(668,36573732722546267128143897),(680,17113743446),(682,8892389092256921264297),(683,1062978718233223341),(702,855786745685713044),(723,111225344855152483302449200),(760,3547457),(769,12618144953603694714902),(775,16980287660),(778,3514649),(784,3481897),(785,3547433),(791,3449143),(801,3416411),(832,1153060604975882388),(837,3416427),(838,9372026982012914884704),(849,139104395894977),(879,1148557009375371445),(884,1720444883154198590),(902,1720444882952609847),(915,819747501359702073),(929,126455112474729),(932,12618144953603694714950),(943,115461271264300344905031774),(949,968391031027835033),(1106,1736825),(1110,864791195288543289),(1111,12214804534),(1114,15033376864),(1119,3383607),(1124,11437373172956122243097),(1125,3481959),(1129,3383639),(1131,1148557009039663285),(1133,96717644530285399425548319),(1139,3383679),(1148,3416421),(1151,17046683769),(1156,1558298803491758106),(1161,3449175),(1165,1148557008972718273),(1176,37222724793056812717511004731463893012),(1180,1720444884228071518),(1182,1040442578087477443),(1190,3449191),(1212,3514721),(1215,1139515171880214698),(1218,1139543212849717450),(1220,1720444884228071486),(1221,12765993678547601547327),(1224,12987016787981838770249),(1232,103367843513966311968006217),(1234,14093884482799194873911),(1239,959370086870974617),(1241,12618117935304666701846),(1249,16107118704),(1263,1139541563380416668),(1270,9335137999664885350570),(1277,14362288214),(1283,139102516650165),(1289,12618117935304666701894),(1295,1008923972798808159),(1313,959372836119945369),(1321,579425458704555281634485403748),(1324,864783495015989297),(1333,918837140468826260),(1353,67707741942622137526788159),(1386,767592344971126034494074978376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2223197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x24f2034c38b0291 0x22b408540778632 0xad401f409582a2 0x29c04a860f007f) (w 0xad41c6409581ae 0xc601881008173 0x183a05ec59101d5 0x183a05cc0950172)) (q (w 0x39c152805d03ae 0x25405c8113049e 0x5ac04340b98216 0x88410f80a900c2) (w 0x25411a82b700ba 0x27b2043c4490172 0x116c05b409586b6 0x42c0878073134a))) (q (q (w 0x2e61c380b781f6 0xb1405c801700d9 0xc07f80fb0216 0x42c04480e6802f) (w 0x54062806d81f6 0x1542044c10f002e 0x169c34f89791322 0x81409980c501e6)) (q (w 0x9205cc0f70226 0xd2405280290776 0x17c434b819911b6 0x121433e88f90c46) (w 0x26bc1eb81610626 0x81405c833f082a 0x29c01f81130266 0x183c15a8089019a)))) (q (q (q (w 0x3ec0858087021e 0x3dc00180ff01ba 0x110400b80150dbe 0x46c024812a802f) (w 0x2fc2d8860f0aaa 0x2da012c5050096 0xa636f80150882 0x414062806d021d)) (q (w 0x1b60148017017e 0x38c05d851d13bd 0x26bc2c381610396 0x740898133040a) (w 0x1b4307844b0b62 0x2fc07d810b020a 0x110401480f7002e 0x11d405a8670802f))) (q (q (w 0xa60878117003b 0x7a036c591002d 0x239c3a48123037a 0x19bc1b283631226) (w 0x96c23a804f0ce6 0xcfc03680eb022a 0x1b7c00a845b0052 0x39c0a280ff00e6)) (q (w 0x5c30782b500ba 0x7e220810f0216 0x1cc07f825d0029 0xe340998113040a) (w 0x183c15a801f01ee 0xc220810f002e 0xe00b858b0216 0x116c2c881150039))))) (q (q (q (q (w 0x43c0a2801500e6 0x5c02e80e70216 0x16c422080170b16 0x1652001c003017e) (w 0x88c0a54017894e 0x239c01e81a30dd2 0x7608b80170d4a 0x213200fc56d14a5)) (q (w 0x23fc014c6e908d6 0x165435288e700db 0x215416289888113 0x1d7a052c8530fba) (w 0x35440140b588c6 0x239c05a80a4816f 0x29609485950d4a 0x146a05ac45b05cd))) (q (q (w 0x10e443d40b98ada 0x2ee2b68829109e 0x29601e80a50195 0x1254249806f0621) (w 0x1c408d84c50342 0x110402880550092 0x82037c0930c1e 0x88c03140218ada)) (q (w 0x116422d885a80c7 0x334004814c819b 0x232c469897900c6 0x5c35686a50d5e) (w 0x1bc0104009822e 0x3c402083d7013a 0x1cc0048117014a 0x2604380030882)))) (q (q (q (w 0x86112816b0255 0x241ea83210026 0x16e2004c4490c1e 0x1a3409687e1015e) (w 0x41c473875f08b6 0xf42ca86ad0d4a 0x116c47f40138252 0x20842018794814b)) (q (w 0x239c45a80a50852 0x5c0ae86a5009a 0x154024806f005a 0x4c04980410c1e) (w 0xc2208073022e 0x163400e4013810e 0x110403980090026 0x82004c0870006))) (q (q (w 0x24009c22502d2 0xf5400940098c1e 0x18a004c60f0012 0x1ab4465858f0176) (w 0x12fc2ca86a511a6 0x7604381170006 0x1cc00e85910011 0x11043078009071a)) (q (w 0x21e406684248013 0x15f407682bb0052 0x68c036401d80be 0x1a9432188e7003a) (w 0x12fc08c85950d4e 0x29ac018805e803b 0x239c374803c8043 0x1aa016c1a30d4a)))))) (q (q (q (q (q (w 0x22d401680cb062e 0x743b583210042 0x29c02e803f097e 0x110400180870012) (w 0x1124225860f00e6 0x25fc16f81008013 0x6440d081c90512 0x1c42c3811b01be)) (q (w 0x1cc02881b10092 0x7636f844b0c1e 0x1fc22c8081019d 0x1cc00e80b70162) (w 0x25e435288bf0082 0x110408b85950d5e 0xc04386df0252 0x21b401a887e803b))) (q (q (w 0x15b43c488151052 0x45c2ca86af12f2 0x4a42208003010e 0x27ea010c0090dbe) (w 0x1a41db83271426 0xb7c2e085c30202 0x17c2be868105ba 0xaf44c88ad4805b)) (q (w 0x22d401685870612 0x1abc45f88d312f2 0x21c08c85950d4a 0x4a422580730006) (w 0x17422484410792 0x84053860f007e 0x242c480090dbe 0x234c4d080d28013)))) (q (q (q (w 0xfe4231825b0d4a 0x21343c3886d0966 0x45c43c88271026 0xdc40d9800a8043) (w 0x2e1ad850713be 0x31c17080110271 0x4140058155004a 0x47c307844b017e)) (q (w 0x2ca008c44100e6 0xcec35383110c86 0x334008858f002e 0x1cc00180870042) (w 0x9c08b854709b2 0x12c038800b00f2 0x2fc22081050a1a 0x12005c60f0896))) (q (q (w 0x1fec230886f074a 0x68c43c87870fc2 0x1ba40508474800b 0x25e400c8005014a) (w 0x1abc47388bf0c2a 0x16340d180170d4a 0x1cc0018087004a 0x110408b80bf020a)) (q (w 0x14340258071060e 0x1644004800b0c1e 0x892002c0090016 0xf5c1c485570116) (w 0x183c286844101e2 0x46009860e8017 0x140058591000a 0x4f404a40058012))))) (q (q (q (q (w 0x17c033807d0202 0x222005c39d0372 0x26ba00bc1a30232 0x5c3b583890116) (w 0x17401f84bf0016 0x21c0828005014e 0x112c03984410006 0x2428680bf0892)) (q (w 0x162400e40058c1e 0x162c00880050b16 0x17405c4009800a 0x1ab446580a7007e) (w 0x11042c481190b2a 0xc04386df0252 0x183c00480050b0e 0x1dc1e18140800b))) (q (q (w 0xbc427400985a2 0xc2b6803d0f12 0x33a00cc441002f 0x7617380291526) (w 0x861d4858f01b5 0x9e42680cd0299 0xb601484631315 0x1e543da80cd0a71)) (q (w 0xbe43c8821110a 0x239c4bc802d004d 0x1a9c35286af0c86 0x125c0048742805b) (w 0x144038802d0b2a 0xf4c0228021010e 0xbc08a844907aa 0x1cc00c860f071a)))) (q (q (q (w 0x260018441000a 0x9c261814f0e91 0x239c4698979003a 0x7608a86a50d5e) (w 0x287c3fe83b90221 0x15b4065835d10da 0x2400e8595092e 0xe340228021005e)) (q (w 0x183c22483d507a6 0x110408a801900e6 0x260028003010e 0x6605a837910e1) (w 0x1d0c2ca856d0035 0x22d422d80d0803b 0x11240308003007a 0x50418840218152))) (q (q (w 0x133c199808d0786 0x144024811b00e2 0xb61ea80730892 0x15b404f845b10d9) (w 0x64018c6c10c86 0xc016803d0b1a 0x110400480730042 0x260048591000a)) (q (w 0xac42db845b1099 0x287c061804e8033 0x454000856d10da 0xc00b838d005e) (w 0x630780730882 0x183c00085910025 0x25fc0d140018012 0xc401440098576))))))) (q (q (q (q (q (w 0x1d0c00f401791fe 0x2400b858d007a 0x1944d7845500e6 0xc000805d0882) (w 0x45406c89308003 0x21c2c3809d002f 0x422080030dbe 0x42c480010b16)) (q (w 0x46000858b0022 0xbd4211817300f5 0x17c44848459032a 0x1ea452c86430c42) (w 0x21f442787e310fe 0x1ab435886f1102a 0x10c2ca856d0d4e 0x2442c488b50266))) (q (q (w 0x70c0b483d70632 0xcc4d781610c1e 0x44053805d082a 0x406286df0882) (w 0x60028003010e 0x21b444280310dd1 0x41401281a30ada 0x2fc03984410006)) (q (w 0x162400b40118002 0x27400886df0b0e 0x4c2208003010e 0xd7c4c240118c1e) (w 0x118c00c84230a3a 0x4142c88027005e 0x1a9c32180bf00e6 0x1abc4bc86a511ce)))) (q (q (q (w 0x163c307838d003a 0xc22080010022 0x46008858b010e 0x239c45f802905d5) (w 0x4e02185950d4a 0x40c1f281250309 0x4c060809b008e 0x2c18c81470e86)) (q (w 0x16bc082816907ae 0x1cc307844b0892 0xc04380090882 0x115420a805d017e) (w 0x19400080a7044a 0x28a004c011000a 0xe443f87a914b2 0x54c04c80e50ada))) (q (q (w 0x1ab431080850512 0x2e09980430b2a 0x2b404d80ed1211 0x2c23682bd1366) (w 0x1a9432188bf11a6 0x31402185950d4e 0x161c18c85890266 0x183c225816907ae)) (q (w 0x115400486df0882 0x1054112806502c2 0x400880a700ba 0x281c0018087000a) (w 0x1d4000c023026a 0x1645281350007 0x2601180370001 0x21ec005c58d143d))))) (q (q (q (q (w 0x232c473824d1272 0x1ea42ca86ad0d4a 0x3d42b6887d0036 0x2400287270266) (w 0x1c32004c9c3115e 0x1284473887b0016 0x1ff42ca82cb0d4a 0x3d42b687e30036)) (q (w 0x2400287270266 0x32400040059386 0x1409a80230013 0x41578159000b) (w 0x4157800e8017 0x1652007c135000a 0x95443d8a1f00ae 0x4cc3d4858f0b22))) (q (q (w 0x15b400d8789001e 0x1409a80f50016 0x14a002c03d1386 0x2e00088d7026e) (w 0x409a82610559 0x3c09d8060801f 0x4d407c88d704c2 0x72007c001000a)) (q (w 0x1f8c16187a9001a 0x95c2c3856d10f6 0x246c09b800b046a 0x3c0008005026a) (w 0x8a002c0f50046 0x20a001c1350006 0x1a005c6c10d16 0x1e0028001055e)))) (q (q (q (w 0x1a8c000400d826a 0x39c0158602801f 0x8c5218073022a 0x5e40ba832b0a62) (w 0x16dc3618913129a 0xc08983d908be 0x2f400082af021e 0x3dc2c780e30a4a)) (q (w 0x4d400180dd0266 0x360068005002a 0xabc2eb8a43012d 0x4d412b80230002) (w 0x12006c001001a 0x4601180010d46 0x24e2007c00f0045 0x116c00780f70016))) (q (q (w 0x3fc06e810f002a 0x1a8c003400b8022 0x2c03940078002 0x2e09a8023000e) (w 0x90c464858d01d5 0xc02d82cb0226 0x3ec38686c30c5e 0x5402c80ab001a)) (q (w 0x400586a3000a 0x23c09a8023000e 0x1400a800901ce 0x4d401180070d46) (w 0x1d80f50002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4085,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1172,Z2241,Z3380⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4150 u114 114),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1457,(R u58 Z2556 58),Z3787⟩,⟨(R Z628 u69 69),Z1637,Z2766,Z3938⟩,⟨Z913,(R u6 Z1909 6),(R u123 (R u121 Z3027 121) 123),Z4021⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4101,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1318 u89 89) u122 122),Z2276,Z3512⟩,⟨⟨Z453,Z4166,Z453,Z453⟩,Z1512,Z2652,Z3832⟩,⟨(R u7 Z697 7),(R Z1742 u114 114),Z2808,Z3962⟩,⟨Z1000,(R u7 Z1971 7),(R u123 Z3088 123),Z4037⟩⟩,⟨⟨⟨Z164,Z4118,Z164,Z164⟩,Z1382,(R u110 Z2367 110),Z3619⟩,⟨Z504,Z1538,Z2678,Z3882⟩,⟨Z752,Z1800,Z2843,Z3984⟩,⟨(R Z1053 u69 69),Z2034,Z3246,Z4053⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4134,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1412,Z2389,Z3724⟩,⟨Z570,Z1582,Z2742,Z3914⟩,⟨Z845,Z1860,Z2907,Z4004⟩,⟨(R u7 Z1116 7),(R Z2195 u59 59),Z3314,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4089,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1193,Z2252,Z3386⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4154,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1479 u89 89) u125 125),Z2601,Z3801⟩,⟨(R u6 Z638 6),(R u1 Z1647 1),Z2783,Z3946⟩,⟨Z928,(R u70 Z1938 70),(R u123 (R u121 Z3037 121) 123),(R Z4025 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4106 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1339,(R u110 Z2304 110),Z3545⟩,⟨Z466,Z1517,Z2656,Z3860⟩,⟨(R u71 Z720 71),Z1754,Z2813,Z3967⟩,⟨Z1004,(R u71 Z1991 71),(R Z3104 u122 122),(R Z4041 u114 114)⟩⟩,⟨⟨⟨Z190,Z4122,Z190,Z190⟩,Z1386,(R u110 Z2372 110),Z3645⟩,⟨Z525,Z1544,Z2683,Z3886⟩,⟨Z771,Z1823,Z2872,Z3990⟩,⟨(R u70 Z1086 70),Z2060,Z3292,Z4057⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4138,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1416,Z2429,Z3739⟩,⟨Z578,Z1587,(R (R Z2751 u113 113) u125 125),Z3919⟩,⟨Z876,(R Z1875 u5 5),Z2911,Z4009⟩,⟨Z1132,Z2224,Z3319,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4093,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1204,Z2261,Z3432⟩,⟨⟨Z368,Z4158,Z368,Z368⟩,Z1483,(R (R Z2620 u49 49) u59 59),Z3823⟩,⟨(R u70 Z667 70),(R (R Z1687 u105 105) u113 113),Z2794,Z3952⟩,⟨Z950,(R u110 (R u70 Z1946 70) 110),(R u123 (R u121 Z3041 121) 123),Z4029⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4110,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1347 u59 59),(R u110 Z2358 110),Z3577⟩,⟨Z478,Z1522,Z2660,Z3864⟩,⟨(R u71 Z727 71),Z1773,Z2823,Z3973⟩,⟨Z1032,(R u71 Z2002 71),(R u110 Z3200 110),Z4045⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4126,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1393,(R u110 Z2378 110),Z3670⟩,⟨Z551,Z1563,Z2693,Z3904⟩,⟨Z787,Z1837,(R Z2885 u64 64),Z3995⟩,⟨(R u70 Z1095 70),(R u110 Z2154 110),Z3302,Z4061⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4142,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1420,Z2435,Z3759⟩,⟨Z590,(R Z1610 u64 64),Z2755,(R Z3925 u114 114)⟩,⟨Z898,Z1890,(R u58 (R u57 Z2950 57) 58),Z4013⟩,⟨(R u71 Z1148 71),Z2229,Z3339,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4097,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1213,Z2266,Z3445⟩,⟨⟨(R u65 Z405 65),Z4162,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1508,Z2648,Z3828⟩,⟨(R u70 Z676 70),Z1721,(R Z2804 u114 114),Z3958⟩,⟨Z977,(R u7 Z1962 7),(R u123 Z3084 123),Z4033⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,Z1378,(R u110 Z2362 110),Z3613⟩,⟨Z490,Z1531,Z2664,Z3874⟩,⟨Z735,Z1778,Z2834,Z3977⟩,⟨Z1039,Z2011,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4049⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4130,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1403,Z2383,Z3718⟩,⟨Z563,Z1572,Z2700,Z3909⟩,⟨(R u65 Z821 65),Z1849,Z2903,Z4000⟩,⟨(R u70 Z1102 70),Z2170,Z3306,Z4065⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4146,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1428,(R Z2460 u64 64),Z3776⟩,⟨Z616,Z1629,Z2759,Z3932⟩,⟨Z905,(R Z1901 u69 69),(R u58 (R u57 Z2954 57) 58),Z4017⟩,⟨(R u71 Z1155 71),Z2233,Z3353,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4086,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1178,Z2242,Z3382⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4151 u114 114),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1468,(R u58 Z2561 58),Z3789⟩,⟨(R Z630 u69 69),Z1638,Z2779,Z3940⟩,⟨Z916,(R u6 Z1912 6),(R u123 (R u121 Z3028 121) 123),Z4022⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4102,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z1319 u89 89) u122 122),(R (R (R Z2297 u41 41) u46 46) u61 61),Z3515⟩,⟨⟨Z457,Z4167,Z457,Z457⟩,Z1513,Z2653,Z3854⟩,⟨(R u7 Z703 7),(R Z1744 u114 114),Z2810,Z3964⟩,⟨Z1001,(R u7 Z1974 7),Z3096,Z4038⟩⟩,⟨⟨⟨Z187,Z4119,Z187,Z187⟩,Z1383,(R u110 Z2368 110),Z3620⟩,⟨Z506,Z1540,Z2679,Z3883⟩,⟨Z755,Z1804,Z2857,Z3986⟩,⟨Z1057,Z2043,Z3247,Z4054⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4135,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1413,Z2394,Z3733⟩,⟨Z574,Z1583,(R (R Z2747 u113 113) u125 125),Z3916⟩,⟨Z860,Z1866,Z2908,Z4006⟩,⟨(R u7 Z1118 7),(R (R Z2196 u41 41) u59 59),Z3315,(R Z4070 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4090,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1194,Z2253,Z3388⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4155,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2615 u49 49) u59 59),Z3803⟩,⟨(R u6 Z641 6),(R u1 Z1653 1),Z2787,Z3948⟩,⟨Z929,(R u110 (R u70 Z1940 70) 110),(R u123 (R u121 Z3038 121) 123),Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4107,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2328 u105 105) u125 125),Z3566⟩,⟨Z469,Z1518,Z2657,Z3861⟩,⟨(R u71 Z721 71),Z1760,Z2817,Z3968⟩,⟨Z1013,(R u71 Z1993 71),Z3158,Z4042⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4123,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1387,(R u110 Z2374 110),Z3652⟩,⟨Z526,Z1547,Z2690,Z3900⟩,⟨Z777,Z1824,(R Z2880 u64 64),Z3992⟩,⟨(R u70 Z1089 70),Z2061,Z3294,Z4058⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4139,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1417,Z2431,Z3741⟩,⟨Z579,Z1593,(R (R Z2752 u113 113) u125 125),Z3920⟩,⟨Z882,Z1884,(R u58 (R u57 Z2947 57) 58),Z4010⟩,⟨(R u71 Z1139 71),Z2225,Z3320,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4094,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1207,Z2263,Z3436⟩,⟨⟨(R u1 Z379 1),Z4159,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1484,(R u123 Z2638 123),Z3824⟩,⟨(R u110 (R u70 Z668 70) 110),Z1693,(R Z2800 u114 114),Z3954⟩,⟨Z951,(R u70 Z1947 70),Z3052,Z4030⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4111,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1365,(R u110 Z2359 110),Z3578⟩,⟨Z480,Z1523,Z2661,Z3866⟩,⟨(R u71 Z729 71),Z1774,Z2824,Z3974⟩,⟨Z1034,(R u71 Z2003 71),(R (R Z3206 u122 122) u125 125),Z4046⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4127,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1394,(R u110 Z2379 110),Z3689⟩,⟨Z552,Z1564,(R Z2694 u114 114),Z3906⟩,⟨Z789,Z1846,Z2889,Z3996⟩,⟨(R u70 Z1097 70),(R u110 Z2156 110),Z3303,Z4062⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4143,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1421,(R (R Z2456 u46 46) u64 64),Z3760⟩,⟨Z596,(R Z1612 u64 64),Z2756,(R Z3926 u114 114)⟩,⟨Z900,Z1892,(R u58 (R u57 Z2951 57) 58),Z4014⟩,⟨(R u71 Z1150 71),Z2230,Z3341,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4098,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1269,Z2268,Z3472⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4163,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1509,Z2649,Z3829⟩,⟨(R u110 (R u70 Z677 70) 110),Z1724,(R Z2805 u114 114),Z3959⟩,⟨Z994,(R u7 Z1965 7),(R u123 Z3085 123),Z4034⟩⟩,⟨⟨⟨Z161,Z4115,Z161,Z161⟩,Z1379,(R u110 Z2363 110),Z3614⟩,⟨Z493,Z1534,Z2665,Z3875⟩,⟨Z739,Z1797,Z2835,Z3978⟩,⟨Z1045,Z2019,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4050⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4131,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1404,Z2385,Z3719⟩,⟨Z565,Z1573,Z2703,Z3910⟩,⟨(R u65 Z824 65),Z1850,Z2904,(R Z4001 u114 114)⟩,⟨(R u70 Z1103 70),(R (R Z2191 u41 41) u59 59),Z3307,Z4066⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4147 u114 114),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1430,(R (R Z2461 u46 46) u64 64),Z3778⟩,⟨Z618,Z1634,Z2760,Z3933⟩,⟨Z907,(R Z1902 u69 69),(R u58 (R u57 Z2955 57) 58),Z4018⟩,⟨(R u71 Z1156 71),Z2234,Z3372,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4087,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1181,Z2243,Z3384⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4152 u114 114),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1476 u89 89) u125 125),(R Z2564 u49 49),Z3791⟩,⟨(R Z631 u69 69),Z1639,Z2781,Z3942⟩,⟨Z925,(R u6 Z1921 6),(R u123 (R u121 Z3029 121) 123),Z4023⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4103,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1320 u89 89) u122 122),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3517⟩,⟨Z459,Z1514,Z2654,Z3858⟩,⟨(R u71 Z714 71),(R Z1745 u114 114),Z2811,(R Z3965 u114 114)⟩,⟨Z1002,(R u7 Z1978 7),Z3097,Z4039⟩⟩,⟨⟨⟨Z188,Z4120,Z188,Z188⟩,Z1384,(R u110 Z2369 110),Z3632⟩,⟨Z507,Z1541,Z2680,Z3884⟩,⟨Z758,Z1805,Z2858,Z3987⟩,⟨(R u6 Z1060 6),Z2054,(R u123 Z3256 123),Z4055⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4136,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1414,Z2398,Z3735⟩,⟨Z575,Z1585,(R (R Z2748 u113 113) u125 125),Z3917⟩,⟨Z866,Z1869,Z2909,Z4007⟩,⟨(R u7 Z1127 7),(R Z2218 u105 105),Z3317,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4091,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1200,Z2255,Z3422⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4156,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1481,(R (R Z2616 u49 49) u59 59),Z3806⟩,⟨(R u70 Z661 70),(R u65 Z1670 65),Z2788,Z3950⟩,⟨Z931,(R u70 Z1941 70),(R u123 (R u121 Z3039 121) 123),Z4027⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4108,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1345 u25 25) u59 59),(R u110 Z2356 110),Z3572⟩,⟨Z474,Z1519,Z2658,Z3862⟩,⟨(R u71 Z723 71),Z1763,Z2820,Z3971⟩,⟨Z1022,(R u71 Z1994 71),(R (R (R Z3182 u46 46) u61 61) u64 64),Z4043⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4124,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1388,(R u110 Z2376 110),Z3656⟩,⟨Z527,Z1553,Z2691,Z3902⟩,⟨Z784,Z1825,(R Z2881 u64 64),Z3993⟩,⟨(R u70 Z1091 70),Z2063,Z3295,Z4059⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4140 u114 114),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1418,Z2433,Z3756⟩,⟨Z580,Z1595,Z2753,Z3922⟩,⟨(R Z894 u114 114),Z1886,(R u58 (R u57 Z2948 57) 58),Z4011⟩,⟨(R u71 Z1142 71),Z2227,Z3333,Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4095 u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1210,Z2264,Z3437⟩,⟨⟨(R u65 Z396 65),Z4160,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1485,(R u123 Z2640 123),Z3826⟩,⟨(R u70 Z670 70),Z1715,(R Z2801 u114 114),Z3956⟩,⟨Z973,(R u110 (R u70 Z1949 70) 110),(R (R Z3077 u59 59) u64 64),Z4031⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4112,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1375,(R u110 Z2360 110),Z3579⟩,⟨Z481,Z1525,Z2662,Z3868⟩,⟨(R u71 Z730 71),Z1775,Z2829,Z3975⟩,⟨Z1035,(R u71 Z2004 71),Z3211,Z4047⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4128,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1395,(R u110 Z2381 110),Z3690⟩,⟨Z553,Z1567,(R Z2695 u114 114),Z3907⟩,⟨Z791,Z1847,Z2892,Z3997⟩,⟨(R u70 Z1099 70),(R u110 Z2161 110),Z3304,Z4063⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4144,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1423,(R (R Z2458 u46 46) u64 64),Z3762⟩,⟨Z599,(R Z1613 u64 64),Z2757,Z3927⟩,⟨Z902,Z1895,(R u58 (R u57 Z2952 57) 58),Z4015⟩,⟨(R u71 Z1152 71),Z2231,Z3351,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4099,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1290 u25 25),Z2269,Z3491⟩,⟨⟨Z421,Z4164,Z421,Z421⟩,Z1510,Z2650,Z3830⟩,⟨(R u110 (R u70 Z679 70) 110),Z1730,Z2806,Z3960⟩,⟨Z998,(R u7 Z1967 7),(R u123 Z3086 123),Z4035⟩⟩,⟨⟨⟨Z162,(R Z4116 u114 114),Z162,Z162⟩,Z1380,(R u110 Z2365 110),Z3616⟩,⟨Z495,Z1535,Z2666,Z3880⟩,⟨Z746,Z1798,Z2836,Z3980⟩,⟨Z1048,Z2025,(R (R Z3236 u59 59) u64 64),Z4051⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4132,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1405,Z2386,Z3721⟩,⟨Z567,Z1575,(R (R Z2721 u49 49) u61 61),Z3911⟩,⟨(R u65 Z830 65),Z1851,Z2905,(R Z4002 u114 114)⟩,⟨Z1105,(R (R Z2193 u41 41) u59 59),Z3308,Z4067⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4148 u114 114),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1450 u25 25) u61 61),Z2486,Z3783⟩,⟨Z625,Z1635,Z2764,Z3934⟩,⟨Z909,(R Z1903 u69 69),(R u58 (R u57 Z2956 57) 58),Z4019⟩,⟨Z1163,Z2236,Z3373,(R Z4083 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4088,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1186,Z2251,Z3385⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4153,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1477 u89 89) u125 125),Z2594,Z3792⟩,⟨(R u6 Z635 6),Z1640,Z2782,Z3944⟩,⟨Z926,(R u70 Z1935 70),(R u123 (R u121 Z3036 121) 123),Z4024⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4105,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1321 u122 122),(R (R Z2302 u41 41) u61 61),Z3543⟩,⟨Z463,Z1516,Z2655,Z3859⟩,⟨(R u71 Z717 71),Z1746,Z2812,(R Z3966 u114 114)⟩,⟨Z1003,(R u71 Z1988 71),Z3098,Z4040⟩⟩,⟨⟨⟨Z189,Z4121,Z189,Z189⟩,Z1385,(R u110 Z2371 110),Z3641⟩,⟨Z524,Z1543,Z2682,Z3885⟩,⟨Z760,Z1820,Z2859,Z3988⟩,⟨(R u6 Z1071 6),Z2059,Z3291,(R Z4056 u114 114)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4137,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1415,Z2401,Z3737⟩,⟨Z577,Z1586,(R Z2750 u125 125),Z3918⟩,⟨Z873,(R Z1874 u5 5),Z2910,Z4008⟩,⟨(R u7 Z1130 7),Z2223,Z3318,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4092,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1202,Z2257,Z3427⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4157,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1482,(R (R Z2618 u49 49) u59 59),Z3817⟩,⟨(R u70 Z664 70),(R u65 Z1673 65),Z2793,Z3951⟩,⟨Z949,(R u70 Z1944 70),(R u123 (R u121 Z3040 121) 123),Z4028⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4109,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1346 u25 25) u59 59),(R u110 Z2357 110),Z3575⟩,⟨Z477,Z1520,Z2659,Z3863⟩,⟨(R u71 Z726 71),Z1769,Z2821,Z3972⟩,⟨(R Z1025 u5 5),(R u71 Z2000 71),(R u110 Z3198 110),Z4044⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4125 u114 114),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1392,(R u110 Z2377 110),Z3661⟩,⟨Z550,Z1562,Z2692,Z3903⟩,⟨Z786,Z1829,(R Z2884 u64 64),Z3994⟩,⟨(R u70 Z1093 70),Z2117,Z3301,Z4060⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4141,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1419,Z2434,Z3758⟩,⟨Z584,(R Z1609 u64 64),Z2754,Z3924⟩,⟨(R Z895 u114 114),Z1889,(R u58 (R u57 Z2949 57) 58),Z4012⟩,⟨(R u71 Z1144 71),Z2228,Z3335,Z4076⟩⟩⟩,⟨⟨⟨⟨Z35,Z4096,Z35,Z35⟩,Z1212,Z2265,Z3439⟩,⟨⟨(R u65 Z399 65),Z4161,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1493,Z2647,Z3827⟩,⟨(R u110 (R u70 Z674 70) 110),Z1720,(R Z2802 u114 114),Z3957⟩,⟨Z976,(R u110 (R u70 Z1951 70) 110),(R u123 Z3083 123),Z4032⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4113,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1376,(R u110 Z2361 110),Z3591⟩,⟨Z484,Z1526,Z2663,Z3873⟩,⟨(R u71 Z732 71),Z1777,Z2833,Z3976⟩,⟨Z1037,Z2005,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4048⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4129,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1402,Z2382,Z3716⟩,⟨Z554,Z1571,(R Z2696 u114 114),Z3908⟩,⟨(R u1 Z804 1),Z1848,Z2896,Z3998⟩,⟨(R u70 Z1100 70),(R (R Z2167 u105 105) u122 122),Z3305,Z4064⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4145,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1426,(R (R Z2459 u46 46) u64 64),Z3763⟩,⟨(R Z601 u5 5),Z1620,Z2758,Z3928⟩,⟨Z903,(R Z1900 u69 69),(R u58 (R u57 Z2953 57) 58),Z4016⟩,⟨(R u71 Z1153 71),Z2232,Z3352,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4100,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1317 u89 89) u122 122),Z2274,Z3508⟩,⟨⟨Z450,Z4165,Z450,Z450⟩,Z1511,Z2651,Z3831⟩,⟨(R u7 Z688 7),Z1741,Z2807,Z3961⟩,⟨Z999,(R u7 Z1968 7),(R u123 Z3087 123),Z4036⟩⟩,⟨⟨⟨Z163,Z4117,Z163,Z163⟩,Z1381,(R u110 Z2366 110),Z3617⟩,⟨Z501,Z1536,Z2667,Z3881⟩,⟨Z749,Z1799,Z2837,Z3982⟩,⟨(R Z1051 u69 69),Z2028,(R (R Z3237 u59 59) u61 61),Z4052⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4133 u114 114),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1408,Z2388,Z3722⟩,⟨Z569,Z1576,(R (R Z2722 u49 49) u61 61),Z3912⟩,⟨(R (R Z840 u89 89) u113 113),Z1852,Z2906,Z4003⟩,⟨(R u7 Z1113 7),(R (R Z2194 u41 41) u59 59),Z3309,Z4068⟩⟩,⟨⟨⟨Z315,(R Z4149 u114 114),Z315,Z315⟩,Z1456,(R u58 Z2552 58),Z3784⟩,⟨(R Z627 u69 69),Z1636,Z2765,Z3936⟩,⟨Z911,Z1905,(R u123 (R u121 Z3026 121) 123),Z4020⟩,⟨Z1168,Z2240,Z3375,Z4084⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
