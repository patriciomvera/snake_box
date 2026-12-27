import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s2223706 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 704519) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 15906480325) (lf 2056419)) (node (node (lf 1187977) (lf 125355600674856) (lf 1187977) (lf 1187977)) (lf 93091568007182266614972436) (lf 48934106603545) (lf 9408965512754617893054)) (node (node (lf 3959676955) (lf 15435874390) (lf 3959676955) (lf 3959676955)) (lf 105016045559979) (lf 13134604255219359170596) (lf 3277117)) (node (lf 55528894308389) (lf 869299194036617376) (lf 131407546245291) (lf 3391859))) (node (node (node (lf 1122437) (lf 11275477032) (lf 1122437) (lf 1122437)) (lf 15906250925) (lf 5436465225) (lf 16980549845)) (node (node (lf 29138736029715) (lf 16912908340) (lf 29138736029715) (lf 29138736029715)) (lf 34638441930791) (lf 12765696388744587329562) (lf 3260685)) (node (node (lf 14832345237) (lf 17047568490) (lf 14832345237) (lf 14832345237)) (lf 139101174472891) (lf 8707908163813707907236) (lf 3342667)) (node (lf 56627600613411) (lf 46734143692867) (lf 1067481769849749676) (lf 10200743941))) (node (node (node (lf 368657) (lf 15302008932) (lf 368657) (lf 368657)) (lf 16040583343) (lf 102762974726248130400632900) (lf 136904835801273)) (node (node (lf 6641530511650192507012) (lf 12482953274) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339772813353) (lf 778319) (lf 3162395)) (node (lf 14966579355) (lf 9298023808194401632412) (lf 131407143297191) (lf 3440987)) (node (lf 8486322024707362447494) (lf 47834058006599) (lf 140203773452495) (lf 704517))) (node (node (node (lf 647199) (lf 10201137176) (lf 647199) (lf 647199)) (lf 12282405043) (lf 9003002018649834406084) (lf 139105067180253)) (node (node (lf 819742003734659206) (lf 14227767368) (lf 819742003734659206) (lf 819742003734659206)) (lf 101716973658265) (lf 6913024067) (lf 3391797)) (node (lf 2886000675) (lf 140200551866543) (lf 57731139051561) (lf 3359079)) (node (lf 128104984289447) (lf 5167996995) (lf 1007715) (lf 10200743943)))) (node (node (node (node (lf 1204359) (lf 15435874311) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 5302214727) (lf 1859763)) (node (node (lf 1543675923) (lf 16912810024) (lf 1543675923) (lf 1543675923)) (lf 101716973740181) (lf 5973385289) (lf 3219847)) (node (node (lf 86871888846994) (lf 2080854) (lf 86871888846994) (lf 86871888846994)) (lf 9224227824150620029098) (lf 13134604255219358924836) (lf 3490115)) (node (lf 99517413499043) (lf 5033730115) (lf 9224444023324234301610) (lf 3539315))) (node (node (node (lf 73735) (lf 12215001142) (lf 73735) (lf 73735)) (lf 3288719403) (lf 1728595) (lf 16443416757)) (node (node (lf 46731190542357) (lf 12214403126) (lf 46731190542357) (lf 46731190542357)) (lf 93696104730989123407855638) (lf 761933) (lf 3244303)) (node (lf 2214846487) (lf 139100906021037) (lf 1892455) (lf 3424597)) (node (lf 56628540137507) (lf 55530505183301) (lf 1957999) (lf 12080021509))) (node (node (node (lf 1417361) (lf 15704662122) (lf 1417361) (lf 1417361)) (lf 11215841098488869093392) (lf 102762974726248130400518164) (lf 9187586568371679461560)) (node (node (lf 1237015) (lf 16644522042) (lf 1237015) (lf 1237015)) (lf 1405154423445192728) (lf 778333) (lf 3277089)) (node (lf 1318945) (lf 34638576148527) (lf 9076843046387410583718) (lf 3375457)) (node (lf 22542605918217) (lf 56630687948871) (lf 1144045712428351662) (lf 15435874309))) (node (node (node (lf 1695889) (lf 126454038577176) (lf 1695889) (lf 1695889)) (lf 12550856883) (lf 9003002017000365523092) (lf 1139548161054572732)) (node (node (lf 84628054252196339615170568) (lf 15704342600) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136902151184553) (lf 15772459235) (lf 3359031)) (node (lf 11476967587) (lf 7084410014100092207262) (lf 136904835915945) (lf 3506535)) (node (lf 128105521160357) (lf 12175328513094859710530) (lf 811059) (lf 12080021511)))) (node (node (node (node (lf 1597587) (lf 2031623) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 14027448519) (lf 7852564565)) (node (node (lf 10403094675) (lf 12886376500) (lf 10403094675) (lf 10403094675)) (lf 103915996881045) (lf 136903762026649) (lf 3416479)) (node (node (lf 6241624093) (lf 16913301604) (lf 6241624093) (lf 6241624093)) (lf 9224227823600260169882) (lf 130307497681093) (lf 3375433)) (node (lf 125906229469349) (lf 13624713411) (lf 130307900350669) (lf 3219847))) (node (node (node (lf 1122439) (lf 1573009) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 712787) (lf 17114800375)) (node (node (lf 117108257235091) (lf 126456051843126) (lf 117108257235091) (lf 117108257235091)) (lf 105015777091751) (lf 139103053717661) (lf 3277077)) (node (lf 4228112407) (lf 139101174472885) (lf 108203214755541699262988326) (lf 3359063)) (node (lf 127004935774371) (lf 117111747289283) (lf 7449927759) (lf 12482723845))) (node (node (node (lf 1679493) (lf 2064529) (lf 1679493) (lf 1679493)) (lf 864788446912544912) (lf 121510330785989) (lf 8255266875)) (node (node (lf 47830836387863) (lf 14228652116) (lf 47830836387863) (lf 47830836387863)) (lf 106115288719529) (lf 761889) (lf 3408169)) (node (lf 106113677910173) (lf 140200686117051) (lf 7047274597) (lf 3490145)) (node (lf 89464347826477860678582308) (lf 126457663250566) (lf 1007733) (lf 2031621))) (node (node (node (lf 1433759) (lf 17046896664) (lf 1433759) (lf 1433759)) (lf 12550824083) (lf 103366625961301253300994070) (lf 140204310388959)) (node (node (lf 119307817394327) (lf 14227783764) (lf 119307817394327) (lf 119307817394327)) (lf 9150449853405433594024) (lf 15504007363) (lf 3522871)) (node (lf 12013854883) (lf 106115691421873) (lf 136355080077480) (lf 3441003)) (node (lf 8560081976655523119240) (lf 128656686547147) (lf 2056437) (lf 12482723847)))) (node (node (node (node (lf 73733) (lf 2080903) (lf 73733) (lf 73733)) (lf 12684992683) (lf 16040714443) (lf 16712114405)) (node (node (lf 14161207443) (lf 125356405981236) (lf 14161207443) (lf 14161207443)) (lf 9002839869819446395028) (lf 6241804363) (lf 3383707)) (node (node (lf 10805813397) (lf 16913317990) (lf 10805813397) (lf 10805813397)) (lf 1423171021246398492) (lf 128108474179749) (lf 3490121)) (node (lf 8412526040113556504708) (lf 14161600707) (lf 139104127590605) (lf 1106053))) (node (node (node (lf 40134926082057) (lf 14228267092) (lf 40134926082057) (lf 40134926082057)) (lf 12819226795) (lf 14295916739) (lf 17114783927)) (node (node (lf 99516339658901) (lf 17047142454) (lf 99516339658901) (lf 99516339658901)) (lf 9076626847213796245654) (lf 138553297830044) (lf 3424537)) (node (lf 12819112095) (lf 139100905971869) (lf 135805726957799) (lf 3490135)) (node (lf 127005875298467) (lf 1026932878448541828) (lf 131407411994831) (lf 589829))) (node (node (node (lf 918828892453732484) (lf 98966247473176) (lf 918828892453732484) (lf 918828892453732484)) (lf 3557187603) (lf 134705007239381) (lf 16980598971)) (node (node (lf 84022336846697872777953286) (lf 15705047146) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136901614297241) (lf 7181475939) (lf 3522857)) (node (lf 864779649745649808) (lf 140200686117039) (lf 7047274537) (lf 3424613)) (node (lf 89464347826477860678565896) (lf 99135754527523827993837576) (lf 1007735) (lf 2080773))) (node (node (node (lf 139273) (lf 12886278184) (lf 139273) (lf 139273)) (lf 64324987297813) (lf 103367511432038389123694614) (lf 1148555360443678910)) (node (node (lf 7969822186296669536392) (lf 16644735060) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064487963) (lf 8634112179769926238370) (lf 3440955)) (node (lf 55528088969251) (lf 7121298999747529801888) (lf 13355992209000575549482) (lf 3441009)) (node (lf 1400875) (lf 13758980293) (lf 2056439) (lf 589831))))) (node (node (node (node (node (lf 1204357) (lf 1106006) (lf 1204357) (lf 1204357)) (lf 102815948431523) (lf 15906611405) (lf 2056403)) (node (node (lf 1319057) (lf 126455112319016) (lf 1319057) (lf 1319057)) (lf 93091568025198314593222676) (lf 5973401673) (lf 3162371)) (node (node (lf 3959644179) (lf 15704342614) (lf 3959644179) (lf 3959644179)) (lf 103916399648939) (lf 13134550210374361710628) (lf 3309885)) (node (lf 55528894341157) (lf 869298094524989600) (lf 130307900334251) (lf 3424627))) (node (node (node (lf 1220741) (lf 12080021521) (lf 1220741) (lf 1220741)) (lf 12684992677) (lf 5436448841) (lf 16980549813)) (node (node (lf 46730922074131) (lf 17047126068) (lf 46730922074131) (lf 46730922074131)) (lf 34638441930775) (lf 12765696389844098957338) (lf 3293453)) (node (node (lf 14832607389) (lf 2064632) (lf 14832607389) (lf 14832607389)) (lf 103916399665325) (lf 9003056068993060733092) (lf 3408207)) (node (lf 30239724216359) (lf 55530236715075) (lf 1135037413930401964) (lf 10201636888))) (node (node (node (lf 630801) (lf 15435874321) (lf 630801) (lf 630801)) (lf 1450033) (lf 102762089264516544363790356) (lf 1121531563521933528)) (node (node (lf 7822122132367603810436) (lf 125356808634426) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 31339772813337) (lf 778271) (lf 3440927)) (node (lf 12819095703) (lf 9298010295745849426076) (lf 9076870068535266394310) (lf 3473755)) (node (lf 8486322024707295297670) (lf 56630151028807) (lf 140203773452463) (lf 1089622))) (node (node (node (lf 9961593105864873607174) (lf 116558433779736) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550840499) (lf 8117540287063797563540) (lf 139104127525053)) (node (node (lf 1253401) (lf 704584) (lf 1253401) (lf 1253401)) (lf 136901614280873) (lf 6913024035) (lf 3473717)) (node (lf 6644097059) (lf 140200551866527) (lf 7047028777) (lf 3408231)) (node (lf 128105521160359) (lf 7181279307) (lf 1007699) (lf 10201653272)))) (node (node (node (node (lf 1335431) (lf 15436144742) (lf 1335431) (lf 1335431)) (lf 129205167022243) (lf 7449731147) (lf 1728691)) (node (node (lf 1812111379) (lf 17047027752) (lf 1812111379) (lf 1812111379)) (lf 103915996995749) (lf 5973385241) (lf 3227907)) (node (node (lf 102265051635858) (lf 126459138850916) (lf 102265051635858) (lf 102265051635858)) (lf 9224227824150620029082) (lf 130307766132963) (lf 3195205)) (node (lf 125905692565667) (lf 5033746499) (lf 9224435015574619766954) (lf 3252619))) (node (node (node (lf 188423) (lf 12482723857) (lf 188423) (lf 188423)) (lf 3288719399) (lf 5839167571) (lf 7986798679)) (node (node (lf 46732801155093) (lf 116560447045686) (lf 46732801155093) (lf 46732801155093)) (lf 93696104703966975552176150) (lf 761885) (lf 3260687)) (node (lf 4228128799) (lf 139100906021021) (lf 61029808365607) (lf 3473749)) (node (lf 56628540203047) (lf 55531042054213) (lf 7449960551) (lf 12080685108))) (node (node (node (lf 1679505) (lf 2031633) (lf 1679505) (lf 1679505)) (lf 106114751783081) (lf 121510599237843) (lf 1121530463204868280)) (node (node (lf 30238247673875) (lf 16912957498) (lf 30238247673875) (lf 30238247673875)) (lf 106115288719541) (lf 778329) (lf 3359011)) (node (lf 2214846489) (lf 34638576148511) (lf 9076870068535266164902) (lf 3408225)) (node (lf 26940786663433) (lf 98531217821735768159698950) (lf 909361) (lf 15436128358))) (node (node (node (lf 1302663) (lf 128653061865496) (lf 1302663) (lf 1302663)) (lf 12282388643) (lf 9003002018649834291348) (lf 1139548160517701820)) (node (node (lf 84628054252200188107210760) (lf 2031688) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136902151184537) (lf 15369789635) (lf 3408183)) (node (lf 12013838499) (lf 9371810785588751483038) (lf 136904835899561) (lf 3539303)) (node (lf 128104447385737) (lf 129206509478091) (lf 679987) (lf 12080701492)))) (node (node (node (node (lf 1597603) (lf 2031751) (lf 1597603) (lf 1597603)) (lf 3020251173) (lf 14966989007) (lf 7852564533)) (node (node (lf 12013707411) (lf 12080185396) (lf 12013707411) (lf 12013707411)) (lf 6936804533563976614036) (lf 14564360344) (lf 3482023)) (node (node (lf 10805813403) (lf 17047519332) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 130307766132933) (lf 3408201)) (node (lf 125906229502117) (lf 14161584323) (lf 130307900350637) (lf 3416479))) (node (node (node (lf 1237127) (lf 589841) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 5839151171) (lf 16712130791)) (node (node (lf 99516339626131) (lf 128655075131446) (lf 99516339626131) (lf 99516339626131)) (lf 7010591510958326464662) (lf 138553297895628) (lf 3162391)) (node (lf 86441664369572614550798358) (lf 139101174472877) (lf 108203214782563847118569510) (lf 3408215)) (node (lf 127005338443943) (lf 125908377182403) (lf 7449927727) (lf 12483338298))) (node (node (node (lf 1417373) (lf 2080785) (lf 1417373) (lf 1417373)) (lf 1466419) (lf 121510330785941) (lf 1007675)) (node (node (lf 47832447000599) (lf 1572950) (lf 47832447000599) (lf 47832447000599)) (lf 106115288719513) (lf 12986931216839938277408) (lf 3424553)) (node (lf 106113677910169) (lf 106115691372719) (lf 57731273498697) (lf 3514795)) (node (lf 89464347790445215167578120) (lf 44535120453701) (lf 958563) (lf 2031749))) (node (node (node (lf 1695903) (lf 98967321215016) (lf 1695903) (lf 1695903)) (lf 6863008549520194945170) (lf 103367511432038939215151126) (lf 140204310388927)) (node (node (lf 119307817394325) (lf 125358553464916) (lf 119307817394325) (lf 119307817394325)) (lf 9150449853405433495704) (lf 15504007331) (lf 3227961)) (node (lf 12013887651) (lf 106115691421857) (lf 1925227) (lf 3457387)) (node (lf 8560118005452542083208) (lf 1679437) (lf 2007267) (lf 12483354682)))) (node (node (node (node (lf 172037) (lf 10200743953) (lf 172037) (lf 172037)) (lf 15906218155) (lf 14966972615) (lf 16712114389)) (node (node (lf 12013756563) (lf 126455917625396) (lf 12013756563) (lf 12013756563)) (lf 9002857884217955877012) (lf 6241738779) (lf 3178765)) (node (node (lf 12684894365) (lf 17047535718) (lf 12684894365) (lf 12684894365)) (lf 106115557187765) (lf 130307497435301) (lf 3539273)) (node (lf 1368103) (lf 14161633475) (lf 139104127590573) (lf 139269))) (node (node (node (lf 684626317392527492) (lf 704529) (lf 684626317392527492) (lf 684626317392527492)) (lf 16040452267) (lf 14295916691) (lf 16577781943)) (node (node (lf 117108525703317) (lf 12886425658) (lf 117108525703317) (lf 117108525703317)) (lf 9076653869361651826838) (lf 1135028616360984732) (lf 3473689)) (node (lf 14966595743) (lf 7084401006900703232156) (lf 131407277777095) (lf 3539287)) (node (lf 127005875364007) (lf 1630279) (lf 131407411994799) (lf 1089608))) (node (node (node (lf 253969) (lf 100065759117336) (lf 253969) (lf 253969)) (lf 3959873587) (lf 121510599237781) (lf 17114816747)) (node (node (lf 100615985504407) (lf 2031808) (lf 100615985504407) (lf 100615985504407)) (lf 106115288703145) (lf 6778806339) (lf 3211569)) (node (lf 1335331) (lf 140200686117023) (lf 57731273269289) (lf 3457381)) (node (lf 97318121824421) (lf 99135754527527676485877768) (lf 974947) (lf 2080901))) (node (node (node (lf 270353) (lf 11274879016) (lf 270353) (lf 270353)) (lf 93089501971846011145191444) (lf 1777753) (lf 1148555360443547838)) (node (node (lf 7969822190145161560200) (lf 16913170516) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 94905178124558541550665770) (lf 1876069) (lf 3522875)) (node (lf 55528894275619) (lf 869299194305118384) (lf 131407546245347) (lf 3457393)) (node (lf 58827831877675) (lf 14832738507) (lf 2023651) (lf 1105992))))) (node (node (node (node (node (lf 1335429) (lf 15301640199) (lf 1335429) (lf 1335429)) (lf 129204227498147) (lf 8707854109071898132676) (lf 2056371)) (node (node (lf 1450129) (lf 128654135607336) (lf 1450129) (lf 1450129)) (lf 103916265447603) (lf 5973401625) (lf 3187075)) (node (node (lf 10404224882845128286226) (lf 2031702) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911276715) (lf 107598678058756990325784612) (lf 3244351)) (node (lf 99517145063587) (lf 1597507) (lf 9224444023324234498250) (lf 3473779))) (node (node (node (lf 1351813) (lf 12080783412) (lf 1351813) (lf 1351813)) (lf 15906218149) (lf 663625) (lf 16443547861)) (node (node (lf 46732801122323) (lf 102266795671606) (lf 46732801122323) (lf 46732801122323)) (lf 31339772698647) (lf 1810525) (lf 3162383)) (node (node (lf 8117414157133615939732) (lf 2081016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665309) (lf 9003074083391570215076) (lf 3375445)) (node (lf 56628003282983) (lf 55531042021443) (lf 9298226494919463764140) (lf 11274616837))) (node (node (node (lf 9887797121271134814212) (lf 15436226662) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719401) (lf 102762974726248130400632852) (lf 1121531563521933496)) (node (node (lf 7822230220957683957892) (lf 126456320278586) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 31339772715033) (lf 6376054815) (lf 3522847)) (node (lf 14966579351) (lf 9298023808193998979228) (lf 9076870068535266394278) (lf 3490139)) (node (lf 1384489) (lf 56630687899719) (lf 1076488969238724782) (lf 15301640197))) (node (node (node (lf 1302673) (lf 10201251864) (lf 1302673) (lf 1302673)) (lf 12148170915) (lf 9003002018649834406036) (lf 1139548161054703836)) (node (node (lf 13745439023113) (lf 15301640264) (lf 13745439023113) (lf 13745439023113)) (lf 136901614280857) (lf 7181459491) (lf 3506485)) (node (lf 87650737709102135901454371) (lf 140200551833775) (lf 136904835916005) (lf 3424615)) (node (lf 97318121808009) (lf 7181295691) (lf 1007667) (lf 11274616839)))) (node (node (node (node (lf 1597575) (lf 15704342535) (lf 1597575) (lf 1597575)) (lf 837765199746654370) (lf 6375989319) (lf 9224480056518695862450)) (node (node (lf 82814444134824463330082835) (lf 100067638165556) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103915996995733) (lf 48933972287513) (lf 3260675)) (node (node (lf 1286173) (lf 128658162139236) (lf 1286173) (lf 1286173)) (lf 9224227824150619963546) (lf 128108474425541) (lf 3211591)) (node (lf 125906229436579) (lf 97322144410151951708749891) (lf 9224444022773874507946) (lf 3449251))) (node (node (node (lf 319495) (lf 12483436602) (lf 319495) (lf 319495)) (lf 4228243495) (lf 696403) (lf 7986798647)) (node (node (lf 46732801187861) (lf 12214517814) (lf 46732801187861) (lf 46732801187861)) (lf 93696104730988573316399126) (lf 6241820701) (lf 3326223)) (node (lf 6375612447) (lf 106115557138605) (lf 108203214782563847118798918) (lf 3490133)) (node (lf 88859811084653856798556166) (lf 55531042086981) (lf 7449960527) (lf 12214255621))) (node (node (node (lf 1286277) (lf 2031761) (lf 1286277) (lf 1286277)) (lf 106114751766697) (lf 119311307530437) (lf 2056315)) (node (node (lf 47830433718291) (lf 17047175226) (lf 47830433718291) (lf 47830433718291)) (lf 101717107974313) (lf 761937) (lf 3227943)) (node (lf 2214830105) (lf 1432179320012783646) (lf 9076870067985174806694) (lf 3440993)) (node (lf 31339370061833) (lf 127007486173379) (lf 1657385142991847472) (lf 15704342533))) (node (node (node (lf 1433735) (lf 16644243480) (lf 1433735) (lf 1433735)) (lf 12282388627) (lf 65426780905495) (lf 9335178535360133824700)) (node (node (lf 84628054252200188107194376) (lf 2064456) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614182553) (lf 15369789603) (lf 3473719)) (node (lf 15235063971) (lf 9371806279240076607646) (lf 128108541542568) (lf 3359083)) (node (lf 128104984289417) (lf 129206509461699) (lf 111830139851395718072385586) (lf 12214255623)))) (node (node (node (node (lf 873787397950718084) (lf 2064519) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 13893198023) (lf 7852433461)) (node (node (lf 14161191059) (lf 116560312827956) (lf 14161191059) (lf 14161191059)) (lf 9002857885867424759972) (lf 16644776088) (lf 3514795)) (node (node (lf 12684861595) (lf 128658296356966) (lf 12684861595) (lf 12684861595)) (lf 33539064504365) (lf 130307766132901) (lf 3424585)) (node (lf 6641602578041397330052) (lf 15235326147) (lf 139104127639757) (lf 3383707))) (node (node (node (lf 1368199) (lf 1187912) (lf 1368199) (lf 1368199)) (lf 16040468655) (lf 680003) (lf 16712130743)) (node (node (lf 117108525670547) (lf 16644489270) (lf 117108525670547) (lf 117108525670547)) (lf 9076653869361651925158) (lf 121510263619740) (lf 3375385)) (node (lf 10805829787) (lf 139101174472861) (lf 131407277777123) (lf 3424599)) (node (lf 127005875314855) (lf 125908377247941) (lf 61030076833871) (lf 1572869))) (node (node (node (lf 1679517) (lf 2080913) (lf 1679517) (lf 1679517)) (lf 3691421747) (lf 117112149942421) (lf 17114833147)) (node (node (lf 47832446984211) (lf 15302393956) (lf 47832446984211) (lf 47832446984211)) (lf 136902151184567) (lf 1859683) (lf 3457321)) (node (lf 106113677893785) (lf 106115691372703) (lf 57731273498665) (lf 3375461)) (node (lf 89464347826474012186542088) (lf 99135754527527676485877828) (lf 958547) (lf 2064389))) (node (node (node (lf 1695919) (lf 100066832859176) (lf 1695919) (lf 1695919)) (lf 1482805) (lf 103367511405016791359471638) (lf 140203773386943)) (node (node (lf 6789122479188201341064) (lf 126458065109076) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 15772442819) (lf 3359035)) (node (lf 8338730055520019054755) (lf 106115691389089) (lf 61030076801099) (lf 3285391)) (node (lf 8560118009301034123400) (lf 5167996997) (lf 2007251) (lf 1572871)))) (node (node (node (node (lf 303109) (lf 10201735192) (lf 303109) (lf 303109)) (lf 11879686309) (lf 16040714439) (lf 16712114357)) (node (node (lf 7748434236364146507923) (lf 128654940913716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9002857885867424645268) (lf 12765696389844770111562) (lf 3195149)) (node (node (lf 14832378013) (lf 16644915306) (lf 14832378013) (lf 14832378013)) (lf 106115557187757) (lf 9003074085041039229124) (lf 3162443)) (node (lf 25841275035683) (lf 8338874188302428700867) (lf 1135037413930598604) (lf 1187845))) (node (node (node (lf 756683911430455428) (lf 1187926) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819226791) (lf 116562394103954) (lf 136905775456473)) (node (node (lf 117110136316053) (lf 12482838586) (lf 117110136316053) (lf 117110136316053)) (lf 9076653868811560468630) (lf 1826911) (lf 3490073)) (node (lf 10671579287) (lf 9298023808194401697964) (lf 131407277777063) (lf 3359067)) (node (lf 6715398561535624495238) (lf 47833655337027) (lf 140203773485263) (lf 14227767301))) (node (node (node (lf 385041) (lf 102264782405656) (lf 385041) (lf 385041)) (lf 3959840803) (lf 119311307415701) (lf 17114816699)) (node (node (lf 711652314142883974) (lf 2064576) (lf 711652314142883974) (lf 711652314142883974)) (lf 106115288703129) (lf 6778806307) (lf 3244337)) (node (lf 2617548835) (lf 105015911309487) (lf 7047258185) (lf 3506533)) (node (lf 101716168335525) (lf 99135754527527676485861384) (lf 974931) (lf 139271))) (node (node (node (lf 401425) (lf 116559507521576) (lf 401425) (lf 401425)) (lf 93091568025198314593337380) (lf 5973401685) (lf 1148555359906676926)) (node (node (lf 1269787) (lf 17047388244) (lf 1269787) (lf 1269787)) (lf 94905178124558541550665754) (lf 64328208785445) (lf 3178813)) (node (lf 29140078370853) (lf 869299194305118368) (lf 138004750246123) (lf 3482023)) (node (lf 58827831894059) (lf 15906480331) (lf 2023635) (lf 14227767303))))) (node (node (node (node (node (lf 1597573) (lf 15301927012) (lf 1597573) (lf 1597573)) (lf 129204361715875) (lf 1695823) (lf 1859795)) (node (node (lf 1712273) (lf 16644374568) (lf 1712273) (lf 1712273)) (lf 101716973740197) (lf 48934106505241) (lf 3195139)) (node (node (lf 102814874558611) (lf 2064470) (lf 102814874558611) (lf 102814874558611)) (lf 7010609527555859234970) (lf 13134604253569890156580) (lf 3547567)) (node (lf 125905424130211) (lf 4765294659) (lf 9224444023324234498218) (lf 3506547))) (node (node (node (lf 1613957) (lf 12214255633) (lf 1613957) (lf 1613957)) (lf 15906349229) (lf 14027440272) (lf 16443547829)) (node (node (lf 29139004497941) (lf 12886392886) (lf 29139004497941) (lf 29139004497941)) (lf 93696104730989123407855654) (lf 761941) (lf 3211535)) (node (node (lf 1302559) (lf 2081020) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 9003074085041038983332) (lf 3391829)) (node (lf 56628540153895) (lf 46734412161093) (lf 1135037413527748780) (lf 11275378728))) (node (node (node (lf 1286289) (lf 15704342545) (lf 1286289) (lf 1286289)) (lf 3288703017) (lf 102762974708232082422267924) (lf 1121531563521802424)) (node (node (lf 7822230220957885309060) (lf 128655343566906) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 31339638497305) (lf 14966964382) (lf 3178785)) (node (lf 14966841503) (lf 1564735) (lf 8781695141208057757862) (lf 3318163)) (node (lf 26940786663461) (lf 56630687883331) (lf 1144045712696787118) (lf 15301910628))) (node (node (node (lf 1433745) (lf 125354526933016) (lf 1433745) (lf 1433745)) (lf 12148170899) (lf 9002984002601856041108) (lf 1139548161054703804)) (node (node (lf 84628054252200188107210772) (lf 15435874376) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288604825) (lf 15504023779) (lf 3522869)) (node (lf 11208532131) (lf 140200551833759) (lf 128108608659625) (lf 3457383)) (node (lf 128104984289445) (lf 7181262915) (lf 811091) (lf 11275395112)))) (node (node (node (node (lf 1335443) (lf 15704580202) (lf 1335443) (lf 1335443)) (lf 1053937981860438178) (lf 100949364644900102929465414) (lf 2007157)) (node (node (lf 10134659219) (lf 102266661453876) (lf 10134659219) (lf 10134659219)) (lf 99517816152213) (lf 5973286937) (lf 3350935)) (node (node (lf 4093878293) (lf 16644866148) (lf 4093878293) (lf 4093878293)) (lf 9224218816401005428890) (lf 128108474425509) (lf 3227975)) (node (lf 99517413531813) (lf 13356277955) (lf 139104127639781) (lf 3187075))) (node (node (node (lf 581639) (lf 1572881) (lf 581639) (lf 581639)) (lf 11879702699) (lf 5704933395) (lf 7986667575)) (node (node (lf 83418980840616371454885892) (lf 125356540198966) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 101717107957927) (lf 139103053717709) (lf 3473683)) (node (lf 6375596059) (lf 106115557138589) (lf 108203214782563847118798886) (lf 3539285)) (node (lf 100616656707747) (lf 97926090784102505085681668) (lf 7449960495) (lf 12214902838))) (node (node (node (lf 1417349) (lf 2064401) (lf 1417349) (lf 1417349)) (lf 797232803100295312) (lf 119311307530389) (lf 1007723)) (node (node (lf 30238650343447) (lf 1572936) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297269) (lf 6241787937) (lf 3375401)) (node (lf 10625473221738958618640) (lf 106115691405495) (lf 1908841) (lf 3473761)) (node (lf 89462576903014139050622984) (lf 113263053914246) (lf 974965) (lf 15704563818))) (node (node (node (lf 1695879) (lf 16912678936) (lf 1695879) (lf 1695879)) (lf 12550824099) (lf 103367511432038939215151174) (lf 1139544861982818492)) (node (node (lf 119307280507029) (lf 2080840) (lf 119307280507029) (lf 119307280507029)) (lf 7084382990303170461848) (lf 15772475619) (lf 3506487)) (node (lf 11476983971) (lf 106115691421881) (lf 136355080093864) (lf 3391851)) (node (lf 6789194545579406164104) (lf 113263389532354) (lf 2023669) (lf 12214919222)))) (node (node (node (node (lf 1089541) (lf 2080775) (lf 1089541) (lf 1089541)) (lf 11611234469) (lf 14966972619) (lf 16980582645)) (node (node (lf 10403111059) (lf 12080300084) (lf 10403111059) (lf 10403111059)) (lf 9002857885867424759956) (lf 6376104011) (lf 3547567)) (node (node (lf 14832345243) (lf 16644882534) (lf 14832345243) (lf 14832345243)) (lf 33539064504349) (lf 134705812644037) (lf 3457353)) (node (lf 8412490009117514285188) (lf 13624729795) (lf 139104127639725) (lf 1105925))) (node (node (node (lf 1630343) (lf 14227767313) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 679955) (lf 17114783975)) (node (node (lf 117110136283283) (lf 16912924726) (lf 117110136283283) (lf 117110136283283)) (lf 9076653869361651925142) (lf 138553297895580) (lf 3408153)) (node (lf 10805829783) (lf 139100905971885) (lf 128108608643239) (lf 3473751)) (node (lf 100617059360931) (lf 954875284410613892) (lf 140203773485287) (lf 1572997))) (node (node (node (lf 1679533) (lf 92369177608216) (lf 1679533) (lf 1679533)) (lf 3959857203) (lf 121510599237829) (lf 16980599019)) (node (node (lf 47832447049751) (lf 15436611686) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297257) (lf 6913040483) (lf 3506473)) (node (lf 725166411895472272) (lf 140200686117047) (lf 7047274569) (lf 3391845)) (node (lf 89464347826477860678582280) (lf 99135754491495030974873608) (lf 958515) (lf 2064517))) (node (node (node (lf 927837191354318982) (lf 102265856147496) (lf 927837191354318982) (lf 927837191354318982)) (lf 33538930286629) (lf 103367511432038939215052822) (lf 1148555360443678942)) (node (node (lf 7969714099905612644488) (lf 128657088397396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638710399019) (lf 15772442787) (lf 3391803)) (node (lf 1351717) (lf 106115691323553) (lf 13355992209000575549514) (lf 3408241)) (node (lf 8560118009301034107016) (lf 6241755211) (lf 2007219) (lf 1572999)))) (node (node (node (node (lf 565253) (lf 11274616849) (lf 565253) (lf 565253)) (lf 12685025453) (lf 16040845519) (lf 16980549861)) (node (node (lf 1220629) (lf 16644472884) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 12765696389844770111514) (lf 3244301)) (node (node (lf 12684861589) (lf 16913350762) (lf 12684861589) (lf 12684861589)) (lf 106115557187741) (lf 9003074085041039229092) (lf 3195211)) (node (lf 30239321546787) (lf 1613893) (lf 1135037413930598572) (lf 1187973))) (node (node (node (lf 237585) (lf 15301640209) (lf 237585) (lf 237585)) (lf 16040452263) (lf 1744981) (lf 136905641238745)) (node (node (lf 117110136348821) (lf 116560715481146) (lf 117110136348821) (lf 117110136348821)) (lf 1515577) (lf 778327) (lf 3522841)) (node (lf 12819095707) (lf 9298023808194401697948) (lf 128108608413863) (lf 3391835)) (node (lf 8486285992611741450374) (lf 56629748359235) (lf 140203773485231) (lf 14228168788))) (node (node (node (lf 647185) (lf 12886147096) (lf 647185) (lf 647185)) (lf 3959840787) (lf 121510330671253) (lf 16846250171)) (node (node (lf 819742003801809030) (lf 2080960) (lf 819742003801809030) (lf 819742003801809030)) (lf 136902151184565) (lf 7181492323) (lf 3375413)) (node (lf 2885984291) (lf 140200551866551) (lf 7047258153) (lf 3539301)) (node (lf 128104447402149) (lf 1663051) (lf 974899) (lf 1187975))) (node (node (node (lf 663569) (lf 11274993704) (lf 663569) (lf 663569)) (lf 93091568025198314593337364) (lf 48934106603593) (lf 1148553160883421374)) (node (node (lf 3959660571) (lf 15301640278) (lf 3959660571) (lf 3959660571)) (lf 105016045559987) (lf 13134604255219359170628) (lf 3244349)) (node (lf 55528357437477) (lf 869299194305052832) (lf 131407546245323) (lf 3359091)) (node (lf 58827831861283) (lf 14832738501) (lf 2023603) (lf 14228185172))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24a647c847d1209 0x24ae4878551122d 0x18a496c1850531 0x1e44353492f8d4e) (w 0x14b2498c0630d0e 0xc6c18549338c56 0x1884336493584c6 0x165c2ca8058926f)) (q (w 0x24ee3ca86e89273 0x114341878f0d35 0x249fc001127b 0x16ac29746838d06) (w 0x1a26344869c9283 0x1a9e353869d808a 0x163411383fd00b1 0x9c400a49438b0e))) (q (q (w 0xcac49c494584de 0x40c1893c928f 0x252634c8724927b 0x252e31b84ef0c19) (w 0x253618585ff0cf1 0x19d418585f70ccd 0x2524398494f8b02 0x25460d382a69293)) (q (w 0x1d6a4a9c0d30551 0x24c400049558d26 0x255e0d481ab1263 0x1bb44acc77d0ecd) (w 0x2576153852f12b7 0x257e06b80d512ad 0x187c4b0c4ed0c19 0x25961fe866492c7)))) (q (q (q (w 0x1b3e3b087950d9d 0x1db24b3c24100ed 0x13642bb476d8f2a 0x25ae319860c92d3) (w 0x15a42a4496d8c3a 0x13642bc496f8362 0x25ce105858c92e3 0xeda4b3c41d12cd)) (q (w 0x25d6291851f0802 0x17b24b2c3fb12c9 0x14024bbc64f085a 0xeac282497989ae) (w 0xffc02c497b8c22 0x119c14b812312fb 0x25fe2ff85fd08ca 0x199a4c0c7950ec1))) (q (q (w 0xb3c15c49838662 0xe0a4c2c2610c6a 0x10b422349878662 0x1ee41e283d89313) (w 0x1c3e3c5870e9317 0x199a4c6c3570fb1 0x1c624c7c58f0cae 0x159432149918d2a)) (q (w 0x1ed416a83829327 0x265612181490626 0xae24cbc2d50c8d 0xd4c03b49998596) (w 0x1e5c16a82bb06aa 0x93a3cbc6350f3a 0xe0c30286670b36 0xb543cb82b900ea))))) (q (q (q (q (w 0x184c3da87d50f8a 0x9ec14083130c1e 0x1e7400e801b04ae 0x1e5e4c287a90c6a) (w 0x9ee13d85d70505 0x185c141c2d50c89 0x1b363c586cc9337 0x1412141c6350505)) (q (w 0x1e343bc499d89ae 0x26864aa86e2933f 0x268e30e82e30c91 0x1c4c4d2c7930e4d) (w 0x1cb43a986e4934f 0x1caa4d5c2811353 0x111c4d6c75b0efa 0x26c634a872c935f))) (q (q (w 0x1b9a4d9c33300b1 0x263415d46e78d2e 0x98416582b6936b 0x26e63488762936f) (w 0x24d24ddc7570a5e 0x191249ac65d06a2 0x6c4c449bd85be 0x185c3ea49bf803e)) (q (w 0x270e17486449383 0x166c02c49c58ad2 0x272634986d4938f 0xada4e5c6e303aa) (w 0x273631a8261059e 0x1f224e7c42b088d 0xf643d283c5036a 0x7c00d89ce93a3)))) (q (q (q (w 0x274e13482b6939f 0xdf20e7c1cf0f49 0x93a4eac3310596 0x1914199823103c2) (w 0x275e3ce837d0702 0x1f520e7c1e1039d 0xadc15d85f713ae 0x1eb43e8863505aa)) (q (w 0x27143e449d78f6a 0x1ee43d283d9078a 0x2704322854f03aa 0x276600f801d0032) (w 0x1eb40a4898d13ad 0xc8418549d78f6a 0x34c4eb49db84d2 0xc2a4ebc0c90f82))) (q (q (w 0x175422449dd8cba 0x1e3c36044438886 0x1af63a986bc8893 0x1c4c360c7930ead) (w 0x187414087a893bf 0x278600e801b0c1e 0x153c4f1c42507b9 0x1b824f2c01f0032)) (q (w 0xb7c32349e78f26 0x187432349e98c3a 0x8f403b49eb859e 0x9ec4f386b693db) (w 0x7400d801901da 0x27be2e0867684f7 0x27724f8c6c10da1 0x1ee24eec26906be)))))) (q (q (q (q (q (w 0x19142a781d513a2 0x2614167861d0336 0x18d400f801d0032 0x274e1a789d293a3) (w 0x90c0cd81cf0c89 0xbe41bd82bb13c2 0x1ed43d882d506ae 0x9ec18987d913ba)) (q (w 0x1b5438b89d10f52 0x1aec34886930dc2 0x6c00c80ed0d6e 0x73e31a80fd003a) (w 0x644e2898b0f91 0x262a13dc54f003e 0x142217cc01f0032 0x1f14281c5030ba6))) (q (q (w 0x153c17c87c90aca 0x7c00e861d0c8a 0xbe63aa87110c6a 0x1ef2284c27b0c89) (w 0x183c30d898b939e 0x1ea416387a50a12 0x18d4388872505f2 0x135c29842f9857e)) (q (w 0x1f243dc87c5078a 0x153c0cd81b50ad6 0x27d625f846e93e7 0x15a44f9862b0f91) (w 0x1d8416386450f4a 0xaec34c87a90bee 0xd5c17c89cd056e 0x73c15f87d90f6a)))) (q (q (q (w 0x18d44eb84850192 0x73e3e080d30f5a 0xbe631c8357136d 0x267600f801d1339) (w 0x1f020e7c1cf0fa1 0x1e3436949d7890a 0x1a5e34b86d88da7 0x1ee236cc3310cd1)) (q (w 0x1c4c4f249f393c6 0x6c253844293cb 0x153c4f94443803e 0x1ea412b89e10c8a) (w 0x1b8436a871713a2 0x1adc35d86910d26 0x1aee31a801f0032 0x1ed431a898d136d))) (q (q (w 0x34c3d680c90dab 0x265417e498d8f82 0x1e9415d81d9068e 0x1c4c4ec85090336) (w 0x1a6434886f50da2 0x6414086df0dc2 0x19142a7801d0036 0x18d44e987b104ae)) (q (w 0x66c3cb450985aa 0x1a443b086e10a62 0xf7438887130d32 0x1ee43e48425078a) (w 0x184c3e2856b0aca 0x6428485cf0ba6 0x5244e987b1003e 0xb5431a86450a9e))))) (q (q (q (q (w 0x1aec076898d0f52 0xb5431a89d30f62 0x34c3d681cf0f6a 0x6c4eb80c90f82) (w 0x1c420e7c9c10032 0x1412284c7610f2a 0x1a4426b86130eae 0x15ac38987c90f8a)) (q (w 0x191413d89c50a9e 0x270413dc01f003a 0x1ea416386bb8f4a 0x73c15f87b5131a) (w 0x34c3d6863513ae 0x66c4da41cf8f82 0x1c4c3da82d513b2 0xa0437086910da2))) (q (q (w 0x174431a801d0036 0x1eb436a87a90bca 0xb1c35d87b48deb 0x1b543d486f5057e) (w 0x34c3d68635039e 0x73e4eb80c90f82 0x1a3e031868f0d59 0x1ab6359878f0d8d)) (q (w 0x14b2359c4e90c19 0x66c29946bb878a 0x73e0e787d08dab 0x25fc14b82230531) (w 0x17fc3ce8017017a 0x1bd623f87b8802f 0x187432380170f7a 0x1eb23abc47b05ca)))) (q (q (q (w 0x1a444f24797930a 0x1e54398479d8e4e 0x26364a4846e92ff 0x19144cac6310fb1) (w 0x1ee43ce8442936b 0xb944da84910f7a 0x110e0e787a10c3a 0x15ac3d281a703a9)) (q (w 0x1b443ad899d0f8a 0x1c9c39586910d26 0x1eb43e487bd139e 0x27a431a8633002e) (w 0x1d5c4da854f0886 0x187400e80190f6a 0x1f040e787a105ca 0x14c436781d48f3b))) (q (q (w 0x1e943dc81a7078a 0x1ef430887c50ad6 0x5c2a787ad0f92 0x191c32586350c66) (w 0xb9430e801d0032 0x1cd200bc5d30b9e 0x110c00b46cf8f1a 0x1e843e0879d0eae)) (q (w 0x156c0ea4017839e 0x110e00e8019034e 0x262a39ac7950ea9 0x1ed23abc47b0922) (w 0x1c4c4f1479d85d6 0x1ee44c5c7270d22 0x19124dac47b0eae 0x7428149b79382))))))) (q (q (q (q (q (q (w 0x1f142a789d1803e 0x270432349d78c32 0x644db854f136a 0x1e843e0879d003e) (w 0x110c3d249b5839e 0x26743e2856b0f72 0x1cb43ab864b0a9e 0x1a4c34a86d10eb6)) (q (w 0x1b8437186e50d22 0x1eb43e482550502 0x26d42f786350c66 0x7400d87c10f3a) (w 0x5c3d481cf0f42 0x73c3ce87a08887 0x192c4ca86468c97 0x183c30a87bd0922))) (q (q (w 0x1e8400b87a90886 0x26da00bc7d1039e 0x273a221c995057e 0x1ef43dc87c11316) (w 0x7c00c847b0922 0x1bd44e7464b8a9e 0x1d6c349872b0f82 0x191c30d89d70f7a)) (q (w 0x1e84221864b057e 0x1e5a221c995039e 0x1d84298819b054a 0xf141ee87110d32) (w 0x1f142b287c9084a 0x1f0430a86110f52 0x11ec24887bd0f72 0x6432286470a9e)))) (q (q (q (w 0x73c3d080c9003e 0x183c2e985cf057e 0x1f4400b8443132a 0x18741728644802f) (w 0x110e1728646839f 0x1a543ae464b8c3a 0x141e223872d0a0e 0x1532349c22300b1)) (q (w 0x1df438b46958336 0x1bd612681f68dc3 0x19ea396c331052d 0x24923abc3570caa) (w 0x21ea3adc9230caa 0x220a3cbc5530aaa 0x1e5e3cb88e70ac2 0x1e76163803901d9))) (q (q (w 0x148a3dec3350cd1 0x1f2c3e3898b89ce 0x9c3dd855b0ac2 0x244a4cac54f004a) (w 0x22024cec8ef0ac2 0x23924dac5630aba 0x26de4da887b0abe 0x259a4e0c3ff076d)) (q (w 0x273e33b867b06b6 0x26ca4ebc96507dd 0x6d40fa49b3866a 0xcfc029833c93b3) (w 0xcfe3c7871c867b 0x2ac0c082c70501 0x140238ec5df0b9e 0x173c0c0871d1342))))) (q (q (q (q (w 0xf8c49f471d8bb6 0x127407f810307ce 0x27860fd81ff093e 0x278e306839b13ad) (w 0x279627f89ad0881 0xf1423749f38756 0x1a0e342868293ef 0x13fa342c9af09fd)) (q (w 0x2ac22249f98756 0x27e24fec42b13f7 0xd441bf49f98aba 0x280630c884c93ff) (w 0x213234dc69b0089 0x9fa501c8510c2e 0xb8c0fb4a05814e 0x28262638676940f))) (q (q (w 0x215442886310caa 0x1714426806900ca 0x282e03480670a52 0x1a1a353c6a700c5) (w 0xba441846878f22 0x2114426856903ee 0x5dc04280811416 0x267e4cf86b89417)) (q (w 0x20f2506c2df1061 0x19543324a0f8862 0xc9c198836b1423 0x2734428806700ca) (w 0xa5422d80b701ba 0x1f7c16782610532 0x20b2509c49100ca 0x94c13185ed0ca2)))) (q (q (q (w 0x194412d85ec942b 0x2144193882d142f 0x18bc50a8a0d052a 0x16845078a131052) (w 0x13ec501804b0092 0x1e040bb884909b2 0x20f427e8181104a 0x282c41083ab1072)) (q (w 0x28543178828941f 0x283c41a4a1384c2 0x111c04f8298941f 0x1364308842b1426) (w 0x285626c84fe9427 0xa7450cc3311061 0xa342d0866c9437 0xa3602580490c0a))) (q (q (w 0x116c1468a190529 0x284c41c88511436 0x13ec501847b1092 0x5dc5078a0d107a) (w 0x60441287810e4e 0x52146ca0b1042 0xf62393c26504ce 0x2132505c3a3077a)) (q (w 0xf14298428d851a 0x21541ab8380941b 0x214041862f1052 0x284e16f883d141f) (w 0x18b442a83571051 0x7dc2b48381108a 0x20940c0882105d2 0x20c04088311426)))))) (q (q (q (q (q (w 0x284e4268177010a 0x153c2b489411089 0x2040f781f70336 0x34c40e4a19810a) (w 0xe0c1988850943b 0x60441280850106 0x21345098a191042 0x136414686910ec6)) (q (w 0x2092146c84902ee 0xba416f88210302 0x19e2146c84d051a 0xa3441846918cba) (w 0x284e3188854851b 0x1684332865510a9 0x12c024849308b6 0x38c42884fb1406))) (q (q (w 0x11c22d84b49433 0x6e42a64a1f8096 0x288e21584449443 0x2132512c2e30c89) (w 0xeac2834a278922 0x184441e88350856 0x286440e8a271072 0x212426c847b013e)) (q (w 0x16a433b4507851a 0x11cc06988289433 0x214426384bf0eae 0x28a603480651062) (w 0x2762515c97f0dbd 0x2140408a2d85ae 0x11c21f84b4945f 0x283c4184a318096)))) (q (q (q (w 0x124440e84311452 0x18f423d8a311072 0x1d5434c87310c82 0x13ec02585a10cca) (w 0x1a6632a8a030092 0x1402398c42b0881 0xa3442484d90d32 0x1102146c85510a2)) (q (w 0x27ac1b446998756 0xdbc0338065064e 0x9fa507c6170c8e 0x2540624a299456) (w 0x11ca518c0470f3e 0x18544fe4a3381a6 0x27ae31a89ea93fb 0x288a519c62f1465))) (q (q (w 0x2524220498d931a 0x10ac1e283ab08de 0x153c1464a358c56 0x1ccc3c98780851b) (w 0x28e63a986ee946f 0x5ac0ca4a3b8e72 0x131a51ec0490f3e 0x1d9251fc06900ca)) (q (w 0x26e43c047658f1a 0x26e60d385ed0a5e 0xa02520c1a70a5d 0x1cd43744a438156) (w 0x184c0c08978948b 0xbc405e82f2948f 0xd1c2d4867885e3 0x1ba43b082a70a5e))))) (q (q (q (q (w 0xbcc39a8a4685e7 0xb5441481a704aa 0xbce26b82bf0caa 0x1ba62d584df0a59) (w 0x3ea39ac69703b1 0x98c1854761817a 0x292e16a83809493 0x2936042808306ae)) (q (w 0xafc1758a1d0551 0x12443b04a1d8c5e 0x293e041808105ca 0x294602580470971) (w 0x20c23a8c7530ea1 0x158c4228821138a 0x2872529c8350aae 0x28cc12d87391472))) (q (q (w 0x29341a88829105a 0xd1c41e847b1062 0x20941458a1a943b 0x183414686670c26) (w 0x159429a88410b42 0x1954024804b0b6e 0x2102145c6310c8a 0xe426b88210ad6)) (q (w 0x1c5c3b383db0a5a 0xf1423787370efa 0x191414588450c56 0x16a42128a53143a) (w 0x195431886770cf6 0x215441e883508f6 0x213441e8431097e 0x112c22c8a3f103a)))) (q (q (q (w 0x12d425c8a1f144e 0x19fa145c0470096 0x18a146c67d0bf2 0x257c15344598d52) (w 0x159c28e45358552 0x19fe26c85008cfb 0x1aa600780130879 0x21404182df130d)) (q (w 0x1d9e51d82a88e2f 0x139c0c885670a45 0x5a41f7858a930f 0x286e034804b0026) (w 0x1a427484e70b89 0x18dc4c94a1d80ce 0x163c2e3c5c70b8a 0x287e30f806700d2))) (q (q (w 0x187c03380690b8d 0xbfc4f1858a8b8f 0xdbc507833b0602 0x18c433386470cf6) (w 0x195c024804700d2 0x162c4a2820c85ff 0xecc22883ef0c1a 0x147428f8a1b096a)) (q (w 0xbfc2e486330aca 0x213450f85c70cae 0x1f7c034804b143a 0x19c02480470f3e) (w 0xbfe30f828b147e 0xf14180c42507a9 0x1df43bd45c78906 0x251632a86768ef7)))))))) (q (q (q (q (q (q (q (w 0xbfc51f8a1310aa 0x11c02584b9109a 0x278e527882485ff 0x1684333836f1061) (w 0x1954024804b0b6e 0x208431682f2941f 0x1c5c1748829104a 0x283c4228831149a)) (q (w 0x191c32a867b1082 0x18c4321854f128a 0xa2c51f88550c42 0xda2145ca5105fe) (w 0x9cc30642f3864e 0x283e4ac873685ff 0x2132509c46f0a5a 0x11c02584b50516))) (q (q (w 0x984313860c8517 0x1bc250fc4e71437 0x1e3438a46f18e0e 0x1c6651c87188e2b) (w 0x1d6235cc78d0d71 0x16dc33b47598f1a 0x1ca63c68728944f 0x1c9e3cf87df0e4d)) (q (w 0x254a51cc3c51069 0x18c44a24a3f84aa 0xf544d3844094a3 0x11ba4d3c5510756) (w 0x18ac5094a53941e 0x11044d685049427 0x295e12b827c94ab 0x2966011802708d1)))) (q (q (q (w 0x296e2f68a3708dd 0x1a9252ec9a104f9 0x27c40ea46a58f1e 0x285c51b8a328f1f) (w 0x136448a4a178c5e 0x4c17f4a3789ae 0x18c448242ff8022 0x60452e8a4694bf)) (q (w 0x13fc4aa878494c3 0x23ca4bbc3ab12ee 0x2292531c6150c26 0x1a62532c25704aa) (w 0x119a34cc489085a 0x27b2533c023004e 0x137c4ae49ed806a 0x1e063c085ec94d3))) (q (q (w 0x2796216848913c9 0x27ca179c33105e5 0x9c29149f389ae 0xcea4bac97514d7) (w 0x162536c05500ae 0x11d2537c4b1095e 0xaca538c0d3090e 0x1682159c2bb0bfe)) (q (w 0xaf215dc05500a6 0x18bc4604a738372 0x18bc4844a75914a 0x6d415a4a779172) (w 0x167402b859e94f3 0x167e0f083808b3b 0x191253dc48311c1 0x10c42394a7d8c32))))) (q (q (q (q (w 0x18642b5864494ff 0x4d408981569503 0x2a0e30c8648826b 0x148629085f30a4d) (w 0x18b40d484e30a5d 0x2a1619086668a4f 0xdf2385c7910e15 0x1a2436d4a8782aa)) (q (w 0x2344c249008a 0x135c47946878d0e 0x100c08e80588db7 0x19a41bd837d0442) (w 0x196430b83210cce 0xaac51d84769513 0x95431780d30586 0xba454488fa9517))) (q (q (w 0x13fa544c7bf1072 0x1d1c3514a8d8bce 0x86c10746a3808a 0x1a9635280628e8f) (w 0x23e2547c6230ccd 0x5041854a899512 0x2a4e08b830a9523 0xdf2348c6370d21)) (q (w 0x1e4c3b741138226 0x17e42f889c28edf 0x1dce3be87729387 0x2a123bec2e914f9) (w 0xe0a53ec6590c2e 0xd4447e4a9582aa 0x9a453c4a899512 0x2a0e2b58a82952f)))) (q (q (q (w 0x65209ac0830269 0x940cb4195804a 0x6660128198832f 0x6fa1dcc0270771) (w 0xd40e141bf806a 0x56604181588387 0x31a128c08504a1 0x9c1db40c78046)) (q (w 0x38601980e0876f 0x7020dec0350379 0xcc06f41c1806a 0x37601980dc81bf) (w 0x55a4b3c03712cd 0xc401d41578106 0x93e042824e8077 0x30a062c0230189))) (q (q (w 0x8c06040c38046 0xc6018803c8183 0xf3a01ec03707a1 0x21c21343cf806e) (w 0xf462b48a2e810f 0x2702213c6390ead 0x189c4c34757804e 0x252e32d894a930f)) (q (w 0xeba4b7c4f312dd 0xbc1e5401f803e 0x6b601681ac875f 0x92206cc02b01b1) (w 0x6c057424980fa 0x53e03d814e815f 0x27121e5c65913b5 0x155452349c18c66)))))) (q (q (q (q (q (w 0x276e31d8a1e938b 0x2a5a50fc63b14f1 0x9ac5394a2f8c76 0x1df62b5877c948f) (w 0x253236cc6230db1 0x18bc538494d8cba 0x273e01b89ce94e3 0x255a51ac6111469)) (q (w 0x195c4a74957805a 0x257e015895e929f 0x29524f9c55313e5 0x184c5304a558c22) (w 0x9ee174827a94c3 0x269a4bbc4d912ed 0x19444f049a78c22 0x14d6316853493c3))) (q (q (w 0x25ce27b865f12e5 0x2539c40300b1 0x1a34000468b8d16 0x1a3635080448003) (w 0x18a022c69f0089 0x1abc04640638d56 0x1a7e3618132811b 0x592099c6c50265)) (q (w 0x1c241c641658d96 0x103e391840e871b 0x17b2350c7850bd9 0x1e0c2f646ab8efe) (w 0x1b0e3c385ec8d5f 0x1ce22f6c7890bd9 0x1d4c3a246c58ea6 0xe363a9838c8d97)))) (q (q (q (w 0x1bea35fc7070d7d 0x1c1c09946fb8e0e 0x1c1e3ca873c8267 0x1aaa0b2c79502c9) (w 0x1e4c37b46ab8f2a 0x1c263c9873e8def 0x1aba391c7930f01 0x1e4438f46af8f1a)) (q (w 0x1bce3c586f28e3f 0x2345c78b0d15 0x1dd434640018eea 0x18e3ba80628d1b) (w 0x52019c0330029 0xd400a406f80de 0xde01b8014806b 0x52035c06b0029))) (q (q (w 0x1f7c00a406d80da 0x1cf63f980148e73 0x5239fc7e70029 0x202c00a4745900e) (w 0x1dd63f180148ea7 0x523bfc7eb0029 0x203c00a47818ff6 0x1e1640c80148f07)) (q (w 0x523c3c8130029 0x1fbc00a4789902a 0x1e363fb80148f17 0x523c8c7ff0029) (w 0x2403b40159006 0x2e00580768013 0x1da006c00d00ed 0x8401d40778f32))))) (q (q (q (q (w 0xc601080308077 0x1da39cc79f0e71 0x18cc4b740778f3e 0xf2e1a783ca8f27) (w 0x1cf23cac63b148d 0x1e9c39f473d8f66 0x1d163e387448e7f 0x1dd23a9c7cb0ea5)) (q (w 0x1eac3bf47758f46 0x1e063dd87808eff 0x1e123c1c7cf0f05 0x1f4c3c347858fb6) (w 0x1e263eb87888f0f 0x1e323c5c7af0f15 0x1efc3c8478d8f6e 0x563e180148f23))) (q (q (w 0x27ca3ccc47f1469 0x1554530479f8c22 0x1f7e30889768faf 0x6523f1c17f12f1) (w 0x86c2c647e7842e 0xee423047eb8b0a 0xa5c11181968fdf 0x1fde05b87f38532)) (q (w 0x169a3f3c1690fcd 0x15323fdc5850fd6 0xa723ffc037006a 0x21b2401c0250046) (w 0x1fda403c905090a 0x1fde314800f04ce 0x1fee1c883b10ff5 0x202e133843b0c19)))) (q (q (q (w 0x203e233812108c1 0x9ca409c3ef0b19 0xc240ac003000a 0x9940cb40318102) (w 0x150a40cc297053a 0x514070496f89e2 0x27ce51d82aa92ef 0x183251ac14501b9)) (q (w 0x1832523c43909ea 0xa62530c4f704ca 0xf6a53cc0250046 0x29aa54bc4250072) (w 0x104c0434a6b804a 0x37e0a280de8827 0x2a66035806f098d 0x2a6e20d84170739))) (q (q (w 0x2a762c687eb0419 0x149254fc075082e 0x4ec0ab4aa1876a 0x2a960a081089547) (w 0x18a405f832f052d 0x2aa62af8878954f 0x2422555c25b054d 0x12fc4784aad897e)) (q (w 0x2ac625f8896955f 0x2ace0a7868d0d91 0x40c0a786ad01b1 0x140a06cc12901fe) (w 0x9ac0df46ad8756 0x2ade2498646956b 0x199433483351271 0xb643224ab98cae))))))) (q (q (q (q (q (q (w 0x2af61d588ee9577 0x1c1c3b689e10af1 0x2b061758646957f 0x2412561c4bf11fd) (w 0x26cc3334ac5897e 0x2ae425884af1272 0x10941ed4ac78cae 0x186c2488ac09593)) (q (w 0x2b2e081893e9583 0x18d424882d90c8d 0x1ac600086b0959b 0x1f4c4268ac71239) (w 0xecc1ce4acf8c42 0x18cc2a14ad18872 0x2b1a569c4e70aca 0x2b5647487bb106a))) (q (q (w 0x284a56bc41d079d 0x11f453d4ad9878a 0x4c0b3897494f7 0x12d256ec1bd15b7) (w 0x14741ff8adf8246 0x195c2c786650cce 0x1a6a570c61f09d2 0x278417d4ae3862a)) (q (w 0xa02572c6f90e82 0x275a573c01b003a 0x161c2c583b30832 0x199c11182190a4a) (w 0x166c31284e90cae 0x233c16a88a895d3 0x2ba4537866495d7 0x2ba631286570b1e)))) (q (q (q (w 0x148c28e82250329 0x6940d0893095db 0x210c40486a68343 0xe1e1c383ae834b) (w 0x199c33484b11271 0x1edc41888d90cae 0x188456343af8c42 0x2bbe21b868a958f)) (q (w 0x235a4fdc48b13f5 0x27ea578c8d50aca 0xa024d5c0ab1356 0x187c4c74af39342) (w 0x2bd62718930931f 0x140a57bc9390ccd 0xe41ee45038302 0x34004803495f3))) (q (q (w 0x2bf609d837e95f7 0x295a57fc42b08e5 0x216a580c31502fa 0x240a581c2eb05aa) (w 0x179c4bd4b0589b2 0x2c1e1d585610882 0x2c2603c807d03b1 0x2c2e35587550a01)) (q (w 0x832586c42b1211 0x13a428f4b0f82de 0x1e7426783dc9623 0x122c01c83ab160e) (w 0x1b8c37089550156 0x133e37286bd1362 0x19a255dc6351575 0x2c4e2528b078626))))) (q (q (q (q (w 0x153258ac4d91139 0x25643504b178c66 0x10bc05284449633 0x1b9435e80e8885f) (w 0x2c7600587869637 0x2b3258fc00b0e7d 0x11f44844acd8c36 0x34005877e9643)) (q (w 0xf6a591c8250012 0x28121e0c4210782 0x1fe2210c257062e 0x281601780291592) (w 0xe41ed838707b9 0x53c03186c8870f 0x2760a0809c80c7 0xfde24f83f70945))) (q (q (w 0x1832564c0ff093d 0x2c9e1358b2589ee 0x2ca648e84d9121d 0x162a564c4ab1591) (w 0x23b2595c5250fce 0x2c0434e4b2d8ac6 0x11ba34ec2c70842 0x25fc3884b2f8856)) (q (w 0x2cce219846e9663 0x2cd630c83b70a49 0x2cca59bc4e70add 0x10b42204b33877a) (w 0x2cc659883d49673 0xee2590cb2111f9 0x2aaa59dc39107f2 0x123c1c34b3d834e)))) (q (q (q (w 0x2cfe1d68502870f 0x11d25a0c4df0e45 0x2bda5a1c02f0056 0x60441f4af78cae) (w 0x16644e34b459612 0x2d1e4aa86a0938f 0x111a4cbc635132d 0x60433f4b499352)) (q (w 0x264e31989929697 0xee25a6c55f1695 0x89c19d4b4f871e 0x2d4e4d886c296a3) (w 0x1cea5aac21f049d 0x1e825abc0eb0d7e 0x6400b8ae71636 0x10b424f40198036))) (q (q (w 0x1e41ee88328f43 0x340194b1b80fe 0x182454e4b598016 0x137c4a04a9d8c0a) (w 0x6d416b81f29283 0xaa411682aa96b7 0x9fc4d48444845b 0x2d7616782b49353)) (q (w 0x13fa49ec17b1279 0xeac2168b5f968e 0x17dc5424b618c22 0xfd400f4a858c0a) (w 0x19741af8308803f 0x13645a38b4a96c7 0x1b043bb4b478c26 0x189c0c8851e96cb)))))) (q (q (q (q (q (w 0xc3c11c874696cf 0x186c23547479492 0x18b40d389ba96d3 0xc2c10c83109377) (w 0x2db637885ec96d7 0x199428f81230d25 0xce44be46938cce 0x25f63338665066e)) (q (w 0x2dbe19b833900b1 0xe4298850907b5 0x142631583c50ab6 0x11d45b8ca0f0a61) (w 0x14c2d24b738c56 0x164402c45a580aa 0x60c33f4b758b26 0x24ce2d589328cff))) (q (q (w 0x29ca4fbc62b13ed 0x199c33480b9044a 0x17fc2fc8297052a 0x1814112829494e7) (w 0x2dde19b86690cde 0x1eda5bcc13b02b1 0x20542fb88030662 0x1b142188a3296f7)) (q (w 0x18bc06982a90dde 0xcc4190827296fb 0x2dea5bfc0050006 0x1eda142c815050a) (w 0x17dc302866916fe 0x8fc0a9807696ff 0x8c01082b301ea 0x1dc11a83809703)))) (q (q (q (w 0x124c5c080db01e2 0xd5c4cb8679083e 0x9a419d842705aa 0x1343348b7f04c2) (w 0x296430285ff009e 0x2a72078c5f70c16 0x3c43ed4a598b72 0x28cc4a489fa81e3)) (q (w 0x200a4a4c47d0856 0x2864299480385be 0xf144fb81a7097a 0x15942b587530e7e) (w 0x1d9422083ab0f8e 0x1400187290d9e 0x10ac30285ff000e 0x1e22394c54f0c5e))) (q (q (w 0x1c002800301e2 0x28661a8867a81e3 0x200a5bfc6050bfe 0xd441ab8815050a) (w 0x19ec401c7b70bee 0x15325c0c6050bfe 0x200c3c44b83879e 0x200e0018005000e)) (q (w 0x19e45c2c41f098d 0x17fc3028803170f 0xc00287891702 0x135c5094b89800e) (w 0x1cfc53589950f8e 0x1400182d70c82 0x11ec2fb8609000e 0x1b524cac7bb078a))))) (q (q (q (q (w 0x265432282b30a9e 0xf1431585ff0bee 0x1eec4fb873712b2 0x69c39f46d588f6) (w 0x34c15f82e30556 0x1b543d7881516f6 0x1dd44fb873b0de2 0x299c23d84910f76)) (q (w 0x2e240a284b50862 0x13402887530c56 0x12fc129860b0bee 0x16a43e180f11702) (w 0x17fc30288030cf2 0xc00280070f12 0x190453585a08dab 0x1441428b7b0cce))) (q (q (w 0x18142fb8609009e 0xabc3208548850b 0xaca157c5ff0c12 0xa1415786450a7a) (w 0x51425a8a67079e 0x1b542db85c300ee 0x1444018679083e 0x17fc30585f7009a)) (q (w 0x1c3c48b810c0a 0xa160788003000a 0xc4c1a385b71299 0x2d2c13e82a90f06) (w 0x1cec36089e70de2 0x10c40698a330e66 0xc2488aa50eea 0x18bc0268007000a)))) (q (q (q (w 0xb040c0861308f6 0x1d340a484d2855f 0x1efc249872901ea 0x1cfc3098425055e) (w 0x15942b487c70f76 0x129412980230042 0x1ebc131877f097e 0x2e04142826912ee)) (q (w 0x19142a787c301e2 0x1e242ff864708f6 0x17dc0018005000e 0x13402884b4855f) (w 0x135c2d48a128dab 0x2a041a387c70cf2 0x69c37887a70552 0xb0c0698a8b0e76))) (q (q (w 0x1dd421883c513ee 0x1d4c36a84910f76 0x191c2a7847b055e 0x17fc12985f70c8a) (w 0x98c3bf84bf0c0a 0x3c40018005000e 0xa1413487af0c5e 0x154c50942af8f86)) (q (w 0x15243a983c509ae 0x19e42d4841f079e 0xaac154819b068e 0x28cc3e3873b0de2) (w 0x1dd42188a6b01a6 0x124423d86410f76 0x182c2fb860914ce 0x12fc30285ff04a6))))))))) (q (q (q (q (q (q (q (q (w 0x1400387891702 0x9a43d7862f0006 0xabc15f87c3050a 0x3c40268051096a) (w 0xeac0c08a5481e3 0x3c607887da850b 0x15a43e38b470e7d 0x14001854f0aca)) (q (w 0x4dc0ac42af800e 0x254a0acc0fb01f2 0x28a451946d58c5e 0x185421584810156) (w 0xf1426f89328e53 0x200e17686468f7f 0x25ec14085e71691 0xa0240ac3ab0c2a))) (q (q (w 0x3d2267c181099e 0x50418649338286 0xc0c1064995828e 0x28a60bd868a8607) (w 0x135c3c185b70f95 0x1c002800309b2 0x4440878a2294d7 0x44611a824e821f)) (q (w 0x288e2d584df1371 0x1400180f10f0d 0x10c400a40f1800e 0x2a9600380050006) (w 0x1cf43d5831b0611 0x14001825b04aa 0x173218dc0f1000e 0x7bc3dd824307a6)))) (q (q (q (w 0x1de43b182e90a5a 0x1abc3918b5f0f4e 0x19543c443d39446 0x2d2600380050006) (w 0x137c010802507a5 0x1eaa1e9c5510c5a 0x183c30987891306 0x1ecc12d865107a6)) (q (w 0xc5a4867b06a2 0xf4e3188007000a 0x1f1c2d087d3154a 0x16a43d7804f00a2) (w 0x1c0018753083e 0x1f3c00285c10386 0x14925bdc0770b7a 0xd4439e4b818b46))) (q (q (w 0x14001825b0636 0xb7c14c431b800e 0x14bc4ad8aaa9713 0x7bc39f81a70582) (w 0x1dfc1a3837106de 0xc84198867b0f66 0x187c29286670bf6 0x94290854f0f12)) (q (w 0x8400380050006 0x1ece31684df004e 0xafc1608a790f55 0xcc414d47ab81e2) (w 0x3c4011802514f3 0xd4419083089717 0x69c3d5895c971b 0x1df43c3495d8c5a))))) (q (q (q (q (w 0xd1c339895d0f4e 0x16a400380050006 0x257631887868ce7 0x137c3398b8f8cf6) (w 0x1c00180050ea6 0xc2ab87808ce7 0x19ca5c8c007000a 0xc6c3d985a30c3e)) (q (w 0x1f3c2d4804f00a2 0x1400187531722 0x19545c04673800e 0x2dec33986010be2) (w 0x17042de81c3041e 0x1440128077083e 0x1ebc0278027000a 0x14001895c8ce7))) (q (q (w 0x186c3c347b3800e 0x1ecc306842d0f22 0xc00280f10852 0x2e3439e47b3800e) (w 0x1400186510f12 0x131a4aec0f1000e 0x1e1a5bdc67300ea 0x16843d98b7b07a6)) (q (w 0x16a402787c709f2 0x170c3a98051047e 0x1f3c0038003000a 0x1ebc3398b490b7e) (w 0xc0028b8e87a7 0x34c3ba44f9800e 0x1bc456082ab0f86 0x14bc30a876b0f22)))) (q (q (q (w 0x1cfc0d387ab1446 0x1dfc2a787d30efa 0x9430f8b8b0a46 0x9c00380050006) (w 0x1e1a3d9c62d09be 0x1ecc2d185250c32 0x14401284f90ce2 0xc6c2d4804f004e)) (q (w 0x143a987cf12ba 0x19ea18dc0070006 0xc6e18d85fb098e 0x1dd43e184250a11) (w 0x299c560847b0f76 0x1cfc21681a70f22 0xc31886190efa 0x1e1c2148007000a))) (q (q (w 0x1d4c3d787cf09be 0xc6c0038003000a 0x16fc2e18b4907a6 0x19cc03a823b06b2) (w 0x945c4431b8f5e 0x3d21e9c0f10046 0x8e011802105d6 0x1f1c27cc55f168d)) (q (w 0x83c4ae82af1316 0x69c3e585b70f9e 0x9540278027004a 0xc00383d30efe) (w 0xf143dd4027800a 0x1f1c2a78a6b0a5a 0x1df417481f30ea6 0x66c01387a71382)))))) (q (q (q (q (q (w 0x1dfc12a82c30556 0x14001802507a6 0x18c42d48021000e 0x1e22013c0d30c5e) (w 0x256437880270c2e 0x121451987370e76 0x4ec3e180230eea 0x18c433d84bd028a)) (q (w 0x1c400380050006 0x2a945a4878706b6 0x1c00280030636 0x35c23940278f5e) (w 0x1e245288786809f 0x9c00380050006 0xc6e2428b7c855f 0x8c25a83730cd1))) (q (q (w 0xd1c18d87a31582 0x13402886310cf2 0x9543e18655097a 0xc0038b8b0efe) (w 0x1c0028787000a 0x9c157800312ee 0x185c3c3404d8f5e 0x14001804d00a3)) (q (w 0xc028404d800e 0x7ba028c007000a 0x941ac81c306ee 0x1e9c4e082bf0042) (w 0xb0c3d180230f56 0x140038b8b0efe 0x1ebc02680510fa6 0x86157800312ee)))) (q (q (q (w 0x84011c6310cf1 0x8601386550fa6 0x27ca012c6f10555 0x843c440278336) (w 0x1f6c00380050006 0x13604581048043 0x2052028c1bd0a99 0x133a045c1810ac2)) (q (w 0x19a2082c0ab0c2a 0x137c36142af8cb2 0x15a4324431b8c9e 0xf4e09b80e086e7) (w 0xc42267c6cd0359 0x50c33d42098412 0x1eda296c0e112ee 0x1b3436e40218042))) (q (q (w 0x19ce11e81be8ce3 0x19ea36ec56916b5 0x185c322477f8be2 0x1de20f80768f47) (w 0x1e9e21884bf08e5 0x136e1d184db0a09 0x60404585e912f5 0x19e411f80768117)) (q (w 0xd5c2138655056a 0xada03bc02101e2 0xd5c2138077028a 0x1e1a03bc02101e2) (w 0x1b044e240f185aa 0x1ebe21889f48f57 0x15841d589af0115 0x1884306408b8c26))))) (q (q (q (q (w 0x1eee09e80dc8f67 0x1e223e1c5b70cf1 0x1f1e0018005000e 0x1f6a045c0ab0115) (w 0x14001878d00ee 0x8431a87c7000e 0x1400180070f0e 0x1c002802101e2)) (q (w 0x24fa001c7b70006 0x1e0bf800582f2 0x344239812d01cd 0x25e43f180048043) (w 0x11d42068472800b 0xeb41d2893c80ef 0x3c607a849281cf 0xa5c14d82e3032d))) (q (q (w 0x15445b08780825b 0x194c3a9862d09ae 0x98c54e873d0b6e 0x1e444eb812d04a6) (w 0x1e1433484b10242 0x1b403789850f16 0x195c31180350066 0xce42c787450b2e)) (q (w 0x103600187391272 0x1ede27786370a99 0x1e1a3e3c5b70a99 0x45c084440d881a) (w 0x1f3e08e81568f97 0x1e1a3e9c65906d9 0xcc41bd87db85be 0x205630282968fc7)))) (q (q (q (w 0xdd408e81190cd2 0x1f4a1bac6230662 0x1f6c1c147d38caa 0x24f63f1833106ea) (w 0x55c07989e90f0d 0x89414a829d0bfe 0x199c4e384030b42 0x1f8c035806d0fa6)) (q (w 0x188c39c893d15ee 0xc19887db0706 0xae4539815692bb 0x1f6c1c1895d04c2) (w 0x1ac01a80330e72 0xc49e86230662 0x17e44cc87d2927b 0x1f8c49e86690c0a))) (q (q (w 0x1ac01a803300da 0x1f4e00186230662 0xa540f389c30f0d 0x19a45bb8605049e) (w 0x1f4c311833100da 0x19143c347e38006 0x29bc0f380c314e6 0xa5c10e8121049e)) (q (w 0x188c0368739052a 0x64414e493d8006 0x93c02c85a10242 0x199c20682210806) (w 0x1ce43f1893d0c0a 0x1f4c311833100da 0x832206c7db0006 0x86418147d3842e))))))) (q (q (q (q (q (q (w 0xfe61fc83ee8607 0x10342138b7f04e5 0xc54c878d0f0a 0x1f8e20083b88fb7) (w 0x1f1e2ff86090f8d 0x24f609181170619 0x24e24a3c003128d 0xc4a149398006)) (q (w 0x16600180589287 0x29ba4aec0031365 0xc3ff49778006 0xde00180368fff) (w 0x1ba01ac0030069 0xc019406f8006 0x1ae001806a8067 0x2ba2036c00300d9))) (q (q (w 0xc55c49998006 0x26ce0018afa935f 0x2b1a349c0030d25 0xc57b49d78006) (w 0x299e0018b7493eb 0x2d624e3c003138d 0xc5b74a6b8006 0xe001897c94df)) (q (w 0x2040f8864103dd 0x113c21e497d810a 0x1634306839b012a 0x10b41d58684812b) (w 0x1ce405b88390c22 0xa6404f809509ea 0xbcc0d78261041a 0x19c0328049064e)))) (q (q (q (w 0xcea04ac65708f6 0x124023835706be 0x13dc0b78812835f 0x2540d781c30026) (w 0x153c03380690cf2 0x135c41a86410c7a 0x77c4208569108a 0x16842d386570cd2)) (q (w 0x18fc024804b0ad6 0x194c39140958516 0x14bc30687630852 0x2994309862d02e2) (w 0x209441481c3105a 0x20c438b8a4d0642 0x19a404a85a90af6 0x12c2d385a10cae))) (q (q (w 0x153c14580670092 0x211426b863f0c7a 0x66c2b588410ad2 0x23043168b3c812b) (w 0x34c43441df9202 0x18bc15382a9034e 0x16ac44e433b83be 0x155c1e28a130737)) (q (w 0x30231ec893112e 0x50c06e463f823e 0x182c2fe82b50572 0x3400487749027) (w 0x1a523bac81d0016 0x18a414b46958b52 0x17dc1494a73817a 0x261c2d34293853a))))) (q (q (q (q (w 0xe441cb854d037a 0x9841318a9d07fa 0x13bc2ff82650ffe 0x193c55f429d84ce) (w 0x170c1ac86789533 0x6cc2a24aa58caa 0x24e419c86689573 0xca43334abf8cae)) (q (w 0x2ba621a8aee958f 0x2bbe201812300b1 0x27f257bc48715b1 0x2c0c44689fd8902) (w 0x89c02c4afb85be 0x148c08f84011607 0x13b414c82950a3e 0x16259ec62704ca))) (q (q (w 0xa54192c323064a 0x47c5814b4784c6 0x162a581c299052a 0x30a5a4c65f0416) (w 0x2d6609087570022 0x19ce15c8673056d 0x1f0e31b865b0f85 0x169a5adc3351271)) (q (w 0x2f42324b618ace 0x18ec3064b6f8c52 0x152e2fd854a96eb 0x2dde1c083510685) (w 0x254e39186eb12a5 0x21525bdc3950fc5 0x1a450e80651412 0x1994024804b0b42)))) (q (q (q (w 0x17cc42886010516 0xb043eb4a1d8bf6 0x70c53281ef1042 0xdbc59181991052) (w 0x20c438b8a4d0642 0x12403488550cf2 0x214040806700ca 0x13dc33483130bf6)) (q (w 0x199427788450af6 0x18042f9884d0516 0x2874274884110a2 0x21404189fe8af7) (w 0x28761ca83b893ff 0x2b624fcc61113f1 0xb4415b4b7d8856 0x7c25bfc6090bf6))) (q (q (w 0x17c43354b818336 0x137c57b466b8cde 0x1594322466f8aae 0x18e41ab867a9713) (w 0xadc55a82b29717 0x1fee1d987fa956b 0x2e3e2b481c303dd 0x2040fb816703e9)) (q (w 0x278c41c4b91810a 0x2d724f1c6110c26 0x135c2974b5d84c2 0x2e5600880c09727) (w 0x1fbe008843b0fdd 0x2e5e56089e90181 0xee25ccc43114b5 0x186c5b484650872)))))) (q (q (q (q (q (w 0x2e6e0b5819896d3 0x21345cec61d1381 0xb1441888251042 0x19543344b9f8586) (w 0x214418988390c42 0x215412b8a57020a 0x293441841058302 0x28425d0c855109a)) (q (w 0x2e8e42688510c2e 0x12c2db8ba58b42 0x215427d828b0092 0x1240258ba4974f) (w 0x4125d2c85509f6 0x1c5c4168b230c26 0x1f0c418885106a2 0xf6c38989e7174a))) (q (q (w 0x1a42b488210072 0x123c145806700ca 0x15145d08829173e 0x18dc5d3854d0776) (w 0x10940cd857b10aa 0x20d42ae884d106a 0x6044e58104974b 0x2c8c41086130072)) (q (w 0x1a430b87171382 0x2e94145806700ca 0x29344148b9f0aba 0x662082c855109a) (w 0x27045c881f70c3a 0x204024856905d2 0x21424e5c4fb010a 0x21541a8882d020a)))) (q (q (q (w 0x6043c78b4a820b 0x212416f8b230c26 0x19403487c30702 0x2154042808300ce) (w 0xe408289cb1042 0x20a45cf89cb1042 0x15745d28855149a 0xaaa082c831109a)) (q (w 0x2a34220478f84aa 0x41608288349397 0x2c8a546c6550db1 0x293419888290586) (w 0x20c4033806500d2 0x191c04a81ee9697 0x18c404280810c8a 0x34c51c8b729723))) (q (q (w 0x183423d8429107a 0x70c0f181710c86 0x135c2bd80670336 0x21543188105108a) (w 0x1fbc06041e39052 0x20d41d5883916d2 0x13ec023804b12fa 0x10a416b81e28853)) (q (w 0x13fc41081771722 0x2c8c30989c512f2 0x2154033806500d2 0x41442284d701c6) (w 0x10a6546883083c7 0x213430b866503c6 0x154442a828b0caa 0x78e4288105108a))))) (q (q (q (q (w 0x2e423f7c3510cf1 0x1f5c0bb882105d2 0x2c8c4168a6514ae 0x1a41988321149a) (w 0x414422806700ca 0xc4c0f1875f0dce 0x185c33286691696 0x20c442a86550516)) (q (w 0x10a2082c851109a 0x214441281e38516 0x41642a81050c26 0x41440e89e31099) (w 0x1f5e00780c48853 0x20964d286c11395 0x1240238b770705 0x65a4bec0850106))) (q (q (w 0x2e3c0fb49cb82d2 0x214040806705da 0x278e4268105103a 0x140c4d0c9a114ad) (w 0x2e4251cc2c10302 0xeac51c88211736 0x1914416854f106a 0x2b0417583211072)) (q (w 0x199433483131062 0x1240348b2310a2 0x207427d806700ca 0x18c41458429020a) (w 0x18142fb8855109a 0x3d2416cba11052 0x2040328a3981c2 0xb941338ba10106)))) (q (q (q (w 0x41440e884d105a 0x1f1c1cb8a9c9697 0x13fc26b88450b6e 0xeac223872b12aa) (w 0x20f441a842b0ac2 0x10a442a847b0a0e 0x293c41c872704c6 0x27c082881d109a)) (q (w 0xa3c4f181bd1042 0x9940338ba11696 0x41440e864b105a 0x20b442a884d0c62) (w 0x141e30b86648853 0xad20f1c1e310a9 0x25404c80e1035e 0xbb4323864501ea))) (q (q (w 0x2074041808100ca 0x15ec3068669020a 0x185c33284290c62 0x215432a884d0516) (w 0x3840d787c2812b 0x191407a80990ada 0x2074041808100ca 0x15ec3068669020a)) (q (w 0x13ec2d084290c62 0xa2c30b86650096 0x12442a8655109a 0x20c204ac1e3012a) (w 0x41440e809505d6 0x2b044184095909a 0x20740f180951462 0x18c42bd860d020a)))))))) (q (q (q (q (q (q (q (w 0x185c42a86550852 0x2b0204ac851109a 0x18cc32440998c62 0x943b541058aca) (w 0x78e0b881bc804b 0x4144d182ed0181 0x2544208567008e 0x261c06044298c66)) (q (w 0x11c214849108ba 0x10a604a88410c4a 0xecc39c83cf0f25 0x1a4145842908d2) (w 0x10a604a88410c4a 0x15223c9c191140d 0xb8414c47c7879e 0x2043c9482d817a))) (q (q (w 0x254420856b010a 0x1941768a38810b 0x21406280830102 0xc844ff4081808e) (w 0x21630f86648107 0x2142062c00f0181 0x1e4e04a88410b1e 0x215428a828b1745)) (q (w 0xa9a4d1c0951082 0x20a42f581cb039a 0x6bc50983db0b9a 0x26443788779068e) (w 0x1d9433c8669097a 0x195452887690ed6 0x17142d584df0f7e 0x14943c988490b46)))) (q (q (q (w 0x124034804b1346 0xa2c241857b00ce 0xf1431584250c32 0x159442288550c62) (w 0x254420856b1042 0x6be426854f107a 0x1e4c2d187171061 0x21520e6c0490096)) (q (w 0x6bc0e6828b1746 0xdbc33441af909a 0x195414586450cf2 0x215442688310c62) (w 0x14743c985a30b8a 0x19c02480690096 0x6bc04a88410af6 0x2544208a010a52))) (q (q (w 0x1ce40b38548839b 0x1a421d8439079e 0xa3c31f47178af6 0x11a4248860d0126) (w 0x18cc291871708c2 0x168c32a828b0cd2 0x254420851d0f26 0x18fe024804b0af6)) (q (w 0x1a400981670f8d 0x77454047178af6 0x254420857b0a92 0x28ac14047398c66) (w 0x207405582c314e2 0x20e4040842b0c2a 0xf3c00883990852 0x20a412a87390776))))) (q (q (q (q (w 0x1a45918aed07a2 0x1c5c0bb806700ca 0x280c291884d0c66 0x21142bd80951082) (w 0x124a032c1af039a 0xf463218081839e 0x18cc03288550c7e 0x7344228a03109a)) (q (w 0xa62032c83d035e 0x1c9c322845d0a32 0x210430c82df13d2 0x21420d7c631012a) (w 0xa2c28981cd9422 0x19404a88410c32 0x19544284429909a 0x190c22685198c1a))) (q (q (w 0x210430c857b0852 0xedc4268631012a 0x1422214c0650096 0x211421281a709be) (w 0xf3c3c985491092 0x15ec034851f107a 0x123c04a88410c32 0x11940498b9680d3)) (q (w 0x144c508897d0c82 0x182c0f18a3d00d2 0x26440e81af0852 0x19c023804b076e) (w 0x20a430c828b00ca 0x21043be8821149a 0x11e4268631012a 0x210430c828b0399)))) (q (q (q (w 0x20c1394067812a 0x19c3c985a3151a 0x293414580490096 0x4400983930a32) (w 0x1942bd8631008e 0x254420884d0c32 0x9bc306404790aa 0x11e02388308093)) (q (w 0x12e16583570569 0x1cba032c321055d 0x65429240678d7e 0x11e023883480d3) (w 0x27b2041c00b1365 0x185c45a4095808e 0x25c3dd41af916e 0x24006878c839b))) (q (q (w 0x1d4a145c0470016 0x11c0058009001a 0xe4e0b487d2855f 0x2dea181c1730605) (w 0x8dc58744298a22 0x14462758ad08a13 0x7a28cc26916c5 0x18644c9401f8712)) (q (w 0x168e2db87b68af7 0x202a31fc4f71691 0x185421747178c52 0x1c9e32e8b8c885f) (w 0x1efa39cc4d913f1 0x188456a47538aae 0x1e4e20f8a9e8f1b 0x2b221e0c4830781)))))) (q (q (q (q (q (w 0x18544fd47b78ca6 0x19fe309867e8f77 0x28fa3e3c55f167d 0x185452147d38c5e) (w 0x6963e481a49017 0x18a1cac3950ff5 0xb0c394406380f6 0x1fee30a89488e53)) (q (w 0x2092096c61d0259 0x16ac337481d8c22 0x68601681a08cdf 0x39a410c6151355) (w 0x7400340e7803a 0x763168a22800f 0x12ce2598055096d 0x2d3225bc54b0a8d))) (q (q (w 0xb0c3e945478c26 0x1ca612a87288a97 0x20a00ec5590039 0x1f4e11f8083808e) (w 0x259a412c1811041 0x243c448298286 0x1e26023800b001a 0x27da418c2410b89)) (q (w 0xf141d584251662 0x20d623e842b0aa2 0xd9441cc5bf0cf1 0x21060a287d2907b) (w 0xf241e386f10a69 0x10ac23e8a5b0bda 0x211658c86e88a6b 0x12fc48348498c9e)))) (q (q (q (w 0x12fc3cc88ec909b 0x186c47d84a7120e 0x246430c86171222 0xe6c44d48518c2e) (w 0x11c0048a6a8737 0xeac244830090ab 0x50c1b443018aba 0x230c0c088769293)) (q (w 0x223c12d888c92fb 0x10ac23f879e9327 0x26ae16a82b49347 0x15142a1841b0129) (w 0x26ce0a385ef0be6 0x17bc0a28147056d 0x185c45049e38bee 0x27e644f89ed8c3a))) (q (q (w 0x128424e812f0099 0x108c1d483d4809b 0xf562e18680825f 0x1512211c01101b9) (w 0x272250c6330ad2 0x2763048607028a 0x18ac3a98a0f08ed 0x14c223bc3c5090e)) (q (w 0x191a4fdc1a70ab6 0x18cc1b949ff8c62 0x19a4090829686e7 0x2806023832713ea) (w 0x280e0238abf0cc9 0x13dc503c2390419 0x1cf22c4c5850b12 0x11c0058009001a))))) (q (q (q (q (w 0x110e221885c8e7b 0x22ea507c6a914c1 0x193433383270662 0x297c2214a238ca6) (w 0x11ec23e848b1192 0x161411d820c8887 0x1e7c45e420d8b16 0x12942f185b7118a)) (q (w 0x2334221858f1186 0x288c49c84b1117e 0x11c329864d1406 0x2a7409688c88887) (w 0x19dc0a3873d082e 0x165c33184430cf2 0x24e4466858f0242 0x194c3268a031446))) (q (q (w 0x16fc5044443808e 0x2334221807500e2 0x12c450786530c9a 0x19345018a231272) (w 0x18c44644443808e 0x110e32988cd0886 0x22d448286d510d9 0x17963aa893b0bca)) (q (w 0x17442f28501121d 0x18dc2a245e18bc2 0xd1c2c785e11256 0xb840ee81e9124a) (w 0x5dc0cb812d059a 0xafc2c185810416 0x2804524830f0536 0x45c090844304c6)))) (q (q (q (w 0x163c33189390b2e 0x11c3268a031446 0x110e24189f683d3 0x6f22f0cb3108e9) (w 0x15244b785e5847e 0x2a42326c5ff0c12 0x20a42a2473d828e 0x11c31d82b90a92)) (q (w 0x11c0068b1e8f3f 0x2e416e88189053 0x89c112829292df 0xd0609183409403) (w 0x2c0a192c0470649 0x189c5b385230802 0x11a2504c0470322 0xaf2511c4010806))) (q (q (w 0x19ea515c6790fa6 0x28c625e84bf14be 0x28f6023800d1639 0x199c51fc2250535) (w 0x1e1a521c04714de 0x11923c3c4eb09da 0x46c08e8a730c16 0x27da526c0bd0c52)) (q (w 0x422527c431097e 0x8ec20f873d0012 0x2a14184830b0cf6 0x11c32c83510cf2) (w 0x187c30c892294c3 0x244430b890e94d7 0x4fc3e54a8594d6 0x251a3e5c30f0612))))))) (q (q (q (q (q (q (w 0x11c49c4947808e 0x250e02389429273 0x259a02cc04700b1 0x11c01d4967808e) (w 0x2576023895c8077 0x324bbc04712ed 0x11c004400d808e 0x2e023800a8013)) (q (w 0x26ba4ccc0471331 0x11c34949af808e 0x275e02389d68d27 0x299a4fac04713e9) (w 0x11c4e34a67808e 0x29be0238a6e938f 0x273a001c0470005 0x11c59e49cf808e))) (q (q (w 0x2a7e0238abe9523 0x2c0a55fc047168d 0x11c5774ac9808e 0x11e0238b5a95a3) (w 0x4fc19482030611 0xad256ac10900b2 0xbc414d4aef869e 0xca44bb42f1852a)) (q (w 0x1644e38aa09607 0x1a9a550c5f50c0e 0xcac4e34b0f87c6 0x16258ec6690cca) (w 0x16258fc32b0652 0xa6a18fc31f063a 0x2cc630585f5017e 0x2cc422989c70cd9)))) (q (q (q (w 0x182c30185f50536 0xcdc19c8aa0967b 0x170c33c4aa1967a 0x62419b829a967b) (w 0x1a020c4c60b0bea 0x2b5c2a44b3f898e 0x12bc5374ad78a8a 0x73a5a3c6670cca)) (q (w 0x1fac2844b498ada 0x2d2e30186070b1a 0xcb6197832d00b1 0x2d360da863b0571) (w 0x19e25adc0b9052d 0x47402c4b6386b6 0xba41bd837d049a 0x24f4117824e96cf))) (q (q (w 0x100c330822100b2 0x86c09a830c845f 0xdec08e82eb00b2 0x100c330822f06fe) (w 0x99c1328784826b 0x1986311872c845f 0x1cb62e085c310a9 0x2da6313818d0531)) (q (w 0x9425bbc21d049d 0x2dee0fa81f3043a 0x2d325c6c1210185 0x525a6c261059a) (w 0x5600680090016 0x2e3e13082cd143d 0x2e462dd85b910a9 0xb2c1a988550571))))) (q (q (q (q (w 0xd4e1aa809504c2 0x1e16004800d0f09 0x1125cbc34f0615 0x36c159470f8e1e) (w 0x19543d94b9b86ce 0x119c40780c08f67 0xd941b3800c8183 0x19a419a89c6973f)) (q (w 0x8641074ba19422 0x50413483110e7a 0x9b413587da8e7b 0x2e9611e81bc9747) (w 0xa4a07fc0ff1595 0x159c0de4acb831e 0x2e9e27385430a9a 0x2ea602c832d16b5))) (q (q (w 0x2112342c6110d09 0x2c3c2484589be 0x64416d82928f0b 0xd241a5892e9757) (w 0x2eb626c8b5e8693 0x27ba153c957054d 0x18bc48249ef8c6e 0x18ac4584baf916a)) (q (w 0x18b44804bb1915a 0x21925d8cbb10c5e 0x218a5d9c8f10916 0x2ece5d9847d090a) (w 0x242a5dac62b1235 0x28de51b890d09be 0x29ca4b5c4f312d5 0x18a414a4bb785ba)))) (q (q (q (w 0x2ed65da89089773 0x22fa5ddc62b122d 0xa525dec8c10856 0x2f061968bbf8596) (w 0x14ba5ddcbbb1209 0x5c43064bc389be 0x2f1e31b854d178b 0x242448d8a0d11dd)) (q (w 0x120c4824a0d976a 0xd940054bc991d6 0x184447d4bcb86ce 0x34c23b4bcd9222) (w 0x2f3e308890e88ef 0x1425e8c1a71281 0x284a028c5690c66 0xb8414b4bd38856))) (q (q (w 0x2f5e1c783ce97ab 0x2f6648886131141 0x223a4efc9df15f1 0x98414c4bdb92fa) (w 0xda603a836897bb 0x234c467875311ad 0x137c2d58a1297bf 0x242448d83c50856)) (q (w 0xbf25f0c92111de 0x2f8e464889f04ae 0x77e45681df10fd 0x2f9647d86151141) (w 0x19925f3c3c50dd1 0xc9414d4be98c42 0x13542a68a36864b 0xdb603a836c97d7)))))) (q (q (q (q (q (w 0xa5a5f6c2cb052d 0x96c00e4bef865a 0x2f061308bc097e3 0x2eaa5f9c2410ced) (w 0x1d4c48c4bf5865a 0x2fde48f88ed120e 0x2fe646080d310b9 0xa6a1b6c07306d9)) (q (w 0xc925fdc1210246 0x2c1447f432584c6 0x2ff61348b74960b 0x9a45ffc6350c19) (w 0x300e16f82969803 0x3e2602c1811141 0xf4e07d87f707a6 0x1fde436848b11f1))) (q (q (w 0x23b24c9ca651325 0x2996483891913ee 0x81627b82050b15 0x301e4878613113d) (w 0x2ee2604c42b16bd 0x1c42e44c0b831e 0x161411d858a8b93 0x303e16d8298981b)) (q (w 0x22d2608c08f0065 0x6dc15e4c1384b6 0x44a0dbc60b0bfa 0x7442b4113822a) (w 0x240c519886a982b 0x9841668294982f 0x2c3658688fc9833 0x1832019c0970065)))) (q (q (q (w 0x2e2a5d1c63b1746 0x30a60dc2d31546 0x307614d829505ca 0x29ec471848911e1) (w 0x10ac23e8a54983f 0x229423b88c694ab 0x22f446288c110ba 0x18340b687f288ef)) (q (w 0x5b613082cf17ba 0x19ca5f0cbe111f9 0x30144444c219822 0x106c20f854c980b) (w 0x240c394886a9847 0x14343064c259166 0x2c845f045178a2e 0x2f86318867a9643))) (q (q (w 0x2f4a613c42b13ed 0x2cf25e9c3c508fe 0x2f7c46c4b3d8c6e 0x2d7631a8b5c97bf) (w 0x19e2614c2df0529 0x30b61bf8c2b8222 0x18325e7cbcf11f1 0x188c0014c2f84c2)) (q (w 0x225430888988007 0x18f444d4a6394c6 0x30ce18f830c9863 0x22d261ac4d70d75) (w 0x2f0a61bc9170c5a 0x240448188ad034e 0x8e41074bc390fe 0x125211cca49061e))))) (q (q (q (q (w 0x29262308469017a 0x2ea251ec0091479 0xf144834ba985ba 0x9a45cb4c3991da) (w 0x30ee3b78576972f 0xc7618e821b0611 0xa4a0d0c0a10341 0x16445644c3d8172)) (q (w 0x13b46104ac98a2a 0x149414c85fb09d6 0x2b22610c2610c4e 0xd4c15b4ac98c4e) (w 0x272e10b89ca987f 0x31063118a6f0cd9 0xf6a414c0091051 0x1fc03c883b078a))) (q (q (w 0x31163148a489887 0x63e16d818f03dd 0xc22623c42b1155 0x95c35542018402) (w 0x2bf60a38afc9893 0xa5a625c26f061d 0x13fa08cc1190236 0x13fe26b897901ce)) (q (w 0xa4a073c0a501cd 0x7ae17080fb03d6 0x17fc2f780b917a9 0x17bc2ff829697ab) (w 0x20f631c883c989b 0x19e2627c2e70701 0x309c47f4c5186ca 0x314e472890b11e6)))) (w 0x3156005800d0e89 0x310e4218c431065 0x1e22624c6511891 0x62bc35906b6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(1,1139548160517513397),(2,32519705015408685204441884995803457386397388816388),(3,2048711556803578913924463196241926),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,113261375897686),(11,188421),(12,45943461186328566346170373),(14,302092432382468758940584132649),(15,1459212463790161989),(16,56830176186674624883840518558694187028),(17,1148555360645005502),(18,108505445994246182942326806),(19,103671550775930616767987734),(24,1376393),(25,106663500800151),(26,106663836401810),(27,109414427410578),(29,1245321),(30,15436726471),(34,14610163604140780027908),(35,1139541013624791229),(36,75566940623001156505264291),(37,77078097667812220531523750),(38,7018411957921266989652399704211477),(39,846786653651262990050518294559),(40,5050909321196418182810300444950690),(44,13691617436),(49,23575750731575332442406918),(50,1139544860908855483),(51,2793753),(52,4949492320208892266996213224898722),(53,106663500832914),(54,106664373272722),(55,113812473921682),(59,103367511405016791359545366),(64,9187586561773603029173),(65,113261375971486),(66,1139548160517775580),(67,1712334),(69,2048741273108432201379575635451929),(70,128149162370373057381564435),(74,113262516822174),(76,1148554808472903833),(78,1022439721631121555),(87,10182981059645553156114),(96,604180029024783603212443910290),(97,954848893111279762),(98,810737553594581141),(99,954862087519273109),(108,2176959013221359091735),(110,86871620378770),(111,122607761555607),(112,100066162565266),(115,2048733840631423137338152492072966),(120,65592047962331188011630728),(127,1541626555795991928347776360955908),(130,9187577554025397813432),(135,102762974708233182135164957),(136,131403519197352),(137,869299194036461723),(140,9002839869819446370461),(150,616563055272628431878146506900),(151,99135754586078869956665414),(153,130869688240410236721250326),(154,5132066195500445878982106867523752),(167,1297054836638056472),(171,88521290514584),(172,65289078637662383513960584),(178,124825206662251983023669283),(182,41543425797410182510244275280122544276),(196,9335002860335821774996),(199,58337349310489194053025928),(202,810742502202319010),(203,1026915284316102818),(204,1026919682631049378),(208,140209296483155817754774280879816640167940),(210,569483248557709473859642834972),(214,10847144907794660253730),(215,16443162678),(219,7785381783651690504342),(222,819750800968704162),(223,1035923583082487970),(224,1035927981531660455),(225,1035927981531652258),(230,10403119255),(231,1121531562716209305),(239,767592344454572154531885858872),(241,819753550150434983),(244,1139544861915390075),(245,576945347238037414245242708116),(256,75564874335441879278411949),(258,9224435015573008916643),(260,75566534551415712392798362),(262,619041354937035039793302831266),(278,93696104703966975552249878),(279,139650997330099),(284,5071181813677716583376004828119194),(292,1369121227842879528),(295,97318457409704),(296,105564995961004),(317,5050929131560190543519668859478021),(321,1121530463204679863),(322,17282012711237931407257788833354653737),(325,113262583988382),(326,140203706269886),(329,846777897163456660),(334,5111756551216446610158013136617644),(339,28317910107462253830139849450799696923886606221316),(343,1035941175671111782),(345,855785096552431766),(349,130307833233565),(376,41211017304696175179310487670139191460),(377,76471605598141849628164254),(380,1148524020133961878),(383,5071211541165059883758896180281524),(384,1477236208819576902),(385,103915862737067),(397,129359416652843104707690546),(398,75566608351904455984562349),(399,112163139592379),(402,9002929945110730014868),(406,112163139592373),(413,6288116485770747807882732737282089),(414,1135012671898730676),(415,3187019),(416,9298154414233064259756),(420,118477608298068373619736582),(425,9076725931904029089973),(436,7637816842660053696670),(438,1144028117624897718),(441,9187577554024525136041),(442,9334921801040624099485),(451,54504960150234700186573878032471498777),(454,129660910084843282132140099),(457,102266259726501),(458,76171551079744411008540867),(461,1053968768722395188),(471,1139527816599535722),(475,116561924366530),(476,125358017388738),(480,12101532534548770398216),(485,1139516821147672730),(487,13826056386),(488,9187586568371679428789),(489,37887379407762565177274430605407453320),(490,77078245480481981489201327),(507,12765696389844098981914),(508,113263322374338),(518,9334926305739763105938),(519,125732343947000001010942022),(521,1827025),(528,93091568020694714965794841),(529,107212988154007),(531,1148557008100139191),(532,15906660549),(535,12544200349672429494291),(545,12618036868861838114889),(548,3186971),(556,14610172612439680614406),(571,70730646787499309564411962),(592,9187550532427431878822),(601,16913244372),(603,1071984270166769830),(615,14647174186978827886626),(621,107598678058756988648054820),(636,302093036845369559055782527017),(639,484581366410980898208382189080447258066950),(641,13134550210372348321833),(643,1139548161390248156),(644,102266125508775),(648,1031441426213814467),(651,75566940573463209871712434),(652,1148521271623344298),(656,1062977070777794724),(659,13208364209916567019555),(662,9408965512750859214994),(666,747946132622510239142658053879162899184747972400376758276),(675,1603340297994412073),(677,11437373172956055117849),(701,136904701681880),(708,619041959436878867652291281068),(718,138554371817700),(719,70427050291549696926474400),(721,1148547113099509926),(722,1135037413930598557),(739,12101532543345400291396),(740,1144045712428351647),(752,19608222526330032975485147415493246998),(754,1076460377775333538),(758,130568490055422470280331314),(798,579410343847911310596254613556),(799,1062978718233223331),(805,1121531561642467481),(806,574474001000288147571924598946),(816,9334921797192333541524),(821,139104060407996),(823,32342566127356713823182873),(824,2498855),(825,609136019352261012152649007254),(830,73753182900152593737613481),(831,13134563722822712467501),(833,14351864145614343290884),(834,257522057164262568514707554324),(835,14499438098204019703812),(836,188181697009966716149051817988),(837,14647012050793696116740),(838,14794631044877875544068),(839,15089787958356128956422),(840,1148548762366886075),(841,626473226745202418463415222476),(842,9076838540037124382759),(843,3547433),(844,12544308443210781990985),(845,14315015698961427202052),(846,65304572562316977852625513340228206596),(847,126940679326662691903455254),(848,128150638416193211930918962),(849,14942204997467551956996),(850,14351918195407746891782),(851,1582216129875072045039775274549252),(852,14228807843),(853,124826092412252981700476978),(854,13134550210373489336356),(855,127243944051482240049889330),(856,10219793473103403728900),(857,75566940623006105582846130),(860,3449113),(861,886400735498763035597200875593),(862,3514649),(863,3547417),(864,3416421),(865,129359564235807841105625138),(866,3514711),(869,3514715),(870,3252519),(871,3449175),(873,3449129),(874,93694961032856553415655449),(876,1139548159443738805),(877,1026937270186041428),(878,9187518980837935972488),(880,3481929),(883,3547445),(884,13208400240362920927302),(888,3547447),(889,3252537),(890,70124818809618394554597512),(891,3416379),(893,3547451),(899,3383643),(900,3416411),(901,3219781),(903,12064512921968861904900),(906,3449161),(907,9224480046622218559635),(908,2695479),(910,35969380511212844699951129),(911,3219787),(913,126035018231867610875183154),(915,9408978994413018955946),(916,28412966877251568434323481),(918,1148549312122437783),(920,102762974726248130534875204),(922,130870057148278909912252424),(924,1603340297994674249),(926,5071181824255928212492799041618079),(927,873790697559441448),(930,1026927378541199460),(931,5071189255220636141737284585406618),(936,3514721),(937,1612347497383649353),(939,121510263562434),(940,3449189),(941,2056440),(944,65289853400927223680278664),(946,3449191),(947,103669742742809814099181590),(950,3383659),(951,3416427),(953,3481963),(954,927837191354384408),(957,3481969),(958,1121531562514981033),(959,1148553161353183422),(960,106663500726344),(961,1053948976305422442),(962,139651802579102),(963,136354811633810),(964,138552290951326),(965,873798394140835894),(966,1139527816665972808),(967,93696104703966975753502742),(968,954869784503271508),(969,75566534713565092133683362),(970,1040435979809480854),(971,126455112343653),(972,31133566520768538924982345),(974,693273021061307823869334331412),(975,574474002033287802400930152614),(976,12765696389844770136090),(977,1139547611433074872),(979,1540295949653041174),(981,1878057676240756777),(983,1540295949653041222),(985,77078356160943674363625650),(987,1558297153620107293),(989,12544200348022960726041),(990,9335178535359059861661),(991,13208350699117685170249),(993,140203505017022),(995,13134536690777977167913),(997,75566018033574449270571154),(999,121506840690840),(1001,131405465313438),(1003,954862087989067925),(1005,1139517370366443666),(1007,35667259750293226786463794),(1009,130307430326466),(1011,98967523492005),(1013,9224444022773874507949),(1015,9408965512754617655483),(1017,604183654732200676539210416276),(1019,136353670168665),(1021,28413151353713248679927833),(1023,74357719596934551747969170),(1025,9187586568370605334681),(1027,16644243545),(1029,93090424309049696622772249),(1031,9002984002601856041117),(1033,7785354762053322211474),(1034,9261364506677715837076),(1036,604183654879788141577304866964),(1038,126034354072506568855429188),(1040,227806659927695040259314450457),(1042,2048751176628746407858931694379033),(1044,927837192025522216),(1046,73752334124717180357738649),(1048,1076488969238724799),(1050,3800484194429417726025),(1052,9408965512754416304303),(1054,1148555359705030831),(1056,1076482920313839767),(1058,2474746160557571981953452359598130),(1060,2393611567662614379632857451118642),(1062,2064479),(1064,16712114406),(1066,113261375897751),(1172,16644735065),(1173,136354878750825),(1174,73751264213560905203736724),(1175,14462598659850004201478),(1176,1582191371073917402547305542893572),(1177,57732997009081030029770888),(1178,1148524020402397338),(1179,9335178530961013514428),(1180,139104127639708),(1181,3383607),(1182,9224367436838580076701),(1183,1541626551262151142884897198227460),(1184,13208400240362920927270),(1185,75566645434563579096678556),(1186,1148557009711120606),(1187,1139541013624758459),(1188,7084410014100092207255),(1189,9408938485109069856946),(1190,9408911438769408139418),(1191,5172640918833043056620468260135066),(1192,767558491468922935149192429609),(1193,166077403523357974247707965192843230068761),(1194,3481957),(1195,2089281327771555914135819929124868),(1196,3481959),(1197,2941239),(1198,139101912703165),(1199,2089303614319446410256819423412228),(1200,75566940623002805772632227),(1201,76473782570673566584815779),(1202,1139548161054449867),(1203,131404995747998),(1204,13355992209000575574090),(1205,75567051303468347541569699),(1206,75567051244918803606708402),(1207,4949472502286529304272157615038617),(1208,13355992209000575574058),(1209,1071985917487964323),(1210,73753035317191154599477412),(1211,139103053717676),(1212,13134604255219493412900),(1213,107598235323386772274618404),(1214,8412553059505115930661),(1215,3383639),(1216,3383655),(1217,9335178535360133603509),(1218,1121496924677259414),(1219,1040457421158785193),(1220,12544308436063486509076),(1221,9003056070092773687460),(1222,19608465930102068645621777047547854868),(1223,139103993372860),(1224,3514697),(1225,102266796671027),(1226,9224376442938323189919),(1227,1121530462130938039),(1228,139103993372885),(1229,9335174032859749425335),(1230,139653278408745),(1231,3023129),(1232,107900909315479171452280868),(1233,3800484193329906098249),(1234,3416405),(1235,2089338280872598561426594077417542),(1236,19275672138467955724214219629283131412),(1237,75264708938394125194379430),(1238,2924885),(1239,1139544861915709633),(1240,3514709),(1241,9039976580387847266495),(1242,125355600715849),(1243,15302197353),(1244,166077403523387689947360473076590839218217),(1245,107900688152732862616363049),(1246,9187586568371679273141),(1247,1531287650886656005),(1248,1121530463137570985),(1249,1130540411238490281),(1250,1603338098971156521),(1251,139104127590556),(1252,3481897),(1253,125355802558629),(1254,1121500773102297238),(1255,9408965512753543962817),(1256,195720049893381),(1257,9076667381809868628118),(1258,9334921800491002667168),(1259,139103993241793),(1260,70126220762173494508462216),(1261,9224412494276874133685),(1262,1148521271623344282),(1263,883920623368058781716325933081),(1264,57491281268285737936859409972021215236),(1265,1103504516601798815),(1266,287233524912201910371190644804),(1267,3416373),(1268,1121531561642565813),(1269,136903694672053),(1270,16712114228),(1271,1148555359436914895),(1272,2924841),(1273,103669742715787666243502102),(1274,1139544861915447452),(1275,103366958029716727928602697),(1276,16443146292),(1277,886400735240481580472949202985),(1278,12544200349122673680409),(1279,1148554810553467064),(1280,1067454278904684692),(1281,9335178535360066715829),(1282,180326886998023),(1283,860289794953273506),(1284,70126147164348934111248553),(1285,812120101569158108182561185800),(1286,13209012797532208381990),(1287,75566940623006104441757859),(1288,1148557009576886492),(1289,2231322579063310946033274303692870),(1290,13134604256868827963460),(1291,19275976399373531589554857620185473049),(1292,9408965512753543913659),(1293,75566940555447162094674101),(1294,125359560949957),(1295,8523251547150365376681),(1296,74357719596934552016576675),(1297,9003078578194030895252),(1298,9187586568371679174825),(1299,9408965512754416640222),(1300,982954919004746136508650536964),(1301,5172633493307357468886607680749718),(1302,75264192600692998406480008),(1303,8523251548799699968169),(1304,140204511314015),(1305,103366625961301253300871193),(1306,122605748281490),(1307,128658297356387),(1308,455616946485482163241080733832),(1309,2810167),(1310,136353267695774),(1311,73753219599959565679304852),(1312,886400735498763035597200613417),(1313,626473226745058275234369872020),(1314,2924855),(1315,75566940623006104508981426),(1316,74962403818124009197306037),(1317,9187347847901326213280),(1318,65289853400927223747420313),(1319,1540287703315832905),(1320,1148557009912447198),(1321,108505446165401113207652422),(1322,257522057164280584012929990692),(1323,93091568025199964062130212),(1324,581901641568073349944506171554),(1325,20273120547284909224066116095167742002),(1326,107900909315477521983488036),(1327,17114783830),(1328,631425893670495605386502430876),(1329,125358554120309),(1330,12618707979973576818770),(1331,130307900350620),(1332,19608344267834515087767680674813067302),(1333,2007269),(1334,923343489412317364),(1335,139101912670389),(1336,103366367679854926216224793),(1337,7859159753297432559769),(1338,102266796171322),(1339,17047142519),(1340,76473560971027511392895124),(1341,14227808343),(1342,1139547610761666747),(1343,12618104422856315822102),(1344,1121531562514907305),(1345,9187586560124268249257),(1346,2007140),(1347,7121298999747529646233),(1348,954869236425367636),(1349,232759326963731764562383650841),(1350,1148557007965921461),(1351,1139548160517439669),(1352,8560320675683117596835),(1353,75566018042582198885171357),(1354,7121289990348714778777),(1355,99135754527523827993616409),(1356,562164749208792876486327279901550330298372),(1357,8338932739496235008195),(1358,71939757146614470708412578),(1359,9335151509914011795637),(1360,9335083942723850772644),(1361,122606352302232),(1362,9408979023553030004911),(1363,7859182271295569412253),(1364,105564391415909),(1365,93696104730990772742447142),(1366,2080863),(1367,14227857492),(1368,12080373812),(1369,188180185373013794954013704196),(1370,609136019573626447385972768918),(1371,9187586568370337022104),(1372,74357719601440902301999273),(1373,1121530463204597913),(1374,139644755419205),(1375,9002929945110931480740),(1376,1121531561441239193),(1377,15301640287),(1378,2031711),(1379,9335178535360133554349),(1380,71637525831346041698820274),(1381,6936804533563641110676),(1382,136903493345433),(1383,1139547059462348906),(1384,130306960498860),(1385,1121527164602982598),(1386,5132068661405631991756113759658130),(1387,9076843046387410550950),(1388,2231322579063310946033274303692873),(1389,73753035317191154599256227),(1390,4949482416688578056012707715678375),(1391,121510263619773),(1392,1139539913912131796),(1393,960664442326796289785557286916),(1394,38365778471049785308155220104408572953469990780932),(1395,11363716797751741530117),(1396,1787974684080390148),(1397,136901613387830),(1398,604184865318429929681886445730),(1399,74356059191786443801772198),(1400,1121524413205626980),(1401,107900909297461474005123092),(1402,17115818597420148480787023611411087364),(1403,2231322579063310946032724212260889),(1404,812120101089506725772176728089),(1405,6896635817718628974937810970255414),(1406,1004408832393609375),(1407,103367511432038939215175702),(1408,93091568020694714965925929),(1409,1139532216055341243),(1410,128658162081878),(1411,1139548161054572605),(1412,10920940896786378424337),(1413,2474746160557461287975462440943652),(1414,17047388243),(1415,17780006657277244793562698656725909508),(1416,9003074086690508021924),(1417,1139548161053532221),(1418,1053941275630002228),(1419,9187550532427432116390),(1420,108505593847455487841943602),(1421,1477237858288304145),(1422,9335178535359664062651),(1423,139101912670395),(1424,9371999958215322042462),(1425,927840490963058740),(1426,75566940623006104307515555),(1427,75566940623006104307556515),(1428,136355147186275),(1429,41543324360600643420055973318064767144),(1430,16912293929),(1431,103367511432038939215175750),(1432,7859263338287885222045),(1433,103367511432038939215077443),(1434,616565474637103355857756242084),(1435,1117020816062308520),(1436,12544308438262711230532),(1437,15302484165),(1438,1148555359436652719),(1439,77078245480485828706156702),(1440,1032478869355459473238712270898),(1441,12618104419557713788935),(1442,89468922835185321613008913),(1443,9335178535360133767349),(1444,75264709105048201993715865),(1445,8781708641010212880551),(1446,1040432131384615062),(1447,125358017405125),(1448,8744621485983115149468),(1449,103065427659189656555765810),(1450,103915728519336),(1451,103668635911130597608833032),(1452,995412079103115413),(1453,73751411801025943633633433),(1454,1121500773102297254),(1455,2474746160557461287975462441091122),(1456,76171071441878296795906217),(1457,9408965512754617655455),(1458,3023205),(1459,75263786650731685355159721),(1460,8449437547608159838356),(1461,9224227823600260194458),(1462,93998484012079937745469490),(1463,8117540287063797440665),(1464,103669742931986839857840166),(1465,2109625644049796111800783270625302),(1466,75566866777478066511208626),(1467,97318457376933),(1468,122608432717980),(1469,70124781916130796891324552),(1470,2231322579063310946033274303717449),(1471,8375691108658105884822),(1472,8560081976655388672039),(1473,74357719596934552553537702),(1474,16040845470),(1475,9408965512753610997918),(1476,9187586568371612459192),(1477,1148555358832697527),(1478,995412076083191954),(1479,1040435979809628329),(1480,1076489519061254295),(1481,108203214782563847118823462),(1482,878300893853974677),(1483,9224241334949502181530),(1484,2474746160557239895515883312300082),(1485,9408668240539762811033),(1486,1121523313761755305),(1487,1148531167764930743),(1488,77078356178967969551581377),(1489,626473226745179897165468156087),(1490,860287595661549730),(1491,609138438938101360918611214498),(1492,73752002137368698985742489),(1493,8449478083853298245780),(1494,2474746160557571981952352847953970),(1495,16644489335),(1496,15436529783),(1497,14228324441),(1498,17047535735),(1499,7859182273494592667801),(1500,7859159753297432559780),(1501,16644882551),(1502,116560715472954),(1503,73751596286482178951757988),(1504,9002929948409399255204),(1505,7261682063565633569095392540033110),(1506,75566940623001156505100451),(1507,5172633492704075335371236874698915),(1508,2031705),(1509,1148531167496429731),(1510,138553767657589),(1511,136354744402037),(1512,108203214769053048236335145),(1513,272378244514564324466885304393),(1514,9113538348659609149593),(1515,13826056389),(1516,138553767395445),(1517,8412553066109567713317),(1518,9002839870919159349396),(1519,196828286730432),(1520,1148555360644874430),(1521,777501304935034430072732221466),(1522,138552693653621),(1523,108203214769053048236597321),(1524,1139548160517701845),(1525,74357719610446450410176611),(1526,73751596286482178951757972),(1527,73752002137370348454559892),(1528,302092432382468758940852609065),(1529,9408965512753543897263),(1530,8449527626197978390676),(1531,196829494722790),(1532,837753097467387927),(1533,9003006503005659103389),(1534,75566866777478066511241399),(1535,75567051303465598762541234),(1536,75567051303465598762574007),(1537,75264635151416730710327444),(1538,1135006073418981413),(1539,136354744139893),(1540,20273120547286722871094991067338539058),(1541,64382236699012567529791657),(1542,9224435015574619766959),(1543,73751596254954231975674004),(1544,106663500767381),(1545,136351656140851),(1546,27916871139835420767353147188666843160),(1547,846821714639935195488879001655),(1548,9002857885317668872356),(1549,77078245241765909853642908),(1550,5050924170128442431733477489737874),(1551,1736793),(1552,4787218188098100620355368194998436),(1553,9076838540038802890918),(1554,579410950118638065931195482165),(1555,103366958029716727928627273),(1556,75264635151416730710327460),(1557,77078245480459438480785576),(1558,5172633493306877853543439608905888),(1559,75566940623001156505231541),(1560,579425458261455080812209389620),(1561,75565390866795591154090138),(1562,886400735498763035597402202185),(1563,136354878374007),(1564,16912277575),(1565,15385134057108626227274),(1566,6936804533563037032601),(1567,609128766129389224053651685526),(1568,9335178530961013440693),(1569,1477307128594759697),(1570,9150575969590041936053),(1571,954863182399823926),(1572,1022574140041529302769648230453),(1573,9224218816400468500634),(1574,1112492474403037332),(1575,7121298993149453271193),(1576,9408965512754617573551),(1577,103371644106261970815795288),(1578,8412643134802909872228),(1579,1148556457270583487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2223706,get4 s2223706 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2223706 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4a5f7c2db17dd 0x171262cc2db030a 0x1ba62dc07300e2 0x317620e8419073a) (w 0x24021b4c07306d1 0x23fc4b48c5f8b56 0x231c5f388c098c3 0x21aa5f3c8c5117a)) (q (w 0x3122631c9030daa 0x21fc44288730856 0x220c44284df10fa 0x166c0c5852498cb) (w 0x18e4617418b8c3e 0xd641ad8a3c985f 0x39e05680e698cf 0x31a606982c50555))) (q (q (w 0x1b0a635c2c1113d 0x12441e94c6d8d8a 0x2f721e9c0bd05ca 0x31c60bb8c6f813e) (w 0x1fca62ac00918a9 0x142c6104c119822 0x16ac490450b8a1e 0x187416f89fe8a1f)) (q (w 0x31ce20185a69843 0x1aea2e4c0730b91 0xb1c42d4b199632 0x256c0ef4c758582) (w 0x11020efcbb11786 0x18544494bc396a6 0x3c43234c7791c2 0xf1421289a681e3)))) (q (q (q (w 0x269e46788d30856 0x313263cc55b1101 0x2f0a63dc32f0242 0x16263ec4d70756) (w 0xb0c42f4c7f8446 0x22e163808a9903 0x18d430e82cf0c89 0x26f630e89bc9907)) (q (w 0x321660683930b15 0x124a643c18d12e9 0x15640ef4c899576 0x19120efc90110fe) (w 0x6345484c8b8c62 0x155c2ac887a9523 0x269e4d388d4991b 0x2c462c7861f1621))) (q (q (w 0xfe2568c22715a1 0x18dc55243f98722 0x2d6622f8b58954b 0x7a2082c6190209) (w 0x9945b441e98c46 0x62e276818a96d3 0x2a7a4e7c655139d 0x188c5014a9f8c46)) (q (w 0xf5631b83d49407 0x2d1a527c483149d 0x13cc5104b478c46 0x63e126818e9443) (w 0x2b82613c47f184d 0xc845304ae19332 0x1936009864c94c3 0x4ba4fdc62d13f5))))) (q (q (q (q (w 0x18ac35d412f8aba 0x22e246808a8d77 0x29025e8c62d17a1 0x18ac61a4a418c5a) (w 0x1a4e30f8692986b 0x2bea3a3c2630e8d 0x14c4b74afb85aa 0x290e02b8a4292df)) (q (w 0x1cf209ac6630269 0x13cc5e3466380e2 0x2f1e30e8c1c8e7b 0x8e25d1c6211745) (w 0x139c285423984c6 0x28ae31c8a2a8a17 0xbc2085cad50215 0x18740b642f18c52))) (q (q (w 0x212626f884882db 0x13fa56ac62b1631 0x193c57244ff8c26 0x14d6317853495cb) (w 0xa9a002c5550009 0x18ac15480d701aa 0x155632b8a02854f 0x288241ec65b1079)) (q (w 0x15645e84a038c76 0x2c662a98c349443 0x290a197c32f12dd 0x4d453e496f8c46) (w 0x198e0a38662826b 0x42a285c50d0a15 0x18d40b6410b801e 0x60e0c1897882db)))) (q (q (q (w 0x185405684ad0889 0x290e3b986a0895b 0x296a164c2c904fd 0x1832219c433078e) (w 0x2c1358bcb036e 0x440098272836f 0x30762d588f697a3 0x1fea61ac2ed1501)) (q (w 0x1e02589c7291626 0x1e06004800d0016 0x22e2647c95913f5 0x20e2648c8711466) (w 0x163c490483986b2 0x31b45194c939226 0x26ac4c94c9584b6 0x8c40e149ab84a6))) (q (q (w 0x64454881f703e6 0x7de073827c8387 0xad254bc3c5152d 0x83a64bc63504d2) (w 0xb8c5044b6b96d6 0x10ac4c64c998ad6 0x326e1758492931b 0x20944384c9d8c86)) (q (w 0x2d9c09a48259116 0x2d4e5a987ba993f 0x32861bd811b02ad 0x239a651c2d71501) (w 0x323664688830ac6 0x32962b582e30385 0x122592c26f1649 0x4d4032404989da)))))) (q (q (q (q (q (w 0xb0c40541358c2e 0x201441f86a6994f 0x211c3534ca98f8a 0x2a0a353c7cd101a) (w 0x89428e4a8385da 0x311c4564cab8a46 0x32b62ab8b20988f 0x662657c01315d9)) (q (w 0x31e44854cb1844a 0x15e23cbc79711ca 0x10742a44c7989be 0x10542a14cb38a8a) (w 0x1f4c2a144158832 0xb5c5174cb58a92 0x21c40458912945f 0x23f447788a31116))) (q (q (w 0x226412a88ae996f 0x32ee30b80649973 0x32f630b89c10269 0xd601a80370a91) (w 0x32d404a89670a89 0x259e101830e812b 0x32fe43f85471205 0x219a660c61915d9)) (q (w 0x226447f88af0a96 0x8d411885449987 0x2dae5b583108463 0x3316489855d11dd) (w 0x331e20d841f0a85 0x191265bcb0d196d 0xd841ea4c9b9936 0x10541cb8cb487ab)))) (q (q (q (w 0x22f42b18876872f 0xb5c3cf8a1e9993 0x15c1db4ccb836a 0x18644ba8cc1032a) (w 0xede30e8a24832b 0x27ea4bac5bb1571 0x69c16280d3004a 0x2a5a012c3c50c56)) (q (w 0x29c2512c4850ab2 0x2a5e01283c50bce 0x200a55cc3591679 0x10a42c648038922) (w 0x186c40144299676 0x2c605884669007 0x2a0a0adc15b127d 0x9ac4b0493f8922))) (q (q (w 0x2cee0da8b7a92c3 0x2cf25bdc26b12d5 0x9bc4b54b3d86ca 0xf3e27883ce999b) (w 0xc941918217061d 0x9c401a421784c6 0x139c1d980490c1a 0xf3c25b40498c4a)) (q (w 0x13c4279806a8647 0xf3e2ae890e864b 0x147a312c2bb16a1 0x271c02c866d0446) (w 0x333e01880f496a3 0x2442219c4e10865 0x802270c91f09b2 0x4fc340420186c2))))) (q (q (q (q (w 0x2b4451f468198b6 0x20b6314882c947f 0x33464118b45103d 0x23c447087bf11e9) (w 0x19a431286648f7f 0x334e31784f88c4b 0x235266ac62f14b5 0x2aa446a4cd78a8e)) (q (w 0x335612d8cd49553 0xd0a628c63918a1 0xc7c19682270236 0x32d21a1c37b0702) (w 0x296a65ac56509ce 0x13a328c65109b2 0x1ce4461404f898a 0x1ce446a44c5917a))) (q (q (w 0xc0445e4cd9919e 0x23aa66dc8bf1186 0x131446343cf879e 0x337e0d58b9299bb) (w 0x1fce2f984f30fe5 0x337a670c16f0379 0x7dc2204cdf8b66 0x2db20fbc9a513ce)) (q (w 0x236431786d509b2 0x2fec5e34b6d91a6 0x338e2b483b6978f 0x19da627c153189d) (w 0x1e0a672c6370b86 0x1e0e00680090016 0x339e31c835f0cf5 0xdfa513c637144d)))) (q (q (q (w 0x244a674c221044e 0xaa255ec8fd157a 0x162094c12b0252 0x64c0c6820d07f6) (w 0x4ae2748a670a4a 0x281c03a8071167d 0x196c2c68173153a 0x19c412441738bfe)) (q (w 0x5741158215035a 0x2fc1128058842b 0x9261318297157e 0x23f2338c331151d) (w 0x293407d4a07894e 0x3ee05f82e50922 0x249a526c2df154d 0x8bc1d9846912ee))) (q (q (w 0x27b416f8aa70c16 0x237c05f805304ea 0x287c0da879e845f 0xa323cfc6050c02) (w 0x2b2c02c4a1f898e 0x250448e4a9d865a 0x100c25a4abf922e 0x20562f88814967f)) (q (w 0xe72675c35b06f9 0x662676c6090c16 0x7d60fa81f3049a 0x131a677c3ff0969) (w 0x31c42234cf1828a 0x332e2b48cca98e3 0x1912679c5f70be6 0x2d1a67ac6330ad2))))))) (q (q (q (q (q (q (w 0x129c47d4cf795a2 0x33ee25388f299f3 0xa0267ec4a711f1 0x1b9c3c781d501ca) (w 0x1d543af893b0d2e 0xf0c49840e584aa 0x59c56b43bf877e 0x1c444bf8a4e8787)) (q (w 0x186c21d80b099ff 0x12143d340b18922 0x9fa680c0d30c5e 0x302c02c427f8c26) (w 0x259e13789669a07 0x2442342c3ab0d09 0x23c2682c8ed0756 0xbea683c431085a))) (q (q (w 0x34044334d0983fa 0x343602984b89a17 0x2862687ccff1449 0x195c2c54d118cba) (w 0xe4402c84bb0432 0x48c27a852507fe 0x16d42bb421995a2 0x185c323439187ca)) (q (w 0x2fec22f84b48977 0x15222dac3ff0536 0x139c56985e58bca 0x277c39c4d138c66) (w 0xeac2b0848b084a 0x277e15d8b3e8917 0x345632a8a8d0ce2 0xc1a68bcd051671)))) (q (q (q (w 0x28e2183c30d0c0a 0xe0c1ab835b03da 0x2bd2186c2e706fa 0x257c29985310b66) (w 0x10c427c45b381aa 0x1e04241801492bf 0x2bd632784f89473 0x2a5c68cca3b0f1d)) (q (w 0x69c160825501a6 0xace1ab82b2952f 0x10c457a4d1b85aa 0x1d1404185a30f06) (w 0x2401b8633196a 0x54317800d0016 0x294c2994cb584aa 0x346c14545338c56))) (q (q (w 0x2154041878b8f16 0x1e14006800b0012 0x32d44e0873e94a7 0x26f42a48b230be6) (w 0x3400480370106 0x294c3c286330016 0x10343c440378516 0x20a465a8b23081b)) (q (w 0x294c14580370ad2 0x3400580090f0a 0x24006840c806f 0x1aca206c28b0016) (w 0x20d46888c5504e6 0x131c3c8843d097e 0x2c004800d13ae 0x18c401b82af002a))))) (q (q (q (q (w 0x21541458d1b081a 0x9ce32a86170106 0x137c33b84bd1425 0x9cc3c185c50b56) (w 0x10c43188a390caa 0xabc00a83c50a9e 0x2e4a139c789006e 0x1b443b181d10b96)) (q (w 0x10f60c087ab03a3 0x10f2139c2730f01 0x5431581a70582 0x1d1401b82af0aa2) (w 0x10f6006800b0012 0x18c432282e90515 0x10f439f885104e6 0x340058009006e))) (q (q (w 0x18c43be828a887b 0x1dd454b87808be7 0x17cc414828b05d6 0x18ac21e86190c8a) (w 0x18c400a8037055e 0x1034591878b04e6 0x2400688550106 0x28f4004c7850016)) (q (w 0x129c21688208017 0x163c2748b2a801b 0x193c5a040158c3e 0x9ce19b8a8e8107) (w 0x93a145c6570ce1 0xd643e783830442 0x47455142af86b6 0xabe157837d17c2)))) (q (q (q (w 0x271c206c5151879 0xb7c3188b49087b 0xabc19886550ce2 0xb7c3388331151a) (w 0xe642a442af8caa 0x63411c439995ae 0x271c2cd811717f6 0x19645478669131e)) (q (w 0x4b211cc263064e 0x1645e3812102d2 0x98c3e5821b12ee 0x185c33484030472) (w 0x5a61938659151e 0x14e02981210259 0x1643a3809112dd 0x98c007805313ea))) (q (q (w 0x185c33484030472 0x5a41938659151e 0x24605f893880a7 0x12ea096c431093d) (w 0x114c0c4416985be 0x107c33d418992ee 0x2a2f9c3690cf2 0x196c33c46b386ce)) (q (w 0x1d161ff86928e7f 0x163c32b80850a3a 0xabc4de474789d2 0xd4409a47758c62) (w 0x1e0e2188ad48f03 0x1e1630c856b1915 0xac016878f0fd9 0x1e2e31587ae8f13)))))) (q (q (q (q (q (w 0x6f23c8c5090b19 0x10c45b647ab82ce 0x4406047af91a6 0x23c404588fe8f97) (w 0x20a6432887f11c6 0x118e23185f508d5 0x2f522fac61118f9 0x1ffa42ac05514de)) (q (w 0x6142fe843b0872 0xa742008c0f08d2 0x13bc3148c730b4e 0x1ffe2b382db1402) (w 0x182c2a68b4f08d1 0x16544bb8661189a 0x28042778629008e 0x17f421c8b829473))) (q (q (w 0x31cc2d3840108d2 0x1d42dd81b31472 0xb6c50084ef0c52 0x61403541b38ace) (w 0x1c5c3058439181e 0x15f429c84690016 0x169c3ff84010b72 0x2804277862918e6)) (q (w 0x275c0d9856705b6 0x49409f83788367 0x16e40ed87d302a2 0x11a41c784290a92) (w 0x182c13387db0726 0xa4c6268c590492 0x11c2ca89770cc2 0x18a432b858f1272)))) (q (q (q (w 0x6cc16d8a0109de 0x28045fa85a6827f 0x61401a415185b6 0x182c21d8439181e) (w 0x11a20edc6290bfa 0xa5c5f78ad10802 0x542124c62905b6 0x17fc4ba813f1446)) (q (w 0x18a40d981db0492 0xec0f9413f89de 0xff414e839d0a82 0x13bc4ba860b00ae) (w 0xec37a41518bfe 0x10040edc0590367 0x7cc0a881da83e7 0x2dc27782db006a))) (q (q (w 0x17fc05f8939017a 0x54609f828f04ca 0x12e40edc60b1889 0x15a409f80bf1272) (w 0xfc454d89448493 0xa762ff860b0c12 0x1cc1b6815706f1 0x14f4676829d07e2)) (q (w 0x2f401d818f0a7e 0x16843ed8a9d049a 0xcb4124859d0576 0x984131826505b6) (w 0x2a039c56704ce 0x76a036c06f00da 0x15a4039806f8806 0x2f401d818e80e7))))) (q (q (q (q (w 0x2d841ca813f0a7a 0x159c20083b90b3a 0x246048813e831f 0x2a7405e8b590db1) (w 0x10040c780910576 0x181416d856700e6 0x89405e81f280e7 0x100415d85a1153a)) (q (w 0x1682048c2db0766 0x2a7411280bd0366 0x261c15d806f0b42 0xd416d87a30122) (w 0x17fc13382650c12 0x1672037c07302a2 0x1bc0398151130e 0x2f414781f28123))) (q (q (w 0xecc20085a5153a 0xd40a8806f0122 0x17fc132826700e6 0x340a01ac2db0c12) (w 0x1be16d8aa7065a 0x29cc201849508c1 0x10e4037840105b6 0x26f2039c0350c52)) (q (w 0x1ce03980918c66 0x1252035c06b00d9 0x1cc230806d8ad2 0x2dc0c2806b0872) (w 0xb6c14b8bb914e6 0x1bc20084030c52 0x252c4924073806a 0x1ac21c8b9d0b3a)))) (q (q (q (w 0x1bc20089870c52 0x10ec234413f806a 0x24920a8c629016e 0xec0f783710f86) (w 0x5d42ce85810942 0x6c40c284f3105a 0x261c16d8073027e 0x1bc200840302a2)) (q (w 0x29cc0364073806a 0x3112036c2db0662 0x10e4230806d0122 0xcc45dc818500d6) (w 0x1004201815100e6 0xb6c314803500de 0x2c1cb8a58806b 0x2e74492406d89de))) (q (q (w 0x282415d80c280e7 0x1b643008605102a 0x4fe19882db153e 0x2a7c09f85670575) (w 0x30e01a80c3171a 0x79c0368ceb1249 0x4741c182bb0496 0x1b640358403153a)) (q (w 0x20546268c5904c6 0x30c1498bab052e 0x2e74311833105b6 0x100c54680728187) (w 0xa54059822500b2 0xb6c06182670cc2 0xaea061c6230662 0x100c25a81211756)))))))) (q (q (q (q (q (q (q (w 0xe0a09fc331151a 0x4fc039415183ce 0x24cc0364073806a 0xdf412581e703ca) (w 0x98c133806b0706 0x2e45d4829318b2 0x24e42cb815510aa 0x188c06180730b2a)) (q (w 0x1f12036c2db0662 0x1e442d1407393a2 0x65a061c4ef0b6e 0x6f4611413f844a) (w 0xed402c418f8016 0x18a428f851d0326 0x79609b812483b7 0x7be1ad83590015))) (q (q (w 0x7ce32f820b1895 0x30208cc11902ad 0x954653408f811e 0x2d605a806a8183) (w 0xc2c18e811700b1 0x89618f8c9e8417 0x324a124ca4f11dd 0x256447787990ea6)) (q (w 0x2ab448482490e6e 0xc845b383511236 0x185c4e08a7d0806 0x92654484a50966) (w 0x92e44887bb10bd 0x93612a862d0635 0x137c12a864f16a5 0x235c45388d90c5a)))) (q (q (q (w 0x934435429d8c2a 0x185414e885b10d2 0x38c12589b11122 0x1c944c08bde8497) (w 0xeac25f88e2849b 0x30d460f8ac30882 0x12fc432429d9a0e 0x1854125824d053a)) (q (w 0x17042de8d071562 0x19ec12083630016 0x2ab4318894519ce 0x12cc0298659094a) (w 0x92e55784bd0492 0x93620f8c5b098d 0x234214eca4f11e1 0xbb4249430b8492))) (q (q (w 0x18cc2b48cf50c86 0xc7615d86668637 0x9bc1b6c6a912d5 0xe4e589889086e3) (w 0x2f7a1cac94f1329 0x23544ac856b0e8e 0x185c4fb88350e6e 0xee631a8ca2872f)) (q (w 0x12cc467839711a5 0x341c185824b0492 0xc6c12488d7183e 0x217a124c4b30c2e) (w 0x234c44888a70ff6 0xc2e3168cde8497 0x124417280bd01f1 0x197c1ae820881f3))))) (q (q (q (q (w 0x271452289508413 0x246a18dc2c104aa 0x23bc4c78633195a 0x159464d857a872f) (w 0x246c2ad8b2087e3 0xe5c3be888b07e2 0x10fc30f898f11de 0x195c00a4397897e)) (q (w 0x1274490839f07be 0x269438480830882 0x2ed448d8a4f0e66 0x10fc30f877d07e2) (w 0x12fc23e84a7085a 0x228c12b86150ca6 0xe5c19088cd0662 0x321449043fd91de))) (q (q (w 0xf1466a852509be 0x259448d88b907fe 0x17e43198635010a 0x187c47783fd0bf6) (w 0x166425f847d085a 0xc84466865312ba 0xe5c19888a30c2a 0x2b5c5eb8cae872f)) (q (w 0x2ba1feccb30a92 0x2be07580ed0112 0x161a200c04915d9 0x2b5a20cc3f90832) (w 0x2a214c01309e6 0x1aa230c41b028a 0xa2c468427184e2 0x1da43628a4e8517)))) (q (q (q (w 0x165414544a193f6 0x15ac3a3428b91f6 0x25941ff80148967 0x5632b85950a0e) (w 0x183c1458a630966 0x18c447e428b91f6 0x88c10c8b348967 0x263c283812300b2)) (q (w 0x86632b84e90b1e 0x48414982df11a1 0xe0c0f383b68a73 0x234416f8c7b1032) (w 0x48432b86670b2e 0x155453789f5023a 0x183c145821914c6 0x29bc2aa89f50a72))) (q (q (w 0xa2c307821914c6 0xe0c119824e8517 0xa2c47d453986fa 0x15061728b5a8517) (w 0x4122adca3b1a01 0x17fc64c457d8926 0x12cc61a45a58bf6 0x1cdc4ac87528967)) (q (w 0x23dc2ea83c514e2 0x218c47088ab0516 0xee447a84b311e2 0x23f468a88d08967) (w 0x12cc5e68a630516 0x2f8412686788967 0xa722dcc6550b4f 0x23d447087690d8a)))))) (q (q (q (q (q (w 0x3a40a581a0853b 0x1efa0d0c2c701d6 0x21f42ac88f7053a 0x23e447a84b30516) (w 0x18cc30783f0853b 0x2f3468a8a628967 0xa7425988f88b77 0xa2e47c828b0b76)) (q (w 0x23f214ec2df0af9 0x66c1fe428b8516 0x6541e68bd68967 0x6562738cc11a26) (w 0x4aa145c28b11a1 0x15544c780030246 0xe11c86570b1e 0x2ce13380b30535))) (q (q (w 0x2fea095c5b50cd9 0x2a3c33489c70a2a 0x17440fd85788b6b 0x99c03545fb8ba6) (w 0x2b7c33346f584ca 0x323c39b47478a0e 0x2ab461383c51112 0x73c48386310b4a)) (q (w 0x1e464f98d008b4b 0x15ac1db47bb81a6 0x1f6e5568b208fa7 0x1e9c39b895917bd) (w 0x286c35486730192 0x153c28587db0caa 0x183c2e780031906 0x307c13082cf0c6a)))) (q (q (q (w 0x1ffc3ba83968fff 0x155c48d47ff8516 0x1ffa40cc7db11de 0xe5c46f47ff8772) (w 0x218e0a384c690ab 0x1dd42f9883114a2 0x18c432a85b90fa6 0x183c3ff800310aa)) (q (w 0x2023ffc0530516 0x1ffc2b2857b0c66 0x1ffe2fd80fe8103 0x1f4c2b282af11a5) (w 0x242431883d10c62 0xfe2040c60f0102 0x321a1e8cc85082a 0x299a1fcc01309da))) (q (q (w 0x1e2c48c440d881a 0x2d741ab88dc882b 0x27ec493819b116e 0x105439b89590a62) (w 0x173c483847f078a 0x24642a788ed0ba6 0x2042b2856b1112 0x329444444158516)) (q (w 0x1694437803b004a 0x174c48c8c83116e 0x241c20a88ed0bae 0x23722d2c28b0102) (w 0x16943198415137a 0xbac3d140818102 0x174c1e284a0882b 0xdb2250c615112e))))) (q (q (q (q (w 0xff40ca85a582e2 0x128444d84e70aca 0x31dc45186310caa 0x2045f2860f053e) (w 0x12860e2828b0c2a 0x18f400ac0150431 0x2ac455d85651136 0x71430785d50ba6)) (q (w 0x12844468be5183e 0x86614586150102 0xbb454086311145 0xa2c30a821910e6) (w 0x1df41c942198102 0x228c31886551562 0xee44468be50c1e 0x20444b821910b2))) (q (q (w 0x30c21c9c28b0c2a 0x12042ea85d30aca 0x20444b821910b2 0x228a250c28b0c2a) (w 0x18f614586150102 0x16a41f383e30ffd 0x1dbc33c849d093e 0x1ccc1a3819f0e12)) (q (w 0x34c51986d50556 0xb543c0888d111e 0x173c2e886f11122 0x208c3f485d70baa) (w 0x86442c84810f52 0x22741c98873112e 0x191415f84a70caa 0x2ac4250860f17ca)))) (q (q (q (w 0x18c414586150102 0x2bec448478b8c7a 0x1e2c397873b1a02 0x18f43188645094e) (w 0x86442c860f0942 0x18540408ab1112e 0x183c1c980150516 0xc32040c08117ca)) (q (w 0x2e40aa832f04ce 0x322c4fa84930a82 0xb7c30785bb1842 0xa2c30888d50662) (w 0x244c0408bcd14c6 0x206040828b0c22 0x199a10cc3390639 0x8e2186c669167e))) (q (q (w 0x185444f89230c1e 0x8e60408bcf0516 0xa18ec0811249 0x185444f8bcf0c1e) (w 0xcbe04089230516 0x245c18e8aa511b5 0x248c197891d0b56 0x18dc33c43938102)) (q (w 0xcbc48e85ab122e 0xc7449186550b52 0xd5c46d44a18102 0x128618e80810942) (w 0x134c080803900c5 0x1d343db849f07b6 0x1cdc36787090dc2 0x174425f846f0e66))))))) (q (q (q (q (q (q (w 0x221c40885d50b9e 0x16b467e82391192 0x6345d383bb0b5e 0x109427385450a9e) (w 0x12843d588eb0912 0xe4c30a889f0322 0x24742d589170c6e 0x16a45e7831d065e)) (q (w 0x204482828b0102 0x15645be88ea865f 0x64444385d3122e 0xcbc30a889f179e) (w 0xa2c48284bf1252 0xd5c4ea43938102 0x1094269814911b6 0x247454c874911d6))) (q (q (w 0x2f3c2ea85d30b1e 0x20443e8884b1246 0xcbc67e82391192 0xc7448284bf1252) (w 0xa2c30a8081113e 0xcbe04088da8473 0x227c30782391306 0xc7432a828b0c2a)) (q (w 0xdfa11cc0811246 0x1454659811d18ce 0x199c5bb87ab138e 0x6441988aa5151a) (w 0x236c31b84e70caa 0x183c18e83930472 0x185444f8923179e 0x30f20c8c0810516)))) (q (q (q (w 0x33bc336423985c2 0x271c30486050a4a 0x149459b85208727 0x1824036851e8943) (w 0xb6c60c82950386 0x1d5c33641c38662 0x147c290860109d6 0x15062f285428a43)) (q (w 0x21b412182dd1529 0x26443bc8af90b9a 0x16ac51087690eca 0x7142b18541122e) (w 0xec0e145bb916a 0x19a20e1c3310472 0x16ec2ff85f917f6 0xe7c5e081c3110e))) (q (q (w 0x1e1c0358523071e 0x14842cc89c70166 0x23ac1fc84250912 0x2ce588891d0662) (w 0xcbc0e1ca8d1249 0xa2c30a889f1246 0x183c05943f98102 0x227c1978191179e)) (q (w 0x204491828b0c2a 0xc7432a86668167 0x227c19783310c1e 0x204491828b0c2a) (w 0x271c5fd83f8863b 0x6444918bcf063a 0xa2c30a8081113e 0x31744a245218c1e))))) (q (q (q (q (w 0x30b22ddc06b1536 0x2fd449285bb18ce 0xcbc198811d0242 0x271c1458615113e) (w 0xc7428989230b36 0xfe40598081179e 0x18142ff860b0c12 0x227c290826704ca)) (q (w 0xc7614580810c2a 0x183c1c9875b0255 0x227c19783310322 0x166402a828b0c2a) (w 0x2045e78923063a 0x180430485b480ab 0xc742cc80550a4a 0xcc40c88bcf0c1e))) (q (q (w 0xa2c30a889f065e 0x15605980811246 0x183c30184530cd9 0x13bc5ba408180aa) (w 0x100c568820a8167 0x275409b81188257 0x6463118261056e 0x82e33d835b0015)) (q (w 0xa2e44987391129 0xc7632e86310fdd 0x124a197c7450109 0x194c4634393999e) (w 0x209445143f98c9e 0x19e40a389448a43 0x16ee58a88988b6b 0x234204ec09d0649)))) (q (q (q (w 0x22e42f88910116 0x225a006c1810019 0x10c448443259052 0x18f621888ac8bcb) (w 0x1d1a336c42d11c1 0x2ad23a2c66714da 0x36e00580db06aa 0xad451a800f037d)) (q (w 0x2dc44fb4747856e 0x95c3614757878a 0x123c42e47658c26 0x1e4c20d8a028f0f) (w 0x289c0a384c70be6 0x1e2e27787c30b6e 0x2c723d5c3e5161d 0x320444847ef8cb2))) (q (q (w 0x20963bd86a08fff 0x20a64358c1510d1 0x1d12145c28b1131 0x2a42ac62513be) (w 0x1892499c5bd0b7e 0xb1c43c494593be 0x253e42f894b9122 0x25d630586071995)) (q (w 0x22720e0c23d0381 0x248211ec873003a 0x25c08449838c9e 0x8ec28c83110656) (w 0x107c62d85c51456 0x9a41af8ce70cf2 0x25dc2cd8ac6812f 0x100c11245c58fde)))))) (q (q (q (q (q (w 0x8960328a7d06a2 0x2a3f7c64f123d 0x2f844f78ce506c6 0x21ac2ad8c62930f) (w 0xbb467a49959206 0x89432788d893a3 0xfe44c187ef0c2e 0x24b6171892c9307)) (q (w 0x228c48984f91115 0x2af45d649d59242 0x96c02a8cc51226 0x24844668d071172) (w 0x4e43e749df94ee 0xdca3e7c38306f6 0xdf24f9c2d719e6 0x8740cc49fb8276))) (q (q (w 0xdca0ccc6dd13b2 0x87630d849105da 0x229a1b9c4bf1159 0xb5c0cc46dd8ffe) (w 0xc8c11841998ad2 0x8d61288075046a 0x5620fac42903e9 0x15844f24159817a)) (q (w 0x252128c4a70756 0x18645c44095828e 0x124432343238c66 0x2b6c1fe47ff8c36) (w 0x12440e78195832a 0x30d430c856509ce 0x159455d86330af6 0x131c20b897293b3)))) (q (q (q (w 0x1e2c2da8361031e 0x13bc2db87c3144e 0x2c2a4b9c6550c66 0x27d24f2c2550302) (w 0x141a504c6690962 0x2824194894712ee 0x3002511c6590c2e 0x2c40704a2b8cbe)) (q (w 0xb942488761026e 0x31fc14c4a3581f2 0xf4c13383b514e6 0x3e409b8a3501c2) (w 0x186c01880fb0ec2 0x3e605e82e50922 0xe721e9c14f09a5 0x28044bb47618762))) (q (q (w 0x2f454682dd168e 0x8cc5bb4a358caa 0xcc40368a8e8467 0x13bc3f580c29473) (w 0x47411080588187 0x28f6201837d06f6 0x22f2137c26f04e1 0x163c49342718f0e)) (q (w 0xe0c119837c8f0f 0x163c5d488dc8467 0x291630c85930b22 0x124c38b8a4700d5) (w 0x186431886491522 0x13a452287870cb6 0x291616f88dc8e2f 0x237238bc58f0e2e))))) (q (q (q (q (w 0x1c5c56482df0b1e 0x291e18e88dc8e2f 0x2374529c4931841 0x21e416288a694b3) (w 0x29643c34a6390be 0x14b407a4a598b1e 0x196c318840d0236 0x322c1728a670172)) (q (w 0x186452c82e50062 0x1c5c13382610f0e 0x46e16f85388173 0x11a4568811d11ba) (w 0x163c05c80bf0766 0x182c30c859314ce 0x1c5c132826700d6 0x2e63c386310fa6))) (q (q (w 0x7cc07b82071291 0x2b4408b811d02ea 0x11ac305843900d6 0x1454289880f0162) (w 0x2ec04c84910c86 0x18c430c8a6709d2 0x21bc54b88ec8163 0x246445b8889120e)) (q (w 0x163c0e080b11142 0x2c65d880310172 0x69c21884830a65 0x222448388ed078a) (w 0x2e62d48919116e 0x2c45f08679097a 0x196c318858f191a 0x18c41b386788163)))) (q (q (q (w 0x7064cb88dc8177 0x7ce2c786190162 0x5cc33c83ed173d 0xf428842078cb6) (w 0x1ac10385bd0afe 0x28ac3068b2704da 0x18c430c859309d2 0x2f82103c0b10cb6)) (q (w 0x99e31886410e8e 0x99c1b3c28311b9 0x196c2df85bd1796 0x18642c7836684cf) (w 0x105c1af8b4a87db 0x19e440980dd036e 0xfb432080bb0cee 0x10ec21c806b04ce))) (q (q (w 0x7cc24882070c16 0x18c430c858f09d2 0x702058c0b10cb6 0xd0a05dc58f0c32) (w 0x237441c8357049e 0x16442c7849305b2 0x2c432d86310b26 0x2bf45c240bb8176)) (q (w 0x18c450c831d063e 0x1aa40b9860c836f 0x2c5c28793082e 0x5ce32d883915fa) (w 0x19ec2de835b0011 0x196c31888390cee 0x38400787928383 0x47c1ad83930016))))))))) (q (q (q (q (q (q (q (q (w 0x70412785390702 0x18c441c815505d6 0x38646e84930cb6 0x6de41c824f036d) (w 0x163c27480e111ba 0x18c42c98a670b22 0x38605d80b10cb6 0x237432d8631036d)) (q (w 0x6de2c985910b1e 0x5cc1b780b90cf1 0x27fc0e0824f097a 0x13a42a788dd1072) (w 0x196c31886190b26 0x38405d858f0162 0x18c40708643036e 0x190a058c7870c32))) (q (q (w 0x1e1449340b9889a 0x23742c780b105d2 0x1df446e40bb8b1e 0x249c0b9c63101c3) (w 0x37600780dc836f 0x422007c00f0211 0x9b403540118022 0x7ce21d806a8213)) (q (w 0x1aa049c09300d5 0x41c035409b8136 0x1ae05b806a820f 0x7ca05bc26b0211) (w 0x9a410441098872 0x81e2a8830a83e7 0x60a104c2651259 0x18bc02741838aa2)))) (q (q (q (w 0x99e3088698809f 0xe42136c62d12a1 0x18b418d430b89be 0x30e2db80c28637) (w 0x3042070c0e11245 0x18ac219431f8dea 0xdbe0a086808687 0x1d5a128c61104a1)) (q (w 0x15463243918c56 0x10363178c9487db 0x392219c61516a5 0x15440e840e5858a) (w 0x10ee30989e483a3 0x16ca0fbc61103ed 0x135c1c8446b81ae 0x1456084860c8a27))) (q (q (w 0x8a296c5370372 0x10c420640238caa 0x245c2ab88ea8a67 0x11641a48d088a6f) (w 0x15fe12d868b0d0e 0x23220edca6703b5 0xa022c8c8cb0c2e 0x207212cc259014a)) (q (w 0x63408445b38756 0x5fc35645bf9542 0x1bd414d417f8aba 0x1d744d887308c23) (w 0x22f426283ab08fe 0x124432444c589f6 0x26446646158c36 0x2f9c3ba80148d03))))) (q (q (q (q (w 0x309c39b89591196 0x230445e862b097e 0x233464587850a9e 0xbac4628681117e) (w 0x129c4d146818c32 0x230c46288c10d33 0x1112356c8bd117e 0x22f238bc6ab0e4a)) (q (w 0x1d1e42e88c11a1e 0x217443b8d0f1181 0x231435688cd0132 0x33dc2aa4757917a) (w 0x1d5c45d47879412 0x11dc4eb88ca8eaf 0x1ab404c88c1097e 0x22ea23bc8bb119a))) (q (q (w 0x231c32d867906ae 0x12fc57b866f0b52 0x200c42e88c10862 0x22f42a9863109ae) (w 0x1ab4466875708ee 0x1aa23bc8c51186 0x18c4466455389d6 0x22ea356c4771502)) (q (w 0x1d1a356c6ad05d2 0x1ab443b88bb0d02 0x3a223bc477118a 0x10fc02a844700ce) (w 0x111e39a875e80cf 0x29d41fc84f9118d 0x265c4eb888f1326 0x230c46084311842)))) (q (q (q (w 0x190c2b488770af6 0x22ec23b86330c36 0x1a0625388bf1196 0x22940cd83571355) (w 0x1b9c51981d504fa 0x1d543af897f0d2e 0xe446185470c26 0x231c4e382c712fa)) (q (w 0xcd444788771992 0x22ec54689c113ae 0x120c340849110ba 0x230421884bf117a) (w 0x195428386690626 0x129423b86331196 0x233425388bf0c36 0x1ab60a180dc8d03))) (q (q (w 0x1aa39ac2b5130a 0x2dec3a3c60d09e2 0x1d5e130861b0c66 0xad44c281430845) (w 0x1cd60dc8734901f 0x2f7411189771195 0x98430d845b052e 0x18cc39a4813859e)) (q (w 0x203a39ac2cf04c2 0x232a407c2cf04c2 0x1d5c30088cd0f66 0x204c39a810908d2) (w 0x98430d863313d6 0x22ea409cacd08ee 0x88c0cb83b5065a 0xa5c5ee873519c6)))))) (q (q (q (q (q (w 0x204c130861b0c66 0x207623b82cf159a 0x204c40e845d13d5 0xcc411982929027) (w 0x3a44658149013e 0x340439d86bf01d6 0x204c45282c51182 0x186c67a88770072)) (q (w 0x2fe445d8477117a 0x217440988a504e2 0x9c416f88ba84e3 0x207610e80f884e3) (w 0x9c623b881304e2 0x204e18986571411 0x11dc3198ac11175 0x2fe40138d00918b))) (q (q (w 0x264c53a88c107fa 0x15942738283114a 0x270443b82c70c66 0x9c444784770c36) (w 0x132496c8c510ba 0x1a0c3518ae907c2 0x1bf438186ff0892 0xa0405380a10632)) (q (w 0x22944c9819f04fa 0xb1c3d8882b0fe2 0x107c011404d911e 0x109c1ab8d1b19e2) (w 0x66c123804d119a 0x1a5c37381d503b2 0x151c3aa875f0e0e 0x24b44618bdb0c26)))) (q (q (q (w 0x332443b8039058e 0x27041fc88c7117a 0x1a0423b88cb13ae 0x2174138888f0c36) (w 0x22ea026c8bb118a 0x11dc31988cb082a 0x11640e484ce84e3 0x3a401080c102ba)) (q (w 0x1b9c3c7822d00ee 0x1cbc49d897f0d7e 0x2ac16189fd0e4a 0x20ac3f8888f1326) (w 0x2ef434084770a52 0x12045fc829f14ea 0x22fc138885d1182 0x18cc45d89bd009a))) (q (q (w 0x122445f402188ee 0x218a03bc8bd009a 0x7043e180c1882e 0x336c1dd88cd0186) (w 0x25543708cdd0cae 0x232c21684410e56 0xeac02a868100ee 0x8445e85651186)) (q (w 0x22ec02688bf08ee 0x1f0c1ab878a8043 0x1594644857a80ef 0x231c46084c51186) (w 0x11dc319865500ee 0x13445f80550d02 0x232c0108591114a 0x4f40084021919a))))) (q (q (q (q (w 0x4f400740338066 0x15d4391400f8066 0x98461f4033893a 0x4f65618c52809b) (w 0x2f0c36183ab0d8a 0x72626f878282bb 0x2232138cadd07f9 0xf8663a8859058a)) (q (w 0x254a001c0030029 0x9941b640158c5e 0x22c467436d8c3a 0x46008826e8117) (w 0x9be0698b571465 0x10564818c5f03bd 0xc42224c95b04d9 0x166403443118cba))) (q (q (w 0x62c2a9406980ae 0x271c314845f0a4a 0x62e4bb81930962 0x182437a83b30a49) (w 0x271c0c9818b0536 0x62e31484b112ee 0x11de1da8a6f0cd5 0x12062df862908d2)) (q (w 0x19aa262c4ed0aa5 0x11dc26285250522 0x1842148c6290902 0xce4234851b0766) (w 0x18a414889c7017e 0xcdc0c542918b7e 0xa46148818b92ee 0x1af41ed846d01d1)))) (q (q (q (w 0xa0437186e50dc2 0xa0624385df0b9e 0x1c1c2a383e90939 0x176437186df12aa) (w 0x40435243378bba 0x594383819d093e 0xebc2a381ff0eaa 0xcdc13e83130632)) (q (w 0x1a3419f86830e02 0x23744bb82110d36 0xe7c1d48469094a 0x20bc57c8a0b0782) (w 0x173c2ec87f50f6a 0x186c2ef85dd0bb6 0x27c25f848711b6 0x109414080a70142))) (q (q (w 0x60427d8aa90072 0x59644881c51296 0x9f446c881311b9 0x173c36089e70a8e) (w 0x236c30d81810bbe 0xea40ad8108833b 0x2be45058165048e 0x674368871303b2)) (q (w 0x109414080a1014e 0x22c01c88d3090e 0x1fd43da882f119e 0x60442f894b0bba) (w 0x13ec0e28aa91122 0x29c0a587aa8117 0xa52050c0e901d6 0x56e31183310466))))))) (q (q (q (q (q (q (w 0x10942b18af910e1 0x67630b899682cb 0x5b2140c4170b19 0x16ac48f416d8eae) (w 0x143423343199232 0x23a219fc4c5066f 0x240a1d7c8e70b56 0x246a236c86b1a1e)) (q (w 0x3ec0ac44778a1e 0x228a07dc2e50922 0x108c18f41598876 0xbe439a828d028a) (w 0x22da240c2df06ae 0x241c24084cf9a02 0x1d6436785471142 0x21bc30d88891222))) (q (q (w 0xea4387450d8132 0xb1c223450f8842 0x22244508c050a8e 0x76427e8af8888f) (w 0x285c39b89c90dc2 0x120445b82c51a02 0x241c4268431088e 0x21bc01c848f0b96)) (q (w 0x94447d861b0132 0x249c18e84250042 0x2444270888911da 0x15942b4854f0b52) (w 0x120648f88dd0632 0x277c53b805302b1 0x22e449084d91306 0x13f42064159961a)))) (q (q (q (w 0x1b84010816503b2 0x228c39b80531392 0x10ec01c82c51a02 0x179453b88710906) (w 0x23f45608aad1212 0x22e42e588df04a2 0x18cc240854f1306 0x136447785691116)) (q (w 0x248423b85651226 0x56c1aa811882cb 0x7620c8c2610322 0xb1c3af86970b96) (w 0x64445185470302 0x38c01c88df05aa 0x237a27ec88b0c2e 0x21c22a9c491033a))) (q (q (w 0x94447e855309fa 0x222c31984810a9e 0x244c26c88ef0ad2 0x59449084770aca) (w 0x124c4f5885482cb 0x257a27ec6550c2e 0x234c448808b04ae 0x4240b688d910f2)) (q (w 0x260c2b68a0309fa 0x8c1af802106ae 0x16d4628800b0836 0x13ec52886310caa) (w 0x2bc2045c4810b52 0x11b444244fd8a52 0x13f41d788d70b56 0x16a401183570116))))) (q (q (q (q (w 0x16ac46c408b8902 0xd5c27ec8d708db 0x22c2b485a90046 0x1364128408b8902) (w 0x236446888d510f2 0x233c27e85650ad2 0x8c1ab808b159a 0x22e2d481650902)) (q (w 0x143a2a9c09911a5 0x1b9c57c83871602 0x151c3ae875f1322 0x143e24784250c26) (w 0x25dc2bac2210f9d 0x2a345a382f305be 0x894010850f112e 0x154c43282c511a6))) (q (q (w 0x23fc456825111e2 0x238c481887f160a 0x195430b883b0f82 0x46c16f85748a1f) (w 0x17cc55186690cce 0x185c029821905e6 0x46e03a86310caa 0x8664bb8ad10ae9)) (q (w 0x22346808a3b0da9 0x40424f42f390b2 0x76401c80630862 0x19a425284d30b96) (w 0x9f45028313062e 0x1c1c4c887510d2e 0x1d543ae875f0dce 0xbcc30981810a8e)))) (q (q (q (w 0x195430b80211326 0x8c1a38a51097a 0x109424184070b52 0x1eba031c3e10b5e) (w 0x184c42f88a704aa 0xf84031831d1122 0x131c01183471306 0x18c432a85b514a2)) (q (w 0x95400a40638b52 0x21d430984310586 0x1364031887310ae 0x16a401183471306) (w 0xb0412a8994802b 0x18e44e88851166 0x219c457855b1985 0x8c1a38063002a))) (q (q (w 0x143c08d80158b52 0x15942638075080e 0x294404585290ad2 0x8c31886550b6a) (w 0x153c24081650b52 0x1364317843a83b3 0x26444842f38862 0x10c4128843b112a)) (q (w 0x28a218bc4d90c5e 0x11cc280845901aa 0x1b143aa83a3009e 0x95436186ab16be) (w 0x207c3f288730c26 0x16bc26c83170f4a 0x120c2d48a51097a 0x10ea18bc62f0862)))))) (q (q (q (q (q (w 0x154e317854f1306 0x1cf4354809911b1 0x22742a984d500a2 0x106c30b8317110a) (w 0x143c218898303b2 0x15942638075080e 0x294404585290ad2 0x8c31886550b6a)) (q (w 0x153c24081650b52 0x1aa404c88d4862f 0x16a426a80510e7a 0x13c65440518aca) (w 0x1b140878315074e 0x1abc5728bc30e4a 0x33ec4798c490d86 0x894560802100aa))) (q (q (w 0x22642d7805111aa 0x20fc40287c51972 0x185c3178317121a 0x120c0ec841b068e) (w 0x101c28784311306 0x15a42b284c700ea 0x294425e808b0a52 0x8c31886550b6a)) (q (w 0x153c24081650b52 0x22ac04c88a680a3 0x21d445784d904a2 0x15940ec80511166) (w 0x1460b2808b0ad2 0x43e07c8d150be5 0x22c0ec805100a6 0x294426385650ad2)))) (q (q (q (w 0x18c424086550b6a 0x46a028c1650b52 0x18c432a8053021e 0x22a41798892821f) (w 0x23a443d88e511c6 0x131c08780510237 0x16d4528854f1306 0x59401186310caa)) (q (w 0x15a404584810b52 0x122c46840518aca 0x235443c88d910be 0x76660e88f4821f) (w 0xab2179c44311d1 0x1cdc295895908d6 0xf145278a5b0686 0x2b041d78a7b00aa))) (q (q (w 0x153c4c1854b10d6 0x2ec40118347097a 0x16d452884c7080e 0x20342d486310caa) (w 0x240c21888470f9a 0x22c2d588b304b6 0x14427e82250042 0xab60b284810c2e)) (q (w 0x862179c43105e5 0x345454686711006 0x195415782e30fa6 0x1b1417942af8c62) (w 0xab42d586ef1206 0x12f427e82af0736 0x12042d4816514a2 0x12b457142ad80a2))))) (q (q (q (q (w 0x2f0c3928ae5074e 0x1a1c2728c490d5e 0x129c06a86a5125e 0x7643d3804f1666) (w 0x2b041d78a7b00aa 0x1f244c18d0110d2 0x24542d788091086 0x129c01941d98862)) (q (w 0x21a456087bf00aa 0x1c244ac86f10a96 0x76439987370e76 0xabc010839b1326) (w 0x185c2a78983044a 0x2ec40118347097a 0x16d452884c7080e 0x24542d486310caa))) (q (q (w 0x10c404588b102ca 0x14415689010902 0xc32019c05109fa 0x31c428240518576) (w 0x32f2045c6c1134a 0x13cc0354165869e 0xb7c64541d989e2 0x17c433c42ad8c3a)) (q (w 0xb8e31883570506 0x220c480855b0675 0x266c17488b11326 0xd1c31889bd063a) (w 0x235c43482bf0046 0xc6431888510c8a 0xbce23b85a90066 0x191417982eb11ad)))) (q (q (q (w 0x11dc42886310066 0x1914175846c85e7 0x11dc42886310066 0x11b4179431785e6) (w 0x266c17480628677 0xcc322833b137a 0x8c1a3863110a2 0x16ac23b85a90632)) (q (w 0x190a031c31705e6 0x172c22342f38c2e 0x9d401c89b7123e 0x2d8c2d6850e862f) (w 0x195455280231206 0x18cc29485a9002a 0x275218cc9b700c6 0x22e453b85e504aa))) (q (q (w 0x9d44c183170632 0xcec4cd83168677 0xc5e03186330066 0x244c17183191221) (w 0xcc2d48275062e 0x10c45ec840c862f 0x2234558847b002a 0x8432188970b76)) (q (w 0x260c18e82ad05c6 0x1fca00ac6330b52 0x182427984f100d6 0x22e453b8c688677) (w 0x26f4451439b9212 0x18cc0198317002a 0x564db861b00c6 0x23bc15682e30235)))))))) (q (q (q (q (q (q (w 0x26dc01985a91306 0xb8c18c8888862f 0x16a400a888b055a 0x21ba00ac3170066) (w 0x21c415682e30632 0xc5c01985a9002a 0xb8e1758614802b 0xc5e3d18c8b124d)) (q (w 0xcc03186330c36 0x1e3c38c83da8633 0x123c2b1803901a6 0x22e453b88a3084a) (w 0x23bc438888b1212 0x1a5c2e581d6874f 0x158c01c83db0e36 0x15140cd83bb075f))) (q (q (w 0x110e21285a909ce 0x21cc223c4bf1515 0x66c1dd844310ea 0x110e2d484e70a8a) (w 0x21fa235c41b14a1 0xeec2128443075e 0x139c2a2819b15a6 0x15ec23d85a90c66)) (q (w 0x2bac2238892875f 0x2b4c1dd83af11c6 0x16a427385450336 0xb7c16a82bf0c66) (w 0x33021d7c57b08f6 0x21ba221c52302ce 0x106c4e782e3075e 0x2b4c16f844317ae)))) (q (q (q (w 0x139c31985a90a8a 0xb5416f83a70c36 0xeec0cd8319057e 0x542738ad30a8a) (w 0x18c31982e30b52 0x18c30d89c10066 0x19e44d98676802b 0x249c64589c30633)) (q (w 0xcc2d482e90f46 0xc621d3c0630c66 0x327464543198be2 0x111e3198319075f) (w 0x249c489899b02b1 0x111c4458633136e 0x16a40198063002a 0xe5c4934159874e))) (q (q (w 0x23f44848159074f 0xcc2d48015088e 0xb6430a401580c6 0x111e00a88de82b3) (w 0x2c158841b096d 0x8c1b281470c8a 0x2372158c63314a2 0x185c158446d802a)) (q (w 0xcc2d4846d0563 0x229a236c44700c6 0x229a23bc6f10a96 0x224423b873b1a02) (w 0x225a23bc8d310be 0x11da240c8ff0c26 0x13cc02981bd13a2 0x106c66385f3096e))))) (q (q (q (q (w 0xd1c0a384c700ea 0x185c52886550046 0x111c23688dd0c66 0x18c01985a9002a) (w 0x294404a80228067 0x269439840638c66 0xf52223cb2f0e66 0x197403a8071098e)) (q (w 0x18cc18c89c087ab 0x10fc2b287da8633 0x944477446d8a9e 0x15a43ed42519116) (w 0x1364128843f0a9e 0x946490846d1226 0x95429083f11225 0x1e8c45182bf05d6))) (q (q (w 0x206431989c1137a 0x185c46f82831172 0x9445868a07124e 0x66c1cd4251887e) (w 0x1cec27386f107fa 0x11ec12a8c9113aa 0x24242f28aad14ee 0x22e4438888b1146)) (q (w 0xb8c4e089bd0c86 0x18cc30d89830506 0x4240dc8ad688db 0x237a23bc6070872) (w 0x340445c446d88da 0x228c16f81911212 0x186c3ac86cf0a8e 0x23f456088711116)))) (q (q (q (w 0x4e41ba81568917 0xb7c198837b0706 0x34406689308273 0x7540b08909019b) (w 0x1d7c35e86970142 0xb1c2a381810eba 0x91412381391146 0x17341f383e50486)) (q (w 0x1dc43bc897112d2 0x21c424780390916 0x244c21288df1582 0x15a42b2888b11de) (w 0x260c319846d0a9e 0x1f6440b89210066 0x284a050c8fd10a6 0x2ab42ab83c50906))) (q (q (w 0x137c47789090bca 0x248401980a11236 0xe6a050c251124e 0x2dcc39d85e90de2) (w 0x34c1e281a714e2 0x92068c9091172 0x121c06885e70bd6 0x249a012c8b91212)) (q (w 0x5e452a40d193ae 0x2bfc36385db0d06 0x36408183bd029e 0x1e8418084d30202) (w 0x1b843a586530f6e 0x2694010897f0e0e 0x99c0b287250e56 0x2af45568a070ada)))))) (q (q (q (q (q (w 0x10941cb899b1226 0x1f6440b89270ac6 0x23bc48484831116 0x23f431a829f01c6) (w 0x36646f8acd1a0e 0xc8419887d70419 0x27d449c805707f6 0x5240788121096a)) (q (w 0x1d2c57f84d30192 0x269431984ef12fe 0x268c133891b0e4a 0x195c4898aad140e) (w 0xbac30b8397135e 0x28446f8927084a 0x23f447789090906 0x36606c8a770062))) (q (q (w 0x3c605080d111bd 0xe9c48440d981b2 0x3c465b88df11fa 0x76a0b0c0d904ea) (w 0x343c48d41db845e 0x76c249420d9212 0x139c2b281050142 0xb7c43888ef041a)) (q (w 0x28606880a0820b 0x18cc050849313d1 0x246c51289088143 0x36446f88710142) (w 0x584451888b11de 0xd5406e831e81a3 0x66c4c28b5d101e 0x3443888981141a)))) (q (q (q (w 0x246c26b80250c6a 0x414489899d0142 0x27b445188df05be 0x23bc06c887102c2) (w 0x10642c540259116 0x2c442c787e70a3a 0x1c45bb40a189d2 0xcc40ad82950232)) (q (w 0x36605b8bfe81a3 0x416111811f00b1 0x197c33289470cd1 0x19645818a08823f) (w 0x195c3c34161823e 0xb2c5dc41db8c46 0xb0c42b420d84c2 0x8be13a83e110ea))) (q (q (w 0x44403a8071143d 0xcda128c37f049e 0x18ac46b42958c0e 0xecc22680d8866f) (w 0x331c04a43558c32 0x20443e88930812b 0xdee2f7877e86eb 0x246a1cbc4d711fd)) (q (w 0x249c30b89c10d32 0x242447788fd004a 0x24241d388df1226 0x9607888fd11be) (w 0xae2078c26117d9 0xe6e277854d1722 0x212a1d3c5651095 0x3bc4cb44198c66))))) (q (q (q (q (w 0x1afc075881b105e 0xe6c1dd83db0e36 0x26140a182990192 0x1fc1308b5d059e) (w 0x2622077c07900f6 0x2f402a88370756 0x269435f80ed1036 0x1e403d87130e36)) (q (w 0x267c076439b813e 0x3e42d4881b0b9a 0xeac1dd8837162e 0x27c1cd8b1b07b6) (w 0x1f403c807b00fe 0x20cc0bb80ef09de 0x20bc198884e81df 0xeec2d180248737))) (q (q (w 0x20cc03c807f07b6 0x20dc25285b288db 0x213c243c1db0cd2 0x153c302846d0e26) (w 0x3bc14d446d9066 0x2c241cd846d02ee 0xe9c654854f038a 0x16c02e805f007e)) (q (w 0x212c20c80410086 0x2c5c2d485cc81df 0x26443bc83db0776 0x1fc07786d70da6) (w 0x153c277807d00f2 0x213a077c84b1066 0x2c6c1d5883703b6 0x66c0eb86d71322)))) (q (q (q (w 0x153c03e807901de 0x17c01f83a71952 0x104021805b00ba 0x275c41740ef9066) (w 0x2c6c1d58837109e 0x3bc66886d71322 0xe9c654854f038a 0x16c02e805f007e)) (q (w 0x3be41980410086 0x20cc1cdc4831075 0x1dc01240ef81de 0xb04413882f02ca) (w 0x213c32b80ef0832 0x2d8c1b6818e81df 0x70441c85b700ee 0x13bc0ed8853105e))) (w 0x3bc41180530cae 0x212c4278419038a 0x1df 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372529668),(1,76473745668181519721201832),(2,3969690553472561391928000300859159158481534980),(3,2048711556803578913924463196241926),(4,136903023509662),(5,13825851550),(6,30528513143992636831768601),(7,10470252695),(8,842271547213447323),(10,136904902713455),(11,188421),(12,45943461186328566346170373),(14,302092432382468758940584132649),(15,1459212463790161989),(16,16711630906),(17,1148557009912447166),(18,2081017),(19,103671550775930616767987734),(24,1376393),(25,16712024175),(26,8744797139563191902377),(27,1121523314634113182),(29,1245321),(30,15436726471),(34,14610163604140780027908),(35,1139541013624791229),(36,5071211537538466977934035887104187),(37,77078097667812220531523750),(38,74356538834153958014361750),(39,12617969311018801094687),(40,626473226745206923162486997180),(41,139104932552885),(42,1736821),(44,13691617436),(49,631425893781185098471377223886),(50,1139544860908855483),(51,1785062519713513823463338049437704),(52,5132053813682385907437330148688034),(53,959373385405841557),(54,9335119981415266427049),(55,7859231815839272812713),(57,195728371417093),(59,77078245480484181116403895),(64,9335115466820186972277),(65,126034870648902874477248562),(66,1139548160517775580),(67,1712334),(69,38093107364329109857324464155798323598796438257732),(70,128149162370373057381564435),(71,4949442797771027277516340513136789),(72,1121523866067804341),(73,106664641708181),(74,9076843046387410788543),(75,631425893818114616515259490487),(76,1148554808472903833),(77,106664641708187),(78,1040456323458916500),(80,626473226745197914863787475112),(87,46528578015425499835378633176240037896),(88,9187546031027096690856),(89,75566866795495213799760050),(90,959373384130732181),(91,13020618931),(92,75264709168100797947994309),(93,1121526615115612389),(96,14966939839),(97,77078245430942384246014138),(98,810737553594581141),(99,954862087519273109),(102,14456936645532034035208933836733857796),(104,5132053802800503896307189111128216),(108,75567051303465598762631351),(109,4990042277183183181346280226226329),(110,89620802109591),(111,122607761555607),(112,138554975756457),(114,59319192923468624940341181406641422361),(115,250089580155203019694128889862),(119,9003069581991300374545),(120,9002880406064719110292),(124,9187437915495692828825),(125,9187437920993250844808),(127,1541626555795991928347776360955908),(130,112162870960277),(131,873801142919995547),(132,14295916706),(133,76473782381494341534449819),(135,70730573117622103670194249),(136,131403519197352),(137,869299194036461723),(140,73751264213560904666824856),(141,579424853872701585646116733000),(143,1139544861915709627),(148,93696104703966975552135199),(149,75566608478006895019778226),(150,12765696389844770152474),(151,12101519024299509882950),(153,130869688240410236721250326),(154,9335174003719872667816),(156,9335174003719268597912),(158,12618608899690181984344),(159,1067478467288015010),(167,1297054836638056472),(168,70427050282542497671717024),(171,88521290514584),(172,9187586561773334356121),(173,76471679362599596372328608),(174,21011628610164082209719206468271596561605973319730),(176,1139544861915652283),(180,9335174032858675683509),(182,5071218964876360482788340613423272),(185,1148556460156559529),(191,13134536690777708666921),(193,13134604254669602988077),(196,9335047913926831808675),(197,1139536614638919861),(199,4990044759108997645812251011334302),(200,5132058769974797292821685386674328),(202,338962116163607513065764610420497314119848),(203,1026915284316102818),(204,616563963442741677045356707976),(206,1139547609419489463),(208,25577427261460879863555783608997776148859185070084),(210,569483248557709473859642834972),(214,10847144907794660253730),(215,16443162678),(217,70124818809618394554597528),(219,138555177083049),(222,819750800968704162),(223,1035923583082487970),(224,1148554809949536449),(225,1139547059932111029),(228,2474741206984026111010409336610866),(230,10403119255),(231,1121531562716209305),(232,1030001779797599193812334592036),(236,1040456322788008085),(237,139103993241781),(239,4746653355894328137718413608337464),(241,819753550150434983),(242,66497856770734982150938772),(244,139103992979579),(245,576945347238037414245242708116),(247,140201558548671),(249,1058448729051619482),(250,40878466961411424322166117482984947848),(251,38091512735807717361219028748353049029154936324102),(256,77078245219249010892988589),(258,9224435015573008916643),(259,1612345298225913903),(260,9187577526533580152980),(261,77078245480477032613159086),(262,7859182273494726910116),(266,459394102711345189),(267,619043771644800484550447939732),(268,76473302842728862218387608),(270,1121523315103834265),(274,9408979025203169861819),(278,93696104703966975552249878),(279,819747501359177781),(280,9076843046387410411695),(281,7121289990348177973408),(282,74357498235986974394908838),(284,6936791016167085154457),(286,38883570126422176300607226520269127730),(292,1121517817478733993),(293,58035154767076532782071893),(294,131407344877791),(295,97318457409704),(296,77076142299432356611948704),(300,93091568137788305277485075),(307,1531279404817883209),(310,93695551328666912121307177),(311,1906764406487333341657514633273352),(312,334878395210165913546763619992989775282344),(313,1139548160517382317),(317,5050929131560190543519668859478021),(319,93091014622876103306788884),(320,75566645434563581378683050),(321,1121530463204679863),(322,17282012711237931407257788833354653737),(325,13135108717756554240052),(326,140203706269886),(328,139103590588597),(329,846777897163456660),(330,73753072210679852042985620),(334,75264155698213595792187544),(339,421967250557172199599835668075929242042372),(342,1148554809747972277),(343,631425893781167084622556176565),(344,77078356174461071590744247),(345,9408708773487305867414),(349,130307833233565),(356,51846139104989868751728572549904400404),(369,9187586561773334438041),(376,5030565002197725974164590453653668),(377,1139547611433074904),(380,1148524020133961878),(383,5071211541165059883758896180281524),(384,1477236208819576902),(385,103915862737067),(387,855787295844155546),(389,1630370142498906191),(390,9335178535358522949788),(392,9408695264337355686042),(395,1121531563521933496),(396,77078208550965587410952361),(397,3800484176835083935785),(398,1148554810150625467),(399,604183655101149070461551001751),(401,136904701681848),(402,68916593948261417912811602),(406,112163139592373),(407,76473782525639220854014149),(411,126456723071063),(413,69823878820476672145793192),(414,1135012671898730676),(415,604185167549889347936138707125),(416,9298154414233064259756),(417,302092432234854277254943891506),(420,118477608298068373619736582),(425,9076725931904029089973),(426,619045283724587866701755359415),(435,1135044011671486647),(436,932350688801276086),(439,77078245480483631293259931),(440,75567051303468347675861155),(441,12214591542),(442,614041835974208503625103327248),(445,140204176031934),(451,54504960150234700186573878032471498777),(454,129660910084843282132140099),(456,2109625644050017477236016997277734),(457,65592047962335586729246868),(458,42374274434316178952812340970798702746),(459,125351238590550),(460,9076843046387410690214),(461,5973286929),(467,128108608659473),(471,77078208587000981566947521),(475,1121531562716209321),(476,136904567087273),(479,17115291237433247915540746219387142148),(480,12101532534548770398216),(481,74357498236005667233374371),(485,1139516821147672730),(487,16644866153),(488,41543364925419850834099816847168192677),(489,7140121262361167726481872198533144),(490,140203236221103),(496,819754098428944425),(502,8377214591767582301127597789503528),(504,75264709168100249265930433),(507,12765696389844098981914),(508,15704998011),(510,4990076947363703154724292097540262),(512,22838706407108919776096350598803924347148737773730),(518,20273079937898651359266528440657305625),(519,125732343947000001010942022),(521,1827025),(522,579425458483194352747218976824),(524,16577781777),(528,93091568020694714965794841),(529,107212988154007),(531,1148557008100139191),(532,1108013067185471651),(535,12544200349672429494291),(537,2474746155116852305785470048419865),(541,2474746156930573135147535872466985),(542,626469297330428751907319619737),(545,5050924176174584365492547456663719),(547,2393611563733162676467502080901188),(548,108504892618946119511457833),(556,14610172612439680614406),(560,122608902586519),(561,990910679573102740),(565,9408979025202767323335),(571,9076843046386538274999),(576,125356406120534),(579,4650049781192283272845778886617719435648638993),(592,74962403890190398388502692),(598,12544182333624451244061),(601,4990076947363703154724292097540135),(603,1071984270166769830),(605,1139547611432943800),(610,1031449123533267093),(615,1540369623240335385),(621,107598678058756988648054820),(624,138554170441827),(636,302093036845369559055782527017),(639,59152755438073712723862309417735290886),(641,13134550210372348321833),(643,1139548161390248156),(644,102266125508775),(645,70428378623756191166537896),(646,573077880149009802865166403747066882097259),(648,1031441426213814467),(649,2109625644956711841946988878307366),(650,75566940623001156706517154),(651,75566940573463209871712434),(652,1148521271623344298),(659,13208364209916567019555),(662,5071211541165318232761415692075175),(665,2474741203356768964754213354004505),(666,91301835309729952961185776349420526427536124626911236),(667,16644882537),(668,7121289990348446433440),(672,609136625549358428175966994594),(675,1603340297994412073),(677,11437373172956055117849),(682,139103993299125),(701,136904701681880),(702,9187519006129589256344),(703,234973840373595295675737033051066022516409461194670084),(708,619041959436878867652291281068),(718,138554371817700),(719,70427050291549696926474400),(721,1148547113099509926),(722,75567051303468347675697315),(723,77078245494001027514155198),(730,9408979025753060262047),(732,77078356174465469771464894),(733,1053967669210669108),(735,1139536614102032565),(738,9335178535359664005307),(739,12101532543345400291396),(740,139654017630367),(752,19608222526330032975485147415493246998),(758,130568490055422470280331314),(761,77078245480468785336369334),(762,20273120515099374823223962525321732146),(765,13355969691002438377517),(776,9002884909664212123796),(778,9187586561773334364313),(786,5132068673496624407056654070661300),(798,12214493238),(799,1062978718233223331),(805,1121531561642467481),(806,70126220825230486764150952),(808,160632553163089755926538081847064914255922),(816,9334921797192333541524),(817,75566497806546353012359327),(821,139104060407996),(822,14227759176),(823,32342566127356713823182873),(824,1139548160517480629),(825,609136019352261012152649007254),(830,73753182900152593737613481),(831,13134563722822712467501),(833,14351864145614343290884),(834,257522057164262568514707595284),(836,188181697009966716149051817988),(837,14647012050793696116740),(839,15089787958356128956422),(840,1148548762366886075),(841,76473782525639220854014156),(842,9076838540037124382759),(843,3547433),(844,463926292795531337),(845,14315015698961427202052),(846,65304572562316977852625513340228206596),(847,126940679326662691903455254),(848,128150638416193211930918962),(850,14351918195407746891782),(851,579387977797812130688010534940),(852,14228807843),(853,124826092412252981700476978),(854,105014300442775),(855,127243944051482240049889330),(856,10219793473103403728900),(857,1148531167496429742),(860,3449113),(861,108202919607636519910301769),(863,3547417),(864,3416421),(865,129359564235807841105625138),(866,3514711),(869,3514715),(870,3252519),(871,3449175),(873,3449129),(874,93694961032856553415655449),(876,1139548159443738805),(877,1026937270186041428),(878,864791196094103609),(880,3481929),(883,3547445),(884,13208400240362920927302),(888,3547447),(889,3252537),(890,13020602547),(891,3416379),(893,3547451),(899,3383643),(900,3416411),(901,3219781),(906,3449161),(907,20273120547284909150279138700817743892),(910,35969380511212844699951129),(911,3219787),(913,126035018231867610875183154),(915,9408978994413018955946),(916,28412966877251568434323481),(918,1148549312122437783),(922,9187518980838741270680),(924,1603340297994674249),(926,631424986902352946211235348643),(927,1148553160883527870),(930,5132068675008150652480813702529204),(931,41543364945225681835775411482954842261),(937,1612347497383649353),(940,3449189),(941,2056440),(944,68312168067070583887151299),(946,1059713550219670280342870646837),(947,103669742742809814099181590),(950,3383659),(951,3416427),(953,3481963),(954,77078356174456670926577832),(957,3481969),(958,1121531562514981033),(960,9408979025199747260584),(961,2474741206983915426039618672861234),(962,1148554809546571945),(964,11437801045707048001543),(965,77078245480484181116453050),(966,1139527816665972808),(967,93696104703966975753502742),(968,292180145474209424786059370518),(969,75566534713565092133683362),(970,1040435979809480854),(971,126459139391593),(972,31133566520768538924982345),(974,693273021061307823869334331412),(975,9261310487121687404713),(976,12765696389844770136090),(977,1139547611433074872),(979,1540295949653041174),(981,2170403532500891916573695763595268),(985,77078356160943674363625650),(987,1558297153620107293),(989,35666521664332205174079513),(990,9335178535359059861661),(993,140203505017022),(995,13134536690777977167913),(997,604180029024783603213450772632),(999,8154330178674146803864),(1007,35667259750293226786463794),(1009,130307430326466),(1013,9224444022773874507949),(1015,16913350779),(1019,136353670168665),(1021,28413151353713248679927833),(1023,1121531561441165465),(1025,1121531561441042585),(1027,16644243545),(1029,93090424309049696622772249),(1031,75264708947397476024107160),(1034,1130506872912519316),(1038,9187518997331482943641),(1040,227806659927695040259314450457),(1042,111527908396492060778709042),(1044,38884584246911426049195009281314144280),(1046,7859128224800700661913),(1048,1076488969238724799),(1050,3800484194429417726025),(1052,9408965512754416328879),(1054,140203504623791),(1056,1076482920313839767),(1058,2474746160557571981953452359598130),(1060,292188912068190231887702704178),(1062,2064479),(1064,16712114406),(1172,16644735065),(1173,136354878750825),(1175,14462598659850004201478),(1177,140203773485214),(1178,1148524020402397338),(1179,9335178530961013514428),(1180,139104127639708),(1181,3383607),(1182,9224367436838580076701),(1183,9187586560124066799769),(1184,13208400240362920927270),(1185,75566645434563579096678556),(1186,42041906573285254058369789795790962868),(1187,1139541013624758459),(1190,9408911438769408139418),(1191,864790095777169465),(1194,3481957),(1195,2089281327771555914135819929124868),(1196,3481959),(1198,139101912703165),(1199,302093036845369561804561596457),(1200,75566940623002805772673187),(1201,76473782570673566584815779),(1202,1139548161054449867),(1203,9224218816400669827226),(1204,13355992209000575574090),(1205,75567051303468347541569699),(1206,75567051244918803606708402),(1207,9335178500721624850580),(1208,13355992209000575574058),(1209,631425893781171587120121692328),(1210,1121523314969731241),(1211,139103053717676),(1212,13134604255219493412900),(1213,107598235323386772274618404),(1215,3383639),(1216,3383655),(1217,16712024187),(1219,9408965514403415572667),(1221,9003056070092773687460),(1222,2393611563733162676467502080901140),(1223,139103993372860),(1224,3514697),(1225,102266796671027),(1228,139103993372885),(1229,9335174032859749425335),(1232,107900909315479171452280868),(1233,3800484193329906098249),(1234,3416405),(1235,8412580045371034239061),(1236,19275672138467955724214219629283131412),(1238,2924885),(1239,1139544861915709633),(1240,3514709),(1242,125355600715849),(1243,15302197353),(1244,166077403523387689947360473076590839218217),(1245,107900688152732862616363049),(1246,1121531562716307637),(1247,1531287650886656005),(1248,1121530463137570985),(1250,1603338098971156521),(1251,139104127590556),(1252,3481897),(1253,125355802558629),(1254,1121500773102297238),(1256,1121530463137374361),(1257,9076667381809868628118),(1259,139103993241793),(1260,1121530463137865881),(1261,9224412494276874133685),(1262,1148521271623344282),(1264,57491281268285737936859409972021215236),(1265,1103504516601798815),(1267,3416373),(1268,1121531561642565813),(1269,136903694672053),(1270,16712114228),(1271,1148555359436914895),(1272,2924841),(1273,1121523315305275561),(1274,1139544861915447452),(1275,103366958029716727928602697),(1276,16443146292),(1277,8228117156068765139103),(1279,1148554810553467064),(1280,1067454278904684692),(1282,180326886998023),(1287,75566940623006104441757859),(1288,1148557009576886492),(1289,2231322579063310946033274303692870),(1290,13134604256868827963460),(1293,75566940555447162094674101),(1294,125359560949957),(1296,1612347497383387177),(1297,1139547610694721723),(1298,12101528030948740112409),(1299,1148555359705424094),(1302,75264192600692998406480008),(1303,9187518984687434784937),(1304,140204511314015),(1305,103366625961301253300871193),(1306,9408979005408537911449),(1307,128658297356387),(1308,9335178528210422243497),(1310,8744752092571600650424),(1311,73753219748578353382531220),(1312,108202919607636519910039593),(1313,109714519667070117016649778),(1314,138555176722613),(1315,1148556460156633275),(1316,74962403818124009197306037),(1317,9187347847901326213280),(1318,9187437921543006863517),(1319,188023401275465),(1320,1148557009912447198),(1321,9408960990460272615576),(1323,93091568025199964062130212),(1326,107900909315477521983488036),(1327,17114783830),(1328,77078356160949170579398812),(1329,864791195288797241),(1330,12618707979973576818770),(1332,19608344267834515087767680674813067302),(1333,2007269),(1335,139101912670389),(1336,103366367679854926216224793),(1340,76473560971027511392895124),(1342,1139547610761666747),(1343,12618104422856315822102),(1345,9187586560124268126361),(1346,2007140),(1347,7121298999747529646233),(1348,954869236425367636),(1350,1148557007965921461),(1353,75566018042582198885171357),(1356,562164749208792876486327279901550330298372),(1358,61662338072320388378099860),(1361,122606352302232),(1362,1148557008704118959),(1365,93696104730990772742447142),(1366,2080863),(1367,14227857492),(1369,188180185373013794954013704196),(1370,609136019573626447385972768918),(1371,9187586568370337022104),(1372,1148555359436677295),(1373,1121530463204597913),(1375,108208011494538635635392550),(1376,1121531561441239193),(1378,2031711),(1381,6936804533563641110676),(1382,136903493345433),(1383,1139547059462348906),(1384,15906611389),(1385,1121527164602982598),(1386,20273079967612235170116556168683397170),(1387,9076843046387410550950),(1388,2231322579063310946033274303692873),(1392,139103993397477),(1394,4683302148164768156582067628768293366152609796),(1395,11363716797751741530117),(1396,1787974684080390148),(1397,136901613387830),(1399,74356059191786443801772198),(1400,1121524413205626980),(1401,107900909297461474005123092),(1402,35667259736771980396216361),(1403,2231322579063310946032724212260889),(1404,812120101089506725772176728089),(1406,1004408832393609375),(1407,103367511432038939215175702),(1408,93091568020694714965925929),(1410,128658162081878),(1411,1139548161054572605),(1412,10920940896786378424337),(1416,1139539913912131748),(1417,5132068673491458683634241707089945),(1419,9187550532427432116390),(1420,13208364209366677250121),(1423,139101912670395),(1426,75566940623006104307589283),(1427,75566940623006104307556515),(1428,136355147186275),(1430,16912293929),(1432,7859263338287885222045),(1433,103367511432038939215077443),(1436,12544308438262711230532),(1437,574474000778877679640929181832),(1438,1148555359436595375),(1441,12618104419557713788935),(1442,89468922835185321613008913),(1443,1139548160517644469),(1446,1040432131384615062),(1448,5132068673496550624587259273904284),(1450,103915728519336),(1454,1121500773102297254),(1455,2474746160557461287975462441091122),(1457,9408965512754617655455),(1458,3023205),(1460,1031425481885638804),(1461,619040748813742612264443461786),(1463,8117540287063797440665),(1465,2109625644049796111800783270625302),(1467,97318457376933),(1468,122608432717980),(1469,75567051303468347541610659),(1471,8375691108658105884822),(1472,8560081976655388672039),(1474,16040845470),(1475,9408965512753610997918),(1477,1148555358832697527),(1479,1040435979809628329),(1482,878300893853974677),(1483,9224241334949502181530),(1484,2474746160557239895515883312300082),(1485,9408668240539762811033),(1488,77078356178967969551581377),(1489,626473226265542026104057381047),(1490,860287595661549730),(1491,609138438938101360918611214498),(1493,8449478083853298245780),(1495,16644489335),(1496,15436529783),(1497,14228324441),(1499,7859182273494592667801),(1501,16644882551),(1503,73751596286482178951757988),(1505,20273120547284909150279138700817891378),(1506,75566940623001156505100451),(1508,2031705),(1512,878304194133917875),(1513,272378244514564324466885304393),(1516,138553767395445),(1519,196828286730432),(1520,1148555360644874430),(1521,777501304935034430072732221466),(1524,1139548160517701845),(1525,74357719610446450410176611),(1527,73752002137368698985717908),(1528,302092432382468758940852609065),(1529,9408965512753543897263),(1531,196829494722790),(1534,75566866777478066511241399),(1537,75264635151416730710327444),(1538,1135006073418981413),(1539,136354744139893),(1540,20273120547286722871094991067338539058),(1541,64382236699012567529791657),(1542,9224435015574619766959),(1545,136351656140851),(1547,846821714639935195488879001655),(1549,77078245241765909853642908),(1551,1736793),(1552,1148554808674230453),(1553,9076838540038802890918),(1554,579410950118638065931195482165),(1556,75264635151416730710327460),(1557,77078245480459438480785576),(1559,77078245471472032650027189),(1561,75565390866795591154090138),(1562,1121531562514784409),(1563,136354878374007),(1564,16912277575),(1565,15385134057108626227274),(1568,9335178530961013440693),(1569,1477307128594759697),(1570,9150575969590041936053),(1571,116560447037494),(1572,1022574140041529302769648230453),(1574,1112492474403037332),(1575,7121298993149453263001),(1579,1148556457270583487),(1581,131407344877727),(1584,109416273204285639135772746),(1587,1148554258247327935),(1589,1116991667460038697),(1590,103669890568996971143118898),(1591,9002839870919159349269),(1596,13355992209000575590442),(1601,136904768413877),(1602,75566571647587285131018405),(1605,1148554810553598136),(1606,15436415081),(1611,9187334335453243826342),(1616,58337681387912966574424216),(1618,75264118804708954893262984),(1620,564530883937658145445458984988),(1621,9003056068993060733101),(1624,1067478468093321378),(1629,1139547609687924923),(1631,13135135715159760879669),(1632,616564265711283732430877687970),(1633,93700163555185471024562238),(1638,75567051303468347541643427),(1641,2474718921342497911164014764113961),(1642,20273079937898651359266528441395535927),(1643,13135108706756538572841),(1644,1603406824555241557),(1648,819750801170038951),(1649,1121531562649100457),(1651,1148555358832648375),(1652,1067459227310989472),(1654,909835989534924979),(1656,14966964375),(1658,1121530463137497257),(1660,16913170525),(1662,16644735069),(1663,180876575694921),(1664,188022327271449),(1666,138553766617157),(1667,1736787),(1669,12618599850701969088567),(1670,138553297830061),(1671,463918595274252313),(1672,1148553159809441979),(1674,77078356106901578279559349),(1675,102767992853141122353659989),(1676,103669742715787666444828694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2223706 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74c2e683bb0d29 0x264434b877707ae 0x140c3ae875f0d82 0x60441988370756) (w 0x1e403f89ed0c36 0x3bc425854f00fa 0x1041d38ca90832 0x17402d8043007e)) (q (w 0x32077c4ef00be 0x209c411881b04aa 0x26f415f82eb106e 0x18cc3d189d71336) (w 0x36417884b01de 0x2c4432b805307a1 0x187c277858f0a3a 0x187c32b80a10c66))) (q (q (w 0x20fc07781c51096 0x44c007400d801a 0x36006884e8143 0x30a2077c62314f1) (w 0x213c417861d0662 0x2d942a341139096 0x209c137881a82cb 0x266c15f82eb08f6)) (q (w 0x1e403d86450c86 0x59465441d38c2e 0x1fc2a785650b9a 0x16c00686a700fa) (w 0x17c021805d007e 0x12fc0e941658082 0x18cc417883b0862 0x44c4118165109e)))) (q (q (q (w 0x151a089c00d0066 0x1046548b4513e2 0x17402d8043007e 0x44c42541d380be) (w 0x1b4c3bc85cc8227 0xc8a137c07d00fe 0x158c1378b09057e 0x34419884b0066)) (q (w 0x19121b6c11302ee 0x209a1d3c2bf0c66 0x206c162882f0322 0x25ec42788370ffe) (w 0x173441187790eb2 0x153c019883302ca 0x1f403f82bf074e 0x13640898177038a))) (q (q (w 0x34353836d1952 0x10c02e803f00b6 0xe9e319804100be 0x1b4c3bc80330b99) (w 0xf4603e807f1612 0x44c0bb83a70abe 0x17c01f836d1952 0x104021805b00ba)) (q (w 0x185c4274113801a 0x592089c84b0226 0x17dc00686450066 0x44c42582bf0bfe) (w 0xeac3178c0882cb 0xc8c654883b09b2 0x3e402a88370ac6 0x16c35381c51066))))) (q (q (q (q (w 0x17c021805d007e 0x344c182530082 0x984413884b057e 0xdb608981651046) (w 0x209c1b682c51035 0x44c0b2882304c2 0x2bc04486b082cb 0x1ae439c80ed01d6)) (q (w 0x17340bc87790eb2 0x11ec654883307a2 0x2444f483230a9e 0x1ec3cd807f05be) (w 0x1a9c3ee807d00f2 0x10c02e803f00b6 0x5942ff804100be 0x44c37a838504ea))) (q (q (w 0x206c417800d0066 0x1364412407b9096 0x32a42e6862f0856 0xcc2b183231076) (w 0x3e44198055106e 0x209c03d884b05ca 0x1fc131826107f2 0x3435381c500fa)) (q (w 0x10c02e803f00b6 0x44c129804100be 0x9bc25981d680f7 0x1f403c81d30aca) (w 0x16c00686a7038a 0x17c021805d007e 0x17fc2fb86090082 0x1ec41181650226)))) (q (q (q (w 0x3441980330ac6 0x33fc621400d9096 0x340d285591076 0x10402f803f0086) (w 0xe6c419805b00ba 0x984025400d9066 0xcc45df404b8c72 0x2bba03cc2610c46)) (q (w 0x614084407b84d2 0x313c5c2407d905a 0xd5c32a84270cf2 0x4ac333407f8c72) (w 0x17fc2f780650123 0x1842057c3210bf2 0x11a41da83b314de 0x181c1cc40ed8316))) (q (q (w 0xba43d1884e81f3 0x207c2b48633105e 0x1d92089c84b001a 0x310c31584311322) (w 0x44c0d284d71076 0x10402f803f0086 0x153c329805b00ba 0x89441589ff08f6)) (q (w 0xfc02187851952 0x16c02e804100be 0x185c41782e91916 0x3440f884b109e) (w 0x121c3898c428257 0x4ac4118331055e 0x32a42a7847b1066 0x1e14645865513fe)))))) (q (q (q (q (q (w 0x16c021803f0082 0x185c089805f00ba 0x212c427882f05d2 0x36429800d103e) (w 0x18a01fc61b0a29 0x106319854308d6 0x2372021c48f11c5 0x13bc2db80410632)) (q (w 0x2fc4464405b8ad2 0xfe448b8887123a 0x17e11e889a80bb 0x18e3fc84831409) (w 0x25fc29885e71685 0x120c03187111302 0x18ac016802f0ff2 0x1fa2031c54f005b))) (q (q (w 0xafc1dc83b70f12 0x1f92089c6190c8a 0xb403181130ab2 0x1cec37888170c62) (w 0xbc40884bf08f2 0x18e218862b0056 0xb403185511009 0x177c405402d9002)) (q (w 0x25fc4c58b4302ee 0x1adc35a839f13ce 0xac05580e900ce 0x10ac01688090052) (w 0x18c14e87e880c7 0xb440486190aca 0x18e07187fd1002 0x29c42ed808b0fd9)))) (q (q (q (w 0x1c4c388897f1686 0xb7c045c55d07b2 0x19c05587e913da 0x1fd403188050756) (w 0x154014802b005e 0x20043fe847f0856 0xbc30e808a80c7 0x11fc21580550052)) (q (w 0xeac03182bf1002 0x6d40fa40298ffa 0x1fd43f287ed0ad2 0xa43f482c70586) (w 0xb44048633100a 0x18c15f80e30076 0x38c03182bf0afa 0xc5a014c02d1012))) (q (q (w 0x18642b287f505d6 0x1f8401688090c66 0x132423840298052 0x1c444d2897f0882) (w 0xac01783010e26 0x1541d5847f0856 0x1ff401488051002 0x1f944e087f48053)) (q (w 0x1cdc3708a050ac6 0x10c425f848308e2 0xb4404802b005e 0x1fe4014861b1002) (w 0xae32a8a388053 0x14e2014c0291021 0x554016c3830442 0xb7432a830d0cce))))) (q (q (q (q (w 0x9ca017c3310c46 0x56c29c802d0c0a 0x194c46540638662 0x22e60988c880cf) (w 0xad2074c1411709 0x2632089c2b90d5a 0x234a095c3c508fe 0x344ab415b897e)) (q (w 0xa400689e082cb 0x616006869a82f3 0x1a3a022c00d0089 0x1a920d2c029001a) (w 0x11620e9c00d0052 0x24ba0fac029001a 0x1a0a11ec029001a 0xa4345426f8052))) (q (q (w 0x340148ae484e7 0x6014800084eb 0x1214ec00d0d39 0x1a002c00d0052) (w 0x2ba2003c029001a 0x3454c42b98052 0xa429a43178052 0x3407f4319801a)) (q (w 0xa41a440ff8052 0xa427f4349801a 0xa4073436d801a 0x3434440e7801a) (w 0xa9e00682a68707 0x7de006802903ed 0xe16014800d077d 0x1eaa0d0c00d0341)))) (q (q (q (w 0x15fa1ccc00d0052 0x3321cdc029001a 0x2aca014c029001a 0x341ba40cd801a) (w 0xdd60e98184801b 0x2402137c26f0309 0x166c3334397872e 0xe9e257897712ba)) (q (w 0xa1dfc6db11e9 0x225a1e8cae10ad6 0x9cc0fa43d78862 0x1066318802487f3) (w 0x22d2057c351015d 0x1aaa215c88718d6 0x101222cc08b186e 0x1df2235c0870b3a))) (q (q (w 0x2fc076446d8832 0x11a2076c6271662 0x21a076c0ed0a36 0x1ac20285110822) (w 0x14940c9818d00b2 0x183c23480bf098a 0x21e02a85bf0316 0x63602a8c41076a)) (q (w 0x3b20c9c4f70b15 0x15430785bf017e 0x102450940ed938e 0x10262ea85d30816) (w 0x199c205c4af12b9 0x15430784119422 0x3b433544718caa 0x3b223cc0550316))))))) (q (q (q (q (q (q (w 0x1540c589c70672 0x1492043c08701db 0xce6274865b190a 0x22221b2c3650d65) (w 0x6c4214447f965a 0x6de0db89228853 0x1574476447f88fe 0x233a23fc47f1222)) (q (w 0x10a408444878ac6 0x18ec23b448b8bfa 0x8f638f823c88ef 0x153c20c83b7136d) (w 0x1814257806e8967 0xcc40368a390cd6 0x12ce25983ce80df 0x12d6309855d1125))) (q (q (w 0x155c48589c111a9 0x26dc25a860f11ca 0x21e2259c4b3180e 0x12441794487890e) (w 0x19a432a8024896b 0x110c1da845712ba 0x190c64684e707fa 0x1064259860f090e)) (q (w 0x121e02a847f0a9e 0x2b5c06980271465 0x17145e882bf114e 0x19543d986450772) (w 0x235c273848b004a 0x56c467848f0aae 0x17542e7885f11a6 0x24fc2a7860f0bae)))) (q (q (q (w 0x9e20c877d00aa 0x131c0058bf317c1 0x8c459d44c58832 0x121a118c4e7145a) (w 0x9e23f84b3004e 0x21c1da8a6f08f1 0x11fc1ef8055004e 0x139c29b40278966)) (q (w 0x14743ad832e810f 0x11fc2a7860f010e 0x236a043c0270966 0x183c32a866912ba) (w 0x12c40138599124a 0x21c23f89c700aa 0x3b40c640278966 0x25da043c0550316))) (q (q (w 0x3b602a860f147e 0x62e20c86371249 0x248c0c6c0ef11b5 0x4241e1805508aa) (w 0x62c307860d0872 0xf0c084447980aa 0x183c30683c38872 0x2b5a23fc0550316)) (q (w 0x62c307860d0872 0x113c0c6443980aa 0xb143c8418d80aa 0x118c05e886d01a6) (w 0x6e444388b5031a 0x12bc21c819b0362 0x42449185d70b9e 0x62c307860d120a))))) (q (q (q (q (w 0x63623f847900aa 0x6c40dc81c305e1 0x20402c821b02ea 0x29bc14d8b3108a6) (w 0x1834084847f031a 0x248c0c580550c1e 0x78c552892482eb 0x248c0d9818d84c2)) (q (w 0x1640ba8289017a 0x2fe46d8055017e 0x248c46d82db0319 0x29bc05f829302ea) (w 0xe444340bf9246 0xf6c26980cd00de 0x40446d8425025e 0x1b843a687b7093e))) (q (q (w 0x1cdc36782110e12 0x11bc25289770e66 0x17445628c451792 0x9c02a85d50b9e) (w 0xf7c043890f0fa2 0x23ac13188c90c16 0x3361dd838f120a 0x248c0c580bf0a92)) (q (w 0x292205fc1750dea 0x15430784af0762 0x1932097c6f50c16 0x1bd42588a9d019a) (w 0x4bc05f828f050e 0x15446d817504c2 0x1b409f40cd9246 0x21c46d80cd1882)))) (q (q (q (w 0x4bc05f826507be 0x65a05fc92302ea 0x3bc33082db12de 0x1ac46d83df010e) (w 0x2fc30484f309e2 0x2b5a05fc0551246 0x1cec378878f0336 0x201c16180d31466)) (q (w 0x139c2ea85cf10da 0x1a4a066cac5120a 0x139c25784b1138e 0x55409240ef80aa) (w 0x1540668937138e 0x11a41da895d01de 0x183402a809b01de 0x2f4204dc4e70c1e))) (q (q (w 0x33602a860f0b8a 0x33404d817115ad 0x227c491860f0c1a 0x26e45a8c0709ce) (w 0xed4228895d0cd1 0xff2066c0550c1e 0x334291818702ce 0x139c307809b0212)) (q (w 0x26e4918c0700aa 0x32ac4e389770f79 0x15430780ef8a3a 0x2d445e280b4824b) (w 0xecc22a845f15ae 0x183c04d8125076a 0x301c273892300aa 0xecc22a8ba28137)))))) (q (q (q (q (q (w 0x139c30780ef09ce 0x26c4918c0700aa 0x11a205ac18b017e 0x183c655897708ee) (w 0x248c603805509ce 0x2d40c580bf0136 0xecc0668ba2816b 0x62c02a809b016a)) (q (w 0x2fc60384e71246 0x2d630786688137 0x236a05fc4771745 0x139c1e1409b8136) (w 0x11a40828668819b 0x148c2cc8977019a 0x62c307851d1956 0x3402066c4e700aa))) (q (q (w 0x234c42f80d31a32 0x2b5c0cd8891114e 0x2fc36e818b0b9e 0x15427380cd0766) (w 0x2d443de83df010e 0x3341da84e70c1e 0x115c32140bf80aa 0x26c0c5860f017e)) (q (w 0x190a05fc055019a 0x2fc02a860f0922 0x22ba05fc09b0316 0x183c32140cd9a16) (w 0x234a077c18b0136 0x175c2e7885f0f76 0x62c07c819b114e 0x3bc245849114c6)))) (q (q (q (w 0x3462082c0550136 0x226443380cd01a6 0x184c3dd8858824b 0x4962eb85cf024a) (w 0x4be45786131119 0x26f415f8481024a 0x3e40cd81050f46 0x62c04d80ef0922)) (q (w 0x15423b8055017e 0x184c4cd88d481df 0x4fe01d8198820b 0x62c4cd81051121) (w 0x5b2082c09b017e 0x62c02a8105076e 0x41607780bf0136 0x59e04d818b076d))) (q (q (w 0x183c23487e30a0d 0x25bc4bb417180aa 0x13cc278806b02e2 0xf6a0b8c0550c12) (w 0xc5c21280390e22 0x236442f87b510f2 0x76c01988cf02b6 0x9c02a85d50ba6)) (q (w 0x11ec25280530042 0xe3c1dd89bd08ce 0x1bd408282650a82 0x2fc0b381710c1a) (w 0x62c04d80ef0c1e 0x116c324417580aa 0x183402a81750512 0x183c04d80bf02e2))))) (q (q (q (q (w 0x19120bac0ef0316 0x1540ba84690512 0x4141328541071e 0x59c0b8860d0dea) (w 0x62c307809b017e 0xb9430a40ef81de 0x26c0c5805501de 0x62c25a809a81df)) (q (w 0x2e04177416780aa 0x25740928223043e 0x141c33384af12ee 0xafc09780550c1e) (w 0x4941108b8082e3 0x5d6097805512ee 0x4920c3c23503e1 0x19a411381870336))) (q (q (w 0xbbc2148cb102ea 0xec0b882bf025e 0x5c6240860f0c8a 0x5d6440861310e5) (w 0x61e3e283991219 0x184c3d483991139 0x17341158247030e 0x17543a087790f6e)) (q (w 0x184c42c4187804e 0x63609780cd1a02 0x4ca0cbc425030d 0x65c1a5812901ae) (w 0xe2c1fa802101fe 0x941ed83dd0f02 0x10942e681cb048e 0x1dec37086f100e6)))) (q (q (q (w 0x1cdc39d86cf0d82 0x5d40cf818d0e66 0x54092811b097e 0xafc0b889c113ae) (w 0x1204321864508f6 0x414077812f02ce 0x175c2e785d1017e 0x62c01380550c1e)) (q (w 0x183c1fe40158136 0x6dc5ec40bf89ce 0x545ec80bf01df 0x16dc49341058316) (w 0x247c2c985090b1a 0x1e740a5814d0732 0x9e40be82450a3e 0x1a5c0ea81d702ee))) (q (q (w 0x123c57c871b0d7e 0x9c1ef82c70072 0x10943ea819b09ce 0x53600a860f11da) (w 0x53443782e311b9 0xe7c44480551142 0x4140c580ef0886 0x545ec84e70136)) (q (w 0x2e402440ef8c1e 0x154273818b0886 0x26c00a8bd90c1e 0x148c0ee8322829b) (w 0x3bc0a6848b0092 0x62c02a860f020a 0x545ec84e70136 0x12452286448093)))))))) (q (q (q (q (q (q (q (w 0x26c307818b002a 0x17ec1168398802b 0x1c243b786f10f6e 0x340406987330e76) (w 0x173c3da815b11a6 0x217c46c85d70baa 0x237c2f984c5024e 0xcc0108419114e)) (q (w 0x2914029804983b6 0xafc16f82cf05ca 0x1cd4084409b80aa 0x26c32340ef82da) (w 0x191a04dc4190c1e 0x248a082c4190c1e 0x21c2b8414d8136 0x1ac2788bfc82cf))) (q (q (w 0x183c10d82030102 0x52040c32700aa 0x26c1ef814d02ce 0x22d45a6816682fb) (w 0x53400a80c901a6 0x59e04d886d07be 0x108c084806b08c9 0x50c02a860f01ba)) (q (w 0x50e0be8b8f169a 0x5f413082cd1815 0x50c257897714de 0x2b3a0a1c14d00aa) (w 0x173c162822d0732 0x25dc10887d10bae 0x1edc39d86f111b6 0x1ccc384849f0202)))) (q (q (q (w 0x2b142ea85d11a02 0x221a0bec4a500aa 0x15446d817d00de 0x1be45a88c910da) (w 0x50c03786d911b5 0x1be0b3809b029a 0x53403783270169 0x4240c58746816b)) (q (w 0x127c07e8967042e 0x2b1468087330e12 0x2d425284af12ee 0x183c2ea85d1116a) (w 0x98c04d886d00aa 0x2d60a6806f064e 0x3f41878081042d 0x1e9c3998709093e))) (q (q (w 0x12942578977158a 0x183c2ea85cf0ba2 0x19a4193826300aa 0x183c0378327016a) (w 0x201c0b3814d0136 0x1be04d89050136 0x154305807d0ae1 0x5341ef808700de)) (q (w 0x2b2a03ec0150136 0x25dc537857105c2 0x1f45b78081895e 0x534043806f017a) (w 0x541ef80550136 0x15405e808080df 0x236a03ec3df010e 0x20602a806f0922))))) (q (q (q (q (w 0x204198806d126d 0xf7c043807d0ae2 0x1bc02a8491002a 0x1bc02a84911246) (w 0x1b424a806e80db 0x298c024805480fb 0x14c46e404991ba 0x15a403680ef0092)) (q (w 0x15403e80150aca 0x11ac20989ee8093 0x250a040c193080a 0x94040859d0b6e) (w 0xa5c14c832d1396 0x1134225844f0db2 0x183c4b6803f149a 0x20602a833b0832))) (q (q (w 0xd6c19689fb0cf5 0x170467684c50762 0x26e37a84190a76 0x2d8c33b83cd098d) (w 0x2ae40f1809b162e 0x15942b4833b0832 0x25da04dc6f50c82 0x2d609c86d90442)) (q (w 0x124040809b0049 0x1594320856901de 0x154037806d00fa 0x1a7a024c01507be) (w 0x40406b834b0252 0x175c2e78021030e 0x4bc09284bf13ae 0x1b3c39d86f107c2)))) (q (q (q (w 0x106402a8ac1031a 0xddc3e7406d97b2 0xc840328135005a 0x46c212806d14fa) (w 0x183c2e886410902 0x10645608175004e 0x2f6402a89d70066 0x1be1128024805b)) (q (w 0x46a03ecbd90c1e 0x9c2e8806d084a 0x1544eb803302ea 0x314049406d97b2) (w 0x183c3f182bb08ce 0x1992040c60b00aa 0x15430786670816 0x1f45e880808127))) (q (q (w 0x2f6456089d7033a 0x257203ec41900aa 0x86423486690762 0x19040168ba3172a) (w 0x183c304860b00fa 0xaec20c8ac10ad2 0x2f6402a89d70126 0x1f600a85650092)) (q (w 0x14b415a83570049 0x15a43078641005a 0x1594024841900aa 0x1b2016c07d002a) (w 0x12045ec860f00de 0x2f642b4802d033a 0xb602480150aca 0x1b644e86131219)))))) (q (q (q (q (q (w 0x1f6448861311a9 0x20657886131121 0x26e47286131125 0x54294802d0101) (w 0x24c46d40158092 0x248c60384b1138e 0xb600a804900aa 0x19a44e3833511b5)) (q (w 0x301c491860f010a 0x560168049002a 0xb62ea85d315b1 0x3432024ca4f1209) (w 0x21c491405780ae 0x3404482408187be 0x2afc042c7690d8a 0x5401385cf13ae))) (q (q (w 0x15449180bd10da 0x2afc2d487ea810f 0x21c46d40c59482 0x245c44388b5034e) (w 0x173c0624087802a 0x69c01383df0ba6 0x32062c015122e 0xaac0ff81310196)) (q (w 0xafc46481fd04da 0xf942d5886d18f2 0x28d4500826307ce 0x2a3423880ed159e) (w 0x1542eb85cf0ba2 0x1dbc3788925034e 0x236c06287630ed6 0x248c00a8917010e)))) (q (q (q (w 0x236a006c8b5110e 0x25dc043c925151a 0x3602a8923001a 0x183c0068c2f1249) (w 0x21e0438922801b 0xd2c17b80cb0735 0x25c413682ab03fe 0x1dac37b876f0de2)) (q (w 0x23240d38a210ec6 0xafc1658727116a 0x86c1f383e50b56 0x24942388acf0432) (w 0x2edc436808712ee 0x3430488db0662 0x1542eb85cf0ba2 0x248c00a89170fa2))) (q (q (w 0x364438081121e 0x1b64040c1890211 0x236c02a8923001a 0x1b6451a8218801b) (w 0x2d1c00688db05b6 0x3649280551246 0x11c44e384b10f79 0x2412043c0550c1e)) (q (w 0x161447585a90d76 0x9c1ef85d309d2 0x346038015122e 0x3460389230b1e) (w 0x24143a988ea801b 0x5448b800d123a 0x245c02488ea801b 0x343b486c5002a))))) (q (q (q (q (w 0x120c0ad8a12801b 0x9c2ea85d3078a 0x131441885b48093 0x234a062c4190b72) (w 0x5446b88cf0092 0x2402024c00d0066 0x21c02440fd897e 0x3401280551332)) (q (w 0x106456080b48093 0x496012800c816b 0x4a648586131135 0x4ca098c17918f1) (w 0x3fc42c80d70296 0x7f40ff861303a6 0x17ec2bc8cc3030a 0x1dbc37880730f6e))) (q (q (w 0x1ccc39d86c10e12 0xf9c1f184bf031a 0x840368481025e 0x26411280b506ae) (w 0x17542e985d108e2 0xcc01380550c1e 0x106402485b9068e 0x3409280c5080e)) (q (w 0x2bdc04d4073802a 0x17542e988591136 0x219c57b88e48267 0x12fc09986131216) (w 0x4ce2ea85d30902 0x235c013802d119d 0xcc00a88d3097e 0xda44f5800d08f6)))) (q (q (q (w 0xcc013813300a6 0x31420c80490b72 0x1cc00a800d024a 0x4ce2248a2080e7) (w 0x5d415f812f0252 0x200c3ff8acd00da 0x1542eb84910c96 0x16e41a380730832)) (q (w 0x3420c8015024a 0x17241b540738092 0x1cc4eb807c824b 0x92024c04900aa) (w 0x76c02441298046 0xfa2024c05500e6 0x15b430a4073847a 0x15420c8bd905ca))) (q (q (w 0x50e08e81ea826b 0x185402b84b90682 0x287401f826305ca 0x424232846707fe) (w 0x4d410484190922 0x2f643078055017a 0xcb40a18a9c829b 0x119423383ff029a)) (q (w 0x185409a82090212 0x183c5ec82e5017a 0x2f602a84910832 0x15400684910209) (w 0x4d620c85a6820b 0x22dc24181a70721 0x23b44268919120e 0x2a0c44485d50ba6))))))) (q (q (q (q (q (q (w 0x10640138015017a 0x41416c80490922 0x1a7a05ec055001a 0x841a3814b0202) (w 0x1c8418e8679034a 0xe241fa83e90b52 0x102450986cf0356 0x34045b985e10cde)) (q (w 0x241c61c884d01a6 0x9c2ea85d30b9e 0x5448c800d0832 0x21bc476848f084a) (w 0x1244938049017a 0x41402488dc820b 0xecc50d87ca820b 0x50e02a860f09d6))) (q (q (w 0x19cc19f808f0529 0x50c05b80d90a2e 0x42420c860f0c92 0xe240d0408f80aa) (w 0x1b8435f83d90782 0x11d45b987370e76 0x241c61c88a10072 0x1f54437891911da)) (q (w 0x9c2ea85d30b9e 0x222405e8049002a 0x320a0a1c47b0092 0x36404781430a16) (w 0x19cc06481090c1e 0x540068419016e 0x249a047c0bd00aa 0xf420e841b0cee)))) (q (q (q (w 0x10641ef808f0a22 0x15400a800d0092 0x241c4268390807b 0x17542e9891911da) (w 0x341dc803c811f 0x241c4268af6807b 0x174c437891911da 0xb5446e40b78baa)) (q (w 0xf6024800d007a 0x540138033016d 0x36600680bd0092 0x44a0a1c2cf16d1) (w 0x16f41b2411384d6 0x79406e4125824a 0xcf409282bd039a 0x1640a1811305aa))) (q (q (w 0x14941da845508a2 0x30342c58c8502de 0x2ec31f82050b0a 0x13b44b0826b01b2) (w 0xf7c02a860f007a 0x1240068419002a 0x343c456400d817a 0x3402488b6807b)) (q (w 0x12c46e400d820a 0x9c493808f0336 0x2f6408288b7002a 0x2f4437848f001a) (w 0x2182006c04911da 0x68c1fc40158906 0x15a43cf4049833e 0x79c0c8405985ae))))) (q (q (q (q (w 0x1e616780790272 0x2c5bb813706f1 0xf340dd804d06a6 0x1174035839d101e) (w 0x1543078c03041a 0x1814301860107be 0x3402c82cf0bf2 0x308446e404d8e6a)) (q (w 0x16600680250caa 0x34012865511b9 0x3432a890680d7 0x13440bc408f804a) (w 0x1dbc35f857901d6 0x28cc399873b0e12 0xcc3ea884d123e 0x21bc162803901a6))) (q (q (w 0x17542e985d11112 0x1974010865b0caa 0x124423d800d004a 0x22dc047805500b2) (w 0x23b4012800d0caa 0x23e00680250caa 0x14fc1968761063d 0xbe4025804d0aca)) (q (w 0x18041ef860f055a 0xb3c012800d0c06 0x164248808f0e6a 0xb448c88dd00aa) (w 0x195402c88ed08f6 0x34012865b0066 0x195448384bf004e 0x2da026c00d004a)))) (q (q (q (w 0x1244026803319c6 0x17e4013805500b2 0x34012865b0caa 0x1661748784809b) (w 0x1345ec85f901c1 0x23e00680250caa 0xa0c0cd87bb116d 0xcc05b8565017e)) (q (w 0x9c30785d70b9e 0x241c5ec865b0bf2 0x26443788a1058e 0x23c444805500d6) (w 0x340128655009a 0x9c3ad800c804f 0x9e32a8086801b 0x2b1426b83470631))) (q (q (w 0x2fbc48b82bf04a2 0x17fc31b8c4d14be 0x199c2cb84030fa2 0x243c4eb88f900aa) (w 0x22d40f4811d131e 0x3c408b89350116 0x195433489f50242 0x11140518006809b)) (q (w 0xb6c3fb886d110e 0x25e40bb829305ba 0x1d5439283a5075a 0x1544316845916be) (w 0x23e402a852909ae 0x63a035c08b116a 0x16dc5138b63141e 0x1ac48b84ef1472)))))) (q (q (q (q (q (w 0x3c449a804d1072 0x263c48784a503d2 0x27d408b8121021a 0x23e421686550cd2) (w 0x106c061404d93ae 0xd44633806b882e 0x1954047ca270f86 0x1c94217836c8147)) (q (w 0xd5c22c89290eaa 0x23e42168055016f 0x2324329891709ae 0x221c173886c817b) (w 0x30dc21d80bf8866 0x36648b84d7116a 0x36441e82d1049d 0x194c216837d06fe))) (q (q (w 0x232432980b704ae 0x135c47c842d00aa 0x16044a640b7922e 0x24ac05b8351127a) (w 0x474026889f0146 0x165c487810d022e 0x199c4eb898f13ea 0x13632a8669094a)) (q (w 0x30cc184836f0021 0xa32008c655015e 0x2712051cc5b15fa 0x55c17388871376) (w 0x33a460d88b50146 0x154415d85a10442 0x245c2d584df09f6 0x7405f40a3923a)))) (q (q (q (w 0x137c45a8c3704aa 0xb4461540b7922e 0xdfc21680b70c72 0x166c258811d11f2) (w 0x28c4878087138e 0x193c25284030caa 0x2902051ca3d123a 0x22d44438559010a)) (q (w 0xb7416582db10da 0x16ac26f80a3113e 0x21651e891d122e 0x10cc02e8bab113d) (w 0x12c409088f9085a 0x129432a8087138e 0x247448b84df0c9e 0xd5c0458c37116a))) (q (q (w 0x14ca02ec08506a2 0x301c5628905100e 0xafc099888705b6 0x17415d830d0432) (w 0x245c26f864f10da 0x22d44648347123a 0x2141a883570116 0x19543348667009a)) (q (w 0x9d413b82a680bb 0x1abc4bc83c70dd6 0x227c60388490106 0xaec495830d146a) (w 0x22d41a3864f121e 0x101c1ab808b186e 0xc5c3aa805d03de 0x23242d589050862))))) (q (q (q (q (w 0x245c26f84a506a2 0x1340428ac5123a 0x1f4432a86690cce 0x1dcc3a0813080bb) (w 0x17404386a10d5e 0x1f4456289050862 0x16ac26f864f094a 0x30dc464891d122e)) (q (w 0x2141a883570116 0x19543348667009a 0x27bc633867a80bb 0x16bc1cc40858c6e) (w 0x5e424f85790202 0x1b2c3b9849d0f6e 0x227c60387650d42 0x21e487864f0fa2))) (q (q (w 0x103430481d901d9 0x21b440388b5031e 0xd40408a350e7a 0x2b1432784a5010e) (w 0x131c20d89050862 0x2e1433c8357175e 0x195431b8aa5010a 0xd5c1a888c90116)) (q (w 0x88457e8b850cf2 0x2ca42d0830d0422 0x19a433384030576 0x21431b804d123a) (w 0x94201ac65500ba 0x1361ab8a3d05a2 0x106c5d386a90e79 0x20631b8b63098e)))) (q (q (q (w 0xb9c44f8b1310d9 0x19d451e82511472 0x23e402688b50102 0x271c2cd84b1023a) (w 0x2b144828085006a 0x199c334805d154a 0x196c04740358caa 0x1d403884c6809b)) (q (w 0x1d64cc83d080bb 0x1064273856507f9 0x19541ab81348103 0x28e04a87c2811f) (w 0x78c221844d12d5 0x2ae40408271037a 0x15ec27384190efa 0x18642b28283055a))) (q (q (w 0x19e406085848103 0x28c51340b78cb6 0x1e7c5bd813e8147 0x15a430d82d712ea) (w 0x16a439f8032817f 0x47418640c18832 0xb7c19880630aaa 0xa1206cc6570c2e)) (q (w 0x2845cb40dd8912 0x106416a89d3069e 0x3444074831c8143 0x30a074c419126a) (w 0x1ac26340eb882e 0x3a42b687c306b6 0x3b60e0865b055a 0x19c405a80d91a29))))))))) (q (q (q (q (q (q (q (q (w 0x14433340d98caa 0x2c7c085896680a3 0x3c625789770cb2 0x261a082c35b189d) (w 0x12f4556810b8cba 0x44e25f8902821b 0x339a08ec4bf10fd 0x2b413741218cba)) (q (w 0x45400740a5814a 0x139c2b28400815b 0x45630d8ccd0832 0x1974038836316d5) (w 0x159415688dc80e3 0x4c604c88dc824b 0x25fc6808367116d 0x4c44378af90e22))) (q (q (w 0xff42418443073e 0x139c30c8419120e 0x158c21281250aca 0xfc40b9888911da) (w 0x241a092c6190832 0x222409289191a1e 0x2374476886f02e6 0x107c6788392824b)) (q (w 0x2ec2748149016e 0x27c5fb84d30382 0x4ac07089590e9a 0x18ac39b86cf1222) (w 0x21344838a65106a 0x1064294885113fe 0x33e402a82eb084a 0x23ec21688ed0912)))) (q (q (q (w 0x315a070c8dd0132 0x196c3e1831d01d6 0x247c1dd81c10b6e 0x255437087390602) (w 0xc8c4888d170e56 0x23ec24480e11232 0x264175805519f2 0x2222070c8ed11ba)) (q (w 0x1ce457c891f00b6 0x341439589550dc2 0x15467c88fb1a2e 0x1574437848f084a) (w 0x23b407081251222 0x301416381d481d7 0x2372095c8891142 0x168c0cd812b01da))) (q (q (w 0x272437083db0776 0x24442ae848f084a 0x3b602d88890072 0xc744838077099d) (w 0x196c076873711ba 0x21bc47684190b6e 0x241a095c0e1024a 0x19e41ab88b71a02)) (q (w 0x213409689068263 0xf8c1f380ff025b 0x25c44b481ff03f6 0xc7428680210ee2) (w 0x186c4e089110faa 0x2d541be41379232 0x22dc16a8a4b027f 0x241c2698d010292))))) (q (q (q (q (w 0x17042e18c57109a 0x1d3c46e89c1026e 0x49421287370e86 0x23b4070886f091e) (w 0x247c4c180eb0c36 0x4de48c812b0066 0x143445b853d0095 0x4b42188741081a)) (q (w 0x8407f884d120e 0x57c60282ad01d2 0x14041d483a30426 0x157424787d5142a) (w 0x3430d89c11222 0x1dcc4b8896911ba 0xcc270813712aa 0x21bc0958983123e))) (q (q (w 0x23b407081251222 0x462025c91901d6 0x22dc1ab8a4b04c2 0x840938907081a) (w 0x126407482df0732 0x90c1238229001a 0x25c44b488a10992 0x1dec3b985470b9a)) (q (w 0x21bc24787d512aa 0x1364255861b0aba 0x22dc637808c8233 0x10340fe825f0052) (w 0x3a416f8021120e 0x22840bb815f000e 0x186c3ea85470a02 0x3284525400789b2)))) (q (q (q (w 0x13c45b835705aa 0x8a41cc8907024e 0x1ddc2e68243048e 0x126c24c80070d82) (w 0x341f383e5092e 0x1574437848f0faa 0x46439b84a90956 0x49c1e08374800f)) (q (w 0x241c12382290053 0x17042e185cd0016 0x1dbc38a850d0eee 0x1f5400389690ee2) (w 0xe425484ab0aba 0x21bc30d89c11112 0x91401440079222 0x17340058907048e))) (q (q (w 0x14343bb85c10b86 0x25c43b8876f0e2a 0x1f542b98033000e 0x12ac488855d084a) (w 0x270444480390952 0x4c2003c86f0c36 0x16dc32d80ed0e6e 0x21bc20c8007123e)) (q (w 0x23b4070812511ba 0x1e025891901d6 0x1fbc03385b7148d 0x2bda003c919000e) (w 0xd4442689070182 0x21bc46e80670bc6 0x1c26b88ed0aba 0xa607081251222)))))) (q (q (q (q (q (w 0x128c080810302c9 0x171c66a83a3001a 0x1c243708021116e 0x1ccc39b831d06ae) (w 0x144c2d485b10182 0x30e42188af7149e 0x123c3ea884d120e 0x135c476855d10de)) (q (w 0x3840928911000e 0x3382003c8dd0052 0x1c4934029846e 0xe639181d0800f) (w 0x9ba025c4d71371 0x9741f383e303f6 0x1db435585770af2 0x1a143aa825f0152))) (q (q (w 0x22742dd828b0fbe 0x10b402a84fb0f52 0x2bcc2a34067891a 0x184c481887f0302) (w 0x22a433788b0811b 0x282054c8b310b6 0x1892050c6590642 0x17d2060c56d00ee)) (q (w 0x107c42040e18c5a 0xb54090807b13a6 0x37203dc31d0832 0x278c5c340dd8ac2) (w 0x234a075c37b0be2 0x14f45cd40ed866e 0x19d45c280eb1576 0x2e92081c2d90832)))) (q (q (q (w 0x87c08841198b4a 0x446175838106fa 0x12092c2eb1915 0x1c941d68259095a) (w 0x1aac5e189550dce 0x135c0c086a10bda 0x23fa002c2550686 0xb0400240cd819a)) (q (w 0x54c088400588fa 0x13a405b8b850cea 0x2de20c81c10176 0x239c43d8bf111d1) (w 0x10640ca40bb9152 0x8b2095c4e70aca 0x10b4041412d84aa 0x33f2098c05511f2))) (q (q (w 0x1abc13a84a517d2 0x194c46d87d10126 0x7ec0fe83748127 0x1edc5f182fb0202) (w 0x1d942f686cb0df6 0x24c4e3890f180e 0xcd419883f3113e 0x2ebc218892312ba)) (q (w 0xd1c3e88905158a 0xd5c0458c67080e 0x236c1a888c90ca6 0x12bc50840938626) (w 0x11c1f58588826f 0x16f4491895d0666 0x319c049891d008f 0x319a049c8db06a2))))) (q (q (q (q (w 0x11e46d8351008e 0x187c3548599026d 0x78c491896312ba 0x2546118567037a) (w 0x137c48b80850c6e 0x1354023891d1652 0xd641ab8c670126 0x132c222404791b6)) (q (w 0x60c28080e7010e 0x24ac3aa872516be 0x22c48b8c3708b2 0x15cc59488c90ca6) (w 0xc5413a4093885a 0x12f45d780870d5e 0x2ca42168093010a 0x2a144fc88f919fa))) (q (q (w 0x183c310861f0c46 0xd1c3e88923006a 0x232432983570116 0x15cc02388db06a2) (w 0x26c425680bc810b 0x24a449584d70eca 0x2a144fc88f919fa 0xd4567898f0c46)) (q (w 0x2ebc48b84311246 0x21448e804d120a 0x23243298357008e 0x248a023c8db06a2) (w 0x2e2a023c0470caa 0x229a042c639170e 0x137c5e9408785d6 0xcc1b988ad0117)))) (q (q (q (w 0xc2a788b11166 0x6bc3228323186a 0x21c45488ab116e 0x1f1c07f40938832) (w 0x136c26e849f02fe 0xa14329870712aa 0x2294392872b0302 0x8942538b39111a)) (q (w 0x21d445388b9005e 0xeac41a88b113a2 0x22a41b988ad188e 0x191c322847b0a9e) (w 0x6bc0438093115e 0x1eb402a88ab116e 0x2b04453402f8832 0x12ea017c02f0832))) (q (q (w 0x22dc20c82e90926 0x2a2043c8a7005e 0x21c456802f13ae 0x22dc31e8373114e) (w 0x21c4e088a6810f 0x2c1c52b4087835e 0x1d7c18b86e7094a 0x4bc0c085470eaa)) (q (w 0x36426c888d07c2 0x2b4c4598033115e 0x105c452841b0186 0x131411285c113de) (w 0xdcc31e88b90caa 0xbc3d688a7116e 0x24e0438875035e 0x2c042e682290731))))))) (q (q (q (q (q (q (w 0x25c44b487b7099a 0x1c1c18b86e70eee 0x1d543af86c10eda 0x157c26c86130a8e) (w 0x20445740958ca6 0x1eb444683e1012a 0x49c0438875005e 0x894452863d06e6)) (q (w 0x16dc45985a9035e 0x195420c88a716c6 0x20645c8093116e 0x4ec04082df00c5) (w 0x22e432a835b17c2 0x229c0498087116e 0x216c01e88a88103 0x22c4017808710ea))) (q (q (w 0x17cc062402f8102 0x18dc32d80a2807b 0x4364408189de 0xc2405682bc810f) (w 0x9a411d823f03e6 0x9040a3800a8127 0x51404240a3883e 0x2a632a83570566)) (q (w 0x3c2038c14100e1 0x19545d040ad8962 0x19541d380bd8c3e 0x86c00840c38c3e) (w 0x199c4bb84af0962 0xc844eb835100ca 0xe52008c6590c42 0x344433c8b850282)))) (q (q (q (w 0xc8432c8351015e 0x18dc4f7820a80cb 0x9ba073c655154a 0x2492078c3e707c6) (w 0x84464412f804a 0x196420c8096826f 0x28605088de812f 0x185c0a1c2d719e9)) (q (w 0x47c04b4147800e 0x51c012814b8c2e 0xc3a0a3c0070492 0x41e27a8583020e) (w 0x53603a81470ad9 0xc320abc35f0049 0x920afc6591526 0x5360a681570f86))) (q (q (w 0x9427785b70081 0x1aa45934167829a 0x24e1ae809282df 0x325c16c849305e5) (w 0x51c04981bf02ae 0x19640b78167029a 0x55c09440938832 0x1c45c240938126)) (q (w 0x941af86910242 0x24c32c826906e2 0x4a404b80248253 0x1a049c0070126) (w 0x24e04981298c2e 0x2fa050c0a1000d 0x1e5433140bf843a 0x5842e08b8519e2))))) (q (q (q (q (w 0x186c01181210296 0x1c1af865d0126 0x48c1a241478142 0x9a405680068297) (w 0x83a056c1470126 0xaf411b81bf0166 0x14644ee8117001e 0x5361af865d04d2)) (q (w 0x8dc0df80b316d5 0x2d744e6800f0622 0x15c0a681230296 0x197430d82690832) (w 0x51c050835f00f6 0x3e04980ad0212 0xca41008037012d 0x25dc0b0841f00e2))) (q (q (w 0x2b400780230242 0x24c30d8269028e 0x3e050835f0cba 0x24c30d8161012d) (w 0x2841af800f145e 0x14c003400f800e 0x15e4eb8006806f 0x22038ca23000d)) (q (w 0x11ca004c36306c2 0x2c9203dc43118da 0x185c32f84190d52 0x1824083409380e2) (w 0xa0400440978cbe 0x944a68a51060a 0x24c4a380970cbe 0x24e430b811f022e)))) (q (q (q (w 0x942de80088127 0x45c4a38581060e 0x24c49c8617023e 0x235418d88788013) (w 0xc744b9889111ae 0xc3c1a38581004a 0x92408b800902be 0x251c49c858f023e)) (q (w 0x1c432f800f005e 0x742004c0530c2e 0xb040c089a903ee 0x234c43c847d034e) (w 0x2ec446b88d504aa 0x199c124831312e6 0x237c4488075023e 0x197c007802f11a2))) (q (q (w 0x29f4029861700aa 0x260388d070012 0x47a038c4a711a1 0x1c30b8009094a) (w 0x24e30c812a8013 0x23cc26c85610875 0x23dc4c188950126 0x341c544887d0012)) (q (w 0x3c01788f10c5e 0x3a4012409391c2 0xbbc19140938126 0x24c468409793b2) (w 0x31c1c986468127 0x2de420c82ef01be 0x235439c88d88143 0x129c222872b12aa)))))) (q (q (q (q (q (w 0x95444840ad885a 0x21fa059c62f00f6 0x2cc44b88ff01ba 0x11840a2872d17d6) (w 0x129c25e842d0192 0x21fc58280dc8167 0x2352063c89711fe 0x37625384470756)) (q (w 0x150425b809d1709 0x31c31780dd0776 0x2cc07b80f50c82 0x46c25380ad013e) (w 0x2de405089b70062 0x6f404b80510656 0x260c007802f0832 0x24029842d00aa))) (q (q (w 0x19641b883d5044a 0x42c25e8617183e 0x2760128093000e 0x14c00784a70495) (w 0x12f404e89d1000e 0x185c01282250216 0xd32049c093000e 0x49c0d686cd0e0a)) (q (w 0x4b43c78b8502c6 0x135437880410552 0x34c680807b0e76 0x260c17a862f10be) (w 0x15a400481c50a52 0x874007802f04aa 0x42c46988910126 0x5c423d810d004a)))) (q (q (q (w 0x15a430d85c50c86 0x196410e800f0dba 0x270400380930832 0x15a41db80930c36) (w 0x340443f40418832 0x335c46c409d90ae 0x18bc4af40a190f2 0x236446a887911a6)) (q (w 0x1a056c89104aa 0xbc09780ad0f02 0x2401b8983001e 0x2e422140ad8082) (w 0x186c20c811501f2 0x24c27380370082 0x9201bc0ad0aca 0x224201bc0370cba))) (q (q (w 0x1ba020c8dd00a6 0x4d2029c04113da 0x14c493865d06a2 0x10601b80090082) (w 0x12ea029c1510465 0x191a049c41905d2 0x19bc46740ad8832 0x10c405682ed10be)) (q (w 0x234c0ad88d911ae 0xdc00480070126 0x10c433740ad8c36 0x236446b885f119e) (w 0x29f2059c8d302b6 0x2cc1748cbb0432 0x2b424880370012 0x32ec00340ad800e))))) (q (q (q (q (w 0x2f7a05cc0ad0492 0x236446b80830ec6 0x2b402a8d070172 0x95401b8bb10012) (w 0x2b6007802f0082 0x2e61a385b90049 0x21e400382c10266 0x2420c88d911ae)) (q (w 0xbc0208255006e 0x1ba004c0ad001e 0x2600380090c2e 0x77c04c877507c1) (w 0x16e4062834706d2 0x106400386550066 0x15c0e2829f0012 0x18b4534400f91a6))) (q (q (w 0xe1406582a8806f 0xae404188450dd6 0xdc0d581a903ea 0xd1c44b84810586) (w 0x130c00385b9055e 0x18b412d84190982 0x240c00480210ca6 0x1062ab80330f82)) (q (w 0xf9c1d1838d0ed1 0xe140b286e9086a 0x137c31680cb019e 0x1be0d481ab0aae) (w 0x7ec44b84210705 0x1734157800d07c6 0x1dec4838c6112e2 0x1bac37689e70ede)))) (q (q (q (w 0x1f0400480210ca6 0x21fc02c88ff0066 0x1dbc20740ad9206 0x1bc1c2830b07ca) (w 0x2b415480cb019e 0x96c01b81ab0352 0x2401086530c5a 0x10942ab80330f82)) (q (w 0x164020890311fe 0xd1c44b82c310fe 0x219400385b9055e 0x106417480990c8a) (w 0xf201bc87f0c36 0xf600484190caa 0x3c471803711a5 0x3c02b88d2801f))) (q (q (w 0xde0048744801f 0x1b845668a2510bd 0x233c4698a4f0e6e 0x1032020c87911ae) (w 0x194c26c8969001a 0xa4400340578862 0x217c019805711aa 0x24010802f11b2)) (q (w 0x1e9c399876f097e 0x1cd4273803e80df 0x1064037826101de 0x217a01fc41919c6) (w 0x1be01f802f01a6 0x2d3408489db01dd 0xfc064806f0e6a 0x1be32a8006807f)))))))) (q (q (q (q (w 0x15a01fc03f025e 0x340439988d90ede 0x56242801480af 0x2b3440e403f807e) (w 0x50c037816c815b 0x2b439a81090c3a 0x4bc01782cf0646 0xfe056803f0c5e)) (q (w 0x1be01f865b0049 0x1064037878b11bd 0x336201fc03f0012 0x99c46c872b12aa) (w 0x235432a84a70f16 0x276446f88cf11a2 0x187401f80090832 0x233c2bd810e80df))) (q (q (w 0x338c32a878b0926 0x2420c806f11be 0xfe4698007007e 0x200a037c10f119d) (w 0x269c46b40cb8832 0x307c25288d1019f 0x187400380750aaa 0x106417287ff007e)) (q (w 0x37e0ed88dc81bb 0x1874074c419156d 0x3be16780df01ba 0x235207bc0df11a1) (w 0x194c46b88cf01c2 0x24010802f04b6 0x129c06e8bb301de 0xfc06f80f7085a)))) (q (q (q (w 0x1874652800281ef 0x37c01f80ef000e 0x37607b80dd0076 0x18b446a804b10f1) (w 0x37401f80b28097 0x3ec06580308167 0x56c04540cb8166 0x234446b88d911a6)) (q (w 0x32c06e8033007e 0x10640e788cf0a9e 0xd54660403f8166 0x25446c408b89ce) (w 0x1ed4448887911aa 0x49c04588d30862 0x17041b2800b1462 0x19541588b7b167a))) (w 0x2043218033000e 0x11dc30d80090042 0xfc20c8159129e 0x103)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979736741134340),(1,76473745668181519721201832),(2,91302018142396269925054511517020409111746872560918532),(3,2064633),(4,2039995),(5,13825851550),(6,958539),(7,77078208514926336440713271),(8,9408979014755729023163),(10,10201276503),(11,188421),(12,45943461186328566346170373),(14,302092432382468758940584132649),(15,1459212463790161989),(16,16711630906),(17,1148557009912447166),(18,2081017),(19,1148557008569901173),(20,100067035119783),(21,9408979015304142561449),(22,289711218490205076404858183753),(23,16711598134),(24,1376393),(25,16712024175),(26,9408979024653414047932),(27,626473226929705890195411828916),(28,1360506089663449971752399450350757889853145124),(29,1245321),(30,77078356174458872432951478),(31,16711680181),(32,9187514493732526678184),(33,5973393433),(34,1783467236833591300),(35,17114792127),(36,193138595433869481400909053956),(37,310369423511541622505521118308886706053170),(38,1148554260193796289),(39,12617969311018801094687),(40,76473782561669117317382332),(41,8597052036443175952544),(42,1736821),(43,38883813371730027891270934707235643417),(44,1148554809546645673),(45,1148554809949610153),(46,1826991),(47,38884584276626822695322594395591966770),(49,9334921797192333459616),(50,1148557008972554427),(51,21376825569979076728390018600641869112935826489369),(52,5132053813682385907437330148688034),(53,77078245430942385655374010),(54,1053967669210816618),(55,8634103163772229451928),(56,14228652125),(57,32039412254177979615526942),(58,1139547611298881765),(59,77078245480484181116403895),(60,5132066198221377703488047176655000),(61,2474746160557239895515883312136214),(62,125357211943029),(63,77078355922229252129628313),(64,631424684228144649690708107432),(65,126034870648902874477248562),(66,9408965483614338211998),(67,1301576578475638788),(70,579406716996611426325293842452),(71,77078356174458872432959671),(72,5132068673496144634068257721508018),(73,1139547609419489449),(74,149742021918412674655045550131077429051396),(75,616567892562543061213233184936),(76,1148554808472903833),(77,125356406120520),(78,1540323441738440744),(80,13135135748151217291317),(81,16040845503),(82,210472778704296257388619669508),(84,77078356057342739045867686),(86,1121523315103932569),(87,1148557009777860795),(88,9187546031027096690856),(90,76473782584188763714887861),(91,631424684338820619329498054809),(92,9335174032859883946047),(93,4746653354684885602107435973673019),(94,1148557008570122433),(95,75264155693710545249534121),(96,23295503729552125013992373182447371013291549032616),(97,1148557008570065089),(98,77078356178970718666277070),(99,4746648402320265415654540495700041),(102,1540356429101334628),(103,8486529200180725219413),(104,5132053802800503896307189111128216),(108,77078356174455571414950056),(109,4990042277183183181346280226226329),(112,20272816274000839660344484262882762802),(114,59319192923468624940341181406641422361),(115,1148557008704356545),(116,1121530461862428824),(117,9408947497803131060407),(118,15436611703),(120,32341532884479464037302276),(126,15435874399),(127,22972025808632253532823556),(129,77078208555468636745556121),(130,9408708769088319774873),(136,75264450683977092253876377),(137,15704342623),(140,5071218968805480072486282633478311),(141,579424853872701585646116733000),(142,11275067432),(146,9408961008055076003993),(148,2040053),(149,616567892562543072208349462696),(151,254),(152,126039667234713650770796594),(155,1523770),(156,9335174003719268597912),(158,12618608899690181984344),(159,58337681387913517202735264),(167,1297054836638056472),(173,1572959),(174,21011628610164082209719206468271596561605973319730),(180,9335174032858675683509),(198,103371570112102504422350935),(206,1139547609419489463),(222,819750800968704162),(224,1148554809949536449),(228,2474741206984026111010409336610866),(259,1612345298225913903),(266,459394102711345189),(270,1121523315103834265),(279,819747501359177781),(280,41377211416042006999028056217856843912),(284,6936791016167085154457),(294,131407344877791),(307,1531279404817883209),(313,1787965338231652356),(314,69786640229296209761233145427231391748),(317,5050929131560190543519668859478021),(319,93091014622876103306788884),(322,17282012711237931407257788833354653737),(334,7971749580360959210525575358914564),(339,51509674140279809521464314950674956292),(342,1148554809747972277),(343,631425893781167084622556176565),(345,9408708773487305867414),(349,130307833233565),(356,51846139104989868751728572549904400404),(383,5071211541165059883758896180281524),(385,103915862737067),(390,9335178535358522949788),(395,8376907545459164328669418095075332),(396,1360503365244417681711700206241317487173320708),(401,136904701681848),(402,68916593948261417912811602),(407,76473782525639220854014149),(412,631423173218462107189189836986),(417,302092432234854277254943891506),(420,1765453939111059511),(451,54504960150234700186573878032471498777),(459,126459138826326),(471,77078208587000981566947521),(476,136904567087273),(479,1035953272848670804),(485,1139516821147672730),(487,16644866153),(489,7140121262361167726481872198533144),(491,12080275508),(502,8377214591767582301127597789503528),(504,75264709168100249265930433),(507,12765696389844098981914),(518,20273079937898651359266528440657305625),(520,77078356178967970021286081),(522,579425458483194352747218976824),(524,2040055),(531,1148557008100139191),(533,1116992775226982457),(535,12544200349672429494291),(537,2474746155116852305785470048419865),(542,626469297330428751907319619737),(566,136904567169193),(576,125356406120534),(581,1044962121438879913),(592,74962403890190398388502692),(598,12544182333624451244061),(610,1148555360644743326),(636,302093036845369559055782527017),(659,13208364209916567019555),(675,1603340297994412073),(677,11437373172956055117849),(701,136904701681880),(719,70427050291549696926474400),(721,1148547113099509926),(730,9408979025753060262047),(732,77078356174465469771464894),(733,1053967669210669108),(758,130568490055422470280331314),(761,77078245480468785336369334),(808,160632553163089755926538081847064914255922),(822,14227759176),(824,1139548160517480629),(830,73753182900152593737613481),(831,13134563722822712467501),(844,463926292795531337),(848,128150638416193211930918962),(852,14228807843),(853,124826092412252981700476978),(855,127243944051482240049889330),(864,3416421),(865,129359564235807841105625138),(869,3514715),(871,3449175),(874,93694961032856553415655449),(878,864791196094103609),(883,3547445),(888,3547447),(889,3252537),(899,3383643),(900,3416411),(901,3219781),(907,20273120547284909150279138700817743892),(910,35969380511212844699951129),(913,126035018231867610875183154),(915,9408978994413018955946),(916,28412966877251568434323481),(924,1603340297994674249),(937,1612347497383649353),(946,1059713550219670280342870646837),(947,103669742742809814099181590),(950,3383659),(953,3481963),(957,3481969),(958,1121531562514981033),(961,2474741206983915426039618672861234),(965,77078245480484181116453050),(966,1139527816665972808),(967,93696104703966975753502742),(969,75566534713565092133683362),(970,1040435979809480854),(971,126459139391593),(972,31133566520768538924982345),(976,12765696389844770136090),(977,1139547611433074872),(979,1540295949653041174),(987,1558297153620107293),(993,140203505017022),(1007,35667259750293226786463794),(1021,28413151353713248679927833),(1025,1121531561441042585),(1034,1130506872912519316),(1040,227806659927695040259314450457),(1044,38884584246911426049195009281314144280),(1054,140203504623791),(1058,2474746160557571981953452359598130),(1060,292188912068190231887702704178),(1173,136354878750825),(1177,140203773485214),(1181,3383607),(1184,13208400240362920927270),(1186,42041906573285254058369789795790962868),(1194,3481957),(1196,3481959),(1198,139101912703165),(1201,76473782570673566584815779),(1202,1139548161054449867),(1204,13355992209000575574090),(1209,631425893781171587120121692328),(1215,3383639),(1225,102266796671027),(1229,9335174032859749425335),(1232,107900909315479171452280868),(1233,3800484193329906098249),(1234,3416405),(1238,2924885),(1239,1139544861915709633),(1242,125355600715849),(1243,15302197353),(1246,1121531562716307637),(1247,1531287650886656005),(1248,1121530463137570985),(1251,139104127590556),(1256,1121530463137374361),(1259,139103993241793),(1260,1121530463137865881),(1267,3416373),(1268,1121531561642565813),(1273,1121523315305275561),(1275,103366958029716727928602697),(1279,1148554810553467064),(1304,140204511314015),(1307,128658297356387),(1310,8744752092571600650424),(1313,109714519667070117016649778),(1321,9408960990460272615576),(1323,93091568025199964062130212),(1326,107900909315477521983488036),(1328,77078356160949170579398812),(1333,2007269),(1343,12618104422856315822102),(1346,2007140),(1347,7121298999747529646233),(1361,122606352302232),(1362,1148557008704118959),(1365,93696104730990772742447142),(1367,14227857492),(1370,609136019573626447385972768918),(1376,1121531561441239193),(1378,2031711),(1383,1139547059462348906),(1384,15906611389),(1386,20273079967612235170116556168683397170),(1387,9076843046387410550950),(1392,139103993397477),(1395,11363716797751741530117),(1397,136901613387830),(1400,1121524413205626980),(1402,35667259736771980396216361),(1407,103367511432038939215175702),(1408,93091568020694714965925929),(1411,1139548161054572605),(1417,5132068673491458683634241707089945),(1420,13208364209366677250121),(1428,136355147186275),(1433,103367511432038939215077443),(1455,2474746160557461287975462441091122),(1471,8375691108658105884822),(1474,16040845470),(1484,2474746160557239895515883312300082),(1495,16644489335),(1496,15436529783),(1501,16644882551),(1505,20273120547284909150279138700817891378),(1508,2031705),(1516,138553767395445),(1525,74357719610446450410176611),(1539,136354744139893),(1547,846821714639935195488879001655),(1551,1736793),(1553,9076838540038802890918),(1554,579410950118638065931195482165),(1562,1121531562514784409),(1565,15385134057108626227274),(1572,1022574140041529302769648230453),(1581,131407344877727),(1605,1148554810553598136),(1606,15436415081),(1631,13135135715159760879669),(1641,2474718921342497911164014764113961),(1649,1121531562649100457),(1656,14966964375),(1658,1121530463137497257),(1664,188022327271449),(1667,1736787)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2223706 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x10e00a804310c9 0x136405083170ea9 0x1ed44488af111b2 0x129446984bf0862) (w 0xcc00386550182 0xfc00480210832 0x196c03b408b8c36 0x14a400484190116)) (q (w 0x10401280810aca 0x15a411880be8083 0x1de16b803f0832 0x1da040ccf511ad) (w 0x235c01dc21d0076 0xf145cc40778082 0x56c03e84d70117 0x194c46a88d301da))) (q (q (w 0x233c40183b90086 0x24010841904ae 0x1dc020803b007e 0x224201dc03f1122) (w 0x1e2c0374041807e 0x27cc46f857b0caa 0xec00484190926 0x1364142406f800e)) (q (w 0x1c4578887911b2 0x19543c589b51a0e 0x233c040864513b2 0x14a4004841911be) (w 0x1bc16c8007183e 0x234401d81290082 0x2c446a406f8076 0x237c32a803711b2)))) (q (q (q (w 0x135c26f803f0c2e 0x3a203bc8dd11ae 0x185c01d807705ae 0x10ca03bc06f11ba) (w 0x217c253807701da 0x341c020825711a2 0x8401d806f0ca6 0x212446c40778012)) (q (w 0x233c06783c500ea 0x3b4322847d0a9e 0x235c30b84a711a6 0x15420c88dd11a2) (w 0x24010804104ae 0xb6401d806f1a0e 0x1d401e403b80ee 0x251201ec6190076))) (q (q (w 0x185c32a803712e6 0x237c01d803f0012 0x185c01d803f012e 0x16a40254037800e) (w 0x1e5c26285b511ae 0x195401b803d0be6 0x237c6838653000e 0xbc010841900aa)) (q (w 0xfc004803b1326 0x135c0c08038806f 0x1f421881a70582 0xf4469887911aa) (w 0xfc4c988dd1122 0x14a400480210ca6 0x235c01d802f0c5a 0x1c4b988d88073))))) (q (q (q (q (w 0x2354317843109f2 0xbc44888d310f2 0x194c01f803b1326 0x25c01c80090042) (w 0x186c01d803f0072 0x8201bc025006e 0x235201cc0090ca6 0x235c46880711346)) (q (w 0x185c4e88803186a 0x234c01b8419000e 0xbfc56b4041919e 0x122c02b88d509ce) (w 0x8420c856900b6 0x186c0ad80370012 0x1cec378878f0336 0x217c06984850f4e))) (q (q (w 0x1b7401788d30c5e 0xfc448803b0082 0xf458c88d4806f 0x16d42d4803711ae) (w 0x17cc39b84c512b2 0x237c46e86550f4e 0x34c31780090832 0x217c242803b005e)) (q (w 0x1fea01bc8d30082 0xbc01b88d1094e 0xfc0ad88d31122 0x233c020885f0076) (w 0x275c4e080b8806f 0x1cec37880070a96 0x340430d80370832 0xf64eb82ae8077)))) (q (q (q (w 0xba44e08c8b000e 0x224c01280370c36 0x46a01dc8610076 0xe406189b701b2) (w 0x239c3e18007006e 0x1b541558347034e 0x1e9c39d812f0de2 0x5443080d3058a)) (q (w 0x24010825b10f6 0x2b04017803b0c5e 0x2c1a00ac0370832 0x4bc2528a570caa) (w 0x1d543af83170dce 0xb1c2a384d90302 0xc8c43d88e50136 0xdc21887b91382))) (q (q (w 0xee00480211126 0x1e401d808f0049 0x1e344cd803310c2 0x106400389d71582) (w 0x5416a84bf0c36 0x3f200ac8e3006e 0x47408980e7003a 0xee01b8039097a)) (q (w 0x23fc43280ab0119 0x219c27c8856807f 0x309401f862f0e52 0x70401d403f853e) (w 0x8412d8037097a 0x124c0ce403b8012 0xdc00a8007005e 0x54c2cf8ab48083)))))) (q (q (q (q (q (w 0x214678805d0152 0x8c20f80410206 0x2bac1ab899b084e 0x195401b8419005e) (w 0x135c38b4041800e 0x3d447388e5013e 0x4440f685690efa 0x2e1467881530702)) (q (w 0x1064011867b083e 0x129c33680550072 0x24010825b0caa 0x18bc60f82eb024a) (w 0x1c30b803711c6 0x12e020801511c2 0x81c4a080730939 0xa943b186cb075a))) (q (q (w 0x1b0c18c8bc301ae 0x129c26b807b0e46 0x2ea02bc3430c5e 0x15c4728059016e) (w 0x1ee402a803911ce 0x10412d829f0cda 0x153c60f80090042 0xd1c47184bf024a)) (q (w 0x12c1ad84c5080e 0x1c32a80370c2e 0x46a02bc01511c2 0x15a407380d900d6) (w 0xd6c262805707e2 0x1064092854f0096 0xdc30b80390012 0xa7c00a80070caa)))) (q (q (q (w 0x27a4449404b8082 0x238c24984bf1626 0x195401b86170832 0x10400a88e1000e) (w 0x56012804b10c2 0x164001808f1761 0x10fc30b8037004a 0x2c4c20a4041800e)) (q (w 0xe4004822f1052 0x1c30b843f00aa 0x354024404b805e 0x2aac599804f15ce) (w 0x25fc1f686e70552 0x84392872f1276 0x15e02a80150012 0xfb4555804f0091))) (q (q (w 0x2bfa024c93b12fe 0x52407a80c90ece 0xe84024874909a6 0x1114220842f013e) (w 0x8420a8057137e 0x540188489094e 0x264c01c802f00be 0x10fc02a842d0012)) (q (w 0x2212018c03705d6 0xb0443f88830392 0x101c1a3804b0062 0x104062803b0b72) (w 0x23c017899300be 0x1640018c8d0066 0x10b401c80090832 0xdc30b843f00aa))))) (q (q (q (q (w 0x109400380250caa 0x15b41d74003802a 0x1c30b843f0832 0xc60018025006e) (w 0x23c51b899302b9 0x15421680390012 0x129c01b8007087e 0xee01280150912)) (q (w 0x154216803902b9 0x5424484a7087e 0x1b243db83d28083 0x269400087070e96) (w 0x99c26e80d50e4a 0x4f45998aff009e 0x10b421f80090042 0xe5c00a8489094e))) (q (q (w 0x53c27180868003 0x134c1d0890b0202 0x99c21784ad0f42 0x2694384874d0882) (w 0x2401087330d9e 0x10fc02a842d0072 0x12600a8489094e 0xbc15981e100fd)) (q (w 0x12457f80010192 0x95c020839704f6 0x122430b80090042 0x38c20c82e90f46) (w 0x1c04980150926 0x226a000c43f006e 0x444b88990f32 0xc401d81c1097a)))) (q (q (q (w 0x109401284a7006e 0x412000c003002a 0x2a4042856d03c2 0xd5c4cd842701d2) (w 0x10fc20c8bb105aa 0x1c32a80370c2e 0x601280030002 0x242c21886130819)) (q (w 0x3f444d890110d2 0x10c01c80090042 0xbc0618a370132 0xdc00389d7011e) (w 0xb43c14003825e 0xc0078557097e 0xcc51b802f1326 0x1c4eb80c3011e))) (q (q (w 0x2409780990086 0xe00a80370072 0xefc003861900e9 0x1ccc041872311ee) (w 0x307c55789f70c56 0x5401c8d0711e2 0x8412b88f500aa 0x400188950012)) (q (w 0x1c06180248003 0x19542084003806e 0x8c29e80a8801f 0xdc4cd835701ce) (w 0x4fc1c0402d8832 0x21642dd840c8063 0x1c3201dc89707ae 0x1c1c37383f7053a))))))) (q (q (q (q (q (q (w 0x1840808865070e 0x25431787550ebe 0x305c06684f90a8e 0x843898733013a) (w 0x109401780390012 0x54021822f0032 0x12665f88fe8083 0xc4c13e81c70429)) (q (w 0x1e3c121834706fe 0x1dec37885cd0daa 0x340406987370e76 0x13e4435404b8c5e) (w 0x18bc025885710ce 0x10436089e70092 0x109401780370072 0x3c2020c22f002a))) (q (q (w 0x1b9c0cf85771602 0x1d543af80e50eda 0x2340248181014e 0x219447f887f1206) (w 0x179c2ee8431086e 0x8411780190082 0xbc4db80390012 0x10c01d80430066)) (q (w 0x3c25e82bb1546 0x14a401c802101ce 0x186c4e084191582 0x264c01780030002) (w 0xdc00389d70012 0xb40974019804a 0x401b82d5000e 0x1cca00cc0190077)))) (q (q (q (w 0x1b401d818d1876 0x12045ec89d70066 0xe400c85d3001a 0x106401b8ac10006) (w 0xb5401680068007 0x2e12006c0370002 0xdc011803102a6 0x23dc66988f08033)) (q (w 0x8e44a88f310fa 0x5c13a83ab1219 0x18bc03d86af1786 0x2fac01184a7018e) (w 0x8420c80510626 0x264c01780550072 0x12f46838c1f0012 0x3408c83470256))) (q (q (w 0xd6c262841b0146 0x544ff84930032 0x4a44e08aa50006 0xdc00080e70caa) (w 0x464262841b0b46 0x27fc249801906b6 0x3409489c10006 0xdc00080e7154a)) (q (w 0x308c26240178caa 0x16dc3e185b50232 0x2704001841909de 0x4073800d0252) (w 0x216200cc655006e 0xc4c01f889900ce 0x6401980510046 0xafc17583250c5e))))) (q (q (q (q (w 0x4ac25e89b7002e 0x8407386551a0e 0x270400180150072 0xbc0008129006e) (w 0x1c004800d1326 0x294c0974001804a 0x2052001c001006e 0x10f4031867101e6)) (q (w 0x26f40b4833108da 0xdc00082df0832 0x8e2004c003000e 0x364186815500a6) (w 0xc16f861d0caa 0xcc420c89bd0012 0x9401b8001000e 0xdc156803d0007))) (q (q (w 0x2601280070002 0x34430280b50ce1 0xdc16f861d0272 0x40018009015a) (w 0x420c8ce3000e 0xe49180018012 0x243a003c0011791 0x241447588f91346)) (q (w 0x449540098002 0x560008570801b 0x245a00bc001121d 0x42b740198002) (w 0x8e000886c8043 0x23e2012c001113d 0x4482402d8002 0xce00088ea805f)))) (q (q (q (w 0x247201bc0011169 0x43e840398002 0xf600088868077 0x2eea01fc001159d) (w 0x45d740418002 0x12600088da8087 0x2ca2025c001079d 0x4026404f8002)) (q (w 0x14600084a0809b 0x2b1201ac0010069 0x460340538002 0x166000842a80af) (w 0x11a02dc0010261 0x2bc53040018002 0x1762538266808f 0x28f202fc6550b69))) (q (q (w 0x1884007406195a2 0x6e00d80a4801f 0x36a031c5ef01d5 0x187c034406785a6) (w 0x1ae1ab808480d3 0x15a036c3cb0005 0x242013c003004e 0x1be12989930642)) (q (w 0x4c2ca841707dd 0xa40de85870b1a 0x5ac35489628027 0x1c045402980d2) (w 0x1040298033005e 0x8a038c0550032 0xcd401a40738586 0xc03ac61f138e)))))) (q (q (q (q (q (w 0x2203bc12f0092 0xe40268019094e 0x95400b802d0fbe 0x12c0198037004a) (w 0x26024804300ee 0x12f400382a314fd 0x6407f80e705fa 0x19fc280875302f6)) (q (w 0xea41d18733026e 0xc8437c875512b2 0x1a845af87230626 0x193c01a86af0d56) (w 0x275c01f8621009e 0x5c02b80490012 0xdc01282550076 0x10c03b804b0066))) (q (q (w 0x4bc001802f0862 0xdc03980248013 0xa84518827480e7 0x1d8c29786af0002) (w 0xe402d85ab09be 0x25744b283ff0672 0x2a1405e80350626 0x18b42ab80e1002e)) (q (w 0xdc01282550076 0x12242168655004e 0x3c01684a70066 0x194c00180090092) (w 0x139c33e4001826e 0x5c02587de80ef 0xcc01b802504aa 0x159c197807680f3)))) (q (q (q (w 0xe403c8a6b09ce 0x195402c804d0086 0x24024800f005a 0x11c1908a86801f) (w 0x3c00c800106a2 0x240398049057e 0xb22000c12f0006 0x1bcc139808901aa)) (q (w 0x14043db804502f6 0x1b7c36583bd0cfe 0x194427c807b0eaa 0x4dc12b8c490eca) (w 0x4bc01a83130642 0x1574218864f0076 0x6c400a85428013 0x1ce2007c5a30b6e))) (q (q (w 0x16a00ac05d135a 0x6401b8bb104aa 0x11e5218578808b 0x2c20d800f0f25) (w 0x16dc277806500be 0x1240738aa50caa 0x6d4054400f8c6e 0x13602482d1084e)) (q (w 0xc0c2c583fb12b9 0x18415b8b7f06fa 0x24cc4d78cf10276 0x18e433c841f107a) (w 0xd5c03184270caa 0x134126804905a2 0x195431c83570cf2 0x2a02cc049084e))))) (q (q (q (q (w 0x13bc02f80131846 0x39c55286550b6e 0x1ba005c6370092 0x12432a899306a2) (w 0x860108ae08027 0x18e4035867918b6 0x16e024865506ae 0x22007c00f025d)) (q (w 0x1ec1d4862101a6 0x15c12a8b5f005a 0x9421880150c9e 0xe4027812f0056) (w 0x12c0038033001e 0x14c00b802f0092 0x1640974007806e 0xb2003c0070013))) (q (q (w 0x12401989d70d32 0x5c0038019005e 0x188c1988034801f 0x17dc39340158092) (w 0xc4c17b8035026e 0xa9c33f801b04fe 0x1b9c0fc83ad0a4e 0x1d8c1e483c712aa)) (q (w 0x17b40238b5f0dd6 0xb402288450d42 0x135c01d804900aa 0x193c21880190b56) (w 0x5401282550002 0x1c2c00f401b806e 0x4dc15389690692 0xf241e386eb0ee6)))) (q (q (q (w 0x1a845af843f0022 0x15c4228ad50e46 0x9400082550036 0x4bc218864f002a) (w 0xdc00780390b56 0x34017803b0092 0x5c003801909ae 0x137c03840078012)) (q (w 0xce432980190072 0xfec1ff813700ee 0x164009895d0642 0x2f403a8015006a) (w 0x1c30f812f0186 0x13402040078092 0x1e0038043025e 0x4dc16382571041))) (q (q (w 0xb40328023094e 0x275c3e180671a0e 0x107c003803d107a 0x195431c83570cf2) (w 0x4da004c049084e 0x1ac624814100da 0x14043aa802f0862 0x6040048039009e)) (q (w 0x109c00a8057004a 0x26dc00b812f0caa 0x26003803d0092 0x33c4273879500d1) (w 0x19e420f800700b6 0x109c32a863906ae 0x187c01a895d07fe 0x4bc006c049017a)))))))) (q (q (q (q (w 0x5409740098012 0xe2004c009001f 0x954003803d15ea 0x5c0128009006e) (w 0x4dc32980048023 0x19400c802f00a6 0x129c21680110016 0xec0248017025e)) (q (w 0x1c01e8009006e 0x160168055004a 0x4602483210069 0x139c31b802900a1) (w 0x744ae801907fe 0xf4327803500ea 0x2401b8255000e 0x195430f8055004a))) (q (q (w 0x10b40028049017a 0x82009c02d025e 0x4bc00980390016 0x160048007000a) (w 0x6042a383131341 0xfc00b8035026e 0x4bc06180270022 0xf401280050c42)) (q (w 0x2400380490002 0x26dc38e4001801e 0x94003803d002e 0x29742a340058002) (w 0x12401a803f0626 0xf40c085df0b9e 0x4bc31080070002 0x5c003803d058e)))) (q (q (w 0x16002802d004a 0xd5c03581530061 0x1954552804305a6 0x8c0038049025e) (w 0x2002c001000a 0x10a002c0050082 0x4bc0028001001a 0x3001e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h45 h48 h54 h56 h60 h64 h100 h107 h112 h120
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u109 := (R u45 Z2276 45)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u56 (R u48 Z3272 48) 56) 64)
  have u62 := (R u64 (R u56 (R u48 Z3278 48) 56) 64)
  have u32 := (R u64 (R u56 (R u48 Z3284 48) 56) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223706 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3959 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,(R u70 Z1950 70),(R u121 Z2939 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4041,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1293,Z2227,Z3263⟩,⟨⟨(R u45 Z596 45),(R Z4126 u107 107),(R u45 Z596 45),(R u45 Z596 45)⟩,Z1456,(R Z2563 u54 54),Z3602⟩,⟨Z860,(R Z1638 u128 128),Z2730,Z3835⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3982,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1099 70),(R u48 Z2016 48),(R u121 Z2978 121)⟩,⟨⟨Z424,(R Z4061 u62 62),Z424,Z424⟩,Z1327,(R u45 Z2301 45),Z3376⟩,⟨⟨(R u70 Z677 70),(R Z4161 u63 63),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1511,Z2590,Z3670⟩,⟨Z902,Z1695,(R Z2802 u120 120),Z3903⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4002,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1156 71),Z2138,Z3098⟩,⟨⟨Z468,(R Z4080 u107 107),Z468,Z468⟩,Z1377,(R u48 (R u45 Z2384 45) 48),Z3441⟩,⟨(R u71 Z727 71),Z1531,Z2639,Z3737⟩,⟨Z949,Z1751,Z2849,(R Z3919 u107 107)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4020 u100 100),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u121 Z1246 121),Z2164,Z3192⟩,⟨⟨(R Z526 u107 107),(R Z4102 u100 100),(R Z526 u107 107),(R Z526 u107 107)⟩,Z1415,(R u57 Z2502 57),Z3564⟩,⟨(R u1 Z804 1),Z1575,Z2663,Z3784⟩,⟨Z984,(R u45 Z1857 45),(R u57 Z2923 57),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3967,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1045,(R u7 Z1971 7),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z370 1),(R Z4046 u62 62),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1298,(R u48 Z2234 48),Z3320⟩,⟨⟨(R (R Z628 u69 69) u109 109),(R (R Z4131 u63 63) u107 107),(R (R Z628 u69 69) u109 109),(R (R Z628 u69 69) u109 109)⟩,Z1476,(R Z2567 u54 54),Z3629⟩,⟨Z876,(R u1 Z1647 1),Z2750,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3986,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1113 7),Z2064,(R u121 Z2982 121)⟩,⟨⟨Z434,(R Z4065 u100 100),Z434,Z434⟩,Z1345,(R u48 (R u45 Z2331 45) 48),Z3385⟩,⟨(R u7 Z691 7),Z1516,Z2594,Z3710⟩,⟨Z913,Z1705,Z2806,Z3907⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4006,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1184 u32 32),Z2143,Z3102⟩,⟨⟨Z474,(R Z4087 u60 60),Z474,Z474⟩,(R (R Z1400 u32 32) u60 60),(R u64 (R u48 Z2438 48) 64),Z3472⟩,⟨Z739,Z1545,Z2644,Z3758⟩,⟨Z954,Z1763,(R Z2857 u120 120),Z3927⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4026,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 Z1255 121),Z2168,(R Z3207 u128 128)⟩,⟨⟨Z551,(R Z4108 u100 100),Z551,Z551⟩,Z1419,(R u121 Z2519 121),Z3572⟩,⟨(R u65 Z824 65),Z1581,Z2682,Z3791⟩,⟨Z992,(R Z1875 u5 5),(R u57 Z2927 57),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3973 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,(R u71 Z1991 71),(R u57 Z2954 57)⟩,⟨⟨(R u65 Z399 65),(R Z4050 u32 32),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1312,Z2265,Z3331⟩,⟨⟨(R u6 Z653 6),(R Z4151 u62 62),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1480,Z2573,Z3652⟩,⟨Z886,(R u65 Z1673 65),Z2785,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3990 u32 32),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1142 71),(R u57 (R u45 Z2076 45) 57),(R u121 Z3026 121)⟩,⟨⟨Z451,Z4071,Z451,Z451⟩,Z1353,Z2374,Z3417⟩,⟨(R u7 Z703 7),Z1520,Z2618,Z3716⟩,⟨Z928,Z1724,(R u56 Z2812 56),Z3911⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4012 u62 62),(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1213 u120 120),Z2148,(R u57 Z3123 57)⟩,⟨⟨Z481,(R Z4091 u32 32),Z481,Z481⟩,Z1406,(R u64 (R u48 Z2451 48) 64),Z3509⟩,⟨Z768,Z1564,(R u56 Z2648 56),Z3762⟩,⟨Z973,(R (R Z1797 u100 100) u107 107),(R u57 Z2915 57),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4031 u63 63),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1261 121),Z2192,Z3254⟩,⟨⟨Z560,(R Z4113 u107 107),Z560,Z560⟩,Z1423,(R u121 Z2528 121),Z3579⟩,⟨(R u65 Z832 65),Z1615,(R (R Z2699 u100 100) u120 120),Z3805⟩,⟨Z1000,(R (R Z1902 u69 69) u109 109),(R u121 Z2931 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3978 u63 63),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1091 70),(R u71 Z2000 71),(R u121 Z2974 121)⟩,⟨⟨(R u65 Z409 65),Z4056,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1319,(R u45 Z2281 45),Z3341⟩,⟨⟨(R u70 Z670 70),(R Z4156 u62 62),(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1505 u32 32) u62 62),Z2583,Z3658⟩,⟨Z896,(R u65 Z1681 65),Z2796,Z3898⟩⟩,⟨⟨⟨Z161,Z3994,Z161,Z161⟩,(R u71 Z1150 71),(R u121 Z2098 121),(R u121 Z3038 121)⟩,⟨⟨Z459,(R Z4076 u63 63),Z459,Z459⟩,Z1372,(R (R Z2379 u109 109) u112 112),Z3434⟩,⟨(R u71 Z720 71),Z1526,Z2625,Z3722⟩,⟨Z939,(R Z1742 u100 100),Z2844,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4016,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1226 57),Z2155,(R u121 Z3138 121)⟩,⟨⟨Z495,(R Z4097 u32 32),Z495,Z495⟩,Z1411,(R u57 Z2493 57),Z3515⟩,⟨(R Z789 u112 112),Z1569,(R u56 Z2654 56),Z3778⟩,⟨Z977,Z1823,(R u57 Z2919 57),(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4035 u32 32),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1289,Z2196,(R Z3259 u128 128)⟩,⟨⟨Z577,(R Z4120 u60 60),Z577,Z577⟩,Z1434,Z2537,Z3593⟩,⟨Z849,Z1634,(R Z2722 u54 54),Z3828⟩,⟨Z1004,(R u70 Z1938 70),(R u121 Z2935 121),(R Z3955 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3960 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1035,(R u70 Z1951 70),(R u121 Z2940 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4042,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1295,(R u48 Z2228 48),Z3317⟩,⟨⟨(R u45 Z599 45),(R Z4127 u107 107),(R u45 Z599 45),(R u45 Z599 45)⟩,Z1459,(R Z2564 u54 54),Z3603⟩,⟨Z863,(R Z1639 u128 128),Z2733,Z3837⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3983,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1100 70),(R u56 Z2023 56),(R u121 Z2979 121)⟩,⟨⟨Z425,(R Z4062 u63 63),Z425,Z425⟩,Z1328,(R u45 Z2302 45),Z3378⟩,⟨⟨(R u70 Z679 70),(R (R Z4165 u60 60) u62 62),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1512,Z2591,Z3682⟩,⟨Z903,Z1696,(R Z2803 u120 120),Z3904⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4003,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1163,Z2139,(R Z3099 u128 128)⟩,⟨⟨Z469,Z4083,Z469,Z469⟩,Z1378,(R u48 (R u45 Z2386 45) 48),Z3463⟩,⟨(R u71 Z729 71),Z1532,Z2641,Z3738⟩,⟨Z950,Z1752,Z2850,(R Z3920 u107 107)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4021,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1249 121),Z2165,Z3204⟩,⟨⟨Z527,(R (R Z4103 u100 100) u107 107),Z527,Z527⟩,Z1416,(R u57 Z2503 57),Z3568⟩,⟨(R u1 Z808 1),Z1576,(R u56 Z2666 56),Z3786⟩,⟨Z986,(R u45 Z1860 45),(R u57 Z2924 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3968,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1048,(R u7 Z1974 7),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z373 1),(R Z4047 u63 63),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1300,(R u48 Z2236 48),Z3321⟩,⟨⟨(R (R Z631 u69 69) u109 109),Z4147,(R (R Z631 u69 69) u109 109),(R (R Z631 u69 69) u109 109)⟩,Z1477,Z2568,Z3633⟩,⟨Z878,(R u1 Z1653 1),Z2751,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3987,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1116 7),(R u57 Z2067 57),(R u57 Z3013 57)⟩,⟨⟨Z437,Z4066,Z437,Z437⟩,Z1346,(R u48 (R u45 Z2333 45) 48),Z3386⟩,⟨(R u7 Z694 7),Z1517,Z2607,Z3712⟩,⟨Z916,Z1707,(R u56 Z2807 56),Z3908⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4009 u60 60),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1194,Z2144,(R Z3104 u128 128)⟩,⟨⟨Z477,(R Z4088 u62 62),Z477,Z477⟩,Z1402,(R u64 (R u48 Z2441 48) 64),Z3477⟩,⟨(R u48 Z746 48),Z1546,Z2645,Z3759⟩,⟨Z957,Z1772,(R u64 (R u56 Z2868 56) 64),Z3928⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4027,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1257 121),Z2169,(R Z3208 u128 128)⟩,⟨⟨Z552,(R (R Z4110 u60 60) u100 100),Z552,Z552⟩,Z1420,(R u121 Z2522 121),Z3574⟩,⟨(R u65 Z826 65),Z1584,Z2688,Z3792⟩,⟨Z993,Z1881,(R u57 Z2928 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3974 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1063 6),(R u71 Z1993 71),(R u57 Z2955 57)⟩,⟨⟨(R u65 Z402 65),(R Z4051 u100 100),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1316,(R (R (R Z2271 u100 100) u107 107) u112 112),Z3335⟩,⟨⟨(R u70 Z661 70),(R Z4152 u63 63),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,Z2579,Z3653⟩,⟨Z889,(R u65 Z1675 65),Z2786,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3991 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1144 71),(R u57 Z2078 57),(R u121 Z3027 121)⟩,⟨⟨Z453,Z4072,Z453,Z453⟩,Z1369,(R (R Z2376 u109 109) u112 112),Z3422⟩,⟨Z709,Z1522,Z2619,Z3718⟩,⟨Z931,Z1727,(R u56 Z2813 56),Z3912⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4013 u63 63),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1216,Z2150,(R u57 (R u45 Z3124 45) 57)⟩,⟨⟨Z484,(R (R Z4092 u32 32) u107 107),Z484,Z484⟩,Z1407,(R u48 Z2457 48),Z3510⟩,⟨Z771,Z1565,Z2650,Z3763⟩,⟨Z974,Z1800,(R u57 Z2916 57),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4032,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1263,Z2193,Z3255⟩,⟨⟨Z566,Z4116,Z566,Z566⟩,Z1426,(R u121 Z2529 121),Z3583⟩,⟨(R u65 Z835 65),Z1616,Z2700,Z3806⟩,⟨Z1001,Z1905,(R u121 Z2932 121),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3979,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1093 70),(R u71 Z2002 71),(R u121 Z2975 121)⟩,⟨⟨(R u65 Z411 65),Z4057,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1320,(R u45 Z2285 45),Z3372⟩,⟨⟨(R u70 Z673 70),(R Z4157 u63 63),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1508,Z2586,Z3660⟩,⟨Z898,(R u65 Z1684 65),Z2797,Z3899⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3995 u107 107),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u71 Z1152 71),(R u121 Z2100 121),(R u121 Z3040 121)⟩,⟨⟨Z460,(R Z4077 u32 32),Z460,Z460⟩,Z1373,(R Z2380 u109 109),Z3436⟩,⟨(R u71 Z721 71),Z1528,Z2626,Z3724⟩,⟨Z942,Z1746,Z2845,(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4017,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1229 57),Z2156,(R u121 Z3142 121)⟩,⟨⟨Z506,(R (R Z4099 u32 32) u60 60),Z506,Z506⟩,Z1412,(R u57 Z2496 57),Z3546⟩,⟨Z792,Z1570,Z2657,Z3780⟩,⟨Z978,Z1824,(R u57 Z2920 57),(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4036 u100 100),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1290,Z2223,(R Z3260 u128 128)⟩,⟨⟨Z579,(R Z4121 u62 62),Z579,Z579⟩,Z1450,Z2541,Z3596⟩,⟨Z854,(R Z1635 u128 128),Z2727,Z3829⟩,⟨Z1013,(R u70 Z1940 70),(R u121 Z2936 121),(R Z3956 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3965,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1037,Z1952,(R u121 Z2941 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4043,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1296,(R u48 Z2230 48),Z3318⟩,⟨⟨(R Z601 u5 5),(R (R Z4129 u60 60) u107 107),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1465,Z2565,Z3609⟩,⟨Z873,Z1640,Z2747,Z3839⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3984,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1102 70),(R u56 (R u48 Z2028 48) 56),(R u121 Z2980 121)⟩,⟨⟨Z431,Z4063,Z431,Z431⟩,Z1330,Z2329,Z3382⟩,⟨⟨Z682,(R (R Z4166 u60 60) u63 63),Z682,Z682⟩,Z1513,Z2592,Z3707⟩,⟨Z905,Z1701,Z2804,Z3905⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4004,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u56 Z1170 56),Z2140,(R Z3100 u128 128)⟩,⟨⟨Z472,Z4084,Z472,Z472⟩,Z1383,(R u48 Z2389 48),Z3467⟩,⟨(R u71 Z730 71),Z1533,Z2642,Z3739⟩,⟨Z951,Z1754,(R Z2855 u120 120),Z3925⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4022 u107 107),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1251 121),Z2166,(R Z3205 u128 128)⟩,⟨⟨Z529,(R Z4106 u100 100),Z529,Z529⟩,Z1417,(R u57 Z2506 57),Z3569⟩,⟨Z814,Z1578,Z2675,Z3787⟩,⟨Z989,(R u45 Z1866 45),(R u57 Z2925 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3969,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1051 u69 69),(R u7 Z1976 7),(R u121 Z2945 121)⟩,⟨⟨Z391,Z4048,Z391,Z391⟩,Z1301,Z2238,Z3323⟩,⟨⟨Z633,Z4148,Z633,Z633⟩,Z1478,Z2570,Z3644⟩,⟨Z880,Z1661,Z2752,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3988,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1127 7),(R u57 (R u45 Z2070 45) 57),(R u57 Z3014 57)⟩,⟨⟨Z440,(R Z4067 u107 107),Z440,Z440⟩,Z1348,(R u48 Z2342 48),Z3390⟩,⟨(R u7 Z695 7),Z1518,Z2615,Z3713⟩,⟨Z921,Z1710,(R u56 Z2809 56),Z3909⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4010 u60 60),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1200,Z2145,Z3105⟩,⟨⟨Z478,(R Z4089 u63 63),Z478,Z478⟩,Z1403,(R u64 (R u48 Z2449 48) 64),Z3501⟩,⟨(R u48 Z752 48),(R (R Z1558 u32 32) u63 63),Z2646,Z3760⟩,⟨Z968,Z1784,(R u56 (R Z2882 u54 54) 56),Z3929⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4029 u60 60),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1258 121),Z2190,Z3209⟩,⟨⟨Z553,(R (R Z4111 u62 62) u100 100),Z553,Z553⟩,Z1421,(R u121 Z2523 121),Z3577⟩,⟨(R u65 Z828 65),Z1586,(R (R Z2696 u100 100) u120 120),Z3801⟩,⟨Z996,Z1890,(R u57 Z2929 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3976 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1069 6),(R u71 Z1997 71),(R u57 Z2956 57)⟩,⟨⟨(R u65 Z403 65),Z4052,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1317,(R (R (R Z2274 u100 100) u107 107) u112 112),Z3337⟩,⟨⟨(R u70 Z667 70),Z4153,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1486,Z2580,Z3654⟩,⟨Z892,(R u65 Z1676 65),Z2787,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3992 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1146 71),(R u57 (R u45 Z2081 45) 57),(R u121 Z3029 121)⟩,⟨⟨Z454,(R Z4074 u60 60),Z454,Z454⟩,Z1370,(R (R Z2377 u109 109) u112 112),Z3432⟩,⟨(R u71 Z714 71),Z1523,Z2621,Z3719⟩,⟨Z933,Z1736,Z2818,(R Z3913 u32 32)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4014 u63 63),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1220 57),Z2152,(R u121 Z3132 121)⟩,⟨⟨Z490,(R Z4095 u32 32),Z490,Z490⟩,Z1408,Z2488,Z3512⟩,⟨Z777,Z1566,Z2651,Z3775⟩,⟨Z975,Z1820,(R u57 Z2917 57),(R Z3935 u62 62)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4033,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1269,Z2194,Z3257⟩,⟨⟨Z574,Z4117,Z574,Z574⟩,Z1428,(R u121 Z2531 121),Z3589⟩,⟨Z840,Z1619,Z2712,Z3823⟩,⟨Z1002,(R u6 Z1912 6),(R u121 Z2933 121),(R Z3953 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3980,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1095 70),(R u71 Z2003 71),(R u121 Z2976 121)⟩,⟨⟨Z417,Z4058,Z417,Z417⟩,Z1321,(R u45 Z2297 45),Z3373⟩,⟨⟨(R u70 Z674 70),(R Z4159 u60 60),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1509,Z2588,Z3661⟩,⟨Z899,Z1687,(R Z2800 u120 120),Z3900⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3996 u107 107),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u71 Z1153 71),(R (R Z2112 u107 107) u109 109),Z3086⟩,⟨⟨Z463,(R Z4078 u100 100),Z463,Z463⟩,Z1374,Z2382,Z3437⟩,⟨(R u71 Z723 71),Z1529,Z2627,Z3733⟩,⟨Z945,Z1748,Z2846,Z3917⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4018,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1234 57),Z2158,(R u121 Z3144 121)⟩,⟨⟨(R Z522 u107 107),(R (R Z4100 u32 32) u62 62),(R Z522 u107 107),(R Z522 u107 107)⟩,Z1413,(R u57 Z2497 57),Z3547⟩,⟨(R u1 Z795 1),Z1571,(R u56 Z2659 56),Z3782⟩,⟨Z979,Z1825,(R u57 Z2921 57),Z3939⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4037,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1291,(R u48 Z2224 48),(R Z3261 u128 128)⟩,⟨⟨Z580,(R Z4122 u63 63),Z580,Z580⟩,Z1451,Z2561,Z3598⟩,⟨Z856,(R Z1636 u128 128),Z2728,Z3830⟩,⟨Z1019,(R u70 Z1941 70),(R u121 Z2937 121),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3966,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1043,Z1958,(R u121 Z2942 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4045 u60 60),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1297,Z2232,Z3319⟩,⟨⟨Z612,(R (R Z4130 u62 62) u107 107),Z612,Z612⟩,Z1475,(R Z2566 u54 54),Z3620⟩,⟨Z875,(R u1 Z1644 1),Z2748,Z3840⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3985,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1103 70),(R (R (R Z2062 u100 100) u112 112) u120 120),(R u121 Z2981 121)⟩,⟨⟨Z433,(R Z4064 u32 32),Z433,Z433⟩,Z1344,(R u48 (R u45 Z2330 45) 48),Z3384⟩,⟨⟨Z686,(R (R Z4167 u62 62) u63 63),Z686,Z686⟩,Z1514,Z2593,Z3708⟩,⟨Z907,Z1704,(R Z2805 u120 120),Z3906⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4005,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u56 Z1176 56),Z2141,(R Z3101 u128 128)⟩,⟨⟨Z473,Z4085,Z473,Z473⟩,Z1389,(R (R (R Z2430 u107 107) u109 109) u112 112),Z3469⟩,⟨(R u71 Z732 71),Z1534,Z2643,Z3756⟩,⟨Z952,Z1760,(R Z2856 u120 120),Z3926⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4025,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 Z1252 121),Z2167,(R Z3206 u128 128)⟩,⟨⟨Z550,(R Z4107 u100 100),Z550,Z550⟩,Z1418,(R u121 Z2516 121),Z3570⟩,⟨(R u65 Z821 65),Z1579,Z2677,Z3789⟩,⟨Z990,(R u45 Z1869 45),(R u57 Z2926 57),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3970,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1053 u69 69),Z1979,Z2946⟩,⟨⟨(R u65 Z396 65),Z4049,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1303,(R u48 Z2241 48),Z3328⟩,⟨⟨(R u6 Z650 6),(R Z4150 u60 60),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1479,Z2571,Z3645⟩,⟨Z882,(R u65 Z1670 65),Z2784,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3989 u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1139 71),(R u57 Z2074 57),(R u57 Z3015 57)⟩,⟨⟨Z446,Z4070,Z446,Z446⟩,Z1350,Z2372,Z3407⟩,⟨(R u7 Z701 7),Z1519,Z2616,Z3715⟩,⟨Z926,Z1715,(R u56 Z2810 56),Z3910⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4011 u62 62),(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1212 u120 120),Z2147,(R u57 (R u45 Z3122 45) 57)⟩,⟨⟨Z480,(R (R Z4090 u32 32) u100 100),Z480,Z480⟩,Z1405,(R u48 Z2450 48),Z3508⟩,⟨(R Z760 u32 32),Z1561,Z2647,Z3761⟩,⟨Z972,(R (R Z1794 u100 100) u107 107),(R u57 Z2914 57),Z3930⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4030 u62 62),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1260 121),Z2191,(R Z3210 u128 128)⟩,⟨⟨Z557,(R (R Z4112 u63 63) u100 100),Z557,Z557⟩,Z1422,(R u121 Z2525 121),Z3578⟩,⟨(R u65 Z830 65),Z1614,(R (R Z2698 u100 100) u120 120),Z3803⟩,⟨Z998,(R (R Z1900 u69 69) u109 109),(R u121 Z2930 121),Z3950⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3977 u63 63),Z35,Z35⟩,(R u70 Z1089 70),(R u71 Z1999 71),(R u121 Z2973 121)⟩,⟨⟨(R u65 Z405 65),(R Z4053 u107 107),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1318,(R u45 Z2278 45),Z3339⟩,⟨⟨(R u70 Z668 70),(R Z4155 u60 60),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1487,Z2581,Z3656⟩,⟨Z894,(R u65 Z1679 65),Z2788,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3993,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1148 71),(R u57 (R u45 Z2083 45) 57),(R u121 Z3036 121)⟩,⟨⟨Z457,(R Z4075 u62 62),Z457,Z457⟩,Z1371,(R (R Z2378 u109 109) u112 112),Z3433⟩,⟨(R u71 Z717 71),Z1525,Z2624,Z3721⟩,⟨Z935,(R Z1741 u100 100),Z2843,(R Z3914 u32 32)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4015,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1223 57),Z2154,(R u121 Z3136 121)⟩,⟨⟨Z493,(R Z4096 u32 32),Z493,Z493⟩,Z1410,(R u57 Z2490 57),Z3514⟩,⟨(R Z787 u112 112),Z1567,(R u56 Z2653 56),Z3776⟩,⟨Z976,Z1822,(R u57 Z2918 57),(R Z3936 u62 62)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4034,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1280,Z2195,(R Z3258 u128 128)⟩,⟨⟨Z575,Z4118,Z575,Z575⟩,Z1430,(R u121 Z2532 121),Z3591⟩,⟨Z845,Z1621,(R Z2721 u54 54),Z3827⟩,⟨Z1003,(R u6 Z1914 6),(R u121 Z2934 121),(R Z3954 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3981,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1097 70),(R u71 Z2004 71),(R u121 Z2977 121)⟩,⟨⟨Z421,(R Z4060 u60 60),Z421,Z421⟩,Z1322,(R u45 Z2299 45),Z3375⟩,⟨⟨(R u70 Z676 70),(R Z4160 u62 62),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1510,Z2589,Z3663⟩,⟨Z900,Z1693,(R Z2801 u120 120),Z3902⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4001,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1155 71),Z2117,Z3092⟩,⟨⟨Z466,Z4079,Z466,Z466⟩,Z1375,(R u48 (R u45 Z2383 45) 48),Z3439⟩,⟨(R u71 Z726 71),Z1530,Z2630,Z3735⟩,⟨Z947,Z1749,Z2847,Z3918⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4019 u32 32),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1235 57),Z2161,(R u121 Z3149 121)⟩,⟨⟨(R Z525 u107 107),(R (R Z4101 u32 32) u63 63),(R Z525 u107 107),(R Z525 u107 107)⟩,Z1414,(R u57 Z2499 57),Z3563⟩,⟨(R u1 Z798 1),Z1573,(R u56 Z2660 56),Z3783⟩,⟨Z981,Z1852,(R u57 Z2922 57),Z3942⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4038 u107 107),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1292,Z2225,(R Z3262 u128 128)⟩,⟨⟨(R u45 Z590 45),(R Z4125 u107 107),(R u45 Z590 45),(R u45 Z590 45)⟩,Z1455,(R Z2562 u54 54),Z3601⟩,⟨Z858,(R Z1637 u128 128),Z2729,Z3833⟩,⟨Z1022,(R u70 Z1949 70),(R u121 Z2938 121),Z3958⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
