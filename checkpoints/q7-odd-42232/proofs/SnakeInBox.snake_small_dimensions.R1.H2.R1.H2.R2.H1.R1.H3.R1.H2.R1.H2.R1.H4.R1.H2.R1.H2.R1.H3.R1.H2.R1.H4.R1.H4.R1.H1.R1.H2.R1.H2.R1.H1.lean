import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s1866862 : Store4 := (node (node (node (node (node (lf 286739) (lf 31339638497305) (lf 9298167940976811344028) (lf 3441009)) (node (lf 1220629) (lf 106115691405495) (lf 1630363545496281130) (lf 102265856147496)) (node (lf 10805829783) (lf 1663051) (lf 1153058409375531192) (lf 119860189937736)) (node (lf 4094009381) (lf 999917878962077846) (lf 3522857) (lf 4094009381))) (node (node (lf 1220741) (lf 136902151184553) (lf 122610245099727) (lf 3383707)) (node (lf 47830836387863) (lf 106115691389089) (lf 110016382146554406048989228) (lf 116560312827956)) (node (lf 7084274890716363292816) (lf 14832738507) (lf 1720444884026638398) (lf 119861129461846)) (node (lf 12819243183) (lf 119311441764505) (lf 3408193) (lf 12819243183))) (node (node (lf 368657) (lf 68723570860077) (lf 141302345490649) (lf 1106022)) (node (lf 101715094462613) (lf 55531042054213) (lf 1974385) (lf 119858981978166)) (node (lf 99517413499043) (lf 8781650092566125297862) (lf 3416479) (lf 15033221216)) (node (lf 91882494582086001678942224) (lf 52232909840411) (lf 3490125) (lf 91882494582086001678942224))) (node (node (lf 1695903) (lf 139100905971885) (lf 62129454243913) (lf 100065759117336)) (node (lf 4093878299) (lf 118211393167559) (lf 991287) (lf 136351925076026)) (node (lf 128105521160359) (lf 1531274456747122708) (lf 3260687) (lf 138554169589866)) (node (lf 846777897163456660) (lf 68725987057741) (lf 3473761) (lf 846777897163456660)))) (node (node (node (lf 1204359) (lf 101717107974297) (lf 69825498701915) (lf 3252619)) (node (lf 29139004497941) (lf 864796144299327662) (lf 68727060930667) (lf 117659019165736)) (node (lf 12819095707) (lf 12175256455500821782594) (lf 1925339) (lf 128656283091016)) (node (lf 11611234469) (lf 48934106603593) (lf 3178801) (lf 11611234469))) (node (node (lf 188423) (lf 1531963) (lf 1008928926708908190) (lf 13422362629)) (node (lf 118209782161559) (lf 9445602264933595545760) (lf 1135039063399415980) (lf 12080414772)) (node (lf 11208532131) (lf 15906480325) (lf 141304224686273) (lf 128657222615126)) (node (lf 12819226791) (lf 136903762043033) (lf 3547567) (lf 12819226791))) (node (node (lf 1679517) (lf 68723839311925) (lf 8302034753247350751392) (lf 1106046)) (node (lf 7969822190145161576584) (lf 97926681115943859833552900) (lf 13577312605488242360368) (lf 128655075131446)) (node (lf 810742502202318980) (lf 62128917192783) (lf 3547567) (lf 835684)) (node (lf 132504104607913) (lf 14967087323) (lf 3391829) (lf 132504104607913))) (node (node (lf 270353) (lf 1564735) (lf 62129454227497) (lf 116558433779736)) (node (lf 10805813403) (lf 1646665) (lf 843863) (lf 116561118134336)) (node (lf 8560118009301034123400) (lf 121510599237829) (lf 3277079) (lf 138555109113976)) (node (lf 104465954168982) (lf 121510733455565) (lf 3391845) (lf 104465954168982)))) (node (node (node (lf 1597587) (lf 101717107875993) (lf 69825364451415) (lf 3375485)) (node (lf 83418980732527781374738436) (lf 1581121) (lf 68726792478797) (lf 11275124776)) (node (lf 1318945) (lf 5167996997) (lf 208915598770268) (lf 117661971955796)) (node (lf 15906218149) (lf 53332287332425) (lf 3473717) (lf 15906218149))) (node (node (lf 1630343) (lf 1414163272302936090) (lf 53332689952801) (lf 1089638)) (node (lf 7895918115861830975622) (lf 13356277955) (lf 69826572574823) (lf 136351522422836)) (node (lf 1351717) (lf 6375989323) (lf 141303419248833) (lf 14362329174)) (node (lf 35737416622121) (lf 119311307448473) (lf 3408201) (lf 35737416622121))) (node (node (lf 385041) (lf 106115557187765) (lf 1603340847951945796) (lf 14227767313)) (node (lf 50029859676187) (lf 918844288368394372) (lf 132507057856721) (lf 105565599039546)) (node (lf 100617059360931) (lf 101553310987325458780586000) (lf 3195149) (lf 16912449636)) (node (lf 1387141674337476644) (lf 53332555817045) (lf 3539285) (lf 1387141674337476644))) (node (node (lf 1319057) (lf 35738356211759) (lf 136905372803241) (lf 10201366552)) (node (lf 14832378013) (lf 128106595147973) (lf 141303956185305) (lf 12885721152)) (node (lf 58827831861283) (lf 118761551593620) (lf 3522841) (lf 58827831861283)) (node (lf 1515577) (lf 139103322218709) (lf 3539301) (lf 1515577)))) (node (node (node (lf 172037) (lf 106115288703129) (lf 123710025195735) (lf 3473789)) (node (lf 6641530511650192507012) (lf 11806208974138999439392) (lf 68727060930637) (lf 100067638165556)) (node (lf 53330676293661) (lf 7315628109) (lf 17249050845) (lf 14227914836)) (node (lf 7449485359) (lf 53332287234073) (lf 3391803) (lf 7449485359))) (node (node (lf 6198790635083801870468) (lf 35738222026797) (lf 12986944728738600452128) (lf 12080021511)) (node (lf 84628054252196339615170568) (lf 55530236715075) (lf 69826572574767) (lf 105565330604086)) (node (lf 55528894308389) (lf 14966989007) (lf 3187075) (lf 131956025983066)) (node (lf 62125695672361) (lf 136903761928345) (lf 3539273) (lf 62125695672361))) (node (node (lf 1302663) (lf 106115557138589) (lf 1908841) (lf 1032209)) (node (lf 10404224882845128286226) (lf 1630279) (lf 9445818464107209818288) (lf 123157785346106)) (node (lf 89464347826474012186542088) (lf 8855378520966094717072) (lf 3326221) (lf 16643981414)) (node (lf 11363464596172608667668) (lf 51133398294557) (lf 3318163) (lf 11363464596172608667668))) (node (node (lf 1812111379) (lf 69823350956063) (lf 131957033337000) (lf 138548666662936)) (node (lf 6375612447) (lf 128107668906181) (lf 140754200363192) (lf 138551351017536)) (node (lf 3288703019) (lf 122610110881943) (lf 3309861) (lf 3288703019)) (node (lf 35737953558569) (lf 139103053717709) (lf 3342701) (lf 35737953558569))))) (node (node (node (node (lf 548883) (lf 35737953443865) (lf 9298167940976811278492) (lf 3457393)) (node (lf 46730922074131) (lf 106115691372719) (lf 1071986469458493610) (lf 105564391079976)) (node (lf 12819112095) (lf 58829979623499) (lf 2072811) (lf 123158724870216)) (node (lf 7315234853) (lf 122060220711062) (lf 3162411) (lf 7315234853))) (node (node (lf 1351813) (lf 136902151184537) (lf 122610245099679) (lf 3408255)) (node (lf 84023517546408279781031942) (lf 106115557105825) (lf 139104396091597) (lf 117659824472116)) (node (lf 8264866511433774596240) (lf 14027432133) (lf 141304224751857) (lf 123159664394326)) (node (lf 16040468655) (lf 136904298930391) (lf 3440961) (lf 16040468655))) (node (node (lf 630801) (lf 68723570860061) (lf 123709890961569) (lf 16643981319)) (node (lf 119307280507029) (lf 55531042086981) (lf 62129856946257) (lf 123157516910646)) (node (lf 99517413531813) (lf 1712209) (lf 3449251) (lf 131956428636256)) (node (lf 106114751783081) (lf 1558297154291458122) (lf 3178833) (lf 106114751783081))) (node (node (lf 1695919) (lf 139100905971869) (lf 62129454243881) (lf 102264782405656)) (node (lf 6241361947) (lf 118211393151171) (lf 1040487) (lf 138550948364346)) (node (lf 128104447402121) (lf 1531272257522401300) (lf 3227925) (lf 15704506474)) (node (lf 1499191) (lf 68725987057693) (lf 3490145) (lf 1499191)))) (node (node (node (lf 1335431) (lf 136901614297269) (lf 53332690034719) (lf 3449251)) (node (lf 46731190542357) (lf 864796144299327646) (lf 68726792478821) (lf 119858042454056)) (node (lf 12819095703) (lf 12175328513094859710530) (lf 1925307) (lf 131954818023496)) (node (lf 11879686309) (lf 48934106603545) (lf 3211569) (lf 11879686309))) (node (node (lf 1122439) (lf 1414164371881812010) (lf 1008928926440472734) (lf 14630469637)) (node (lf 118209782145171) (lf 9445602264933327044768) (lf 1135039063399170220) (lf 12080431156)) (node (lf 11476967587) (lf 8707854109071898132676) (lf 141303956250849) (lf 131955757547606)) (node (lf 16040452263) (lf 123709622493385) (lf 3178821) (lf 16040452263))) (node (node (lf 1679533) (lf 68723839311917) (lf 9445746397716005126304) (lf 12080021521)) (node (lf 7969822190145161560200) (lf 117111478853827) (lf 13577312604388730732592) (lf 136351656640566)) (node (lf 56628540153895) (lf 53331750395977) (lf 3383707) (lf 15704342628)) (node (lf 8855234388183685070992) (lf 14967070875) (lf 3424597) (lf 8855234388183685070992))) (node (node (lf 401425) (lf 35738356244535) (lf 57731139051561) (lf 117657945423896)) (node (lf 10537361557) (lf 99135754527523827993837576) (lf 843831) (lf 117660629778496)) (node (lf 8560118009301034107016) (lf 119311307415701) (lf 3408153) (lf 16644030584)) (node (lf 101167352037526) (lf 139103053766869) (lf 3424613) (lf 101167352037526)))) (node (node (node (lf 1597603) (lf 136901614297257) (lf 52232909938719) (lf 3391869)) (node (lf 117110136283283) (lf 11806208975238779568176) (lf 68727060930661) (lf 128654135607336)) (node (lf 35736342749209) (lf 6241755211) (lf 208915598770236) (lf 119860995244116)) (node (lf 15906349229) (lf 53332287332377) (lf 3506485) (lf 15906349229))) (node (node (lf 40134926082057) (lf 855787295844155546) (lf 53332555735073) (lf 16644087928)) (node (lf 7896026205551422750854) (lf 13624713411) (lf 62129856897103) (lf 138550545711156)) (node (lf 55528088969251) (lf 6375989319) (lf 1157563659344150720) (lf 123159932829786)) (node (lf 62125695688745) (lf 136903762026649) (lf 3424585) (lf 62125695688745))) (node (node (lf 647185) (lf 103916399665325) (lf 1603340847951945764) (lf 835601)) (node (lf 50031738724379) (lf 954873085387358340) (lf 132507057856689) (lf 109963645616186)) (node (lf 783718705347707014) (lf 132506252353741) (lf 3244301) (lf 1032292)) (node (lf 1387141674337476628) (lf 68725987057755) (lf 3359067) (lf 1387141674337476628))) (node (node (lf 1450129) (lf 35738356211743) (lf 136904835670185) (lf 10201382936)) (node (lf 12684861589) (lf 128107668906183) (lf 141303956185273) (lf 12885737536)) (node (lf 10994520702001000833058) (lf 120960574849172) (lf 3162395) (lf 10994520702001000833058)) (node (lf 35737953558581) (lf 123709890928797) (lf 3359083) (lf 35737953558581)))) (node (node (node (lf 303109) (lf 136902151184565) (lf 123710025195727) (lf 3506557)) (node (lf 7822122132367603810436) (lf 106115691421873) (lf 68727060930605) (lf 102266661453876)) (node (lf 53330676293657) (lf 100344827939109294114947140) (lf 16980484285) (lf 131955623329876)) (node (lf 4228243499) (lf 123709622509781) (lf 3522875) (lf 4228243499))) (node (node (lf 7379382255801213173892) (lf 35738222026781) (lf 12986944728738332016672) (lf 12214255623)) (node (lf 84628054252200188107210760) (lf 46734412128323) (lf 69826438324327) (lf 109963377180726)) (node (lf 55528894341157) (lf 16040730831) (lf 3195139) (lf 138553095848026)) (node (lf 62126769446957) (lf 8265118743802991411352) (lf 3162443) (lf 62126769446957))) (node (node (lf 1433735) (lf 139101174472885) (lf 62129454243941) (lf 1187966)) (node (lf 10404368998033204142098) (lf 47834058006599) (lf 9445818463007429755056) (lf 12483067962)) (node (lf 89464347826477860678582280) (lf 8855446076609906966672) (lf 3162383) (lf 16912449638)) (node (lf 103366442524836) (lf 53332555767885) (lf 3375457) (lf 103366442524836))) (node (node (lf 10134659219) (lf 69823216705591) (lf 1117024664621220008) (lf 10201579544)) (node (lf 6375596055) (lf 128106595131529) (lf 140754200232120) (lf 12885934144)) (node (lf 3020251173) (lf 122060287959238) (lf 3408169) (lf 3020251173)) (node (lf 35737953558553) (lf 139103053717661) (lf 3285391) (lf 35737953558553))))) (node (node (node (node (lf 548899) (lf 106115288719541) (lf 1826911) (lf 3482023)) (node (lf 46731190509587) (lf 106115691372703) (lf 1941613) (lf 109962437656616)) (node (lf 14966595743) (lf 58829979639883) (lf 2072795) (lf 13422592072)) (node (lf 7315365933) (lf 1777753) (lf 3195179) (lf 7315365933))) (node (node (lf 1613957) (lf 136901614182553) (lf 1008928926708973774) (lf 3539327)) (node (lf 100615985504407) (lf 7121298999747529801888) (lf 139104396091565) (lf 119858847760436)) (node (lf 8265006124671624773776) (lf 14832771277) (lf 141304224751841) (lf 14362116182)) (node (lf 11745452199) (lf 123709622509721) (lf 3473729) (lf 11745452199))) (node (node (lf 9887797121271134814212) (lf 35738221977645) (lf 141302345474209) (lf 16644104312)) (node (lf 119307817394325) (lf 97926090784102505085681668) (lf 13577312605488510992464) (lf 12214632502)) (node (lf 774711505958748292) (lf 53331750412365) (lf 3482023) (lf 138553498501216)) (node (lf 132504104607919) (lf 1558297154291458074) (lf 3211601) (lf 132504104607919))) (node (node (lf 927837191354318982) (lf 9298023808194401632412) (lf 57731273269289) (lf 105563317338136)) (node (lf 4093911069) (lf 927851487757353094) (lf 1040471) (lf 12483280954)) (node (lf 128104984289445) (lf 1531274456545656852) (lf 3277077) (lf 138554572243056)) (node (lf 105015777091735) (lf 68725718556749) (lf 3514795) (lf 105015777091735)))) (node (node (node (lf 1597575) (lf 106115288719529) (lf 69825498701911) (lf 3187075)) (node (lf 46732801155093) (lf 864796144299262110) (lf 59930565189709) (lf 123156577386536)) (node (lf 14966579351) (lf 1053955576194228418) (lf 1794235) (lf 138551887888456)) (node (lf 12685025453) (lf 53332287348809) (lf 3391797) (lf 12685025453))) (node (node (lf 1237127) (lf 1414164371881811994) (lf 1004422578034032798) (lf 819205)) (node (lf 118209782210711) (lf 9445602263833815416992) (lf 62129856929895) (lf 128654940913716)) (node (lf 11476983971) (lf 5436465227) (lf 141303956250817) (lf 136353804124246)) (node (lf 16040583343) (lf 136904298930389) (lf 3227973) (lf 16040583343))) (node (node (lf 918828892453732484) (lf 68723570810925) (lf 9445746396616225063072) (lf 12214255633)) (node (lf 1269787) (lf 117111747289283) (lf 132507192074417) (lf 138550679928886)) (node (lf 100616656707747) (lf 62128917192781) (lf 3227913) (lf 16107044964)) (node (lf 8855301943827497320592) (lf 999920078253801626) (lf 3473749) (lf 8855301943827497320592))) (node (node (lf 663569) (lf 35738356244511) (lf 62129453998121) (lf 119856968712216)) (node (lf 10805813397) (lf 99135754527527676485877768) (lf 712759) (lf 119859653066816)) (node (lf 58827831877675) (lf 120960776315076) (lf 3424537) (lf 16912466044)) (node (lf 855785096552431766) (lf 121510733455517) (lf 3457381) (lf 855785096552431766)))) (node (node (node (lf 873787397950718084) (lf 136901614297241) (lf 69825364451407) (lf 3416479)) (node (lf 117110136316053) (lf 11806208975238779568160) (lf 62129722662989) (lf 131952670539816)) (node (lf 53328528793625) (lf 5436448837) (lf 208915598639164) (lf 123159530176596)) (node (lf 3288719403) (lf 66526426865737) (lf 3522869) (lf 3288719403))) (node (node (lf 79790579942186610048679940) (lf 1548349) (lf 12986944728738600517712) (lf 1032197)) (node (lf 1253401) (lf 111063963566275) (lf 62129856897071) (lf 12080627764)) (node (lf 55528894275619) (lf 7449862223) (lf 1157563658807279808) (lf 14630551642)) (node (lf 62126769446959) (lf 136904298930377) (lf 3457353) (lf 62126769446959))) (node (node (lf 385055) (lf 103916399665309) (lf 1603338648727093284) (lf 1187942)) (node (lf 50031738740763) (lf 954875284410613892) (lf 132506789224625) (lf 116560715481146)) (node (lf 1384489) (lf 132506252353737) (lf 3260685) (lf 15704342630)) (node (lf 1387139475112755220) (lf 53332555816989) (lf 3391835) (lf 1387139475112755220))) (node (node (lf 1712273) (lf 69823350956087) (lf 136355549880520) (lf 128653061865496)) (node (lf 14832345237) (lf 128106595147913) (lf 136904835801273) (lf 128655746220096)) (node (lf 10994736874783114616866) (lf 990910679573102740) (lf 3490077) (lf 10994736874783114616866)) (node (lf 31339772813353) (lf 139103322218701) (lf 3391851) (lf 31339772813353)))) (node (node (node (lf 565253) (lf 136901614280873) (lf 123710025162959) (lf 3539325)) (node (lf 7822230220957683957892) (lf 106115691421857) (lf 68726792429645) (lf 105565196386356)) (node (lf 123708011454623) (lf 14027432139) (lf 141304224522429) (lf 138552693194836)) (node (lf 4228243495) (lf 119311441764553) (lf 3350935) (lf 4228243495))) (node (node (lf 7379454313395251101828) (lf 68723839311931) (lf 12986944727638820388896) (lf 13422362631)) (node (lf 84628054252200188107194376) (lf 55531042021443) (lf 131957436268750) (lf 116560447045686)) (node (lf 88255274378863047984037892) (lf 14966972615) (lf 3219847) (lf 14630764634)) (node (lf 62126769446953) (lf 52233044189259) (lf 3195211) (lf 62126769446953))) (node (node (lf 1695879) (lf 139101174472877) (lf 57731273498697) (lf 92369177608216)) (node (lf 837756402579759250) (lf 56630687899719) (lf 1040505) (lf 12483084346)) (node (lf 89464347826477860678565896) (lf 1744981) (lf 3211535) (lf 1032294)) (node (lf 103366442524820) (lf 68725987057749) (lf 3408225) (lf 103366442524820))) (node (node (lf 10403094675) (lf 69823216705583) (lf 1925227) (lf 98967321215016)) (node (lf 86441664369572614550798358) (lf 7969930299079227113608) (lf 136904768684216) (lf 116561655005256)) (node (lf 7315234859) (lf 122060287959190) (lf 3424553) (lf 7315234859)) (node (lf 35737953542185) (lf 9298167940976811344076) (lf 3375473) (lf 35737953542185))))) (node (node (node (node (lf 9518817198302440767492) (lf 101717107974313) (lf 53332690034775) (lf 3506545)) (node (lf 46732801122323) (lf 105015911309487) (lf 62129722712165) (lf 116559507521576)) (node (lf 10671579287) (lf 58829979607107) (lf 2072763) (lf 13422608456)) (node (lf 11879686315) (lf 53332287348821) (lf 3309867) (lf 11879686315))) (node (node (lf 73735) (lf 7084382990303170461848) (lf 1008928926708973726) (lf 12885426181)) (node (lf 118208171548823) (lf 9445602264933595545776) (lf 1135039063399416012) (lf 123157382692916)) (node (lf 2885984291) (lf 14832738501) (lf 141304224751809) (lf 14362132566)) (node (lf 12819226795) (lf 136903762043081) (lf 3522881) (lf 12819226795))) (node (node (lf 1417373) (lf 35738221977629) (lf 9445746397716005191888) (lf 1032199)) (node (lf 7969822186296669536392) (lf 97926681079912863791333380) (lf 13577312605488510992432) (lf 12214648886)) (node (lf 810742502000967812) (lf 53331750412361) (lf 3514795) (lf 15033417824)) (node (lf 132504104607917) (lf 12765570287955624935450) (lf 3375445) (lf 132504104607917))) (node (node (lf 139273) (lf 9298010295745849426076) (lf 62129454227529) (lf 109961363914776)) (node (lf 85837127663781805736280084) (lf 963880284776317062) (lf 1040439) (lf 109964048269376)) (node (lf 6789194545579406164104) (lf 12544200349672429617172) (lf 3211543) (lf 16107159664)) (node (lf 104465954168998) (lf 123709890978005) (lf 3375461) (lf 104465954168998)))) (node (node (node (lf 1335443) (lf 136902151184567) (lf 69825498701855) (lf 3219847)) (node (lf 46732801187861) (lf 860289795624386718) (lf 59930565189677) (lf 11275108392)) (node (lf 14966841503) (lf 5436448843) (lf 2072701) (lf 13422805064)) (node (lf 12684992677) (lf 53332287348761) (lf 3424565) (lf 12684992677))) (node (node (lf 1368199) (lf 11584834534455803985946) (lf 1843297) (lf 835589)) (node (lf 6715326495144419672198) (lf 5033730115) (lf 69826572574827) (lf 131953475846196)) (node (lf 93469629776035) (lf 5302214727) (lf 141303956119745) (lf 138552827412566)) (node (lf 1450033) (lf 136903762026697) (lf 3342661) (lf 1450033))) (node (node (lf 253969) (lf 68723570810909) (lf 59930162274341) (lf 13422362641)) (node (lf 32437673631771) (lf 117111747322053) (lf 141303419347177) (lf 12214845494)) (node (lf 100617059377319) (lf 62128917192777) (lf 3178765) (lf 16643981412)) (node (lf 1482805) (lf 1810525) (lf 3490133) (lf 1482805))) (node (node (lf 1187977) (lf 69823350956091) (lf 136905372803273) (lf 123155503644696)) (node (lf 12684894365) (lf 99135754527527676485861384) (lf 2039929) (lf 123158187999296)) (node (lf 58827831894059) (lf 120960776315028) (lf 3490073) (lf 58827831894059)) (node (lf 104465886920854) (lf 123709890928845) (lf 3506533) (lf 104465886920854)))) (node (node (node (lf 73733) (lf 106115288703145) (lf 69825364451359) (lf 3441021)) (node (lf 117110136348821) (lf 11806208975238511067168) (lf 62129722662957) (lf 11275321384)) (node (lf 35736342732825) (lf 6241755205) (lf 1711436585126035516) (lf 14227898452)) (node (lf 4228259887) (lf 48933972287513) (lf 3359035) (lf 4228259887))) (node (node (lf 110512261243017) (lf 35738222026805) (lf 12986944728738600517664) (lf 1089662)) (node (lf 84628054252200188107210772) (lf 1613893) (lf 69826572574799) (lf 102266795671606)) (node (lf 55528357437477) (lf 14027448523) (lf 3162371) (lf 14630568026)) (node (lf 35737416605737) (lf 136904298930329) (lf 3490121) (lf 35737416605737))) (node (node (lf 9961593105864873607174) (lf 106115557138605) (lf 13134568226422339960868) (lf 16643981329)) (node (lf 50031738707987) (lf 954875284611965060) (lf 9445818464107210014896) (lf 117660227125306)) (node (lf 89464347826477860678582308) (lf 8265082710607389065360) (lf 3293453) (lf 16107044966)) (node (lf 1387141674136010772) (lf 68725718605909) (lf 3440987) (lf 1387141674136010772))) (node (node (lf 1543675923) (lf 69823350956079) (lf 136355549880488) (lf 131951596797976)) (node (lf 14832607389) (lf 128107132035269) (lf 140754200363224) (lf 131954281152576)) (node (lf 1053937981860438178) (lf 1761367) (lf 3408159) (lf 1053937981860438178)) (node (lf 31339772813337) (lf 139103322218653) (lf 3457387) (lf 31339772813337)))) (node (node (node (lf 1122437) (lf 136901614280857) (lf 123710025162911) (lf 3359103)) (node (lf 1237015) (lf 141300197744829) (lf 68726792429613) (lf 109963242962996)) (node (lf 123708011454621) (lf 13758980293) (lf 1153060608667254972) (lf 14228111444)) (node (lf 11879702699) (lf 136903762043093) (lf 3375425) (lf 11879702699))) (node (node (lf 237585) (lf 68723570860085) (lf 141302345490653) (lf 835591)) (node (lf 88520954929301) (lf 55530505183301) (lf 131957436268718) (lf 117659958689846)) (node (lf 99517145063587) (lf 16040845519) (lf 3227907) (lf 15033204832)) (node (lf 91880723694654925561987088) (lf 52233044189211) (lf 3342667) (lf 91880723694654925561987088))) (node (node (lf 1433759) (lf 139101174472861) (lf 57731273498665) (lf 98966247473176)) (node (lf 981871590655615122) (lf 118210990497987) (lf 991335) (lf 131953878499386)) (node (lf 128104447402149) (lf 1531274456747122756) (lf 3244303) (lf 131957099724906)) (node (lf 101167217803412) (lf 53332555767837) (lf 3440993) (lf 101167217803412))) (node (node (lf 10403111059) (lf 69823216705567) (lf 1630363545496281162) (lf 100066832859176)) (node (lf 10805829787) (lf 8560262142083443753096) (lf 1153058409375531192) (lf 117661166649416)) (node (lf 3288703013) (lf 118761685827734) (lf 3457321) (lf 3288703013)) (node (lf 35737953542169) (lf 8265136760400524181660) (lf 3408241) (lf 35737953542169))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x185a3b7c09506e1 0x1dc628885438a86 0x1c0a3b9c55d00ad 0x92428947758582) (w 0x153a3bcc4930eef 0x1c02285370c1a 0x14de29b80068ef7 0x11429ec53d0aa1)) (q (w 0x17b22aec55d0aa3 0x18842f9477d8a8a 0x1dfe245847e8be7 0x16aa3c0c4870901) (w 0x5ca3c1c5bb0c1a 0xe7c1be4785832a 0x1e2612b804c8f0f 0x7423c5c2c108a9))) (q (q (w 0x14ac27b478d847e 0x1e4610581ea8f1f 0x13e23c9c39d06fd 0x151c2db47958a5a) (w 0x1e5e10784fa8b6f 0x13e22a5c54b0b2d 0x1e662938597841e 0x187a3cdc3d30a29)) (q (w 0x1df42c8461f8c42 0x13f23cfc4550f3b 0x18542e447a1843a 0x164a3d2c5b10f47) (w 0x1ea62e787a78bca 0x18142e647ab83aa 0x1eb61b185ed8bda 0x13ea3d7c52509f5)))) (q (q (q (w 0x151c2e747b18a4e 0x1ece10381ea8a8f 0x5a23dac25d0099 0x16520b4c2210392) (w 0x108c1c145958a92 0x1ee610d84f88f6f 0x13ea3ddc39f09ed 0xe7c27e47bd873e)) (q (w 0x1f0629784f68f7f 0x185430947c38746 0x1f1e09581768f8b 0x15fa3e4c22109f1) (w 0x8f428a45458a8a 0x1f2e10581e88aff 0x1f3612d82050551 0x1f3e249845b08a5))) (q (q (w 0x15ca3e8c4730f41 0x11bc27b45738c1a 0x15be2f2856e8fa7 0x17a23eac4a50099) (w 0x10641be45e98c2a 0x163630a858c8faf 0x16823ecc21b09f5 0x82c27d47db8b1a)) (q (w 0x1f7e0d480648fbb 0x7a23f0c5e90af5 0x150c2e547e38502 0x1f9e2a1858e8fcb) (w 0x1e2a251c4a30fa9 0x1f9c28a47d58f5a 0x43c0d4828c8fd3 0x15f6305857c8fd7))))) (q (q (q (q (w 0x13f22c0c5490b01 0xac417247ed8416 0x172430a85dc8fdf 0x1fce1a7843a8fe3) (w 0x76a3fac23f0459 0x6f40ae47f784a2 0x1fee10f84fa8ff3 0x16d23fec3a909f9)) (q (w 0xe841bf45b58c0a 0x200612d81dc8fff 0x200e22e845f0d09 0x200c383846b0d21) (w 0x1c2c23586949007 0x1cc41cf871e8d2b 0x80401980bc900b 0x1a5634a874c900f))) (q (q (w 0x2026387846b0ea5 0x202e23684670d1d 0x202c34284690e09 0xc9c16a46958d2a) (w 0xe9c1da87229017 0x1c0c1d186fe901b 0xe8c392480d901a 0x8340f3480f8e7e)) (q (w 0x97e12f87b4841b 0x1ed6159831f05a9 0x7522ddc60d0b75 0x204604681390402) (w 0x114a409c26f0a41 0x4e440888158f3a 0xc1c181877a9023 0xf141e180d301ae)))) (q (q (q (w 0xd7a40bc16d02e2 0xb0440cc4510bda 0x11443b885ea9037 0x207604681d28ee3) (w 0x144240fc2490a29 0x14e429b48218916 0x14e63d684508a6f 0xd82411c2c108a1)) (q (w 0x153c0224825811a 0x6040bf82988a9f 0x15762ae80568303 0x144a29dc60f0a75) (w 0x2040ef48278916 0x123416184509053 0xf3c15b83729057 0x20be1ee8510905b))) (q (q (w 0x1312418c34f0995 0x82c0ed4833869e 0x150e2a185ea906b 0x195632a84e30cb5) (w 0x13e22a4c5490b4d 0x101c21a45a7843a 0x20de160835e8cb7 0x10da41cc1bd098d)) (q (w 0x6f40ad483b8236 0x7443ce878a82b7 0xd3c21a483d8272 0xe4c41d483f8722) (w 0x210e1d384fc9083 0x114a422c3a90ff5 0x2a43ff48478272 0x212610a80c88fff)))))) (q (q (q (q (q (w 0x10dc28a87c50bb9 0x213604a80ca9097 0x15062a086130a21 0x114a309c23f0a29) (w 0x121c229484f8262 0x214e2c781d290a3 0x178a42ac4890a21 0x157c02b45e38bca)) (q (w 0x173c3d381d28abf 0x180e30286028b9f 0x1692240c8170901 0x124c41145a58c06) (w 0x16ce30585b28f4f 0x205e30b860b10a5 0x15b2429c52d0fb1 0x182c2f5456d8c16))) (q (q (w 0x215e2a184528bd7 0x150626285410bfd 0xd7a2e5c60b0b95 0xb0442cc5110fca) (w 0x116c228485b8926 0x217e0de84ca90bb 0x17b61af85ed08a9 0xc32430c4e90e49)) (q (w 0x1e740e8430d8566 0x156e306855a8f3b 0x211a0acc7e102b1 0xdba3cec1390f3a) (w 0xb042f647e1873e 0x1f4a432c13910c7 0xe4441b4867874e 0x4e41c8886290d3)))) (q (q (q (w 0x1f7e01787de90c7 0x172630a85c906bd 0x169a40cc3911031 0x143437245a788e2) (w 0x76c079809a90d7 0xe1c1af486d83be 0x118424484c490df 0xa32438c34f095a)) (q (w 0xbd41bf4873821e 0xfd41fb804c90eb 0xfec1fc804c87eb 0x1454072843687ef) (w 0x39630b85df07c6 0xa26145805f0511 0xa2e085810f0f0d 0xfee3ae84e50e4d))) (q (q (w 0x21de35f84e50d9d 0x21dc27384ed0e61 0x21e6234883890ef 0x129e253804b0951) (w 0x144c254c7c50bfd 0x138c38f487b898e 0x21fe23984fe90fb 0x1c62440c4e90e21)) (q (w 0x124c43d488390fa 0x221e2718718910b 0x222623983a709fd 0x51a445c3d30a21) (w 0x18242d6412b8256 0x11429e858a8b5b 0x14ec003453d837e 0x223623884f88a77))))) (q (q (q (q (w 0x144a447c3d30e25 0x17642ab48918912 0x93c28a4557808a 0x156c02b424f87c6) (w 0x176630a85f48ab7 0x17da2c7c60b0b1d 0xcec26d45f58c0a 0x47c156433b89ae)) (q (w 0x46c0ff8294823f 0x61e0c381cc89af 0xc320e6c0250f69 0x8c0a2430d863e) (w 0x51e0118146828b 0xb4216bc02505ad 0x9416a42d1804a 0x54e017815285ab))) (q (q (w 0x522092c0710249 0xb405941498046 0x2c601680b08167 0x48a057c02d015d) (w 0x5e43c2412380e2 0xee015803a82f3 0x48201cc02b0071 0x1cc0e5407180e2)) (q (w 0x276010809c8243 0x26204dc0210135 0x1d41ac40218042 0x72e03a835a8133) (w 0xf203ac07506ad 0x94169402b8056 0xb4e01882e4807b 0x202a172c03105cd)))) (q (q (q (w 0xc43f74025804a 0x1ce039818685cf 0x4aa0c3c21b0fed 0x5c01a412b8312) (w 0xd460368350806b 0xb12164c01d0591 0x7416342c5803a 0xa601480a2858f)) (q (w 0x6fa051c01b0279 0x64048413d80d6 0x6fe03581c08123 0x1e9a0e0c45f108d) (w 0x117440d435788c2 0xd6e235883c86b3 0x112003c53f000d 0x154c02244618aaa))) (q (q (w 0x1162ac80448a7f 0x39a02bc56100ad 0x15dc07e40e78aea 0xc6e2e0831a81fb) (w 0xc6a073c5e501cd 0x16a42b8431b8bca 0x15562d4859a8aa7 0x16622acc6210ba5)) (q (w 0x18542ea45618c2a 0x15d630685828ae3 0x16f22bbc60f0b09 0x18242a645838c1e) (w 0x158e30485628a9b 0x1182003c609000d 0x17ec02b44618bf6 0x1162ce804480af))))))) (q (q (q (q (q (q (w 0x52016c02d0029 0xbc00a405d80ba 0xc60188014805f 0x5202cc0590029) (w 0x190400a405b80b6 0x166632480148b0b 0x19200ac6450029 0x2c03240098012)) (q (w 0x3600680648017 0x9e03380270069 0xe201ac01f0075 0x7c0154039803e) (w 0xae0cf8072803f 0x1612011c0230255 0x18dc2cc403b8c62 0x56319801480cb))) (q (q (w 0x114a033c45f0f39 0x80c14c4073826e 0x7e4149412b8236 0x4e40e8458584d6) (w 0x63c0a2459983fa 0x24c2cdc1df03ba 0x16a609c878c8b3b 0x16f632f82150d31)) (q (w 0x144a2e0c04901b9 0x124c2d485d38fce 0x124c35445d5847e 0x16722f2c6130a22) (w 0x2ac0f4459d801e 0xdc407a836c8bef 0x1224249874a8bf7 0x7e037801e8c0b)))) (q (q (q (w 0x10aa037c10d0161 0x1092304c05d00b2 0x1b3a212c42700c2 0x182e3ae842789d6) (w 0x18143af848b0e99 0x183611e88268c0b 0x1d4a307c48b08a1 0x122c3a9461588a2)) (q (w 0x185630a86218ec6 0x18ce137827b0d71 0x139c320c4e30d8d 0xc4016837e8c8b) (w 0x1d1c1e9873c8c93 0x137427086ce8f0b 0x25c12c81dc89c3 0xd341a4855c8f3b))) (q (q (w 0x1cc4203873c8f4f 0x103439044078e8e 0x104439147b58812 0x101e20387b50e66) (w 0x1c92208c2370b31 0x1fbe3a987b589ca 0x202e38f84e50e21 0x120240dc4e50d45)) (q (w 0x13ea240c5590be6 0x1dea41ec3b30446 0x85427d477b81ae 0x157244ac3b31127) (w 0x20c213ec27f04fa 0x88c2804897837a 0x6f40fe82928a03 0x18962a486249133))))) (q (q (q (q (w 0x1aea44dc7f106bd 0x4aa44ec6e7041e 0x2a40f4412b837a 0x228611b81d2913f) (w 0xe84451c0a906f9 0x194c31f855c914b 0x22a61c98824914f 0x22ae1a783990869)) (q (w 0x1e2a33bc83f0ced 0x1eac45448ad88d6 0x172c1af47ab811a 0xf6c2a848af8582) (w 0xea427d43db87be 0x22c601982ee87bf 0x74a047c08f03a5 0x22ce04684d70fb6))) (q (q (w 0x131c26281b30f4d 0xf7e11183de8367 0x22d6111820f0cc1 0xd7a45bc2c108ad) (w 0xea444942bb8576 0x22ee2e783609173 0x22f637d826b0d9d 0xaea459c2371165)) (q (w 0x157c003854f07b6 0xbba003c55b0ee6 0xb0441b88070866 0x16d404683930066) (w 0x164c2b785470b22 0xf6e04580bc8577 0x52219c3a91145 0x117c22a455f8016)))) (q (q (q (w 0x223e1ee888e917f 0x230611e811b0529 0x127c03948c384de 0xd1c16d82ec80e7) (w 0x144c0be822a85b7 0x15b42ef417d8482 0x3ac03e8020868f 0x231e0a881e6918b)) (q (w 0x22c2464c03305d5 0x34c1e248cb88da 0x135e11b84d6919b 0xf5446648cf84de) (w 0x232e1a788ca87ab 0x233615882f105a1 0x9bc44cc2371131 0x2a41d4884891a3))) (q (q (w 0x234e0ff88b29093 0x13f23d3c06d0f4d 0x126c26348d588b2 0x1f9c30941b98372) (w 0x23661ce836c91af 0x236e21a80f90879 0xb422a6c54d0a7d 0xa5a46ec2b3063e)) (q (w 0x144a46fc2030236 0x14fa24dc2410936 0x1452164c2c90b5a 0x230a2d6c3e30486) (w 0x104439a48e18406 0x2396243845091c7 0xdba473c5ff0989 0x17ac22948e987e2)))))) (q (q (q (q (q (w 0x1b403584c891d7 0x11a409c885080d7 0x214615882d080db 0x1f841b883ef1199) (w 0x20760ff881c91db 0xf0a2aac5550c39 0x1e5a477c6110ab2 0x14bc41e48f18a5e)) (q (w 0x49c0bd817491e7 0x23de03d802091eb 0x1e5a226c4d10899 0xb043a848f9875a) (w 0xdfc19e82e691f7 0x2c006802c91fb 0x1e263ce878891ff 0x144a3cec20b03cd))) (q (q (w 0xb12126c24d093e 0x17a42ff42c58622 0x1144481c8791203 0x23aa482c469095e) (w 0x173c1b149078272 0x22a22e7c38b011a 0x98c026490987a2 0x11bc17f426184c2)) (q (w 0x242e04a81dc84c7 0x4ec229490d843e 0x24461cd836e921f 0x13f2489c1050249) (w 0x1fc421b491588e6 0x4923f8c11b104a 0x209606580c70202 0x161248bc2c10a71)))) (q (q (q (w 0x185c2894585837a 0x174e2e981d29233 0x112e22584f10891 0x18c631b84e30c61) (w 0x75231bc22509f5 0x49215dc1390576 0x14bc3ec40a7814e 0xc2248ec3a31237)) (q (w 0xf94288491f855e 0x2486257878087cb 0x13fa456c1391159 0xaea491c52d08de) (w 0x11c411342bb811a 0xf741c988ba844f 0x2ca45dc249011a 0x91c04740b38202))) (q (q (w 0x24961d2837c811f 0x184a013c54d004d 0xd3c264454d87ba 0xf5c1b044c9837a) (w 0x249e1eb851486c3 0x144c494c7c50b41 0x92443d492b8526 0x6a40a9492d837a)) (q (w 0x2a41d287d6925f 0x1f5e11b8066874b 0x55a131c35504c5 0x7620abc1b7026e) (w 0x22b209dc2450276 0x1e32122c2c10f5a 0x11c43c7435591ae 0x22b629788f88f5b))))) (q (q (q (q (w 0x91246bc47109fd 0xed427b4245811a 0x752498c46f11f3 0x3b40ee4135826a) (w 0x132150c25b0542 0x18c412f404d8c62 0x128e31884a284bf 0xfd2436c63110d9)) (q (w 0x18c41fb43f58c62 0xc6318803087ef 0xba324c6310c91 0x18c402e402f8c62) (w 0xb6318802c80bb 0x182202cc63100b1 0x18c402d46098c62 0x23fe31888fe80b7))) (q (q (w 0x1e22130c63104c1 0x3cc01046318c62 0x1142fc84a081e7 0x7400d84568943) (w 0x3fc07480dc8bf3 0xdb2074c3cd0a1a 0x121c4114789873e 0x7ac49781e89267)) (q (w 0x24de27186e4926b 0x13e223fc48708fd 0x104249cc4710426 0x20562358139102a) (w 0x76a49dc20503b9 0xa94285819f0f8e 0x24ec07580ed0466 0x67e1408205008e)))) (q (q (q (w 0x19a3e3c09506dd 0xe441ac406783ea 0x2404228493b87ba 0x24f61a782c1098a) (w 0xf742ff87c510a9 0x119c499493f90e2 0x25061ee88549267 0x144214ac9290529)) (q (w 0x122442c494387ae 0x1dc6249877090b3 0x14424a2c24903a5 0x122c2294947893a) (w 0x7bc0b081e89293 0x7be08a843682c3 0x252e0ef807b10d9 0xa624a6c2010b9d))) (q (q (w 0x92c149494f837a 0x254611e85128497 0x1fe601982030ff1 0x4a40a2495388da) (w 0x8d409881da92ab 0x255e245882708a6 0x20c245dc1ff1175 0x180c0ae88b1089e)) (q (w 0x177c2f0857d0b66 0x46c0de834f0876 0x113e23580330406 0x7722f0c0110041) (w 0x1dc24acc081046a 0x2576160895b87ba 0x257e007812910d9 0x79a17fc47305fd)))))))) (q (q (q (q (q (q (q (w 0x241c48c4961829a 0x24a42c249198492 0x14022c2c23d12a2 0x8fc28945018a5a) (w 0x2340fb81d292c7 0x174e11f85d292cb 0x21b44a5800f1269 0x259e00780209297)) (q (w 0x25a6054820903d5 0x576019820302b9 0x25ae20483d30869 0x21ba4b6c1f303a1) (w 0x1394397486f87ba 0x19543ef472f8eda 0xd6e0fe835a8fbf 0x2c004800d0075))) (q (q (w 0xabc162403b8caa 0x25be1cd88e8858b 0xb6a039c45f00e5 0x7f43eb42db871a) (w 0x1f5e31788a6871b 0x257215dc46b0575 0x119c49e48a788ce 0xff40248400927b)) (q (w 0x12f403184be87fb 0x123e247890e8803 0xaea25ec4871209 0x22ec37942bb8402) (w 0x223c28844bf8ce6 0x243e056837c920b 0x79a4aec93f0e95 0xe4c3f84971829e)))) (q (q (q (w 0xcdc18e81ca8fe3 0x1c541eb87328397 0x12fc3a0431d911e 0x25b219bc7190d56) (w 0x2447f44bf8272 0x1fc06e48ff8caa 0x25ce04685d292db 0x25d636f84930db5)) (q (w 0x25de0f981fd0cfd 0x39a32dc3870cb5 0x2141ea82430862 0x14ec0bc830901ae) (w 0x1e9c3b985770b06 0x49c0bd8349032a 0x114c26284c7057a 0x186c24587711056))) (q (q (w 0x156430186170bd6 0x17d43c0877f0c22 0x2161ee88210c32 0xdea06bc4e30d55) (w 0x226c41f40e78746 0x8320bdc2c10722 0x35c35a4195829e 0x10c627186b48487)) (q (w 0xab229dc38910b5 0xb841bd41c7838e 0x20ae07680708b07 0x235a44dc10712d9) (w 0x13246bc2210a5a 0x25b632a83ef07e6 0x2ba0acc159117d 0xf74410497980f6))))) (q (q (q (q (w 0x230c494895092f7 0x64c0c881e092fb 0x63c07b82648327 0x786295886681ef) (w 0x157e32a800d0abd 0x242a4bfc5050e79 0xe841b8498181de 0xfb41f4804c8743)) (q (w 0x195402643ed8caa 0xd632a8034809b 0x97a01cc6550071 0x1954251425f8caa) (w 0xfd632a83f48947 0x321fbc65507ed 0x1954004400d8caa 0x2e32a800a8013))) (q (q (w 0x18c2130c65504c1 0xc0c2ae46318caa 0x19560de88de8abb 0xba46fc7c50f35) (w 0x84c27e4983829a 0x261e23983af130b 0xe24c4c39f06f5 0x219a4c5c2150426)) (q (w 0x1f6c0e8498d8a5a 0x95c026498f8526 0x13743ae425984b2 0xf5c2bf44dd89be) (w 0x4860c5812089bf 0x5120c5c7c51115 0x21b6436809b008e 0xdba4c8c20712e1)))) (q (q (q (w 0x12a42634993879e 0x230446f85a08953 0x6f443d48df847a 0xa0c47f81ea932b) (w 0x265e14287df040a 0x114a08bc11707b5 0x1921edc4871206 0x1362032c009001a)) (q (w 0x121c40849998342 0x29605281ec9337 0xdb24cec3d10fe1 0x82220c441087e) (w 0x160a4cfc3710bf6 0x16643a4439d873a 0x26863be84548b07 0x160a492c0a91249))) (q (q (w 0x92440f86170b1e 0x258c2aa822c8b07 0x121c4814555847e 0x2541d049a380da) (w 0x34e069877a8743 0x9e08c811b004d 0x9623bdc9190d31 0xa0c15549a5864e)) (q (w 0x1960058064934f 0x45421b80fb0175 0x1240258266822b 0x1d6c1eb873684cf) (w 0x1da626e87689353 0x1c8c38883930cd5 0xe1c1c5866e9357 0x19a41c78714870f)))))) (q (q (q (q (q (w 0x1d5a1c3c9ab070e 0x13a41fd438f89c6 0x1d1c437871e9357 0x26b6271875a90df) (w 0x21bc39849af8eda 0x26c627183fa90df 0x1cc44d9c4e90eb9 0x1d042068726936b)) (q (w 0x26c43b349b789c6 0x185448088709373 0x1d1c38787630eba 0x1cbe39789b91362) (w 0x13743b5487188b2 0x1d6627187589203 0x1cc210cc2191215 0x26ae4d589b99362))) (q (q (w 0x11544ddc4e30e91 0x10844d549bd8bd6 0x3744e0c3cd137f 0xbe4178837a9387) (w 0x271e10281da938b 0x135c33949c984b2 0x1d0436e86f30d56 0x324076809c9397)) (q (w 0xc7c4e1409d818e 0x4c00782d10092 0x37218fc0610a1a 0x50402649c381d6) (w 0x26aa0a0c9c9012e 0xbc44df89cd86f6 0x4ba18fc31f05f2 0x4be00587df034e)))) (q (q (q (w 0x69e08781090799 0x4c01e412f825e 0x274620c89aa939f 0x11de23b84d90a66) (w 0x11bc3ee89d10a69 0x11de282813f08ee 0x1d6626e87590ed5 0xa0c23b814908e6)) (q (w 0x13620a4c1ad0342 0x191430544778a62 0x52600581490a63 0x6f4256823d1109) (w 0x1b943b186fb0ece 0x1a5c3b687530eba 0x3740a483cc93a7 0x124097804b001e))) (q (q (w 0x4c16a81cd034e 0xc7c4e782f705f2 0x1d5425e86f281bb 0x121c3b241498eae) (w 0x143406e41a78ec2 0x137427386ca81bb 0x139c36246cb9202 0x18140d387508ec3)) (q (w 0x1bec141860a834f 0x122c3be861912a2 0x1d4c3b1876d1292 0x273e098850510d6) (w 0x1b743aa860d0de5 0x11543be861909c6 0x136429689ad1376 0x4c4282845908f2))))) (q (q (q (q (w 0x8405486448c1b 0x1f841bf860d027e 0x273c4d8800f073e 0x1d640d081ad08b2) (w 0xb4c0248323025e 0x37400982b705a2 0xdba097c31f061a 0x14c2306c3cd1386)) (q (w 0x273e4e989ad8506 0xa0c0f2853509f5 0x10643c9864503cb 0x11bc28289ab139e) (w 0xbc4306875908e6 0x1164186812f05f2 0x17c06e831f001e 0x142418640dd8a12))) (q (q (w 0x4be0878109079a 0xc7c09780dd0015 0x1bc412486a88017 0x2e286800a81bb) (w 0xc7e17882b10079 0x996024804b04c9 0x183617b832305ad 0xf416b80110b81)) (q (w 0x275e30a876c93ab 0x1d74310893b0e8d 0x1d4c38f870f0eda 0x1d0415d86729277) (w 0x1a443a487070d56 0x24ec4ecc4e30e32 0x51421581db0152 0x9941e6828903d6)))) (q (q (q (w 0x14b429584f30096 0x11c426c82d713aa 0x18340e6800b08de 0x6b40d0805f00c6) (w 0x276e3ac85050352 0x275c4eec54312a1 0x275e3b686fb0c42 0x10aa4efc50510d6)) (q (w 0x17c03181e506f2 0x278e20c89b093c3 0x84c1e681eb13c2 0x17c0e6847913aa) (w 0x14144ef82890352 0x26c24f0c459056e 0xdfc21549e586f6 0x79602f806303ca))) (q (q (w 0x7924f3c6050a25 0x278417c89e513c6 0x141415b845913be 0x276c4d68289063e) (w 0x139439641e58eb2 0x1f603e89c28e5b 0x1cb626e872d0ed5 0x137400a49ad8842)) (q (w 0x43c4d6800d0012 0x1d9c4538746802b 0x1d4c38f870f0eda 0xf44e0800c935b) (w 0x7940e683cd021e 0x24d44e088fe9387 0x5410789c308e6 0xf34087828f051a))))))) (q (q (q (q (q (q (w 0x560f281cd0016 0x3400485c105a9 0xf2c1bd872c85ab 0x170423784008b83) (w 0x275417c82d50682 0x73400a81090796 0x560f2860d063e 0x157a084c41910ed)) (q (w 0x520e6c00909ba 0xc8c03a40158a1a 0x13c429941e585ee 0x1cb216ac1e509b2) (w 0xb5417bc3ad0736 0xdbc0d081ad00c6 0xf2e00a805f00fa 0x79426c84f10d95))) (q (q (w 0x18c1e5828305ee 0x1f41b781a1035a 0x1ac217bc01500be 0xf2e26e86e10aaa) (w 0x13d40f5807f0161 0x11d4200c7e10766 0x155617c807d0512 0x17ac22b84e10e9d)) (q (w 0x4c430289e70c2e 0x85c0ee81df046a 0x11ec3b486050796 0xbe406682b708b2) (w 0x3343f08876819b 0xc341e6807d06de 0xdbc17b85550506 0x6a418683cd00fa)))) (q (q (q (w 0x54134806300be 0x4be030812e819b 0x19cc101848b12f9 0x1d543a486f30e82) (w 0x277c27186910dba 0xdfc05489af0353 0x11bc23882e7042f 0x10ac16a84d90a66)) (q (w 0x9a615b845903ca 0x1c3c31088150d2d 0xb5643586fb0d6a 0x18c14489d104d1) (w 0xa3406681a1035a 0x2ac02d4269825e 0xbde17882cb0f26 0x11e41cf821309f5))) (q (q (w 0x14d421582f708ea 0x33413489d100c6 0x4bc005828d0512 0xb8c0184269802a) (w 0xdf41bd88ff0156 0xf341b584008513 0x14b446e892f0f2e 0x4bc3ac846f08e2)) (q (w 0x34004864885c7 0x14b43cb40098842 0xc3600489aa85ef 0xa0c210839f0399) (w 0xb8c18689ab0797 0x54097800b0506 0x14b436542e384d2 0x6b40d081e509b2))))) (q (q (q (q (w 0x4bc171828f00c6 0x1f41b741e584d2 0xa3c08480cc80fb 0x33609781e505c6) (w 0x11d203ec07d0799 0x42614482f9073e 0x26aa0f2c07b1269 0x426141812f0212)) (q (w 0x22144c39b0511 0x1822004c2830796 0x21c4165847303ca 0xadc396820f06de) (w 0x796084812f0012 0x240f282f90e5d 0x42409782b708b2 0x22b420d81cc8013))) (q (q (w 0x4bc14181090012 0x2c13480cd0a62 0x262868505002a 0x8b2005c4e30de5) (w 0x12243b34015846e 0xb7446440cd8ec6 0x1c3c1c487308213 0x73644d83cc825f)) (q (w 0x1b720f2c12f0e3d 0x3344b14269926e 0x336372876d0d6a 0x1d9c3ae893f0e8d) (w 0x1d8c3b6871f0e1e 0x1ca40848674851f 0x42638486930eaa 0xb76102863103b5)))) (q (q (q (w 0x1f841cf807b06fd 0x26284800885c7 0x273201dc4e30075 0xc9c18f82d705f2) (w 0x1d2218fc009061b 0x138c14186910292 0x11bc23989cf0a62 0x320a4c4590eb2)) (q (w 0xc7c0878149137e 0xc9c16b8025056e 0x149c1ef410f8012 0xc7e29387968293) (w 0x2732087c505021d 0xc9c466810f06d2 0xb543b6410f8012 0x84c23c42d58ea6))) (q (q (w 0x26621c4c4fb06d3 0xf2408741ad835a 0x15fc37840098012 0x8f434e410f8db6) (w 0x1424004439b847e 0xf2e10481de8013 0x19ea200c20703bd 0x1c7c35a86fb0fe2)) (q (w 0x12b4496441b8e8e 0x11d623782d088af 0x26aa01dc03b00c9 0x143400440659312) (w 0x1d5c25d875e8013 0x12c4257875488f7 0x3c0a2447b88f6 0x961f38024828b)))))) (q (q (q (q (q (w 0x12ee371826f0df1 0xf3422480ff00f9 0x138627386cc81ff 0x32c2ce80b3018d) (w 0x23fc46386488167 0x1084211837f0bee 0xb40a888fe8a67 0x19220a8c1e903ce)) (q (w 0x1ada2aac37f00f6 0x100213ac6d104ea 0x57c0a6802f00f6 0x57e0b0820703ce) (w 0x584106807b1305 0x100620c837a841b 0x258a2afc14303b5 0x184c35745c18926))) (q (q (w 0xf743a046058dbe 0x183613586e88c13 0x1af2318c07b0059 0x924368460d8c1a) (w 0x8b40cd81748ceb 0x253c348419b8462 0x4ac37442318de6 0x1c9a349c6690d0e)) (q (w 0x81c0ed46af89da 0x43408383cc840f 0x1b7413786f28d63 0x1b3645e86e48d97) (w 0x271203fc07f0059 0x122426346df8832 0x1cb619e82d28e13 0x1d3e369826f0dcd)))) (q (q (q (w 0x1a6a3afc89f1295 0x1b4233ac39b0cea 0x14541cd869b103e 0x1826304875a8da3) (w 0x1e7c20847698e32 0x1e7e249838c8f27 0x9ae379826b0d8d 0x17522c2c4930b09)) (q (w 0x150c228487183e2 0x1bcc20886aa9137 0xdf245ec7490d22 0xce403e41cd839a) (w 0xdfa03ec09900c2 0x108c210897905a6 0x232620c80fe8133 0x26646280990799))) (q (q (w 0x1e744aa875f1355 0x256c3a348c58436 0x1d4c3b687670e3e 0xf436f89aa91ff) (w 0x1c6430487708dbf 0x26bc27187570e92 0xf423786df11fe 0xf63ac82b708b2)) (q (w 0xeb417884011355 0x1bea200c759007a 0x182634b86b50f3e 0x1b943b6875d0ece) (w 0x23244d546df8ea6 0x100446e82d10646 0x1d6401e83ad004a 0x100628489de804b))))) (q (q (q (q (w 0x14c23cfc8ad10ed 0xbe429a88c98fba 0x1aaa496c0250eb2 0x1d5c3a4869110e2) (w 0x26bc27184fb0dba 0x9429a892d0dbe 0x1b7e3ac847305f2 0x16c02e80590075)) (q (w 0x2714107853280b3 0xbc436f89ab0a62 0x16e3ac800905f2 0x17623c815f0a61) (w 0x84c11280991355 0x57e23c836f09f6 0x57c178c39f1355 0x2fc152415f8a6a))) (q (q (w 0xb4c0e1837f017f 0x73421184210076 0x1424106872f0132 0x11e4110845906de) (w 0xe7c284872e8133 0x174133815f0132 0x23741688049064e 0x2415b845900b6)) (q (w 0x960128759007a 0xdfc057820b0a65 0x734211842105a6 0x24341b780931356) (w 0xdac27a81dc80b7 0x12446e826500b6 0x16dc084405b864e 0x1d8422a88270bde)))) (q (q (q (w 0x182c27089bd0c2e 0x4c44aa879d0a12 0xe7c0ee81df046a 0x13ec1c2836b0766) (w 0x116402d852d0436 0x11d40258471056e 0x2a4298405b88de 0xb4c1bf82e30042)) (q (w 0xdbc4d581cd0842 0x2663cb853080bb 0xc9c02d82f100b9 0x11bc23a88dd0092) (w 0x1d6401e8009004a 0x150c41340258a0a 0x924448403d8c1e 0x176274873080b7))) (q (q (w 0x1db2012c50d0049 0x4263a98763007a 0x138c3aa803d0e91 0x1d4a084c109135e) (w 0xcfc26c415f9376 0x275c37241cd8672 0x54c031842a841b 0x7a40f386b106f2)) (q (w 0x14b404c84f50a62 0x1914106426588e2 0x8364d8820c84cf 0xadc22c8267042e) (w 0x143413284710562 0x4c159850913a2 0xbc43ac8009004a 0x21240d442178eb2))))))))) (q (q (q (q (q (q (q (q (w 0x244c10689af0a62 0x99410b82d70092 0x4c00482b708b2 0x1d642378471003e) (w 0xacc284850d13a2 0x4220d4c505004a 0x84c4b8420d846a 0x1084211800c842f)) (q (w 0x2fc057400d9356 0x17c11081950386 0x18dc10980ae817f 0x83405f419589f6) (w 0xdfc23c81950a6a 0x2744215839f0fc2 0x4415b84590596 0x3402f80630562))) (q (q (w 0x11e410b8530817f 0x1b7411f86aa832b 0x166a0e1c9af09c6 0x83c46280470136) (w 0x2a40e187dd0a6a 0xdfc47f81090a62 0x10ac0ca82f908e6 0x18c02f80bf13a2)) (q (w 0x2415b8459001a 0x1d6415880130022 0x14340d480250a12 0x2fe1d987c6801b) (w 0x26aa084c2b100c9 0x4244ea86b10f6e 0x14341e682b108de 0x1f422441098566)))) (q (q (q (w 0x2624166872f075a 0xac415b84590596 0xacc286801101d2 0x58429840e98212) (w 0x5864ea86b108f2 0x3a40b089c51355 0x341e6850d0212 0xacc3ac85090a0a)) (q (w 0xf24004c009004a 0x964838616801b 0x2419388cd00c9 0x1bf2032c759001a) (w 0x1b32074c715069e 0xc3400441098c66 0xdb2004c00d00ca 0x3e405d400d87ce))) (q (q (w 0x3e611f822a80cb 0xdf2032c0fb00c9 0x1dba07dc38305e6 0x8f44ca41618762) (w 0x6a61d2868c832b 0x70e2f487c512ad 0x114208cc1190879 0x32106c2c3093a)) (q (w 0x6dc125400d8756 0x265c2fb8150842f 0x54610282e105be 0x9f2115c09f016d) (w 0x150c417424b8b5a 0x1bca106c49d041a 0x144a132c6dd0afe 0x251a120c49f0482))))) (q (q (q (q (w 0x150c126426787c2 0x90412542a5891e 0x129412e851e8483 0xace1d887c68497) (w 0xb2e07680ef03b9 0xe8415989a50431 0x64e0c983ec8433 0x227c21084230fbd)) (q (w 0x59a159c8a312d2 0x1dca0c6c18f031a 0xb5e25a84c311b6 0x19a170c39b0a25) (w 0x8f437b4067847e 0x144428a89750926 0x50c103410f821e 0x6d425a888485c7))) (q (q (w 0xbe61bb89aa85e7 0x26aa186c011015d 0x14c43cb83398746 0x138c16a433f8eb2) (w 0x14c44d583a30fba 0x1d6419f847108de 0xb0411e803c86d7 0x1c64383875b0de6)) (q (w 0xdac36e87490eaa 0xcfc3ac846f08b2 0xdb42688008867f 0xcfc1f383ad088e) (w 0x138c387433f8eb2 0xdf6271875286d7 0x11bc1c1c4e31275 0x252a1d8c759074b)))) (q (q (q (w 0xcfc1d243c98866 0x226c4bd43a58eb2 0x1c1c3ad848b0582 0x1d243a087550e32) (w 0x1d642378459074a 0x19c36743a5867e 0x1a5c16a86b50f2e 0x1b941cf88c90c42)) (q (w 0x11bc1be84e31356 0x26bc1d2875908e2 0x1bcc4be867280cf 0xb560f8821b0ff6) (w 0x1aac09c885712c5 0x26ac1cf84fb05aa 0x1d743aa875b0916 0x1b7434887490e82))) (q (q (w 0x116419f83a500ce 0x2f2033c75908e2 0xcc1cc82030236 0x1ad42b6876f0cf6) (w 0x1bec410838d0c2e 0x1d4c3b186210e8e 0x138c34b870f0dca 0xdb41b883cf0102)) (q (w 0x13c4238846f0762 0x243ac852b0a5a 0xb564d78067099e 0x1c64470876f0ce5) (w 0x1aac30e82c10a92 0x8f440a8951007a 0x1c1c3ad86f30916 0x1d243a0875d0eaa)))))) (q (q (q (q (q (w 0x2416a86dd0d22 0x13c429684cf0a56 0x11c4237845900ce 0x139434440678eb2) (w 0x20409887d485ab 0xcfe16081dd03b6 0x1a8a1c6c3b71125 0xd6e34486eb06b6)) (q (w 0x25410f83b30165 0xe4445787528167 0x19e2848066874b 0xd5a1d8c1311051) (w 0xed448d43cd93ba 0x1c3c1e686fa8857 0xf3624984e30e3e 0x274a223c3b50fb9))) (q (q (w 0x116427180ad02a2 0x11e41d3837b01f6 0x14c403385090eb2 0xb0438740fb9356) (w 0xa3e271828e8893 0x24741e684e30ecd 0x3ec2398509051e 0x26ac0338759126e)) (q (w 0x82c1e440fb86fa 0x3ee07d89ae8793 0xfb429a814305b9 0xe7c3c487dd07d2) (w 0xeb41b642dd9356 0xb7423c43ed87ce 0x1424253800907da 0x11d60a9879c85bb)))) (q (q (q (w 0x2622247c05f050a 0x24d424780b102a2 0x16741f485350282 0x5841b683710fba) (w 0xfb416e83af130e 0x82c28484a70012 0x3ee3ac80fb00ce 0xb7623d84ad0ec5)) (q (w 0x1d4a07dc0fb0a61 0x204433d448f8ec2 0x1a5c35a84330926 0x26ac3b3871f0ea6) (w 0x1d6422c89af09c6 0x127629880fb00ce 0x1be435984bb11a5 0x1c743b687450cf2))) (q (q (w 0x12c43b6449f8dc6 0x18243a944a58eca 0x138c4d787670dca 0x19c284828e899f) (w 0x13463ac849d08e6 0x114438d82c10e15 0x185c2f5837d079a 0x23c44d7893705c2)) (q (w 0x14240d389ab0746 0x11cc07d806708b2 0x14c42688759093a 0x2428484a685c3) (w 0x10cc298400d801a 0xdc403d899f079b 0x19c28484a70012 0x26ac3c3839f01f6))))) (q (q (q (q (w 0x198207dc75905c2 0x1c9a170c1f50402 0x11cc09886c70792 0x1c1c4a484e709ca) (w 0x185c1a785eb0e92 0x1d043b4882f0a82 0x1d6c244871908b2 0x65421586f28793)) (q (w 0x122422c84790d22 0x14243aa847b0792 0x19c3ab875d0eb6 0x12763ac80fb0dba) (w 0x8f4379891d07f5 0x11cc38382c1007a 0x1c6422c8749093a 0x14243aa847b0792))) (q (q (w 0x19c3ab875d0eb6 0xf63ac80fb0dba 0x185c2f588470d21 0xf263ab849312c6) (w 0xf2423988230e0d 0x124c4b186170bd6 0x19c3ab875908b2 0x1d2407d875b0dba)) (q (w 0x1c6401e86ab01f6 0x504324403d81f6 0xbf439386c705be 0x15041a184e509ce) (w 0xe41e783e90126 0x1bcc0b0836d06e2 0x11ec25381950012 0x11e43488509075e)))) (q (q (q (w 0x1d6401e86dd08b2 0x19c3ab84930eba 0x24e07d875b0e92 0x11ec1a781c311cd) (w 0x87428487070eaa 0x1d6422c809308e6 0x1d5c3a484930eba 0x24e07d875b00ce)) (q (w 0x24194807d01fd 0xeb41f6800d11ba 0x142423d400d87ce 0x1c1c301834f098a) (w 0xf244b184730c32 0x343a080930d56 0x1d6422c87490926 0x1d7401e87570dba))) (q (q (w 0x3603380fb0eb6 0x234a01ec525088d 0xaec33d406784de 0x1f635a870f0d2e) (w 0x263a049c0ab1269 0x141400640fb8272 0x3fe232868e801b 0x19cc13289291181)) (q (w 0x1d743a086f30d96 0x19ea0a0c6dd0eb6 0xf263a381619176 0x1e521f3c22509f9) (w 0x83c29843e9801a 0xe0a1f4c3e9088f 0x26ac27e83a70a12 0x20dc383449d801a))))))) (q (q (q (q (q (q (w 0x1c9c27e8385074e 0x99430b85cb09ca 0x1c643ae87490ed2 0xfa4006849d0eb6) (w 0x1bec0b086b484cb 0x138c3a344d18e3e 0x19e2278c74109b3 0x134227ac8d3044a)) (q (w 0x14c427184330416 0x26ac13283e9135e 0x1da41e681408a27 0x144c26c43cd83e2) (w 0xfa413289ab079a 0xe9c453870684cb 0x1d243ab83fb09fa 0x3424e875b0e32))) (q (q (w 0x14c21f4c4f104ca 0x138c268449d8416 0x13c424e84cf044a 0x82c27044d1888e) (w 0x133c27a86b289b3 0x1db437c84bb09b2 0x13c426886e30e3a 0xf344d544bb888e)) (q (w 0x9941f484470976 0x7cc0fb866484cb 0x3429584f8879b 0xe8c44043e984ca) (w 0x14ac00684f70e32 0x13a41ad880c8977 0x84c13284bb085e 0xfa443b820b0736)))) (q (q (q (w 0x994295800d09ee 0xed4131435b90c2 0x9144a68707056e 0x1aac34886730716) (w 0xe6c1ad87490e4e 0x84c10582650976 0xfa443b898b042a 0x91447c86d284c7)) (q (w 0x1a6c34086630716 0x85413186db0dae 0x3443b820b0426 0x9941f484bb0a56) (w 0x1c6080807084c7 0x98c1adc3a309ed 0x98e132852b001a 0x98c10787c310ed))) (q (q (w 0x98e132800d07d2 0xe2e109820b099d 0x13f21cdc20b09f1 0x98c00685310716) (w 0xe2e4d582650746 0x19cc40e87ed0d55 0x185c2c785310866 0x1bcc249823d12a2)) (q (w 0x341c587570e32 0x26ac13283a304c6 0x1b74271886a84c7 0xe2c131815e8717) (w 0x344d583a30f82 0x10f2131c9af04ca 0x89427c42658f4e 0xf340fd865e8717))))) (q (q (q (q (w 0xedc11284fe87d3 0x1ad41e4876c8867 0x138c19b43c98df6 0x12ec1e4871e8977) (w 0x15fc49488c28793 0x1b0c45986608977 0x98a268c6bd0d32 0xcec03a42638a0a)) (q (w 0x121c49e407589b6 0x1f603e87528677 0x1d5c3aa833b0e0d 0x234c33344d98e82) (w 0x1d3c38186e70d3e 0x66e03c819a89b7 0x2002270c311123d 0xfac1b644f5840a))) (q (q (w 0x92e294824a87d7 0x4221f4c29107d1 0x82415941098452 0x144e1e8865a8567) (w 0x266a122c3970489 0x5c013452988d2 0x9e22d82f2802f 0x6ca0acc45f02b1)) (q (w 0x9540cf406b80d6 0x6ce26082dc833f 0x24a00bc069002d 0xe642274069801e) (w 0x148c238838a8127 0xb76256833a84ab 0x248a179c4ed0d9d 0x19c219dc2230772)))) (q (q (q (w 0x19ea1c5c6f1103a 0x21fa227c6fb103a 0x11bc27e45338442 0x11cc1f345438772) (w 0x7022cec3b907cf 0x4642a845f79206 0x131c2d282988233 0x9c40da82968c13)) (q (w 0x5860b0876c836b 0x1cfc3a8895d0e09 0x21ea14bc74d0e92 0x1d2c23181bd095a) (w 0x1d24378868f0ea2 0x18ce22e833e8c1f 0x48a324c8170a29 0x3be15582a701de))) (q (q (w 0xb6016802f03d5 0x1bea017c7df03d5 0xb743b1416182c2 0x1d4c3a387670e1e) (w 0x121c43c42ab8eba 0x196e3ab869105bb 0x1c7a331c28712e1 0x11ec26c46b18556)) (q (w 0x220c4d68297051e 0xa5e1098888851f 0x1d1a26cc4e30e81 0x276403ec71f00fa) (w 0x1b7e10989148db7 0x1ecc371c7df0f95 0x854034809c8df3 0x1e42397c2b30152)))))) (q (q (q (q (q (w 0x21d439746e38dc6 0xe9c05482150ffa 0xa3e284828e8e97 0x141429a89ab052e) (w 0xa3e282828e852f 0x1cbc1bf82f509fd 0x1d3e1d380a9042a 0x26bc3a784cf066d)) (q (w 0xa5c14783a70fba 0x14344d585050a6a 0xcde26d86d2852f 0x1ba433481fb0d79) (w 0xa5e14b8530899f 0x1ff226dc21f0ff9 0xe6433446d3844a 0xe4c333474f8722))) (q (q (w 0x24e23a7c74f0dfa 0xf2424f47518a46 0xf241d4872e893f 0x1cbe4d789ab003e) (w 0x26bc397874b0791 0x219c45c86da8793 0xa5c4d585230ea2 0x11c4369849e8e5f)) (q (w 0xa5c4d5872f0792 0x1b4a1e4c5310a1a 0xde437c449f88e2 0xaca37cc4710f42) (w 0x80c0a042b38752 0x1bcc34886730ed2 0xde427e846f0706 0x1be428482b30dc6)))) (q (q (q (w 0x98c21184210416 0xf2428289ab0a1a 0x227a0a0c531052e 0xbe0548215005e) (w 0x19ec14bc4e30ce5 0xde61d389148567 0xe0e110852d1119 0xec0e2828301dd)) (q (w 0x98c2118421041e 0x26ac29683df0a1a 0x3be2988141051e 0x3bc1d385270131) (w 0xad204cc1411356 0x16416f82fd0396 0x1a41418039118e 0x13f400485310e96))) (q (q (w 0xec253844706f2 0x3bc1d3898d0132 0x108c21081410a12 0x2664d5850d04c6) (w 0x1b4a077c5e50c09 0x183c3a6414188e6 0x7cc32441cb834e 0xa3e32086ce83e7)) (q (w 0x1cc215ac03502d5 0x6440a342df85e6 0x1c1407f87488323 0x13b435c40ff9006) (w 0x106428682628793 0x10ca131c0991356 0x1c1a20cc52b08e2 0x268c3a9442189c6))))) (q (q (q (q (w 0x19ec12287528847 0x1c7c38786b50d2e 0x1a5c43c87528867 0x13b637d84478ece) (w 0x1d9c3a984670e1d 0x181629685968bcb 0x183e38a86930e35 0x166a320c2cb0249)) (q (w 0x149427b459b90da 0xebc23984f68c93 0x1b8e45e86dc8d27 0x1f4237cc3b30c6d) (w 0x2427e4705875e 0x64c1d9821f0ede 0xecc3e38095043e 0x1cbe23487708327))) (q (q (w 0x49407680f106dd 0x3c62f587ce81db 0x7ca06ec0dd0395 0x7f432e41258492) (w 0xd3c25684c48397 0xc5c18a8434895b 0xb143c184e0862f 0x174e0ff85d289c3)) (q (w 0x1542074c0e90e35 0x24cc37842398472 0x1dd439f474b8dce 0x6240bb47518e2a) (w 0x562b0801482ef 0xf920c4c5a50ca9 0x11243a943e58932 0xd1c21d44498e3e)))) (q (q (q (w 0x60413240b7816e 0x17743b3808f036a 0x148c20585950a92 0x106c3d585d10f46) (w 0xf4448483930eda 0x18d4217811b1176 0x1bec33d871f0c8e 0x7ca047c4f70d6a)) (q (w 0x19243b6824907ae 0x7c439e808f0e8e 0x19ec04682210df6 0x1c7c10986cf044a) (w 0x23e131821d0d6a 0x19ec3a3821f0f5d 0xe541cb83910ed6 0x6d6387871f070a))) (q (q (w 0x177417780170879 0x5e2e687a30b6a 0x87c1d989810195 0x4bc29c41f3812e) (w 0x4be3a9871f0892 0x147413082cf06e9 0x153a132c90d012a 0x7a123c537048e)) (q (w 0x267439f42ef85ea 0x19ba17ac6a90e6a 0xd1e3a78703072e 0x1cec3a283d10e39) (w 0x14b43e94395863a 0x6dc04485508837 0x207438f41b7900e 0x4e43e7443b8b1e)))))))) (q (q (q (q (q (q (q (w 0x23aa2e8c75d0ea6 0x1d1609c84690926 0x1b923b0c3ad0c91 0x92411b876d0a0e) (w 0x2341cb83628ecb 0x4e434b84190cf6 0x172c2f5845d0f16 0x12fc34b47698e3e)) (q (w 0xf7c31b86cf0df6 0x1d7225fc525071a 0x1c7c3a9876706ae 0x1d4c3b4875c86af) (w 0x1d1c3b4c2e90892 0x1bea3b7c71f0722 0x12fc1ef87658eca 0xe143a9858f0a4a))) (q (q (w 0xe443a382e903ca 0x79638f83970cf6 0x1dbc0f283570ed9 0x140c3b641e58bd6) (w 0x114425fc49306af 0x1c7c49987630bd6 0x1d4c2f587670bca 0x1da43b7c2e90892)) (q (w 0x19ec12a876c8ed3 0xd8c1af808d07ba 0x20243bac69704ab 0x1da43a385eb0f16) (w 0xba422481e50ede 0x1e2e2e587530e3e 0x1d1c3c581390ee9 0x172c0f2876f0ed2)))) (q (q (q (w 0xba4224871f0ea6 0x1cb41bf41e59202 0x267c03d80110f0e 0x148c3dd407b86e2) (w 0xfe4168472d88e2 0x25e4057836f0022 0x4341738988815f 0xe7c057876980c2)) (q (w 0x1dbe47e8786815f 0x874109807b015e 0xe7c34984fb0df2 0x1be61cf876e8d27) (w 0xd3c0ff811b016d 0x1c3c33d86b50732 0x2de3b386fb0e8e 0x1b74290862509ad))) (q (q (w 0x19cc36587410d56 0x2dc23d800b09c6 0x27c04085070a06 0x2dc28c836e816f) (w 0x1494293872d080a 0xe7c23986f90d26 0xfe401087e0816f 0x2dc4c488cd0092)) (q (w 0x11cc37c80af0156 0x2584283828c8043 0xac4173803100c6 0x258403188728063) (w 0x24283802d0852 0x132016c329059a 0x25c01682610abe 0xc41bd85250fc2))))) (q (q (q (q (w 0x13cc37c80ab015a 0xe7c349852708e6 0xfdc28e855e805b 0x1be40578021005a) (w 0x8634984f308e6 0x14740a182070a61 0x843c4807b07ee 0x863498473073e)) (q (w 0x7b2016c3cf0f11 0x10a4424828b02c6 0xcf42fd83eb1226 0x2a445287ff0df2) (w 0x11cc27980210a62 0x1a4c2928527073e 0x1ae446786b68043 0xc636186990cc2))) (q (q (w 0x13f4031c2130a61 0x86010839f015f 0xc205bc76912f1 0x7b62a4803189ce) (w 0x1a6435c88a10d6d 0xc42d184e70b1e 0x1ad44a2876c8063 0x7b430e42078df6)) (q (w 0x2041b783cf0da2 0x25e2018c39f0062 0x18637c82e700c2 0xd6a0f6c4710f41) (w 0xe6c43b82618a56 0xd8c47d870c8517 0x18843b642e786c2 0x1b3408482748653)))) (q (q (q (w 0x1d441a3835e8213 0x16cc45842758e2a 0xd6e3c2876c868f 0x9d21b1c3b10179) (w 0x11241af42758fca 0x8e611d823886f7 0x100a11dc0470805 0x64c1d087c7064e)) (q (w 0x14ca0c9c3b303e6 0x147a1f5c52f076a 0x3ce1f8896f01e6 0x1c4c39988a70e75) (w 0x227c081864087ef 0x29a1fcc21f1092 0x64c06380cb0a4e 0xe7c10f81f3012a))) (q (q (w 0x1c7c1ee876c814f 0x8c0158166818f 0xae1d983e68047 0x32e27e84710a69) (w 0x13ea201c2250c6e 0xebc20d40cb8196 0x5a6238816889af 0x104c050801501f9)) (q (w 0x5606a811304da 0xe02050c3d10f55 0x25a4054816305de 0x35626d83a907f2) (w 0x3f608d83990879 0xbfa089c4931115 0x82c0ee4037806e 0xbfe105887685df)))))) (q (q (q (q (q (w 0x1ec21c0c2c10ccd 0x238c34544138436 0xe8c324443d8dda 0x147627486be8a33) (w 0x14ce1a783d30a81 0xdbc16780970099 0x82444f462186da 0x1c4412287248c4b)) (q (w 0x18de33586890dfe 0x1ee2320c44910dd 0x102439a46938a4e 0x1c3a366c7530e7e) (w 0xdba368c7030812 0x222a04bc09707e6 0x48a386c3d311de 0x42c23a472d8596))) (q (q (w 0x42e105893500be 0x11d64a187e506c1 0x1c5438980e912d5 0xd3c07e473b8e3e) (w 0x1d1c37d876701fb 0x19c417a86f08ea3 0x1c1c0bd874885eb 0x1cda0bdc4e30eae)) (q (w 0x125400b476989c6 0x1dbe2048768802f 0xfde39c83f70e69 0x1f141738959124d) (w 0x1ce62ef85dd0b96 0x4ba1b5c36b0e0d 0x1d9c3a98763090e 0x1dd61bc89aa825f)))) (q (q (q (w 0x21da3c2c52511f1 0x1dd4109808f074e 0x21da3bac47306ba 0x1dd438f89870042) (w 0x1e2e1e8873c8eeb 0x1ec2264c4c90df5 0x79438747958446 0x1ebe47785108f4f)) (q (w 0x3523d9c5250719 0x85444f89690fd6 0x13ec23785348f6f 0xbc427e47c189fa) (w 0x1e3a3e9c4710426 0x844052478f875a 0x8461a385de814b 0xab21a3c52f0f71))) (q (q (w 0xe0433447b989a6 0x4ec12381d88703 0x7144d34135826a 0x147c14d81cc8277) (w 0xfd412e81c6838b 0x7362718690838f 0x7a43e681010e59 0x208428386b28203)) (q (w 0x14343524247877a 0x1f14290824704bb 0x176423f85fd0c3e 0x121c41c89a30bfe) (w 0x4cc0b9424788d2 0x1dcc2bb83db026e 0x17643c0847f060a 0x11a424388390bfe))))) (q (q (q (q (w 0x9dc13c86390c96 0x9744d1869b048e 0x1f720b9c9a30d36 0x1adc36c83a30a4a) (w 0x26bc28386e10dae 0x139c27284dd02e6 0x8e611c877282e7 0x8e2123c64d0c76)) (q (w 0x8e212ec6570c86 0x97441a864b0c72 0x5bc1168235048e 0x10241e0882102e6) (w 0x1f144d18417077a 0x1e0426e85f90ac2 0x17f430f85210662 0x11fc25e831109ce))) (q (q (w 0x114c09885ff0bb2 0x11a441c86010bd6 0x20ec34e4173890e 0xaec35e422d8d4e) (w 0x19fc36188b50d76 0x10ca11cc6990d8a 0x1a1a11cc23909ce 0x19f4340865d00ce)) (q (w 0xbd438b40678d06 0x1fc433942478d9a 0x9de107887684bb 0x95213cc93910ed) (w 0x1c7c224844f0f52 0x1ada12ac6b50e8e 0xa6e27386b909a2 0x21da17ac3a310ed)))) (q (q (q (w 0xcdc37e4331842a 0x1f61d1807c866f 0x19aa1dec1390141 0x4e439087230142) (w 0x206c16a880b09ca 0x139437540a18fde 0x2860f880a085ab 0xf0627b83a704f1)) (q (w 0x19ec34b83bd0e3d 0x25fc35a87530e8e 0x7c428283c10142 0x24c427b83a709f2) (w 0x13e41d382ff0a46 0xeea050c52309ee 0x28429184f70516 0x139431b86a28517))) (q (q (w 0x9e414580a1077b 0x1f243b243c18a46 0x1c7c22484330b9e 0xf0435a87310cf6) (w 0x148c27c81f10516 0x8dc12a428b8142 0xa6c35a86e50df6 0x7c43e489390212)) (q (w 0x95627b838509f2 0x4e42ee822d0cbd 0xb041af85ed0f46 0xcdc20483d108d6) (w 0x914353406780ce 0x19c34687030cde 0x10443ed88ce80cf 0x1a1c36a8669045b))))))) (q (q (q (q (q (q (w 0xa6e35086e90e2a 0x1a2c35282bb0cd9 0xa6c03387330e02 0x83c11c4067848e) (w 0x141412a807d00ce 0x2841c284f90a0e 0x148c27b828b0746 0x19e29184f9093a)) (q (w 0x13e403383a90661 0x1dca033c52309ee 0x57416d81b1036e 0x12342a285b50ade) (w 0x205409c85910b26 0x54019811b0822 0x19ec37d869708d6 0x1d1c39887630dca))) (q (q (w 0x18d432386590d6a 0x140c283897f0e1e 0x1bac1168688802b 0x1b5c391866b0d46) (w 0x141c3f7801509ca 0xeb41d7839f070a 0x148c27b80670766 0x19c1cf84f904ee)) (q (w 0x13e417f852309ee 0x148c27b8067073e 0x13dc033839f04f2 0x91435d40158a46) (w 0x1a6433f86bd0cc2 0x3cc415844c80cf 0x92a03ec3f112de 0x286025804707fe)))) (q (q (q (w 0x26ac45c84e30865 0x11c41ae85230a62 0x19ca079c01508de 0x3cc3558691048a) (w 0x26ac45c801508e2 0x10cc4dd85230a62 0x148c29889ab1172 0xd7400a846f08e2)) (q (w 0x57616a86fa81e7 0x26aa0d8c3b70ff5 0x6de0798523108a 0x1a342db83431161) (w 0xf442f781ad0cde 0xcfc2f684550a36 0x1e443ce80ad051a 0xe8c098859b0252))) (q (q (w 0x1f744a58069070a 0x6dc4d585310416 0x5423884590a46 0x3cc0af82c10a0e) (w 0x138c39e40f386ba 0x141407981ad8e6e 0x3ce00a846f06d6 0x54a0dbc443038d)) (q (w 0x2c40d581c7801e 0x47423b81e903ce 0x1ba058c2a3053a 0x1be0f481e7038e) (w 0x1bc14281c50859 0xd4c058813b0896 0x54238851f04be 0x6dc1d187b30a0a))))) (q (q (q (q (w 0x148c0798797041e 0x146c269811e80df 0x54291806f0946 0x1ee2037c0f3041e) (w 0xd7436d40b18a36 0x47e0a489aa823b 0x11bc23884f5023a 0x6ae079801500de)) (q (w 0x24d41a0801305c9 0x11c40a480c3084a 0x1e5c282801508de 0x1bc079820f0a46) (w 0xeec034809a8187 0x3d41ff83210186 0x1354266803b0356 0x147c15482ad050a))) (q (q (w 0xd74282846f08e2 0x2c409d806f0f2e 0x148c00a80f3041e 0x96c23786da8163) (w 0x1bc00a84710162 0x3cc08f835d01e6 0x11c445c811c8163 0x1bc00a852308de)) (q (w 0x51404d40c39356 0x13d40ed82cb018a 0x28405880c304b6 0x148c3cb820f00de) (w 0xd74282801508e2 0x1b92037c53101e6 0x138c37d86b50f26 0x26c09c84308137)))) (q (q (q (w 0x28627186968137 0x1ec15b837d0136 0x11c422c887d073e 0x22e4037801508de) (w 0x141c29185311356 0x2b403e87408137 0x168437c88cf0156 0x1d741cf858d00f6)) (q (w 0x1bcc36e88bd0d56 0x141c04d87190ce6 0x1bc00a846f08e2 0x148c29889ab1172) (w 0xe7c4438804802b 0x26ac1bb80150fba 0x56298806f0a46 0x1e5c178806f1105))) (q (q (w 0x562918531002a 0x1aaa037c3050ab9 0x19cc39b87411212 0xfa41e6869c80fb) (w 0x2c63c5871e8137 0x13ea061c3810ce1 0x19f2062c4f7044e 0x1a0a079c69d0406)) (q (w 0x3ce079820103fe 0x3cc33281cb0cbd 0x1bcc27186fa81e7 0x1de43a28616823b) (w 0x1d4c1c8885a8277 0x5163b3876d0e1e 0x19e27380670d89 0x1d1c34b88970e1d)))))) (q (q (q (q (q (w 0xca43bb41ab8df6 0x1ae20dbc6fb0d6a 0x26c330869903fe 0x51c02580748137) (w 0x7dc36140758322 0x14144d741918cde 0x13f41108534838b 0x13f20e3c39f0f76)) (q (w 0x26aa0e5c263075a 0x141413181cb038e 0x20cc1c741cb80c6 0x7a60d3847b0842) (w 0x1d9c3ae84ad0e1d 0x186430181e90ec6 0x26e43c483cf0a22 0x13c40d381c505f2))) (q (q (w 0x11cc004850507da 0x141425381cb08b2 0xe7c0f641c584c6 0x7a61d787c08397) (w 0x1d9c12185d10d2d 0x102c1ea422788e6 0x15d42ad804502f2 0x71a116c5ab0b5e)) (q (w 0x14240e241c78042 0xb0423588188473 0x1f9c2cc424587a2 0xf4c123c249103e) (w 0x95615b88be8497 0x74212fc38f0ecd 0x111442642778fd2 0x87c1d487c7014e)))) (q (q (q (w 0x9e605486f8814f 0x2112145c0950795 0x29e00f80b3014e 0x272059c1f30099) (w 0x85400f806907f2 0xb043a640698152 0xa360d08120813b 0x1a5c35a820112e5)) (q (w 0xa6e372871f0cf6 0xaa2063c0c70e8d 0x19b2146c2ad051a 0x1c5214ec66f0812) (w 0x1b5433486e911be 0x19da151c71d0e26 0x19ec333866f053a 0x1a2c1eb8686853b))) (q (q (w 0x19b449386788553 0x1fe437942bb8cd2 0x1a4433987070eae 0x3e00780de8597) (w 0x162008c01101bd 0x118c22b40598156 0x37e25781728157 0xb2a06ec50f01b9)) (q (w 0x21c0ea41738d2a 0x7be20781ee810f 0x119c24b8137116d 0x17242ff88308597) (w 0x119c16084970376 0xecc27e41bb8722 0xb6e1dc879485ab 0x11c404d82610061))))) (q (q (q (q (w 0xe7c24f81ed0706 0x26e10980ca8063 0x2122172c3b30a01 0xea403443058222) (w 0xc861db864880d3 0xb5a198c0ad02a1 0x46625984c30232 0x1fe03f81070021)) (q (w 0x3e03f8107001d 0x69409681770fed 0x1f8c0f3800f0466 0x9440cf82050502) (w 0x7cc2958824801f 0x1fe04a83b3112a 0x41e14182850075 0xc2096c3ef0fc1))) (q (q (w 0x1d52018c39f130a 0x1ea0bbc7490916 0x138c0bb419f90a6 0x252a0bbc50f0652) (w 0xe7c42941e78262 0x1fb410a807a83e7 0x1ea102c39f09fa 0xa061cf82150416)) (q (w 0x242a141c2950a29 0x107c48742098412 0xb5e20e839c852b 0x116448c80a10d21) (w 0x57c1d9821509fa 0x1fc121811d02ee 0x13f42a18471003e 0x1fe1d9821505ee)))) (q (q (q (w 0x28629683df0a39 0x127c053877b0cfd 0x28435c84e90d7e 0x1b140bb86c708ba) (w 0x16f2050c07f0d76 0x89410f867f1232 0xcec35c8543016a 0xac22f867e814f)) (q (w 0x1b1405080a70d8e 0xb2015c17700fe 0x1f142288511056e 0xbc417b402d8bd2) (w 0xe8c478407f8a62 0x29e24480aa8143 0x14c2055c13b0d2d 0x11ec29040b583c6))) (q (q (w 0x249420e802e82bf 0xe8c05a828f052a 0x1b3c2c28696805f 0x2d63b686fb0ea6) (w 0x112439e83d70ee1 0xd92178c76d0ea6 0x112a19bc8b70762 0x25c48d878700e2)) (q (w 0x107416940718746 0xac41f7832300e2 0xa22038c02f119a 0x157c0c6814f029a) (w 0x25b4298829508f2 0x13cc038844106da 0x1c61d1802f006a 0x14c205ac0b50ecd)))))))))) (q (q (q (q (w 0x1c61d180710fda 0x4fc02682cd00b1 0x26440d081670286 0x82c3f68479029e) (w 0x110401d891112f2 0xdfc20e841f087e 0xbc01a807101ce 0xdc202cc3a3012e)) (q (w 0x1c64bc830d05a2 0xe8c073837f083e 0x13ec10e8478812f 0x1661d180590f76) (w 0xe8c02c802f00f5 0x23b2030c02f00c2 0xda4030413f8746 0xe8c27d87bb027e))) (q (q (w 0x17844b3855480c3 0xe8c1c487ba827f 0x25c4bc812c8287 0x39c1bf841f0286) (w 0x18601783a300c2 0x7fc0e987db0525 0x25e005823704de 0x25c3b685d30df5)) (q (w 0x6bc0d18483034e 0x90c15982690046 0x11e4331814f02ce 0x8e040803509e6) (w 0x1bec3a980ab0ecd 0x4ec34840ab8eda 0x4ee12f812d89c6 0x6f4285809704d1)))) (q (q (q (w 0x4ec34780dd0e9a 0xacc05589af0016 0x8c27e82130486 0x12ac1688013028e) (w 0x124023803b12f2 0xdfc09f841d083e 0x149429783a301ce 0x2043c488dd00c2)) (q (w 0x4e01780591222 0x1244b386310df1 0x244400982b105a2 0x4e02c802f0f12) (w 0x262447b885106e1 0x10fc1f783f30f0e 0xe8c02c80610026 0x4c445f4013805e))) (w 0x11e1ee87aa8047 0x604880010335 0x132c0bf81990a79 0x49898a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,427444172193749217512109798307643250638869),(3,254427066361588396300845661517396213053130167845699588),(4,129758010237125),(5,12885942336),(6,128108004597946),(7,8634058117330259861685),(8,981891931754954907),(9,9187559536327413899464),(10,16980582641),(11,255176816935722839364906695775913409203653608999321640),(15,13423149193),(16,1139547609352544425),(17,13134824931051344265257),(18,14056905430107817418793),(19,37783101291044111387164719),(20,10256777044239291965458),(21,75264524655613615191072822),(22,1032517256329337447074457518181),(23,136904298913945),(24,5050916748533832085824540741984381),(26,13423018121),(27,75263602201309745218134169),(28,11275534473),(29,13825851550),(30,9335174021312796876981),(34,15089778950057228369924),(35,37782510914144219571716121),(36,4103490942106170434016579903012271205191385092),(38,13691617436),(43,14794640053176776130566),(44,75264487721594174664409269),(45,14020088508102268690485),(46,14362329191),(49,16711622825),(50,84628312650745602659000328),(51,64080447956958929583538303),(52,5050874653434450910525082240876697),(53,4103490942438558622028691486305885560546312196),(54,13134590746069744132137),(55,17780270328602092265278209970992627716),(56,534854479798351159825108500631),(57,13134644787066249257001),(58,5192893615759725761635405052289186),(61,616559429491437895255252697240),(62,102766959790472186743799893),(63,136905372639425),(66,1393950400817067627923708945881330515504578564),(67,11363577186163292930067),(71,75264192533154947518505086),(72,10182981046451145187346),(73,279804977834532940315026071577),(76,136904231837908),(77,76171514123195422036385961),(78,1080925488924926021),(80,1121520016703365303),(81,10773348923201055662114),(82,7010586999661312336025),(83,37783101309059609408217129),(85,9298239982624574521397),(87,136904768684201),(88,981901275455823965),(89,75263491502819907724320904),(90,76171181937668213879849019),(91,5050852369908838128498751919284373),(95,1121517267789979801),(97,954873082366435352),(98,633900564638689238027324522648),(99,1135030265627787357),(101,76171514123195422036394153),(102,114857251103395487124193406),(105,15121510078609214046209153087049875460),(106,616561847601340544345871655065),(107,12080635956),(111,314470926080948848466913116201),(114,15495828025202067570717),(116,8855446078258770772049),(118,8265114239652265730206),(119,114856808138313647308636219),(120,15532721522146183782436),(121,864790095777169465),(123,9298154414233064259749),(124,11585118262331840045098),(125,250083535267882065161221439529),(126,106389641527147772022104089),(127,13423149161),(128,5192923323901673228366377509101720),(131,113262651236535),(132,105565600006207),(133,9187302806956243435679),(135,14020606465495427686492),(137,14020088508101866299483),(138,7140101456227233525095251621126152),(139,693273021504083733080027897864),(140,263407994179478035778405889610805321551109998898102276),(142,1572928),(143,139104932602009),(144,1080961229026295973),(145,1008894837821505688),(146,4612100385330925314068),(149,96718234970215894344867865),(150,50779570459821230170578997),(151,594281948913591324386609922068),(154,28135032809709213965315388573732459634530516516868),(158,11215908654132681343016),(160,1121514518205505689),(162,76171181973666219808227413),(164,1139547609352380569),(168,64987179291726390381420702),(169,95668787273890),(171,732891939054790170753278222374),(172,255046175978743024162051489800),(173,732894659248564768110910160904),(174,14362869824),(175,14094393464876050399294),(176,76169410870062361577431093),(180,9187564022331767832712),(185,732933046185684413472217808932),(187,15704498285),(188,1342104578082299938),(189,72542928446517719602004053),(190,14020939695025891532845),(192,11806208971939237896224),(195,1121502422638174372),(196,111527576260495101869236249),(197,1878069771338784859),(200,8264961083723387183157),(201,623997043697212405267184165000),(202,309519166034519324153791078441),(207,5050916743698128807373722437034136),(212,66196621548103743476334632),(213,7464481391734789853505520699015272),(214,1785946),(216,1153058408905482393),(217,128650444660839),(218,9335007374381346177113),(219,114857251076350799212691581),(220,111225787599531549472956457),(221,279804977834523939713378164781),(223,11216124826914795126824),(224,13134568225872584024105),(225,126037305911864475790409829),(226,1121528264315855017),(227,75264487753124319992651945),(229,9187564034429348651177),(230,11275329576),(240,1121528813467656393),(242,1896131999811838005),(243,64079857665652720261070885),(244,76171514123193773372997816),(246,1121528812863398057),(247,106390158035981836895903769),(249,9187564034429348749493),(258,75264192528651898653802679),(259,93096586134129689024200724),(260,959370087005331609),(262,4612154448320481894477),(264,874017103053775739517132939289),(267,96718677547956825762406441),(268,7933059328929609195673),(275,881488572458948371001063227517),(277,84630378686081858195890196),(278,258937625890162415602954175163537931741801187295412228),(280,792339659780599849739247616032),(284,136905305579689),(285,9298167940976811278509),(288,4237314471934450431324449677973685030027837444),(289,1474612),(290,32644723808797074385346601),(291,4612140932571649712169),(293,37782658542159247035506729),(294,1711436584655953965),(295,1711436584387518493),(298,13134969046239419899940),(300,112163139592373),(302,376364603130247515861154275381),(303,1966192),(304,1121528813937500375),(305,16711901396),(306,636377653938227529931797471385),(307,1711436584656314445),(308,1523770),(309,864791190858883131),(314,115158449414511533136543836),(315,4612100382582213353508),(316,75263565330339046247293081),(318,21103076649220553042591711637287256068),(320,75263565330339046180200631),(321,37782326356634788933599264),(325,959367338091905177),(326,633897842784581568847011946656),(327,1490998),(330,1013428677844066463),(331,10201587736),(333,524942798349197871658029785196),(334,7140002459412134551400249712877592),(336,9334921801040624099485),(337,41875225666782005251897739189076607032),(338,4612167960768899620909),(340,8043735271625733152808),(341,8855491120852114587733),(345,1245208),(346,70125077064037075755761816),(349,114857251004304198411452440),(354,1459212463790161989),(355,11953940561512800755778),(356,2028448957263903506902800960454660),(357,107598567364772951415431209),(362,1121523864859771033),(363,1013428127954231497),(365,1139547608412856473),(366,111225344864161332093001769),(367,14362787966),(368,819738698890780713),(369,846777347407716521),(370,9187564043775197585561),(371,102767992727026588623478804),(375,1121499673590669460),(376,623987674079320932294320783445),(377,12214845527),(378,136904298930358),(379,1121528812863496375),(380,87),(383,136903560470709),(386,9187446923242824073249),(395,12986944728738331992133),(397,129661279064764051601571908),(398,1008926177526521949),(399,1139547609419489463),(400,1139547610493493401),(404,138554169606253),(408,64987179291726390381420695),(411,484618586417648764907407025725172475306052),(412,16711950553),(413,1121528811856863385),(415,465521072037195040879454888009),(419,1121523865665151157),(424,12396644407632502292552),(426,4612100382032457539620),(427,15771615356),(428,32644797613788317690273865),(429,1135030266030440541),(432,12544348970109601751060),(433,5679530305664064955387258519887880),(444,1121514518205628585),(445,102766516987519933581295701),(449,136905372475561),(451,1008923978503487577),(453,93094372344652875566645301),(454,1153058408905498777),(458,1135030266031145053),(461,1153058409375260853),(464,968391031027835033),(466,15532726016948979802185),(478,64685353669688806492799103),(484,105565330792512),(495,1153058408234492057),(498,1711436585461522509),(499,1121515067961319577),(501,1121520015763841193),(507,76171182081803196117499977),(508,616561847342982539574571638920),(509,1753190),(510,1135030266232520916),(512,986393879966974020),(513,76171514123195422036271257),(515,123159933796447),(520,11363649248705535975465),(521,1139547609419489461),(524,1121528813467279513),(525,1121528812863561921),(528,13422813256),(529,38085332777476264607260713),(531,12214845543),(533,1121520015763841205),(537,7822320306145646018686),(541,127247264501416264691261465),(542,93095331755526077289029685),(547,111230030598375278671396929),(548,116561655349317),(560,14794631044877875544068),(570,4612172457220829257748),(573,131957099847791),(575,13355951676603929239626),(576,562164749229097569010686127702842412154884),(583,1491044),(589,1711436585461309485),(590,16711622837),(592,2271899778577775211282198008299524),(594,1135039055815106663),(595,138554573168874),(596,14056927951404959334448),(605,314474552489432264189546004505),(607,1058415189248811109),(612,7464402141204233079512767224422441),(615,7822284278447064383545),(619,1121528812662235329),(620,15033426016),(621,1121523864993964185),(623,14020088496006164389947),(624,3320792278522405650501),(630,111230030706484760546230380),(632,1835104),(649,12986944727088997507152),(652,1139547610493493463),(660,34156102462255343195201561),(664,182),(665,309519166034519324155938824265),(667,14351864145614343290884),(668,32644834507274265884655636),(669,37783101282031965806698569),(671,14610163604140780027908),(672,37783101322573159686963280),(675,3514709),(676,3547457),(677,3383611),(678,14020088499304699224117),(679,14315015698961427202052),(680,14499483139698522718212),(681,3547417),(683,14942204997467551956996),(684,3383643),(685,14351918195407746891782),(688,3416379),(689,3252501),(694,3449113),(695,3514649),(696,3416411),(697,3186971),(698,3186987),(702,3449129),(703,1711436584052072507),(704,3547433),(705,4612145436171277082665),(710,3416373),(711,3449141),(714,3547445),(715,1153058409375342775),(718,136902687924377),(722,3023169),(723,1153058409979224233),(724,93091900251240875556249641),(726,1711436584387567645),(729,3449161),(730,3481929),(731,3514697),(733,3187019),(736,14020088508101865988149),(740,1878051628054650948),(741,3449173),(746,37783101282013821784203305),(753,3514721),(754,131954818138217),(756,3416421),(757,3449189),(758,31435797966662797806305316),(761,3383659),(762,3481963),(763,279807698323495990642088517673),(765,118761551593629),(769,3481969),(770,1121528813937238199),(772,2292184664666115886695801392857120),(773,1491070),(774,7822284278442500808763),(775,6490965352095059700885056257687612),(777,1711436584052023349),(778,13135135692071627456580),(783,3383679),(784,8117540287063193460908),(786,968378385771700377),(792,106663500767381),(793,465521072037190537279827517513),(800,102766959772475383641784445),(802,1491071),(810,96718234970215894479085593),(813,911196410661818223632375914561),(826,864793395117137981),(841,1139547610493231285),(842,131954818482281),(855,14362132535),(856,8855491120852920500350),(869,864793391560179775),(872,1008916274069856328),(873,1121523864993865881),(879,1121515067961434281),(881,11364059142800201285734),(892,9187446939738653106326),(898,1121513418693976233),(900,111225787599531549674766384),(902,4612172460519766843466),(918,8264970106869923430552),(919,4612194980716792545321),(924,7160314572321919689082770851299413),(925,7140002459412134605469835735007316),(933,107601777508084738412945472),(935,954873082366664793),(936,871582331471090696705207246873),(940,248),(943,532378296971744604511410651300),(944,1139547610493493461),(948,14630772826),(951,119855291048031),(952,4612194982366664163396),(954,1139547608412659838),(955,1711436585125814325),(956,14020088508101866037301),(958,3481957),(959,13356005719799457685578),(960,13355951676603929239594),(961,2711877),(962,1139547610493493449),(964,1121517267924459716),(966,11363757331797856657444),(967,1121528813937500373),(972,1139547610493231287),(973,1711436584387829820),(974,1121500773102297254),(975,1121520016636420289),(976,1121523865061073065),(977,3416405),(978,2793801),(979,1896132004778328117),(982,1121528813467664553),(983,4612172458870365184074),(984,1139547609419489464),(985,1139547610023387289),(986,14362337380),(987,616561847342982541223973527705),(989,1153058409375523029),(990,1153058408234655928),(991,1121523864994226360),(992,76171514123195422640439480),(993,1121523865665331393),(994,3416445),(995,990910679572979865),(997,1121500773102297238),(999,13134644792563942072356),(1000,1121515067961417897),(1001,1121528812662087849),(1003,30830486434547406045691932),(1004,1153058408301600949),(1006,1153058408301519029),(1008,1121517267924459668),(1009,869297544769233046),(1014,1121523865061089461),(1015,1753188),(1017,106389641527148872540430368),(1018,11585118262331840045082),(1022,1121523864993988761),(1023,968391031162069145),(1026,1121515612683288660),(1028,109959619354665),(1031,1121515610938540118),(1033,14093884489946221781051),(1034,32644723700696387932299305),(1037,117659824807988),(1038,11363577191111565156377),(1039,1711436584052072501),(1040,1711436585059000412),(1046,117107921231941),(1048,111225344855152483302449200),(1049,111225344864161882050404425),(1050,1121499673590669476),(1052,111225344864161882050142249),(1054,1153058408100274329),(1055,106389641527148872808964169),(1056,106389051217826615239647257),(1057,1121523864994128056),(1058,1153058408234393753),(1059,13134568226422339837993),(1060,9187446923243293974664),(1061,37782510954696409776357408),(1063,1603372184301797477),(1065,1121528812863496373),(1066,1711436585461702748),(1068,37783101309053563638030404),(1070,13134590746619634556996),(1071,111225344855152482161532969),(1073,257522057127387094765193830441),(1074,257522056942901639629588832297),(1076,12544240887017348177993),(1079,102766959772475378675720260),(1083,1753270),(1084,111225344864161881848815657),(1089,1736788),(1091,14228119636),(1095,981901275388715101),(1098,1153058408100192409),(1100,96718234826099056934559785),(1102,9187379370342488735798),(1105,999917878961954969),(1106,999917329071923353),(1107,4612194980717128228937),(1108,12544222869869589602329),(1109,106389641527148872808865817),(1110,1121520016569147575),(1112,812120101089506725772176728089),(1116,1153058408234410137),(1117,4612122914324849532953),(1119,13134545706772720853028),(1124,140754200232117),(1125,812122821504678280811610710041),(1126,128106796474565),(1128,96718751551107552183230505),(1130,136903694680169),(1131,1121528812863496361),(1132,990910129817329860),(1136,792320013149539043741066928153),(1138,13134590746069945851972),(1140,1139534415280119956),(1144,1121520016770474167),(1145,1121520016569147545),(1146,1342130966160039973),(1148,1153058409375604937),(1154,14020507397294648033377),(1155,15532644956004581548073),(1156,12544222869319833788441),(1161,1008928924963709084),(1162,1121515067961442473),(1163,32644834507274265884696596),(1164,37782916828106973918961705),(1165,1121520016770474165),(1166,1121520016703365301),(1168,13356014728647979868202),(1171,1711436583985127484),(1173,37782916652445147639250992),(1176,1153058409979584713),(1177,13134590746069744394313),(1178,828762948025729174),(1180,1153058409979240617),(1184,14020088508102268952661),(1185,1711436585126027349),(1188,13134644789265474297892),(1189,64079857665652720261169304),(1192,1711436585125814331),(1193,89464679944441726964629529),(1199,7822248249101296885912),(1201,1711436585125765173),(1202,11363577188362450542617),(1205,106390158162085375443140688),(1206,123709890928812),(1211,819747495520706613),(1214,314474552895283151809292992537),(1219,1121513418693992617),(1220,1121518367436087494),(1222,1121528812796453057),(1225,118761551200349),(1232,1914087023015657508),(1233,34156213169750180115161129),(1236,1135026959710658645),(1237,214),(1239,2064508),(1240,1753215),(1241,1032279),(1242,1753214),(1243,123159664648287),(1244,1753174),(1245,1040484),(1251,869298094457921700),(1252,918840439138066596),(1253,792349332072929287970629664830),(1267,1711499815500619836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1866862,get4 s1866862 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1866862 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18612d828d03b5 0xbba04bc4af08fd 0x26418e40dd846a 0x144204cc3a3073e) (w 0x2641d483a704ea 0x203a073c3a3073e 0xddc3a180e70926 0x1e0c18540e78746)) (q (w 0xc5c157832d058e 0x10241e1896b1156 0x4fe3a8870e8277 0x50e20488ab04bd) (w 0x50c34b88cb0ecd 0x1e8c2da85dd053a 0x8420a1c35f0b9a 0x1c6c343873b08da))) (q (q (w 0x3a60a1866901d2 0x9f4185800301b1 0x153c29085730b76 0xf9419684c3030a) (w 0x10d40f785150a22 0x185c07283c50786 0x172c30f85590bba 0x199c1af85c70f46)) (q (w 0x18a4327870f0dfa 0x3a431e870b0da2 0x2154089813a8007 0x114a06cc5d70c2e) (w 0x3642f5813b08d2 0x394257848081cb 0xf0c180832b090a 0x249c13486110ab2)))) (q (q (q (w 0x8d412882590262 0x1a7c04082ef03be 0x3642e5890906c2 0x193c314863d056e) (w 0x46c37384350686 0x216400140d9886e 0x2272001c6fd0e16 0x78c21b80d90236)) (q (w 0x37604080dc81b3 0x24241b085150d3e 0x177c2ee85cb0f8a 0x1bf4333800301b2) (w 0x1c2c368870f0d0a 0xc2a001c50f07fa 0x11b42df82ed065e 0x192c33e80450066))) (q (q (w 0x24241b0808105de 0x194416440d9869e 0xf0c07082af01b2 0x126411a801d078a) (w 0x144442a8113030a 0x16cc3e285710a2a 0x25ac2ef85dd0b96 0x3a4224834f0812)) (q (w 0xe8c04c80e70006 0xe141cf83a70752 0x7404e871a803b 0x264073800301d2) (w 0xe7c1d383a90746 0xc07480c3070a 0xe8c1d483a7070a 0xe0738099073e))))) (q (q (q (q (w 0xe8c287839f07ed 0xe00183a70e02 0x1d5c23d89a30ea9 0xf435587490a06) (w 0x7637986df0d22 0x1d7204cc4a50eb5 0x27612f81b308f6 0xd7a061c3ad1235)) (q (w 0x1cb206cc2c1072e 0x3860808061050a 0x141c35a881504d1 0x22b41d686fb0fba) (w 0x23448b40e58a4a 0x3a610a82d481cf 0x22c407e80811059 0x15bc2db85e3017a))) (q (q (w 0x11b408d8399069e 0x1db2080c2030066 0x98c39e413b8a0a 0x12241ae851107ae) (w 0x1a5a0a1c7630ece 0x1ad433d82210a52 0xe8c48e83df09f6 0x26d43a987630ece)) (q (w 0xe6c35a41478a4a 0xc8433d82f3011a 0x14941ae85e5025e 0x4be3c285190e62) (w 0x14dc04181b10cf5 0xc4c18383d90a9e 0x11fc1af816d02e2 0x14e42f985470f02)))) (q (q (q (w 0xb040da85e70bde 0x18d432382e91266 0x121c292835d0cb2 0x14c20a6c50704d2) (w 0x534387803d807a 0x4d20a6c4590ec6 0x11fc04383070606 0x19ec2f98595011a)) (q (w 0x4e43d985e70be2 0x1a5c21381c103fa 0x18d432384730eba 0x1d8c24386fb0cb2) (w 0x1d9c0a3814d0d6a 0xe5c0734087813a 0x1ecc017887681cf 0x1c3c073867b026b))) (q (q (w 0x121c0a686b5010e 0x1d8c3b3809d0ea6 0x1db439e812f08b2 0x13b2043c1430276) (w 0x17fc454867b05b6 0x7042f785e90a8e 0x4be34b87530e8e 0x101c09880d51295)) (q (w 0x17ac2408453080a 0x1bec43c86010bfa 0x121c32c86350c8e 0x1d1c058873d0ece) (w 0x38206ac20b0d2e 0x9a406a852705b6 0x4bc35a85070416 0x1a5c122870f0eba)))))) (q (q (q (q (q (w 0x1d4c3b3848708b2 0xd743a380b10e7a 0xd7423986b0825f 0x50c097860a8287) (w 0xd7404e89050eda 0x1d4c3b384870e8e 0xd741318763010e 0x1d9c4a0813a825f)) (q (w 0x4ee04387470ec6 0x1d1c3b389410ed9 0x51e3cc84268287 0x1ad428380d504d1) (w 0x27437d85310bee 0x121c3ae869708c6 0x1d4c0a387630ece 0xd743ae82ab0eea))) (q (q (w 0x21c097813b0286 0x40430340878ec6 0x40637d846d0992 0xab408182a10245) (w 0x149c10d825b054e 0x201418f84268207 0x1bec27481238eba 0x4be3ae8767037a)) (q (w 0x20d209dc02100b9 0x180411a85eb109e 0x1d4c24384c70c12 0x1bec29882030236) (w 0x1d1c3b1809d0826 0x1d743b3869708c6 0x48c21186fa8287 0x13a440281430d6a)))) (q (q (q (w 0x19ec09d8697025e 0x1d7404e87670ec6 0x17ec48941238e3e 0x1b3c13c88a51092) (w 0x5541d9801f09d6 0x994422412f8eba 0x1d4c24385f70d6a 0x1d9c0a486fb025e)) (q (w 0x27402e83b30eba 0x1a5a02ec7630eba 0x1d74091805d0276 0x88c27e405d8e3e) (w 0x2fc1b681b70012 0x44c410873d079e 0x1db43a38753094e 0xecc3b1876700ba))) (q (q (w 0x70a05fc0870e3e 0x17ac03686b50436 0x40441986010bfe 0x13f2080c4690912) (w 0x5e411480cd0436 0x161c2df8309000a 0x155c02283490df6 0x6e438484c510f2)) (q (w 0x17cc2ff877f0f02 0x2422885e70bd2 0x1c3c1d7836d056e 0x71434b84690202) (w 0x1cf41e783e307c2 0x1d4c25381131042 0x1c7c32c8635013a 0x1743b684890e8e))))) (q (q (q (q (w 0x19ec3b18767010e 0x14944644005817e 0x21c38f8005075a 0x1bec1108696808b) (w 0x74c0ea82370272 0xadc22885f10b2a 0x9a4474836d0102 0xfc427d850703e2)) (q (w 0xeb429284f708b2 0x1402286b5017f 0x1d4c24380870e3e 0x182a022c7630ece) (w 0x1ad402d86fb115a 0x1d9c043871f000a 0x336022876d0ec6 0x17fc01682ff0385))) (q (q (w 0x27434b844708d2 0x121c06680870e3e 0x1bec3b387630ea6 0x26d2022c0450eda) (w 0x246c022870500b2 0x21c38f8005075a 0x14cc3a34005819a 0x1c7c01080130eda)) (q (w 0xde438785e51266 0x714243873d1356 0x1d8c3b3809d0ea6 0x87400286170bd6) (w 0x1d9c41c86fa808b 0x1d9c419874680b3 0x104c06a8530810f 0x1c3c1e28407074e)))) (q (q (q (w 0x17412283d106ba 0x121c30885590e8e 0x34c022869708d2 0x191c181865902e2) (w 0x141439e847f060e 0x1d9c3a9878102da 0x1d8c00286190bea 0x18d42838269013a)) (q (w 0xb7a01ec03d019b 0x24cc38f801301ca 0x17ac066803d0e1e 0x11434b80050c2e) (w 0x1d8c3a98767090e 0x246c1da8448807b 0x102c24040cd8186 0x31c04282630e7a))) (q (q (w 0x196431a86470e3e 0x2163a3876d090e 0xd74270822d0589 0x1c242628349010a) (w 0x5bc0668747010e 0x4dc188818704d2 0x252430a81310266 0x11a401e876d00b2)) (q (w 0x1d4c243878108fe 0x1d9c04e80450d2e 0x196431a86470ec6 0x17d430186170bd6) (w 0x1430885590c32 0x1160368752807b 0x1d9c00286170bd6 0x16601e86b50ec6))))))) (q (q (q (q (q (q (w 0x1cf4484859d0cf5 0x185c2e5871f038a 0x1d1c01e86b5000a 0x21da042c0590d2e) (w 0x11cc04281c7130e 0x21a02cc0590d2e 0x27402c870f0bca 0x122400286190c06)) (q (w 0x1663b187670eda 0x10ea042c1e50d69 0x1a5c1f586fb0492 0x17ac33d875300da) (w 0x21e3b3876d0d6a 0x1d9c03683e70d2d 0x1c3c04387530746 0x1430b85eb010a))) (q (q (w 0x1643b1803d0d6a 0x1a5c053875c80db 0x216479859d0df6 0xadc3a9885d0eb9) (w 0x7fc103808106e2 0x19ec1d184890df6 0x1d9c35a876d010a 0x21411387c2810b)) (q (w 0x17ac03680130eda 0xf400286170b1e 0x1664da80590ec6 0x172022c0450d2d) (w 0x7942438933017e 0x17ac3b187670ea6 0xf435a80050c2e 0x1dd4022405d80b2)))) (q (q (q (w 0x1ad402c805d0e1e 0x1430b85eb007a 0x24c2002c7670ec6 0x138c00e403d8a56) (w 0x7601e8531076a 0x12022c12d1375 0x17600a80598a06 0x1b61da88f10c15)) (q (w 0x1b402cc0590155 0x1ad2036c8f908de 0x1b61da806d1192 0x5d413680cf045d) (w 0x17142ba855b0aa2 0x4cc18a83510b86 0x1f3c03984510996 0x12cc2f586030a96))) (q (q (w 0x9c30b86190c22 0x9a411e8951032a 0x142c0de849308be 0x1bec3b3800508fa) (w 0x10bc17487530eda 0x191c31a86590d2e 0x1b429585250a5e 0x142c00240278eba)) (q (w 0xb842ea406d8982 0x246c47888f30d6a 0xeb403682690d2e 0x21623c87ec80e7) (w 0x1cc05580b50d6a 0x9a401384c10a1e 0x2d2039c3ad00da 0x130414d891d010a))))) (q (q (q (q (w 0xe8c01382690a1e 0x142439e4087805e 0x1cc429d83d7014f 0x1b4039871f010e) (w 0x13043878493000a 0x13040028357004e 0x1f74305406d8ea6 0x1d9c295833900e7)) (q (w 0xe34298408780da 0x1d9c29580270866 0x182a043c08700da 0x1b43b3852b071a) (w 0x2044c985168157 0x92428581d902ee 0x22b42d486fb04d2 0x1df436785950c32))) (q (q (w 0x56445f814b0be2 0x19ec03d8033056e 0x1c3c27d81f10156 0x1d741d6852b004e) (w 0x1d4c09c80150eda 0x1ad40368767010e 0xeb403989ab0d2e 0x1b43b3852b010e)) (q (w 0xdfc0868070804f 0x67a036c39f1312 0x142c1344071873e 0x70c2bf876300e7) (w 0x80c05e856b0f8a 0x1c43b686fb0236 0x11943a98479002a 0x1d74102828100f6)))) (q (q (q (w 0xcc01387470732 0x182c34b870f0cf6 0xdc40408789079e 0x80c05d4087873e) (w 0x11e43df40ab8236 0x1bec05ac20f05ee 0xbac2dc85530156 0x1d7437c8465013e)) (q (w 0xe6416c8087056e 0x19ec01980270e8e 0x182c1cf86970e1e 0x2d61cf80b4810f) (w 0x2ee3a387f30ecd 0x11943c482b70801 0x10dc3ae83cf06b6 0x15b42ef80bb002a))) (q (q (w 0x2d437d811b0156 0xdfc4c4809f080a 0xe641cf860b010e 0x19ec01980270e8e) (w 0xd82043c6970e1e 0x143439e892701ba 0x22ec2bf86b504d2 0x1db438f87a30f8a)) (q (w 0x67410b40b5802a 0x15a42a8805702ae 0xa4199834b0ace 0xbac458843700ee) (w 0x45c05580bd022a 0x15ec2d085b10bba 0x46c01983990ad6 0xcd400340298406)))))) (q (q (q (q (q (w 0x132403b819d0266 0x1940ad89530caa 0xb2c08b80ab017a 0x154c2c085490c02) (w 0x16e42d985e90f46 0x112404988b10b62 0x1d9c236834f0ea6 0xe6432c86350c8e)) (q (w 0x46c38f870f0066 0x19ec37d82030e8e 0x112405a8028800f 0x182c0f187531012) (w 0x1c00a876d018e 0x196431a86470df6 0x19ec1cc83770d2e 0x1c7c01387470e1e))) (q (q (w 0x1df40114007810e 0x17343a9875d1296 0x19ec1cc869706be 0x31c38f87470e1e) (w 0x1c1078087004e 0x185c30982688047 0xd9c04f85cb0fc6 0x83c100808d0172)) (q (w 0xa401186b48053 0x1d1c1cc85c90ad6 0x1a5c387867b0066 0x31c3b680070e3e) (w 0x17b2003c087004e 0x112400340238262 0x22c2003c531010e 0x1d4c22488690f4a)))) (q (q (q (w 0x1d9c058846d069e 0x1c7c00380150a0a 0x1a5c33d8399010e 0x1e38780270e8e) (w 0x6ac24a81190eb9 0x1e8c30185dd0992 0x196431a86470b9a 0x6ec34b846d0722)) (q (w 0x52437d870f0ea6 0x1d9c0138747000e 0xe44224835f002a 0x9c1ae87470e1e) (w 0xa428480b08053 0x9c3a38015000a 0xfe4298402986ba 0x21940a286b510a6))) (q (q (w 0xe4400383a9003e 0xa406387470e1e 0x20243a9835d004e 0x30437c40298d2e) (w 0x19602e876c80af 0x17ec489852d08f1 0x3a413c88491146 0xa438f860b112a)) (q (w 0x7c01380070752 0x142400240079356 0x1c13184d70053 0x21e078861680ef) (w 0xbf2049c2630161 0xe41b68151064a 0x1f2c312875f015a 0x4c40ed89c9053e))))) (q (q (q (q (w 0x185c15b85eb0f9e 0x1cf41ad81130e5e 0x1d9c3b6853100ee 0xe9c4c684130fb2) (w 0x1d1c34b821b1356 0x1d4c3ae8007004e 0xe9c02e87c080ef 0x9c29889ab0416)) (q (w 0x11a03bc077000e 0x4e419d867b0402 0x98c05882470df6 0x44a023c71f0e8e) (w 0x11c3b34087810e 0x1cf43ae8139010e 0x1c032874704c6 0x1d4c03b86b5004e))) (q (q (w 0x21c05340478d2e 0x1d4c09c80270e8e 0x143b3875d0d2e 0x1ad402383af0836) (w 0x141ab800700ee 0x1c02383af0836 0x1dc35a8059000f 0x1d4c1948918804f)) (q (w 0x9543c440598eda 0x26ac2c883cf0efa 0x142c134878d06aa 0x9c00a876d00b2) (w 0x11c00386fb03fa 0x1ad409c875d08be 0x1e34b875300ee 0x86c42180279362)))) (q (q (q (w 0x1cb402f8120808f 0x40c12d806103b6 0x16610d852705b6 0xc2a02fc76f09e1) (w 0x34c1344061857a 0x4c40998137030e 0x8343b88453057a 0x18442f58559078a)) (q (w 0x194c31f85110c2e 0x124c34887370c5e 0x97c4dd826309c6 0x13c41ca805f135e) (w 0x116413180591106 0x1442023c007008e 0x16627184931352 0x1a023c42b008d))) (q (q (w 0xb0c397406589c6 0x12e42ad85c306a2 0x1864301883910be 0x105c20a849300b2) (w 0x194c31f874908d2 0x1944d486910e6e 0x98c21782e9135e 0x220c00380470016)) (q (w 0x16ec030406584be 0xc3c1a885c30ee2 0x1ebc30c860310be 0x1d24234849300b2) (w 0x12c44d486910e6e 0x220c2578099096e 0x124c254805880c3 0x1a443a481bd08d2)))))))) (q (q (q (q (q (q (q (w 0x97c03084e3135e 0x98c005888300ca 0x10bc02382e9000e 0x9c1d388c880c3) (w 0x9e02380610a6a 0x11e1ad85150ed9 0x98a030c5790145 0x14c400380290fa6)) (q (w 0x1f5c27186588053 0x13c021803f0082 0xad201fc05300a2 0x8840e483b3075e) (w 0x182020c8d708e2 0x49c12f85570ef2 0x74c0eb81fd0036 0x28c249825e8037))) (q (q (w 0x10c20887b48087 0x2440ff878d024e 0x2041e7835d0fc2 0x158c2ab857900f2) (w 0x3e400d80190a7e 0x5f401f823f0b1a 0x158413787f501c6 0x1f143bb881f0632)) (q (w 0x36c1df88128087 0x167c02a84b90c3e 0x97c02d889911ea 0x28c40f80e304de) (w 0x8e439a404f824e 0x3cc0d4868880a3 0x139402882a912ee 0x7fc04884df0a9a)))) (q (q (q (w 0x1de402781d103fa 0x158c2b9804304be 0x14fc2a785790b0e 0x6c00c80790aae) (w 0xfc2c6823f039e 0xc6407c817d0522 0x9bc3fa80e30eee 0x663e2881f0ac2)) (q (w 0x10f439984190575 0x16343e2823f0a1e 0x153440e89270a12 0x16343e2823f06ba) (w 0x11c4018401b8522 0xc600c82291362 0x10e11484e30dc5 0xa44018858d039e))) (q (q (w 0x640bb801b110e 0x1cda00cc7c50eee 0x8fc2718719124e 0x279a00dc2630f8a) (w 0x1cfc3cd87350a12 0x97a018c7c5047e 0xc63e280310b82 0x1f144b1850902ed)) (q (w 0x1b0449c868a809f 0x75c00081f70402 0x15842c6823f03a2 0x104345400186ba) (w 0x159400081310272 0x155c230852d0b0e 0x934027862b0dda 0xc400d8019007e))))) (q (q (q (q (w 0x145418c824f0f36 0x258c0bb847d047e 0x242cb40018f8a 0x9ec04086c506e6) (w 0x12840c1817d03ae 0x1bc439a862d0a5a 0x16340bb847d0002 0x6c00c803f0ac2)) (q (w 0x93c3cd80310982 0xf3c4b18319090a 0x63e2823f0a2a 0x4c409c80410d19) (w 0x19bc44a86c28013 0x642020c20103ea 0x1a34238893905ca 0x1cfc00481d10082))) (q (q (w 0xc400086ef0a5a 0x6c00c858d047e 0x6c45686448003 0x600c800b0002) (w 0x23c27f40098052 0x249c38f401988e2 0x43e2823f0e7a 0x11c43c7401b8012)) (q (w 0x258c02384930ece 0x8fc2878753000e 0x6c00480010f8a 0x543a840018eb2) (w 0x1d1c13180b102c2 0x2633d870f0e3e 0x1ad410e86330ea5 0xe9430b401b800e)))) (q (q (q (w 0x5400d8235008e 0x1d7413180b10ea2 0x26d200dc71f0e8e 0x6c33d40318752) (w 0x6e38783850062 0x1c3c00481e50bbd 0xd3c28980a68013 0x1d1c00a8767000a)) (q (w 0x106398870f0e3e 0x1043b680c7103d 0xea43d385df0c2e 0xdea004c6fb0012) (w 0xe143a382630162 0x6c2ef85cb0e3e 0x4a403a40098012 0x11c40b485a702d6))) (q (q (w 0x6e110852d0392 0x1d4c00d88a70ecd 0x1db43878747000e 0x17401a80090e3e) (w 0xe9c4d540098062 0x26cc40240098012 0x19ea004c00906ba 0x1fb416f401b8806)) (q (w 0x1c23880090396 0x1f4c09286ce8063 0x1bec3b680310d6a 0xd6c003800911ae) (w 0x1060408035802a 0x11c4027c6d31355 0x142c0844051800e 0x7fc3e982490506)))))) (q (q (q (q (q (w 0x19ec018811b0d6a 0x1d1c284835b00a2 0x235c37d80150eda 0xc6a018c0070012) (w 0x156c2a883450922 0x1bc15b85890b16 0xa640c08371037e 0x187413882730a92)) (q (w 0xa0c13b80890c36 0xd6c0208035008e 0x18d432386590e7a 0xc43b184c102aa) (w 0x9240ff87470236 0x1db400488d70df6 0x19ec3e986cf002a 0x7b435a8029000e))) (q (q (w 0x11c402780070012 0xdc3204029800e 0x21bc28982b70686 0x543b687470e62) (w 0xa4131873d0e3e 0x185c2e58009000e 0x207c3fe861b0bc6 0x23c46b86fb0eda)) (q (w 0x1c2388015018e 0x26aa018c0290012 0x11c401886b509b6 0x7b435a4031800e) (w 0xa438f803102c2 0x1d1c003801511ae 0x177409f40298012 0xbc41af87b10f46)))) (q (q (q (w 0x98c22c84490162 0x1ad410e87a10fa2 0xa43b38009000e 0xc63a3871f0726) (w 0x44c11087b10ed9 0x1cf42ef8617027e 0x1d4c387826303ca 0x243a3800708e6)) (q (w 0xc601880290ece 0x24003808f09f9 0xd40498030806b 0xbc2018c67b0e8e) (w 0x894131871f06f2 0xc44da875308b6 0xa43b3875d000e 0xd640dd8016806b))) (q (q (w 0x1bec1c8834f10d2 0x1dd43d8870f0892 0x1d743a9845b006a 0x98c0588031044a) (w 0x1d1c00381550e3e 0x5e01487670012 0xc2c068840b078d 0x4f42c485bb0ab6)) (q (w 0x6a018c17f0092 0x20c4018829101fa 0xae42ee85ff0ab2 0x184425a84b3057e) (w 0x21c2998771005a 0x196439e835b0226 0x240aa86350c8e 0x124c22c800508fa))))) (q (q (q (q (w 0xd3c3a980210eda 0x5c0e384730e1e 0xa43b38747000e 0x1d7401480050a12) (w 0x2bc00340099356 0x1a00bc009075a 0x6e00483ad0f5a 0x6c014c0131355)) (q (w 0x1494178401b8012 0x6c131871f0012 0x1d4c387875d08ba 0x1c29580188063) (w 0x12fc07340198012 0x87411286b50cf6 0x6c38f870f000e 0x1d9c002803109f6))) (q (q (w 0x26cc39883a30032 0x1c3c004875d08ba 0x13e2002c7530036 0x1f4435a40198a4a) (w 0x1c0028009076a 0x1423980168037 0xf9c33d4017800e 0x1cf449386170876)) (q (w 0x6c124871f04c6 0xfac37d87750eda 0x141da8017000e 0x3ac00840058012) (w 0x18c40d282330a1a 0x1f2c09481530216 0x1e41a82ef0f3a 0x2294424810501d9)))) (q (q (q (w 0x96c4e340098766 0x5e24380e68023 0x6e010839f0195 0x8631f84e30c8d) (w 0xc64b683ab0c41 0x14da01ac03f0a9d 0x8403540378042 0x8401f84808083)) (q (w 0xfc0108240808f 0x8401f822c8093 0xd601b80348043 0x8ea01bc1770a21) (w 0xbec059403f8096 0x12e10f82d5059e 0x1e24040822b0df1 0x2334036404f8fc2))) (q (q (w 0x14ac3ee4051864e 0x2dc37c4053875a 0x40c0b280e080ab 0x5410580110a4e) (w 0x16e27180048023 0x1202ec7690009 0x139c002406189ca 0x1e2402a87e080cb)) (q (w 0x124c0de892a80ab 0x124c01285c080d7 0x1c9c2068004804b 0x26dc002406d8e82) (w 0x96407a81dc80df 0xadc4d0404d809a 0x1de01980aa80eb 0x1203cc3af1229))))))) (q (q (q (q (q (q (w 0x26bc298831f003a 0x4c0ae401d876a 0x119c24380e70dd2 0x1a7428186f50de2) (w 0x199400a86f70dce 0x1f741e44087826a 0x5400983ad0dd6 0x5b401a40898a4a)) (q (w 0x1e04183830302e2 0x20c04585f3012e 0x1d2c1cb89170bce 0x119c24380890dd2) (w 0x189c37b86e7000a 0x27402e81350cca 0x1bc428186f5002a 0xd62828269010e))) (q (q (w 0x4d41de80a100cd 0xce427d4083800a 0x20e29280830442 0x5404180130f3d) (w 0x1bfc19f87108107 0xe1412d821b05f2 0x24741a384591236 0x1fba041c0830186)) (q (w 0x20c3f74087923a 0x2264d7801d006a 0x13ec110801300cd 0x21c04483a30142) (w 0x149400a80350106 0x26bc00e8135000a 0x6201ac9af0a0e 0x5422c86950426)))) (q (q (q (w 0x13ec272880e8033 0x141c4d740678426 0x26bc00a825e8107 0x1d5400c8016810f) (w 0x14c438386730e32 0x4d4002850309c6 0x14033848e802f 0x16342d088d10d1e)) (q (w 0x10bc00b87170716 0x8dc14881350a4a 0x1ca200bc00504d2 0x16443be84e511ca) (w 0x7c404087ef03a6 0xdb427d836f056e 0xfc41d684590a06 0x21c00b87610026))) (q (q (w 0x26bc00e8525002a 0x20c1348237000a 0x37c3624017806a 0x87403286c90cfe) (w 0x174002826904de 0x13ea00cc5030a0a 0x66292801905ea 0x6429283390fb9)) (q (w 0x37c28186ac8033 0x18c35480050cfa 0x13ec002826904de 0x17200ec5250746) (w 0x6440d801d0a0a 0x20c00b8087000a 0x1d0200bc9af006a 0x17c41f401980b6))))) (q (q (q (q (w 0x178c12f82390842 0x26ea00ec0050c36 0x1412f823900b2 0x138c03e40358a1e) (w 0xde400e803480b3 0x14c427883dd0426 0x142c0778268803b 0xd627883dd006e)) (q (w 0x1d24031c493108d 0x116427186910d56 0x16400282150ffa 0x141ae826304be) (w 0x172c2f5801d0a62 0x21200ec0350c2e 0x98c28780270006 0xc1bc817a8007))) (q (q (w 0x82c131805d0812 0x141ae83dd003a 0x144d8853109e2 0x7623588628007) (w 0x22e42f681e70d55 0x1c1c4d882c1003a 0x116423787490d22 0x83c2968383070a)) (q (w 0x138c1ae82f70c0a 0xb04011894a803b 0x11bc38380690722 0x8e105835d08b2) (w 0xe1433987391081 0x1fb43fe8843006b 0x82c28787490046 0xf7400e86f31362)))) (q (q (q (w 0xc13187370812 0x14271835d0a62 0x1b4c01a402389e2 0x8c23881ed06f2) (w 0x26c437987370812 0x143c1ae820b04c6 0x14c4001801d09c6 0x8e27883dd000a)) (q (w 0x1aac369840904b9 0x98c4d886f30e6e 0x7423884e306ba 0xf7400285310006) (w 0x1a4201ac02309e2 0xd437986ab0b06 0xc271801d0046 0x13c41ee80050a62))) (q (q (w 0x1f440f080268007 0x11412f401d876a 0x90c29880a10016 0xd74001801d000a) (w 0x259415940238a1e 0x163c36f8141051e 0x207c12480358c2e 0x8c1f582430016)) (q (w 0x1741eb83b5000a 0xd74001801d0a1a 0xf4001401d8a1e 0x9a00ec01d0047) (w 0x744d540278fa2 0xed40138242803b 0x116001835d0a1e 0x9c33a8035124d)))))) (q (q (q (q (q (w 0x98c02e850f076a 0x114001835d1356 0x185c2c78043003a 0x9a40028675124e) (w 0x143c1da8027003a 0xc1ae826300ba 0x1d242348062806b 0x185c27181cd0bd6)) (q (w 0x90c11f892704be 0x98c02e803507d6 0x143c1ae8005004e 0x741348003076a) (w 0x14ac062401d8046 0x9e131805c8047 0xc002802f1361 0x185c3098072806b))) (q (q (w 0x11d417381770b96 0x90c1eb808d072e 0x98c02e82970842 0xd4002835d0a1e) (w 0xd741314035803a 0x26ac1d188c88087 0x11601a80030a56 0x185c2f585cb066d)) (q (w 0xb0402e894307ae 0x1bfc021849308ce 0x82c030872b0e4a 0x11401a801d10ee) (w 0xdc285810e8087 0x1082022c3d7008a 0x141eb829701b2 0x185c2e589bb003a)))) (q (q (q (w 0x10c0178005008a 0x761ae80270006 0xd400e891d0085 0x1444380038006) (w 0xa3c4c38012803b 0x1427284e71372 0x106449c8022804f 0xeb40e780270a56)) (q (w 0xf407f4023803a 0x4b43488757120e 0x1ddc30b87490046 0x14271800502ee) (w 0x1eb401440238a16 0x164409c8074804f 0x13ec37186910502 0x984295893908b2))) (q (q (w 0x8c27287270026 0x1400e83ad039e 0x1d5a011c05b0e92 0x8c36f812d007a) (w 0x1d2400e83ad000a 0x8e002864500b6 0x8e011800b0009 0x24d2007c50b001d)) (q (w 0x1daa014c1eb12be 0x744d7402f800a 0xf602d8718806b 0x1a021c5070069) (w 0xb5c129803b050e 0x26e423c82950062 0x1412184e50fda 0x10c4568023075a))))) (q (q (q (q (w 0x1c02980d6800f 0x10c4568023000a 0x1c4c38026800f 0x1da003c043075a) (w 0x92c35540278732 0xe6438381e90416 0x1bcc339811b086e 0x186c2f181cd09c6)) (q (w 0x143c04d80051042 0x1d243aa81ad07a6 0x1024018c00509c6 0xac4d5839f09b2) (w 0x6b402181e30a16 0xc2015c007000a 0x225428589ab073e 0xac02f84f10a6a))) (q (q (w 0x10c003850f000a 0x65c09380208057 0x57c49082a51292 0x17d42ac82c5098e) (w 0x1c3431787550bd6 0x17fc3118349069a 0x186430885330ee2 0x62c2a084e30c2e)) (q (w 0x27401b825f1376 0x1efc22c850b02ee 0x13c412183d31356 0x14021835d00be) (w 0x3c1078007035a 0xac021807f0056 0x14322850d0106 0x3e0118242800f)))) (q (q (q (w 0x152010c6450009 0xe7c1b7878900ae 0x8c028807a8047 0x3e00780168057) (w 0x9bc0e6806b1375 0x14005825f047a 0xc60038269002e 0x3dc0c7804b06e9)) (q (w 0xacc1458209012a 0x7340fc8203051e 0x1c00780310016 0xeb400b850f000a) (w 0x7c423c84fc8017 0x1c92018c00b075a 0x8f4272868900d6 0x9a400b800504de))) (q (q (w 0xc40058013000e 0x2c009815d04be 0x1c1400989b88017 0x2e0058061001e) (w 0x2c00780530a61 0x3e00e80168017 0x244e5400b8016 0x1413784e30c8a)) (q (w 0x9a408e80010b42 0x26bc00f800b000e 0x13a004c243002a 0x12ec2d183cf0ada) (w 0x80c003826911c2 0x1c1c1cc802f0236 0x1bcc3a086910ce6 0x13bc004819300b6))))))))) (q (q (q (q (q (q (w 0x544d7801f0016 0x19a404f80268013 0xa3c1fc820b0052 0x163c20884eb0d42) (w 0x223c2bf86170ada 0x98c38c86fd0e2e 0x2437487150d0e 0x7c005800704d2)) (q (w 0x2600a89af0006 0x4e4e580010b41 0x46c1cc803306c5 0x82c33981730406) (w 0x1bcc004801f07f2 0x1c1c348800b0e82 0x1b8c2be856d0042 0x7600385a30b1e))) (q (q (w 0x4ac11883050ce5 0x1c134823703fa 0x2c34887410de6 0x1954137875c804f) (w 0x9c35583f90ce6 0x1a443ab8021003a 0x1c13486f30e82 0x76004801f0016)) (q (w 0x13bc32a826f005d 0x3ea013c00704d2 0x2c00d4029837a 0xc600580188037) (w 0x1c134860d0545 0xce4d780030016 0x1400587b70c89 0x2201bc9ab000e)))) (q (q (q (w 0x14d424e89ab0036 0x2423c403b8016 0xec3de87bb043a 0x7a201dc5031356) (w 0xec005820b0a06 0x1bc21b403b8042 0xc4334811b070e 0x1ba42bf861b0bc6)) (q (w 0x2c001800704d2 0x210c237860e8087 0x18742a4804306f2 0xc374823d0afe) (w 0x1c13489af072a 0xdc28180438016 0x116105803b04c6 0x14204817b110d))) (q (q (w 0x12e0188263035a 0x1402583d1110d 0x12e13181ad0062 0x12027c0450076) (w 0x8f408d884b0812 0xe5400186e90cd2 0x1d3c0278015135e 0xdc018800b008a)) (q (w 0x9a401d8263035a 0xc2674045800e 0x11428189af0066 0xce01d8263006e) (w 0x1d5c32d85a5004d 0x1bcc0188015013a 0x9e34880330eaa 0x26bc00181e90e31))))) (q (q (q (q (w 0x82c3a4800b004e 0x1d5c2438046804f 0x210400a85db013a 0x1b40d6804307a2) (w 0x1c141bc82630e32 0x1c134820b004e 0x18bc37980310016 0x16c3aa86730e92)) (q (w 0xde435740278066 0x62416e403b843a 0x10e3aa809d0eae 0x26bc0bb897d0eb9) (w 0xec3488043002a 0x9c147826b03f6 0x16c37987490ce6 0xcc018800704d2))) (q (q (w 0x16c00e89aa804f 0x72c01a4031804e 0xce4d58031002a 0xcc01dc01b0095) (w 0x9c018821d1356 0x138c0174027806e 0xce00a80348063 0x1423780091361)) (q (w 0x1aac07480128013 0x2427185310d96 0x26bc013800704d2 0x2c0028033002a) (w 0x26c4109801a8013 0xcc00480050a62 0x26ac109803b0013 0x2c018801c8017)))) (q (q (q (w 0xa2005c9ab09de 0x1a44365823703fa 0x138c35586f30e92 0xe9c36f800504be) (w 0x1c13489ab0016 0x260108009004e 0x1912005c4210009 0x2400283af063e)) (q (w 0x1d2446a80248027 0x191427181cd041e 0x24003826904be 0x6e12189af000a) (w 0x76004822100f1 0x135c1d780130035 0x1f2a009c01d0012 0xc9414f82fd0662))) (q (q (w 0xadc4e4883511b2 0x1f6422984510262 0x7410c8039075e 0x2410d87bf08b2) (w 0x1424202815e804b 0x186408981ad001a 0xb431180250efa 0x11642788005000e)) (q (w 0x124c010821b0f7e 0x104c4d780c30e92 0x135c3ab83af0026 0x12dc02040278012) (w 0x99c24d85ad0092 0x942ff877d0c32 0x86c3df8459005a 0xebc20989af0926)))))) (q (q (q (q (q (w 0x1c134827f0012 0x1d5c3a48691004e 0x30c27880050c5e 0x8400e800909ae) (w 0x144dc84e30026 0xd2009c0610016 0x19141d38009063e 0x2c00989ab000a)) (q (w 0x177441f825e8017 0x26bc00a88690f46 0x102400583d10006 0x6b400289bb000a) (w 0x4e00180170032 0x20f43dd88ad0055 0x14bc00582e90f7a 0x16c38c83a30012))) (q (q (w 0x136401740158026 0x5627789ab002a 0x58c08380a50851 0x2294064833d003e) (w 0x19cc08880a90ffe 0xd3c2ee88ab0872 0x16c35587570002 0xbdc3df89af07a6)) (q (w 0x1024010820f063e 0x1c134839f000a 0x6b400582e90012 0xbc4d88015085e) (w 0x6009803d09de 0xe7c28282390035 0x4e4d5800104c6 0x1eec17b80510045)))) (q (q (q (w 0xba41cf80710f7a 0x24296883d0016 0x400989ab04c6 0x1a4c00880208003) (w 0x2401e8003135e 0xd2001c001001e 0xe0018009023e 0x400181f31355)) (q (w 0x30c037400f8012 0x4600480010006 0x400480c30031 0x340d640138006) (w 0x443df80050812 0x86c00384050026 0x1600180090002 0x17743e281130e91))) (q (q (w 0x1f1c003c6731156 0x3c3ab80050016 0x30c02d874107a6 0xc1cf8413135e) (w 0x132006c0090002 0x410d800d064e 0xb8c23c400d8012 0x95c01f87c700aa)) (q (w 0x3c061800b05d2 0xe7c209821b0f7e 0x4600480010006 0x4400683a1000d) (w 0x1400581ad07a6 0x1d041cf8413135e 0x2400080030186 0x1602d800f0eae))))) (q (w 0x1efc002823908f1 0xc10d800b05d2 0xfec00780090002 0x75900b6) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h64 h114 h115 h125 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866862 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1389,Z2378,Z3828⟩,⟨Z421,Z1561,(R (R Z2722 u49 49) u61 61),Z4034⟩,⟨(R u71 Z717 71),Z1852,(R Z3104 u122 122),Z4104⟩,⟨(R u6 Z1074 6),(R Z2221 u123 123),Z3515,(R u6 Z1074 6)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1419,Z2419,Z3881⟩,⟨Z481,Z1619,Z2776,Z4052⟩,⟨Z786,(R u70 Z1940 70),(R (R Z3235 u61 61) u64 64),Z4123⟩,⟨(R u71 Z1144 71),Z2253,Z3615,(R u71 Z1144 71)⟩⟩,⟨⟨(R u6 Z256 6),Z1490,Z2467,(R Z3968 u115 115)⟩,⟨Z556,Z1707,Z2859,Z4068⟩,⟨Z876,Z2005,Z3331,(R Z4141 u115 115)⟩,⟨Z1186,Z2291,Z3677,Z1186⟩⟩,⟨⟨(R u71 Z312 71),Z1525,Z2653,Z4017⟩,⟨(R u6 Z641 6),Z1777,(R u59 (R u57 Z3003 57) 59),Z4087⟩,⟨Z986,(R (R Z2140 u41 41) u58 58),Z3386,Z4160⟩,⟨(R Z1321 u122 122),Z2343,Z3761,(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1404,Z2385,Z3854⟩,⟨Z433,(R Z1582 u127 127),Z2755,Z4038⟩,⟨(R u71 Z726 71),(R Z1874 u5 5),(R u125 (R u121 Z3148 121) 125),Z4108⟩,⟨(R u70 Z1089 70),Z2225,Z3545,(R u70 Z1089 70)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1428,(R Z2432 u127 127),Z3915⟩,⟨Z510,Z1636,(R Z2801 u114 114),(R Z4056 u114 114)⟩,⟨(R u65 Z821 65),(R u70 Z1950 70),Z3305,Z4127⟩,⟨(R u71 Z1153 71),Z2259,Z3620,(R u71 Z1153 71)⟩⟩,⟨⟨(R u70 Z278 70),Z1494,Z2483,(R Z3978 u127 127)⟩,⟨Z578,Z1718,(R Z2884 u64 64),Z4072⟩,⟨(R Z897 u114 114),Z2019,Z3339,(R (R Z4147 u114 114) u115 115)⟩,⟨Z1207,(R u125 Z2305 125),Z3708,Z1207⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1534,Z2660,Z4021⟩,⟨(R u70 Z661 70),Z1799,(R u59 (R u57 Z3013 57) 59),Z4091⟩,⟨Z1002,Z2154,Z3427,Z4165⟩,⟨(R (R Z1371 u89 89) u123 123),Z2360,Z3776,(R (R Z1371 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1409,Z2394,Z3873⟩,⟨Z443,Z1587,Z2761,(R Z4042 u115 115)⟩,⟨Z739,(R u6 Z1912 6),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4113⟩,⟨(R u70 Z1102 70),Z2234,Z3568,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1453 u25 25) u61 61),Z2444,(R Z3928 u115 115)⟩,⟨Z522,(R u65 Z1670 65),Z2811,Z4060⟩,⟨Z845,(R u7 Z1973 7),Z3310,(R Z4131 u127 127)⟩,⟨Z1168,Z2264,Z3653,Z1168⟩⟩,⟨⟨(R u7 Z286 7),Z1508,(R (R Z2562 u49 49) u58 58),Z3993⟩,⟨Z584,(R Z1742 u114 114),Z2897,Z4077⟩,⟨Z935,Z2033,Z3373,(R Z4151 u114 114)⟩,⟨(R (R Z1291 u25 25) u58 58),Z2330,Z3715,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1539,Z2691,(R Z4025 u114 114)⟩,⟨(R u70 Z674 70),Z1828,Z3095,(R Z4095 u114 114)⟩,⟨Z1022,(R (R Z2167 u105 105) u122 122),Z3439,Z1022⟩,⟨Z1375,Z2367,Z3783,Z1375⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1413,Z2409,Z3877⟩,⟨Z468,(R Z1613 u64 64),Z2767,Z4048⟩,⟨Z755,(R u6 Z1925 6),(R u125 Z3187 125),(R Z4117 u115 115)⟩,⟨(R u7 Z1120 7),Z2241,Z3591,(R u7 Z1120 7)⟩⟩,⟨⟨Z188,Z1483,(R Z2459 u64 64),Z3947⟩,⟨Z551,Z1696,Z2815,Z4064⟩,⟨Z860,(R u71 Z1993 71),Z3318,Z4136⟩,⟨Z1176,Z2269,Z3660,Z1176⟩⟩,⟨⟨(R u71 Z308 71),Z1519,Z2647,(R Z4013 u127 127)⟩,⟨(R Z601 u5 5),Z1746,Z2909,Z4082⟩,⟨Z975,Z2060,Z3380,(R Z4155 u115 115)⟩,⟨(R Z1295 u58 58),Z2336,Z3756,(R Z1295 u58 58)⟩⟩,⟨⟨(R u1 Z373 1),Z1544,(R (R Z2696 u114 114) u115 115),Z4030⟩,⟨(R u7 Z695 7),Z1839,(R (R Z3100 u122 122) u123 123),Z4100⟩,⟨(R u6 Z1060 6),Z2203,Z3495,(R u6 Z1060 6)⟩,⟨Z1380,Z2372,Z3817,Z1380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1392,Z2379,Z3829⟩,⟨Z425,Z1565,(R Z2749 u113 113),Z4035⟩,⟨(R u71 Z720 71),Z1860,(R u125 (R u121 Z3136 121) 125),Z4105⟩,⟨(R u6 Z1076 6),(R (R Z2222 u105 105) u123 123),Z3517,(R u6 Z1076 6)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1420,Z2421,Z3882⟩,⟨Z500,Z1627,Z2793,Z4053⟩,⟨Z787,(R u70 Z1944 70),Z3301,Z4124⟩,⟨(R u71 Z1146 71),Z2255,Z3616,(R u71 Z1146 71)⟩⟩,⟨⟨(R u6 Z257 6),Z1491,Z2474,Z3973⟩,⟨Z557,Z1710,Z2862,Z4069⟩,⟨Z882,Z2011,Z3333,Z4143⟩,⟨Z1194,(R (R Z2297 u41 41) u61 61),Z3689,Z1194⟩⟩,⟨⟨(R u71 Z313 71),Z1526,Z2654,Z4018⟩,⟨(R u6 Z642 6),Z1783,(R u59 (R u57 Z3010 57) 59),Z4088⟩,⟨Z987,(R (R Z2141 u41 41) u58 58),Z3415,(R Z4161 u127 127)⟩,⟨Z1322,Z2345,Z3762,Z1322⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1405,Z2386,Z3861⟩,⟨Z434,(R Z1583 u127 127),Z2758,Z4039⟩,⟨(R u71 Z729 71),(R Z1875 u5 5),(R u125 (R u121 Z3149 121) 125),Z4109⟩,⟨(R u70 Z1095 70),Z2227,Z3546,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1450 u25 25) u61 61),(R Z2433 u127 127),Z3921⟩,⟨Z516,Z1638,(R Z2805 u114 114),(R Z4057 u115 115)⟩,⟨(R u65 Z824 65),Z1952,Z3307,Z4128⟩,⟨(R u71 Z1155 71),Z2260,Z3632,(R u71 Z1155 71)⟩⟩,⟨⟨(R u70 Z279 70),Z1496,Z2485,Z3983⟩,⟨Z579,Z1721,(R Z2885 u64 64),Z4074⟩,⟨Z907,Z2022,Z3341,(R Z4148 u114 114)⟩,⟨Z1212,(R u125 Z2318 125),Z3710,Z1212⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1535,Z2663,Z4022⟩,⟨(R u70 Z664 70),Z1823,(R u59 (R u57 Z3014 57) 59),Z4092⟩,⟨Z1003,Z2158,Z3433,(R Z4166 u127 127)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2361,Z3778,(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1410,Z2395,Z3874⟩,⟨Z457,(R Z1609 u64 64),Z2764,Z4043⟩,⟨Z745,(R u6 Z1914 6),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4114⟩,⟨(R u70 Z1103 70),Z2236,Z3569,(R u70 Z1103 70)⟩⟩,⟨⟨Z161,(R Z1475 u89 89),Z2450,Z3934⟩,⟨Z526,(R u65 Z1673 65),Z2812,Z4061⟩,⟨Z849,(R u7 Z1976 7),(R Z3313 u127 127),Z4132⟩,⟨Z1170,Z2265,Z3654,Z1170⟩⟩,⟨⟨(R u7 Z287 7),Z1512,(R (R Z2563 u49 49) u58 58),(R Z4003 u115 115)⟩,⟨Z590,(R Z1743 u114 114),Z2898,Z4078⟩,⟨(R Z947 u115 115),Z2051,Z3375,(R (R Z4152 u114 114) u127 127)⟩,⟨(R (R Z1292 u25 25) u58 58),Z2332,Z3733,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1540,Z2693,(R Z4026 u115 115)⟩,⟨(R u70 Z676 70),Z1833,Z3096,(R Z4096 u115 115)⟩,⟨(R Z1025 u5 5),(R (R Z2168 u105 105) u122 122),Z3441,(R Z1025 u5 5)⟩,⟨Z1376,Z2368,Z3801,Z1376⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1414,Z2410,Z3878⟩,⟨Z469,Z1615,Z2768,Z4049⟩,⟨Z758,Z1926,(R u125 Z3193 125),Z4119⟩,⟨(R u7 Z1124 7),Z2250,Z3596,(R u7 Z1124 7)⟩⟩,⟨⟨Z189,Z1484,(R Z2460 u64 64),Z3949⟩,⟨Z552,Z1698,Z2817,Z4065⟩,⟨Z863,(R u71 Z1994 71),Z3319,Z4138⟩,⟨Z1178,Z2271,Z3661,Z1178⟩⟩,⟨⟨(R u71 Z309 71),Z1520,Z2648,(R Z4014 u127 127)⟩,⟨(R Z602 u5 5),Z1751,Z2911,(R Z4083 u114 114)⟩,⟨Z976,Z2061,Z3382,(R Z4156 u115 115)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2340,Z3758,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z396 65),Z1547,(R Z2699 u114 114),(R Z4031 u127 127)⟩,⟨(R u7 Z704 7),Z1841,(R (R Z3101 u122 122) u123 123),(R Z4101 u127 127)⟩,⟨(R u6 Z1063 6),(R (R Z2217 u105 105) u123 123),Z3509,(R u6 Z1063 6)⟩,⟨Z1381,Z2374,Z3823,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1402,Z2382,Z3830⟩,⟨Z428,Z1566,Z2753,Z4036⟩,⟨(R u71 Z721 71),Z1866,(R u125 (R u121 Z3137 121) 125),(R Z4106 u114 114)⟩,⟨(R u6 Z1077 6),Z2223,Z3519,(R u6 Z1077 6)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1421,(R Z2429 u127 127),Z3886⟩,⟨Z506,Z1634,Z2794,Z4054⟩,⟨Z789,(R u70 Z1946 70),Z3302,(R Z4125 u114 114)⟩,⟨(R u71 Z1148 71),Z2256,Z3617,(R u71 Z1148 71)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1492,Z2477,Z3974⟩,⟨Z566,Z1715,(R Z2880 u64 64),(R Z4070 u114 114)⟩,⟨(R Z894 u114 114),Z2013,Z3335,Z4145⟩,⟨Z1198,(R (R Z2299 u41 41) u61 61),Z3690,Z1198⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1531,Z2657,Z4019⟩,⟨(R u6 Z647 6),(R Z1795 u115 115),(R u59 (R u57 Z3011 57) 59),(R Z4089 u127 127)⟩,⟨Z990,(R (R Z2142 u41 41) u58 58),Z3417,Z4163⟩,⟨Z1354,Z2346,Z3763,Z1354⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1406,Z2388,Z3866⟩,⟨Z437,(R Z1584 u127 127),Z2759,Z4040⟩,⟨(R u71 Z730 71),(R Z1901 u69 69),(R u125 (R u121 Z3150 121) 125),Z4111⟩,⟨(R u70 Z1097 70),Z2228,Z3564,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1451 u25 25) u61 61),(R Z2434 u127 127),(R Z3925 u114 114)⟩,⟨Z519,Z1639,Z2807,Z4058⟩,⟨(R u65 Z830 65),(R u7 Z1962 7),Z3308,Z4129⟩,⟨(R u71 Z1156 71),Z2261,Z3635,(R u71 Z1156 71)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1499,Z2487,Z3985⟩,⟨Z580,Z1724,Z2892,Z4075⟩,⟨Z926,Z2025,Z3353,(R Z4149 u114 114)⟩,⟨Z1213,(R Z2324 u105 105),Z3712,Z1213⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1537,Z2666,Z4023⟩,⟨(R u70 Z670 70),Z1824,(R u59 (R u57 Z3015 57) 59),Z4093⟩,⟨Z1013,(R (R Z2164 u105 105) u122 122),Z3434,(R Z4167 u127 127)⟩,⟨(R Z1373 u123 123),Z2362,Z3780,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1411,Z2396,Z3875⟩,⟨Z463,(R Z1610 u64 64),Z2765,Z4044⟩,⟨Z746,(R u6 Z1918 6),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4115⟩,⟨(R u7 Z1113 7),Z2237,Z3570,(R u7 Z1113 7)⟩⟩,⟨⟨Z162,Z1481,(R Z2456 u64 64),(R Z3937 u127 127)⟩,⟨Z527,(R (R Z1687 u105 105) u113 113),Z2813,(R Z4062 u127 127)⟩,⟨Z854,(R u7 Z1978 7),(R Z3314 u127 127),(R Z4133 u114 114)⟩,⟨Z1172,Z2266,Z3656,Z1172⟩⟩,⟨⟨(R u7 Z295 7),Z1513,(R (R Z2565 u49 49) u58 58),(R Z4004 u115 115)⟩,⟨Z596,(R Z1744 u114 114),Z2904,Z4079⟩,⟨Z951,Z2054,Z3376,(R Z4153 u115 115)⟩,⟨(R (R Z1293 u25 25) u58 58),Z2333,Z3735,(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1541,(R (R Z2694 u114 114) u115 115),Z4027⟩,⟨(R u70 Z677 70),Z1835,Z3098,Z4097⟩,⟨(R Z1027 u5 5),(R Z2169 u122 122),Z3456,(R Z1027 u5 5)⟩,⟨Z1377,Z2369,Z3803,Z1377⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1416,Z2413,Z3879⟩,⟨Z472,Z1616,Z2770,Z4050⟩,⟨Z775,(R u70 Z1935 70),Z3200,Z4121⟩,⟨(R u7 Z1127 7),Z2251,Z3613,(R u7 Z1127 7)⟩⟩,⟨⟨Z190,Z1485,(R Z2461 u64 64),Z3955⟩,⟨Z553,Z1701,(R (R Z2853 u115 115) u127 127),Z4066⟩,⟨Z868,(R u71 Z2002 71),Z3320,(R Z4139 u127 127)⟩,⟨Z1181,Z2278,Z3663,Z1181⟩⟩,⟨⟨(R u71 Z310 71),Z1522,Z2650,Z4015⟩,⟨(R Z627 u69 69),Z1754,(R u59 (R u57 Z3000 57) 59),(R Z4084 u115 115)⟩,⟨Z977,Z2117,Z3384,(R (R Z4157 u115 115) u127 127)⟩,⟨(R (R Z1318 u89 89) u122 122),Z2341,Z3759,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z399 65),Z1549,Z2700,Z4032⟩,⟨Z709,Z1847,(R (R Z3102 u122 122) u123 123),Z4102⟩,⟨(R u6 Z1067 6),(R (R Z2219 u105 105) u123 123),Z3510,(R u6 Z1067 6)⟩,⟨Z1386,Z2376,Z3826,Z1386⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1403,Z2383,Z3831⟩,⟨Z431,Z1571,Z2754,Z4037⟩,⟨(R u71 Z723 71),Z1869,(R u125 (R u121 Z3138 121) 125),(R Z4107 u115 115)⟩,⟨(R u70 Z1086 70),Z2224,Z3524,(R u70 Z1086 70)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1422,(R Z2431 u127 127),Z3913⟩,⟨Z507,Z1635,(R Z2800 u114 114),Z4055⟩,⟨(R u1 Z798 1),(R u70 Z1949 70),Z3303,(R Z4126 u115 115)⟩,⟨(R u71 Z1150 71),Z2257,Z3619,(R u71 Z1150 71)⟩⟩,⟨⟨(R u70 Z277 70),Z1493,Z2482,(R Z3977 u127 127)⟩,⟨Z577,Z1716,(R Z2881 u64 64),(R Z4071 u115 115)⟩,⟨(R Z896 u114 114),Z2016,Z3337,(R Z4146 u127 127)⟩,⟨Z1204,(R Z2300 u61 61),Z3707,Z1204⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1532,Z2659,Z4020⟩,⟨Z656,(R Z1796 u115 115),(R u59 (R u57 Z3012 57) 59),Z4090⟩,⟨Z998,(R Z2143 u58 58),Z3424,(R Z4164 u127 127)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2356,Z3775,(R (R Z1370 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1408,Z2392,Z3868⟩,⟨Z440,(R Z1586 u127 127),Z2760,(R Z4041 u114 114)⟩,⟨(R u71 Z732 71),(R u6 Z1909 6),Z3158,(R Z4112 u127 127)⟩,⟨(R u70 Z1100 70),Z2230,Z3566,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1452 u61 61),Z2435,(R Z3927 u115 115)⟩,⟨Z521,(R u1 Z1647 1),Z2808,Z4059⟩,⟨(R (R Z840 u89 89) u113 113),(R u7 Z1971 7),Z3309,Z4130⟩,⟨Z1163,Z2263,Z3641,Z1163⟩⟩,⟨⟨(R u7 Z285 7),Z1500,Z2560,Z3991⟩,⟨Z583,Z1730,Z2896,(R Z4076 u127 127)⟩,⟨Z929,Z2028,Z3372,(R Z4150 u114 114)⟩,⟨Z1269,Z2329,Z3713,Z1269⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1538,Z2690,Z4024⟩,⟨(R u70 Z673 70),Z1825,Z3052,Z4094⟩,⟨Z1019,(R (R Z2166 u105 105) u122 122),Z3437,Z1019⟩,⟨(R (R Z1374 u89 89) u123 123),Z2366,Z3782,(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1412,Z2398,Z3876⟩,⟨Z466,(R Z1612 u64 64),Z2766,(R Z4047 u127 127)⟩,⟨Z751,(R u6 Z1923 6),(R (R Z3183 u58 58) u61 61),(R Z4116 u114 114)⟩,⟨(R u7 Z1118 7),Z2238,Z3589,(R u7 Z1118 7)⟩⟩,⟨⟨Z187,Z1482,(R Z2458 u64 64),(R Z3938 u127 127)⟩,⟨Z550,Z1693,Z2814,Z4063⟩,⟨Z858,(R u71 Z1988 71),Z3317,(R Z4134 u115 115)⟩,⟨Z1174,Z2268,Z3658,Z1174⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1518,(R Z2567 u58 58),Z4009⟩,⟨Z599,(R Z1745 u114 114),Z2907,Z4080⟩,⟨Z973,Z2059,Z3378,(R Z4154 u115 115)⟩,⟨(R (R Z1294 u25 25) u58 58),Z2335,Z3737,(R (R Z1294 u25 25) u58 58)⟩⟩,⟨⟨(R u1 Z370 1),Z1543,(R (R Z2695 u114 114) u115 115),Z4028⟩,⟨(R u70 Z679 70),Z1837,(R (R Z3099 u122 122) u123 123),Z4098⟩,⟨(R Z1053 u69 69),Z2170,Z3462,(R Z1053 u69 69)⟩,⟨Z1378,Z2371,Z3806,Z1378⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1417,Z2415,Z3880⟩,⟨Z474,Z1617,Z2771,Z4051⟩,⟨Z781,(R u70 Z1938 70),(R Z3210 u122 122),(R Z4122 u127 127)⟩,⟨(R u71 Z1139 71),Z2252,Z3614,(R u71 Z1139 71)⟩⟩,⟨⟨(R u6 Z255 6),Z1488,Z2464,(R Z3967 u115 115)⟩,⟨Z554,Z1705,(R (R Z2854 u115 115) u127 127),Z4067⟩,⟨Z873,(R u71 Z2004 71),Z3321,(R Z4140 u114 114)⟩,⟨Z1184,Z2280,Z3670,Z1184⟩⟩,⟨⟨(R u71 Z311 71),Z1523,Z2651,Z4016⟩,⟨(R Z628 u69 69),Z1774,(R u59 (R u57 Z3001 57) 59),Z4086⟩,⟨Z981,(R (R Z2138 u41 41) u58 58),Z3385,Z4158⟩,⟨(R (R Z1319 u89 89) u122 122),Z2342,Z3760,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z405 65),Z1550,(R (R Z2721 u49 49) u61 61),Z4033⟩,⟨(R u71 Z714 71),Z1851,(R Z3103 u123 123),Z4103⟩,⟨(R u6 Z1069 6),(R (R Z2220 u105 105) u123 123),Z3512,(R u6 Z1069 6)⟩,⟨Z1387,Z2377,Z3827,Z1387⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
