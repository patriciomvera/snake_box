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
private def s2475971 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14228095060) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 1531274456545656852) (lf 3277077)) (node (lf 1712273) (lf 106115288719541) (lf 1826911) (lf 3408249)) (node (lf 7969822190145161560200) (lf 11806208975238779502624) (lf 136904835915945) (lf 16107233392)) (node (lf 56628003282983) (lf 128107132035271) (lf 8120901689) (lf 116560312827956))) (node (node (node (lf 1122437) (lf 1835108) (lf 1122437) (lf 1122437)) (lf 1482805) (lf 118761685827734) (lf 3522857)) (node (lf 83418980840616371454885892) (lf 106115288604825) (lf 141302345490641) (lf 1106053)) (node (lf 14832345237) (lf 9445602263833815416992) (lf 68726792478821) (lf 14362001425)) (node (lf 89464347826477860678582308) (lf 7315529805) (lf 2105583) (lf 15033876534))) (node (node (node (lf 6198790635083801870468) (lf 16643981418) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228325431) (lf 136903762043093) (lf 3547567)) (node (lf 118207768879251) (lf 33539064504349) (lf 131407277777095) (lf 1089626)) (node (lf 10625473221738958618640) (lf 117111747322053) (lf 132507192058063) (lf 10201022488)) (node (lf 1400875) (lf 7449862223) (lf 17248821441) (lf 16107044922))) (node (node (lf 1433745) (lf 35737953558569) (lf 136904298930329) (lf 3277151)) (node (lf 84626873552489231146975240) (lf 1564735) (lf 62129454243881) (lf 12214919222)) (node (lf 93469629776035) (lf 127008023109831) (lf 132507192074417) (lf 105564391079976)) (node (lf 15906250925) (lf 123709085573325) (lf 3383707) (lf 13422510152)))) (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (lf 62126769446959) (lf 990910679573102740) (lf 3490073)) (node (lf 10134659219) (lf 106115288719529) (lf 123710025162959) (lf 3506553)) (node (lf 50031738707987) (lf 106115691421857) (lf 132506789159081) (lf 10201735192)) (node (lf 100616656707747) (lf 128106595131529) (lf 140754200363224) (lf 12080414772))) (node (node (node (lf 73735) (lf 16644833400) (lf 73735) (lf 73735)) (lf 1387141674337476628) (lf 48934106603593) (lf 3473717)) (node (lf 99516339658901) (lf 7084382990303170461848) (lf 9445746397716005191888) (lf 11274616837)) (node (lf 6375596055) (lf 13624713411) (lf 62129722662957) (lf 1835153)) (node (lf 97318121824421) (lf 14027432139) (lf 17248936127) (lf 131953610063926))) (node (node (node (lf 1286289) (lf 16644014200) (lf 1286289) (lf 1286289)) (lf 101717107859607) (lf 123709622509721) (lf 3457353)) (node (lf 100615985488019) (lf 35738221977645) (lf 130857454854342) (lf 15435874309)) (node (lf 123708011454623) (lf 1630279) (lf 16040911055) (lf 117657945423896)) (node (lf 96218878664867) (lf 16040730831) (lf 141303419248833) (lf 116561118134336))) (node (node (lf 1695879) (lf 66524279136297) (lf 1558297154291458122) (lf 3391845)) (node (lf 88520954929301) (lf 35738356211743) (lf 62129454227497) (lf 12886007872)) (node (lf 29140078370853) (lf 57730333745223) (lf 9445818464107210014896) (lf 11275026472)) (node (lf 8707709976289488486564) (lf 132506252353741) (lf 3178765) (lf 13422641224)))) (node (node (node (node (lf 1597587) (lf 14362312790) (lf 1597587) (lf 1597587)) (lf 132504104607919) (lf 1761367) (lf 3211553)) (node (lf 29138736029715) (lf 136901614297257) (lf 15101321375) (lf 3375485)) (node (lf 6241394717) (lf 141300197728441) (lf 1080992019110232232) (lf 12214255633)) (node (lf 127005875314855) (lf 8560262142083443769480) (lf 1153058409375531192) (lf 136351522422836))) (node (node (node (lf 1368199) (lf 16107044964) (lf 1368199) (lf 1368199)) (lf 103916265447589) (lf 48934106505241) (lf 3359035)) (node (lf 6641530511650192507012) (lf 1414164371881811994) (lf 9445746397715736690848) (lf 12214902838)) (node (lf 14966595743) (lf 46734412128323) (lf 16108069036) (lf 15436226662)) (node (lf 128104984289447) (lf 14832771277) (lf 1827007) (lf 13422362682))) (node (node (lf 1417349) (lf 101167352037526) (lf 123709622493385) (lf 3342673)) (node (lf 6715326495144419672198) (lf 68723839311901) (lf 130857387475110) (lf 16643981317)) (node (lf 8264866511433774596240) (lf 118210990497987) (lf 62129722499121) (lf 126454038577176)) (node (lf 3288703013) (lf 16040714439) (lf 3195139) (lf 12885721152))) (node (node (lf 927837191354318982) (lf 66524816023605) (lf 68725718605909) (lf 3539301)) (node (lf 101715631349911) (lf 12953575599) (lf 66528037642313) (lf 14362402902)) (node (lf 99517145063587) (lf 99135754527527676485877828) (lf 9445818463007429755056) (lf 11275157544)) (node (lf 7449468971) (lf 8855446076609906966672) (lf 3326221) (lf 117661971955796)))) (node (node (node (node (lf 73733) (lf 868442) (lf 73733) (lf 73733)) (lf 7084346957107568115856) (lf 119311441649815) (lf 3408169)) (node (lf 29139004497941) (lf 136902151184565) (lf 141302345490653) (lf 3473789)) (node (lf 10805813397) (lf 9445602264933595545776) (lf 1630362445917274154) (lf 12885426193)) (node (lf 127005875364007) (lf 58829979607107) (lf 208915598639164) (lf 109963377180726))) (node (node (node (lf 79790579942186610048679940) (lf 131956831289446) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 103366442524820) (lf 66526426865689) (lf 3408193)) (node (lf 47830433718291) (lf 35738222026797) (lf 1603338648727093284) (lf 13422862408)) (node (lf 8191210140627843104918) (lf 55531042054213) (lf 62129856929871) (lf 1187964)) (node (lf 8560081976655523119240) (lf 1695823) (lf 17249018081) (lf 1835066))) (node (node (lf 1679533) (lf 35737953558581) (lf 119311307448473) (lf 3490133)) (node (lf 1253401) (lf 105565801316524) (lf 57731273498697) (lf 11274616839)) (node (lf 2617548835) (lf 127008023060679) (lf 13577312605488242360368) (lf 10201563160)) (node (lf 90673421238059478307651620) (lf 62127843418185) (lf 3449251) (lf 136352327729216))) (node (node (lf 663569) (lf 35737953443865) (lf 123709890928845) (lf 3408241)) (node (lf 6789122479188201341064) (lf 864796144030826654) (lf 136905372803303) (lf 1106020)) (node (lf 810742502000967812) (lf 114912455614661) (lf 843863) (lf 100067638165556)) (node (lf 16040468655) (lf 51132995510293) (lf 3260687) (lf 126458065109076))))) (node (node (node (node (node (lf 1204357) (lf 14362034262) (lf 1204357) (lf 1204357)) (lf 8781505959783715651750) (lf 12544200349672429617172) (lf 3408153)) (node (lf 1204243) (lf 101717107974313) (lf 52232909938767) (lf 3424633)) (node (lf 32437539397651) (lf 11806208975238511067168) (lf 128108608430249) (lf 16643981319)) (node (lf 56628540153895) (lf 114912455614601) (lf 1693419987324829752) (lf 117659824472116))) (node (node (node (lf 1220741) (lf 15436873830) (lf 1220741) (lf 1220741)) (lf 31339638464533) (lf 999917878962077846) (lf 3457325)) (node (lf 99516071190675) (lf 136902151184553) (lf 123710025113761) (lf 1089553)) (node (lf 14832607389) (lf 1597507) (lf 59930565189709) (lf 14362484822)) (node (lf 89464347826474012186542088) (lf 7315497029) (lf 2105567) (lf 12214632502))) (node (node (node (lf 7379382255801213173892) (lf 1015914) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11437260579666835849238) (lf 119311441764505) (lf 3457347)) (node (lf 100615985504407) (lf 68723570860085) (lf 131407277777063) (lf 1835013)) (node (lf 106113677910173) (lf 918844288368394372) (lf 132507192058031) (lf 105563317338136)) (node (lf 58827831877675) (lf 14027448523) (lf 141303956250849) (lf 16643981370))) (node (node (lf 1695889) (lf 35737953558553) (lf 136903761928345) (lf 3318163)) (node (lf 84628054252196339615170568) (lf 35738356244535) (lf 57731273269289) (lf 475143)) (node (lf 1351717) (lf 7896134315035445444742) (lf 132507191877809) (lf 109962437656616)) (node (lf 12684992677) (lf 123709085573321) (lf 3178761) (lf 15034024008)))) (node (node (node (node (lf 1335431) (lf 14362165334) (lf 1335431) (lf 1335431)) (lf 35737416605737) (lf 120960776315028) (lf 3522845)) (node (lf 84672462880915) (lf 106115288719513) (lf 15101321431) (lf 3539321)) (node (lf 10604478619) (lf 106115691389089) (lf 136904835670185) (lf 11274616849)) (node (lf 127004935774371) (lf 7969930299079227113608) (lf 140754200363192) (lf 126455917625396))) (node (node (node (lf 319495) (lf 1835132) (lf 319495) (lf 319495)) (lf 1387139475112755220) (lf 66526426882133) (lf 3506485)) (node (lf 117108525703317) (lf 9150449853405299277976) (lf 8302034753247350751392) (lf 11275378728)) (node (lf 86441664369572614550798358) (lf 111063963566275) (lf 68726792429645) (lf 819217)) (node (lf 92919941079177) (lf 13758980293) (lf 17248805055) (lf 136351656640566))) (node (node (lf 1417361) (lf 105015642742935) (lf 136903762043081) (lf 3490121)) (node (lf 118208171532435) (lf 35738221977629) (lf 130857454854310) (lf 15436128358)) (node (lf 123708011454621) (lf 47833655337027) (lf 16040911023) (lf 10201284632)) (node (lf 11678351531) (lf 13893198023) (lf 1157561459784024256) (lf 117660629778496))) (node (node (lf 1433759) (lf 66524279136281) (lf 1558297154291458074) (lf 3424613)) (node (lf 84122774184073) (lf 106115691372719) (lf 66527500738633) (lf 13422878792)) (node (lf 55528357437477) (lf 48933703852101) (lf 8892402629997261095088) (lf 15033761832)) (node (lf 1433647) (lf 132506252353737) (lf 3195149) (lf 131954818023496)))) (node (node (node (node (lf 1597603) (lf 1835098) (lf 1597603) (lf 1597603)) (lf 106114751766697) (lf 6376054807) (lf 3162407)) (node (lf 29139004465171) (lf 136901614297241) (lf 14967038159) (lf 3391869)) (node (lf 4093878293) (lf 106115557105825) (lf 1117024664621220008) (lf 12215001142)) (node (lf 100617059360931) (lf 8560262142083443753096) (lf 1153058409375531192) (lf 12080611380))) (node (node (node (lf 1630343) (lf 16643981412) (lf 1630343) (lf 1630343)) (lf 103916265447573) (lf 66526426882073) (lf 3391803)) (node (lf 7822122132367603810436) (lf 1414163272302936090) (lf 9445746396616225063072) (lf 475141)) (node (lf 12819095703) (lf 55530505150531) (lf 15906472108) (lf 16107315312)) (node (lf 128105521160357) (lf 15906513101) (lf 16040845503) (lf 14227767354))) (node (node (lf 1679493) (lf 855785096552431766) (lf 136904298930389) (lf 3391829)) (node (lf 7895918115861830975622) (lf 68723570810925) (lf 1908841) (lf 16644087928)) (node (lf 8265006124671624773776) (lf 127007083520195) (lf 13577312605488510992464) (lf 10201415704)) (node (lf 4094042157) (lf 16040845519) (lf 3219847) (lf 126456722931776))) (node (node (lf 139273) (lf 31339638497305) (lf 51133398294557) (lf 3359083)) (node (lf 119307280507017) (lf 12953575583) (lf 66528037642281) (lf 1106010)) (node (lf 99517413499043) (lf 99135754527523827993837576) (lf 991335) (lf 131952670539816)) (node (lf 7449468967) (lf 1744981) (lf 3162383) (lf 14227816532)))) (node (node (node (node (lf 172037) (lf 16107044954) (lf 172037) (lf 172037)) (lf 8855234388183685070992) (lf 122609976533143) (lf 3424553)) (node (lf 46731190542357) (lf 101716973658265) (lf 123710025212065) (lf 3539325)) (node (lf 12684894365) (lf 9445602264933595545760) (lf 1941613) (lf 12886089792)) (node (lf 6715398561535624495238) (lf 113813212455107) (lf 1711436585126035516) (lf 116560447045686))) (node (node (node (lf 79791760533807327459983364) (lf 136354877866086) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 101167217803412) (lf 66526426767385) (lf 3440961)) (node (lf 47830836387863) (lf 35738222026781) (lf 1603340847750348836) (lf 14228168788)) (node (lf 1318945) (lf 55531042086981) (lf 62129856929839) (lf 92369177608216)) (node (lf 8560118005452542083208) (lf 5436465223) (lf 17249018049) (lf 819258))) (node (node (lf 918828892453732484) (lf 31339772813353) (lf 136903762026649) (lf 3539285)) (node (lf 18143619768341) (lf 105565801316508) (lf 57731273498665) (lf 11275395112)) (node (lf 11208532131) (lf 118211393151171) (lf 13577312604388730732592) (lf 98967321215016)) (node (lf 12684992683) (lf 12396576851988690042896) (lf 3482023) (lf 12885917760))) (node (node (lf 1187977) (lf 66524816023593) (lf 123709890928797) (lf 3457393)) (node (lf 7969714099905612644488) (lf 1581121) (lf 132506789404873) (lf 15435874311)) (node (lf 1368103) (lf 128106595147973) (lf 843831) (lf 12080070708)) (node (lf 16040452267) (lf 1531274456747122756) (lf 3293455) (lf 14227947604))))) (node (node (node (node (node (lf 1335429) (lf 15034138710) (lf 1335429) (lf 1335429)) (lf 1450033) (lf 119311307415701) (lf 3424537)) (node (lf 1543675923) (lf 101717107974297) (lf 52232909938719) (lf 3449251)) (node (lf 50031738724379) (lf 11806208974138999439392) (lf 136905372803273) (lf 16644104312)) (node (lf 88859811084653856798556166) (lf 128107668906183) (lf 141303956185273) (lf 12080332852))) (node (node (node (lf 1351813) (lf 1835114) (lf 1351813) (lf 1351813)) (lf 33538661720085) (lf 122060220711062) (lf 3391797)) (node (lf 117108257235091) (lf 136902151184537) (lf 141302345474209) (lf 1187973)) (node (lf 1302559) (lf 1450199766641705027) (lf 59930565189677) (lf 1187930)) (node (lf 89464347826477860678582280) (lf 7315628109) (lf 2105535) (lf 126456051843126))) (node (node (node (lf 7379454313395251101828) (lf 136355548954736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 105015777091751) (lf 123709622509769) (lf 3227973)) (node (lf 118208171548823) (lf 68723570860077) (lf 128108608413863) (lf 1835141)) (node (lf 106113677910169) (lf 954875284410613892) (lf 16175194319) (lf 109961363914776)) (node (lf 58827831894059) (lf 14027448519) (lf 141303956250817) (lf 1015866))) (node (node (lf 1302663) (lf 66524816023607) (lf 9150593986187843240136) (lf 3514795)) (node (lf 84628054252200188107210760) (lf 35738356244527) (lf 66528037642341) (lf 1105978)) (node (lf 55528088969251) (lf 8486430125394151096454) (lf 141303419314353) (lf 116559507521576)) (node (lf 15906218149) (lf 132505178595529) (lf 3211529) (lf 13422592072)))) (node (node (node (node (lf 1597575) (lf 131955757547606) (lf 1597575) (lf 1597575)) (lf 62126769446953) (lf 118761551593620) (lf 3408159)) (node (lf 1220629) (lf 136902151184567) (lf 123710025162911) (lf 3187075)) (node (lf 10470252690) (lf 141300197744825) (lf 1117024664621465800) (lf 11275477032)) (node (lf 100617059377319) (lf 8560226109437932765320) (lf 140754200232120) (lf 12080463924))) (node (node (node (lf 1122439) (lf 15435874404) (lf 1122439) (lf 1122439)) (lf 1387141674136010772) (lf 48934106603545) (lf 3522869)) (node (lf 117110136316053) (lf 34638576050203) (lf 9445746397716005191840) (lf 12080685108)) (node (lf 10805829783) (lf 1613893) (lf 68726792429613) (lf 1187940)) (node (lf 128104447402149) (lf 14832738507) (lf 1958111) (lf 12214829110))) (node (node (lf 1679505) (lf 104465954168998) (lf 119311441666201) (lf 3457357)) (node (lf 118209782145171) (lf 68723839311925) (lf 127558852591782) (lf 1089642)) (node (lf 123708011454617) (lf 56629748359235) (lf 1080995317645164718) (lf 15033630744)) (node (lf 1417261) (lf 16040714443) (lf 3162371) (lf 12885639232))) (node (node (lf 1695903) (lf 35737953542185) (lf 1558296054712582170) (lf 3457381)) (node (lf 101715094462613) (lf 106115691372703) (lf 66527500738601) (lf 14228185172)) (node (lf 55528894308389) (lf 57730333810761) (lf 9445818464107209818288) (lf 11275108392)) (node (lf 3288719403) (lf 8265082710607389065360) (lf 3244301) (lf 136352864600136)))) (node (node (node (node (lf 873787397950718084) (lf 819290) (lf 873787397950718084) (lf 873787397950718084)) (lf 132504104607917) (lf 12617996333166656798742) (lf 3211559)) (node (lf 46731190509587) (lf 106115288703145) (lf 14967038111) (lf 3416479)) (node (lf 85837127663781805736280084) (lf 141300197728417) (lf 1630363545496281162) (lf 475153)) (node (lf 127005338427555) (lf 58829979623499) (lf 208915598770268) (lf 12214288438))) (node (node (node (lf 1122313) (lf 1015908) (lf 1122313) (lf 1122313)) (lf 846777897163456660) (lf 66526426865737) (lf 3522875)) (node (lf 7822230220957683957892) (lf 1548349) (lf 1603340847951945796) (lf 1089594)) (node (lf 14966579351) (lf 55531042021443) (lf 1957999) (lf 16643981329)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 140753462083774) (lf 14362001466))) (node (node (lf 1417373) (lf 104465886920854) (lf 123709622493337) (lf 3424597)) (node (lf 7896026202252887867526) (lf 106115557138605) (lf 62129454243941) (lf 1089660)) (node (lf 8265006124671624741008) (lf 118211393167559) (lf 13577312605488510992432) (lf 131951596797976)) (node (lf 4094009381) (lf 8781650092566125297862) (lf 3227907) (lf 12885770304))) (node (node (lf 270353) (lf 66524279119913) (lf 68725718605901) (lf 3457387)) (node (lf 119309428007063) (lf 12819292335) (lf 62129453998121) (lf 1835015)) (node (lf 99517413531813) (lf 99135754527527676485877768) (lf 991319) (lf 136350717116456)) (node (lf 11879702695) (lf 51133264076869) (lf 3211535) (lf 15034122324)))) (node (node (node (node (lf 303109) (lf 16643981402) (lf 303109) (lf 303109)) (lf 8855301943827497320592) (lf 122060287959238) (lf 3457321)) (node (lf 46732801155093) (lf 136901614280873) (lf 123710025179345) (lf 3383707)) (node (lf 14832378013) (lf 9445602264933595480224) (lf 62129722712165) (lf 13422960712)) (node (lf 8486285992611741450374) (lf 13691871426) (lf 1711436585126035516) (lf 117659958689846))) (node (node (node (lf 79791760605864921497911300) (lf 15436054630) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 103366241058964) (lf 123709622509781) (lf 3473729)) (node (lf 47832447000599) (lf 68723839311931) (lf 13134568226422339960868) (lf 14362001413)) (node (lf 35736342749209) (lf 97926090784102505085681668) (lf 61030076833871) (lf 98966247473176)) (node (lf 8560118009301034123400) (lf 6376005711) (lf 17248952545) (lf 15435874362))) (node (node (lf 9961593105864873607174) (lf 31339772813337) (lf 136904298930377) (lf 3359063)) (node (lf 48930482233365) (lf 105565801250972) (lf 66528037642343) (lf 12080701492)) (node (lf 11476967587) (lf 127007486173379) (lf 132507192107241) (lf 100066832859176)) (node (lf 11879686309) (lf 12396716465226540220432) (lf 3514795) (lf 116561655005256))) (node (node (lf 1319057) (lf 66524816023577) (lf 123160135041180) (lf 3482023)) (node (lf 7969822186296669536392) (lf 11806208975238779568176) (lf 132506789404841) (lf 15436144742)) (node (lf 56627600613411) (lf 110514274869385) (lf 712759) (lf 105565196386356)) (node (lf 12819226791) (lf 1531274456747122708) (lf 3490067) (lf 131955623329876))))) (node (node (node (node (node (lf 1597573) (lf 14362116182) (lf 1597573) (lf 1597573)) (lf 35737416622121) (lf 120960776315076) (lf 3473689)) (node (lf 1234000593027235859) (lf 136901614297269) (lf 1576312102153994270) (lf 3473785)) (node (lf 50031738740763) (lf 106115691421881) (lf 136905372803241) (lf 1106044)) (node (lf 88859811120685952352403462) (lf 128107668906181) (lf 136904835801273) (lf 15033860148))) (node (node (node (lf 1613957) (lf 16107962480) (lf 1613957) (lf 1613957)) (lf 1387141674337476644) (lf 1777753) (lf 3424565)) (node (lf 117110136283283) (lf 136901614182553) (lf 123709622460577) (lf 10201636888)) (node (lf 2214846491) (lf 13356277955) (lf 68727060930661) (lf 1835025)) (node (lf 89464347826477860678565896) (lf 100344827939109294114947140) (lf 17248936159) (lf 12214681654))) (node (node (node (lf 9887797121271134814212) (lf 16107143280) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 105015777091735) (lf 136904298930391) (lf 3424585)) (node (lf 118209782161559) (lf 68723570860061) (lf 131407143297191) (lf 1089636)) (node (lf 123705863954585) (lf 954875284611965060) (lf 16175194287) (lf 116558433779736)) (node (lf 58827831861283) (lf 14966989007) (lf 141303956119745) (lf 109964048269376))) (node (node (lf 1433735) (lf 31339772715033) (lf 8265118743802991411352) (lf 3375461)) (node (lf 84628054252200188107194376) (lf 35738356244511) (lf 62129454227529) (lf 12885426183)) (node (lf 55528894275619) (lf 1646665) (lf 9445818464107210014928) (lf 117659019165736)) (node (lf 15906349229) (lf 132506252353743) (lf 3227913) (lf 126457259802696)))) (node (node (node (node (lf 1335443) (lf 136353804124246) (lf 1335443) (lf 1335443)) (lf 132503030849705) (lf 120960574849172) (lf 3522847)) (node (lf 15944596496403) (lf 101717107875993) (lf 15101321423) (lf 3219847)) (node (lf 2214830101) (lf 141300197744817) (lf 1117024664621465768) (lf 12080783412)) (node (lf 127005338443943) (lf 8560262138234951729288) (lf 136904768684216) (lf 131953475846196))) (node (node (node (lf 1237127) (lf 868452) (lf 1237127) (lf 1237127)) (lf 11363464596172608667668) (lf 66526426882121) (lf 3424567)) (node (lf 117110136348821) (lf 1414164371881812010) (lf 9445746397716005126304) (lf 12214255621)) (node (lf 12819112095) (lf 55530236715075) (lf 16108069068) (lf 15435874321)) (node (lf 101716705222823) (lf 14027432133) (lf 1958079) (lf 12885426234))) (node (node (lf 1286277) (lf 104465954168982) (lf 136903762043033) (lf 3211601)) (node (lf 118209782210711) (lf 68723839311917) (lf 1071984270166769830) (lf 16107217008)) (node (lf 7084274890716363292816) (lf 56630687899719) (lf 1974385) (lf 10201366552)) (node (lf 7315234859) (lf 14966972615) (lf 3187075) (lf 15033958464))) (node (node (lf 1695919) (lf 35737953542169) (lf 1810525) (lf 3506533)) (node (lf 119307280507029) (lf 12953575607) (lf 57731139051561) (lf 14362001415)) (node (lf 55528894341157) (lf 48933703852041) (lf 9445818464106941382832) (lf 126455112319016)) (node (lf 7449485359) (lf 8855378520966094717072) (lf 3260685) (lf 13422788680)))) (node (node (node (node (lf 1089541) (lf 15435874394) (lf 1089541) (lf 1089541)) (lf 132504104607913) (lf 122610110881991) (lf 3309863)) (node (lf 46732801122323) (lf 106115288703129) (lf 1008928926440472734) (lf 3441021)) (node (lf 10805813403) (lf 7121298999747529801888) (lf 1630363545496281130) (lf 1187898)) (node (lf 127005875298467) (lf 58829979639883) (lf 208915598770236) (lf 105565330604086))) (node (node (node (lf 40134926082057) (lf 15435907174) (lf 40134926082057) (lf 40134926082057)) (lf 103366442524836) (lf 48933972287513) (lf 3350935)) (node (lf 1237015) (lf 35738222026805) (lf 1603340847951945764) (lf 12885991488)) (node (lf 14966841503) (lf 55530505183301) (lf 62129856929895) (lf 16644186232)) (node (lf 8560118009301034123428) (lf 15906611405) (lf 17249018097) (lf 737338))) (node (node (lf 1679517) (lf 1515577) (lf 136903762026697) (lf 3473749)) (node (lf 7896026205551422750854) (lf 106115557138589) (lf 66527500755045) (lf 10201653272)) (node (lf 1335331) (lf 127007486189767) (lf 13577312605488510795824) (lf 136349643374616)) (node (lf 7315234853) (lf 1712209) (lf 3416479) (lf 131954281152576))) (node (node (lf 401425) (lf 66524279119897) (lf 68725718605853) (lf 3285391)) (node (lf 119307817394325) (lf 12819292319) (lf 66527500509225) (lf 1835143)) (node (lf 774711505958748292) (lf 99135754527527676485861384) (lf 991287) (lf 11275305000)) (node (lf 12819243183) (lf 48933972254741) (lf 3244303) (lf 14227898452)))) (node (node (node (node (lf 565253) (lf 1015898) (lf 565253) (lf 565253)) (lf 8855301943827497287824) (lf 122060287959190) (lf 3506473)) (node (lf 46732801187861) (lf 136901614280857) (lf 123710025179297) (lf 1089543)) (node (lf 12684861589) (lf 9445602264933327044768) (lf 68727060930667) (lf 14228267092)) (node (lf 1384489) (lf 5436448837) (lf 1711436585126035516) (lf 12214550582))) (node (node (node (lf 110512261243017) (lf 16107044970) (lf 110512261243017) (lf 110512261243017)) (lf 1499191) (lf 119311441764553) (lf 3522881)) (node (lf 100615582834835) (lf 33539064504365) (lf 1892455) (lf 14362386518)) (node (lf 35736342732825) (lf 117111478853827) (lf 16175194343) (lf 100065759117336)) (node (lf 8560118009301034107016) (lf 7449747535) (lf 17248952513) (lf 868410))) (node (node (lf 1302673) (lf 66524279136309) (lf 123709622395033) (lf 3359067)) (node (lf 48930482233353) (lf 103915929829532) (lf 62129454243913) (lf 12214255623)) (node (lf 11476983971) (lf 127008023044291) (lf 132507192074449) (lf 11274764328)) (node (lf 12685025453) (lf 114912858317001) (lf 3547567) (lf 117661166649416))) (node (node (lf 1450129) (lf 66524279021593) (lf 121510263619740) (lf 3252619)) (node (lf 7969822190145161576584) (lf 11806208975238779568160) (lf 136904835915977) (lf 1106026)) (node (lf 30239724216359) (lf 119311039013063) (lf 2039929) (lf 109963242962996)) (node (lf 16040452263) (lf 1531272257522401300) (lf 3522835) (lf 136353669906516))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a43fa842b1009 0x135c27288389097 0x20b426e883089af 0x135442244d789ae) (w 0x135e26b88331076 0x137612f82650ef9 0x1032426c2710f2d 0x31c210484f815a)) (q (w 0x214e2ec869690a3 0x17d402e48558b2a 0x174434785f490af 0x1f8a42cc00100ba) (w 0xd6420e485b8672 0x217e166859690bb 0x1a342f448618a4e 0x219602385cd10c7))) (q (q (w 0x173400048678002 0x11c2e985ea8b9b 0x5822f5c5f50ba7 0x5bc43245f582c6) (w 0x194c1fe48658002 0x176c33648698bae 0x1d3404e878690d7 0x21be29b882290db)) (q (w 0x19ca438c20100e1 0x21ce34886738d3a 0x1c243ac51d0a2d 0x21c243bc54b07a2) (w 0x110420f487187a2 0x21ee16a805a90f3 0x163243ec0a70815 0x12e243fc5b908c2)))) (q (q (q (w 0xb0c11348818672 0x22162e185889107 0xa1c128488789f2 0x222e21f84209113) (w 0x162a446c3590999 0x160a447c2990b8a 0x177432548918d0e 0xd64445461f8c3e)) (q (w 0x224e146858c8c97 0x225600e801b0455 0x18c244bc53f099d 0xa342c546318bc2) (w 0x226e14682509133 0x163a44ec86b0c51 0x1a54329489f853a 0x228e332862a9143))) (q (q (w 0x229e11588a58cb2 0x22a6336867d0cad 0x177432c48ab87fe 0x22b614182508bbb) (w 0x22be34a86250455 0x22c615182170379 0xc82316c5df0c59 0x122c20f48b3842e)) (q (w 0x94a45bc43d116b 0x93a45cc28905de 0x111c45a48bb8502 0x22f62258588916b) (w 0x162245fc2990b15 0xbbc12748c18882 0x23160c882509187 0x1632461c28d1185))))) (q (q (q (q (w 0x11042c748c78882 0x232e2e385889193 0x1a04466c6950d25 0x23461448252919f) (w 0x1404469c2a30b15 0x18762ed861c91ab 0x93a46bc2bd0b31 0x85c18f48d9850e)) (q (w 0x149c26a84b691b7 0x237e285889e91bb 0x1622341c5d90d05 0x199430448e18a0a) (w 0x19a2471c6890c13 0x1a5431246698d2a 0x239614c858c8c4b 0x1622473c2870b19))) (q (q (w 0x16ec2c648e989f2 0x1c2476c28d11d7 0x64445648ef83fa 0x23c61ac84c8915b) (w 0x132a479c2ef1175 0x214c32a48f58322 0x23e6429862691ef 0x188230dc6850c35)) (q (w 0x188634581a30bbe 0xd9247dc2870b1d 0x95c2c648fd864e 0x22ce14a88b291ff) (w 0xffa46dc29511b5 0x1a04329c5d70ca6 0x240e10681a69203 0x8aa482c29f0b19)))) (q (q (q (w 0x176e33685db0c52 0x163a336c6950c31 0x5ec2654907889e 0x240648085829213) (w 0x1922485c5410991 0x7e42b346498cfa 0x13ec265490d8ae2 0x244629f84c8921f)) (q (w 0x12c2489c3570991 0x151c2da491588be 0x136c3b1491785e2 0x13bc3b7491989b2) (w 0x1dca48cc9190fce 0x1b1a48dc7eb09de 0x20c248ec6b909de 0x150c2b7491b9236))) (q (q (w 0x13d4273876c923f 0x1d8c27487e49243 0xd1248dc91b1242 0x11744024921876a) (w 0x111c3ef49238896 0x201a492c9230fc6 0x14ca493c821088e 0xd844854929876e)) (q (w 0x24ae144824c9217 0x8ea496c1910379 0xb62497c15b0492 0xd1216cc2db00aa) (w 0x8aa16dc3290756 0xca604e816d04e6 0xca41d5c89d096d 0xe54433493182da)))))) (q (q (q (q (q (w 0x11a408281090732 0x11a60e181c708d6 0x12d4499c8a907f5 0x215433549358672) (w 0x2741144855896a 0x24e61668598926f 0x1c8a49dc2ef063d 0x14842ca493d8aea)) (q (w 0x17362e785cc927f 0x173e38f843d1279 0x2744a0c8ab0969 0x1cda4a1c33909ce) (w 0xce425a49458aea 0xff24a4c4eb128f 0x644495494b813a 0x22024a7c2ef129b))) (q (q (w 0x17a4023495182da 0x9c415b82268bd3 0x255615b82fe92a7 0x15aa4abc0990451) (w 0x134025853f0a66 0x184a025c08100fe 0x172309c04710c6 0x1a3c2e845eb8bd6)) (q (w 0x147427284b48ba3 0x218e2be87228d1f 0x15e439884f90095 0x256629085968097) (w 0x148e291833b0969 0x12d4237832d081d 0xcbc1a5837292b7 0x257619b84b48697)))) (q (q (q (w 0x8da4afc2810641 0x214c3354961850e 0x258e47b859c90a7 0x13322efc5df0c7d) (w 0xa742c5463f832e 0x259e49e873692cb 0x15524b4c33907f5 0x95c114496b841a)) (q (w 0x10b404e83fd114a 0x25b610681a4914b 0x12e24b4c9690e59 0x1cb4196896f82da) (w 0x1ec1a7871d0716 0xd3e26983490102 0x1ccc01b816d1205 0x13fc27c871d0e5a))) (q (q (w 0xd3e269834f0e62 0x25c6026804908fd 0x12e24b9c0c701fd 0x22021fbc22b07ee) (w 0x25d60b68227113a 0x8aa317c6850c5d 0x112c2c74977813a 0x13fc225839092f3)) (q (w 0x20403d897b86b2 0x25fe227890492fb 0x10324c0c16d096d 0x110c07f4983865a) (w 0x9f43898709018e 0x1f403d825704ca 0x124245847c930b 0xa4c07f4987809a))))) (q (q (q (q (w 0x262e05681009313 0x25f6398897d0e39 0x263634d862d044d 0x263e2eb86930b29) (w 0x1cda431c98710c5 0x261c39185750096 0x24f64c3893c8097 0xc7a4c8c2c30b31)) (q (w 0x1fc03e82ef051a 0x218c38949938b76 0x265649e87371326 0x1052336c66d0d25) (w 0xd3c18280dd01b6 0x8a4384870d041a 0x163412b82930522 0x1ca422984990b12))) (q (q (w 0x186431c86270cd6 0x17842eb85d90cba 0x235c34886930d2e 0x261c391848108de) (w 0x1cdc4b8804b0e66 0xb344318713127a 0x1c5c39c89950e36 0x114c24b404b8e1e)) (q (w 0x261c031805f11ce 0x12c49e873712e2 0x1ca2025c8630e26 0x145a025c04b0932) (w 0x147425b40dd90e6 0x10563138228869f 0x11f2240c51f0b29 0x17224cc049009a)))) (q (q (q (w 0x114c23f45d78bee 0x12402685750e6e 0x228c11445d98932 0x10f423f45e18cb2) (w 0x13424c85d90e46 0x19f433d44998092 0x17de2dc87368bb3 0x10ec2c146598aea)) (q (w 0x19ee46785828cbb 0x1c2421d869391ae 0x31c38e871b0e2e 0x1c4c39883590b82) (w 0x15dc2b9841d083e 0x11f4258873908de 0x126403e8049009a 0x12c42fb804b0102))) (q (q (w 0x1f4024804d08fa 0x1c3602580810932 0x19ea398c6830b05 0x228e43088638876) (w 0x12c438686590e45 0x1f4024804d08fa 0x1c3602580810932 0x1c8c27384d512f9)) (q (w 0x1cb42e186590e66 0x13942de8732927b 0x1cb4386893d0e6e 0x124026847d0962) (w 0x12c040849900fa 0x1f432c84b08e1b 0x13423e804b0102 0x1c6a49ec4990092))))))) (q (q (q (q (q (q (w 0x24f439189850b82 0x13423e84b10e1a 0x20424c807d0092 0x11f425885f70096) (w 0x20403e8049009a 0x145a24cc4990096 0x176431e446988d2 0x13424c847e8c7b)) (q (w 0xce420140498092 0x100e2938946809b 0x191a24cc43f10b9 0x136c4b746478d0a) (w 0x1a5c34284148e1b 0x24f62e288e4882b 0x19aa302c6850c09 0x263c33c466b8d0a))) (q (q (w 0x1a1432a496f8aa6 0x25c647b83fa8cab 0x149c19c897d8b2a 0x261e26a84b4930b) (w 0x12e24c7c20d0ab5 0x201a454c3fb1152 0x265e22089958af2 0x17ca4ccc89d044d)) (q (w 0x7142f545f38d1a 0x2602346c397072a 0x102a4ccc16d1332 0x15ec3b7499b8882) (w 0x1e8a4cfc75d133b 0x268e41689a18af6 0x23824d2c57b1059 0x9c20649a78896)))) (q (q (q (w 0x151c2b749a98046 0xc447749ab841e 0x26b62bd875c91df 0x1b2c4d7c57b0d61) (w 0x26ce2bd87789363 0x141c4b249b58f16 0xece1d983ec936f 0x26e63df82bd0fa9)) (q (w 0x26ee17680c3049d 0x8ec11b811f0165 0x26f62db8588823f 0x1e724dfc19704a9) (w 0x1ed24e0c5750aee 0x27163ca89c38afa 0x9324e3c4e912d5 0x16429849c98322))) (q (q (w 0x233433c452f8a5e 0x272e2aa85970a63 0x27362e483eb0add 0x16424e7c35b0839) (w 0x274e2e389d18a16 0x10724eac5271395 0x147c3fd49d786a2 0x276e2be879a93b3)) (q (w 0x8a24eec4630b21 0x19fc32249df811a 0x17462e880008c8b 0x15c24f0c57d0fe1) (w 0x147c2cb44a7894e 0x279624785b493c7 0x189a2f9c5f300b9 0x19f433a46278d0a))))) (q (q (q (q (w 0x15a41e485708ceb 0xf4c1e3856e8d0b 0x27a61b084d093cf 0x16324f5c03f01fd) (w 0x9c16d49ed888e 0x5de012817685b7 0xd1a0bcc02502f1 0x9c1a14347804e)) (q (w 0xd1601383448687 0x54a0cec0310339 0x1fc10e415380fa 0x35e01780d6843b) (w 0x3520cdc0310335 0xbc06940d5805e 0x34601780d081a7 0x542438c03310e1))) (q (q (w 0xb4021415180fa 0x10601680408087 0x53a0aac07d02a9 0x1fc10f414f80fa) (w 0x86603f8218843f 0x2d203fc07f0435 0x8c05940b58046 0x2c601180b08167)) (q (w 0xfc210dc08107dd 0x2041f643ef8102 0x116016804487db 0xd8a1b2c03306c9) (w 0x9c49043638066 0x23f601988fc87e3 0xf21d9c0810765 0x1e41ee403d8032)))) (q (q (q (w 0xe600c803887bb 0xf6a00cc0190075 0x7c19e403b80f2 0x61e0158186867b) (w 0x282015c02b0309 0x1d40a040a18036 0x506019887680eb 0x26020c2c5bf122d)) (q (w 0xa2c4dd43db89b6 0x100e26f840290ef 0x25d248bc4d91269 0x1754000492189de) (w 0x17562f780468003 0x11a2f6c5ed008d 0x17e402e40478be2 0x1762fd805c8bdf))) (q (q (w 0x21a2f8c5fd010d 0x182c08a40878bfe 0x17e6306812a822b 0x762095c60f0255) (w 0x190c19241d98c46 0xe9e32683a6864b 0xc920ecc67d03b1 0x19f41d343258cfa)) (q (w 0x17c633285f0874f 0x21a2fdc6410c69 0x190408a40878c82 0x4ae320812a822b) (w 0x18ca2fec69d0cbd 0x19fc2f345ff8d2a 0x633f80008bcf 0x17ba2eac6770ba9)))))) (q (q (q (q (q (w 0x198c02e45ef8cee 0x11e31b804680bb 0x52017c02f0029 0xb400a406980d2) (w 0xc60188014805b 0x52019c0330029 0x19c00a406580ca 0x182e379801480cf)) (q (w 0x52306c6e50029 0x1be400a460f8db6 0x18ce37e80148c47 0x5231ac6d70029) (w 0x1bac00a46378dba 0x190e37f80148c83 0x52326c7050029 0x1c1c00a465f8dee))) (q (q (w 0x199637080148cc7 0x5233bc6e90029 0x1bc400a467d8dda 0x5638080148cff) (w 0x1c2004c00900e1 0x34038400b8016 0x1c63508070801b 0xe201ec0290079)) (q (w 0xa400c40398052 0xa6039803c8033 0x6201cc0730071 0x84021401980e6) (w 0x1060108040807b 0xb2021c0210089 0x1a94038402d8042 0x1c6360860a808b)))) (q (q (q (w 0x183a305c6b50c19 0x1b1c311460d8d56 0x188e36586328c1f 0x18da319c6a70c69) (w 0x1ae432046358d5a 0x190636686428c6f 0x197a321c6d30c99 0x1b54331464d8d8a)) (q (w 0x198e35886648cbf 0x19f2332c6b70ced 0x1afc33f46778d76 0x5636780148cfb) (w 0x266233fc5b913d9 0x5ac25b469589b6 0xb8c13082fc8d3b 0x9b40b682268d43))) (q (q (w 0x1b0627f858e8d4b 0x78c0bb46d588ae 0x1b6e11d82390daf 0xa4c3a746dd814e) (w 0x5b444146e18f46 0x1cf414987788dcb 0xcc01884d08dd3 0x1bb647c85968dd7)) (q (w 0x1bc616185270dca 0x1e1a36ec00f0db9 0x93a379c5970586 0x48420346f7819a) (w 0x10cc3a646f9881a 0x149c41046fd900a 0x147c293882e8dff 0x9e4130873e8e03))))) (q (q (q (q (w 0x1d74131873a8e0b 0x1ec02147058e0a 0x13a427988328087 0x1c1e437882480f7) (w 0xe2a37ec6fd1051 0xd041c5486f867e 0x1f8c21d874c926b 0x4d406949759052)) (q (w 0x94011823a9333 0x20fc29088309377 0x12d430747018e02 0x27be29084b493db) (w 0x27c6019802f0841 0x13424f9c4fb0991 0x7fc0b04195832a 0xdc0d341fb83f6))) (q (q (w 0x14843d149f584fe 0xb5c11c49f78f4e 0xaf417e49f9815e 0xf3c1c849fb85c6) (w 0x125400643c7878e 0xadc35249fd8926 0x1d6c12f875c93ff 0x9a413a87789403)) (q (w 0xa4c2c542699402 0x76629281d89403 0x11a62fe867308d1 0x1c2501c2a50b19) (w 0x1c9400680090016 0x281627f85888e4b 0x219a501c45b1405 0xa4c2c64a078212)))) (q (q (q (w 0x762505c45b1413 0x5ac15c820b0386 0xae627c858a83b3 0xbf22c9c2a50b25) (w 0x1f8a506c20d04da 0x2162507c7f50852 0x5640c34127824e 0x89a0c3c1a7034a)) (q (w 0xafe15f816982d2 0xa2c508c0c7049d 0x285610682fc9427 0x110c50bc0c7083d) (w 0x13b427b87e49433 0x287627788809437 0x181a50fc3391065 0x113c2c646078c92))) (q (q (w 0x288e27688349443 0xc2512c03706ed 0xc72513c00d0012 0xa2c3ac4a298262) (w 0x28b604f82289457 0x2882517c4631409 0x112c5024a21854a 0x28ce19c84bc9463)) (q (w 0x69a198c33107f5 0x289a039c07300ee 0x108203bc19706c2 0xff251ac44d06b2) (w 0x640d14a378bc2 0x17b42e685e702fa 0x5f604f80970bd2 0x23c22f3c16d1069)))))))) (q (q (q (q (q (q (q (w 0x26c0734a3989f6 0x28f61e285669477 0x3f24efc9df0815 0x8542b84a3f818e) (w 0x290e00586429483 0x12e2522c00b0c19 0x4740804a4789b6 0x3400586349493)) (q (w 0xaba387c70f0012 0x73e1628597039e 0x1caa162c2c112ad 0x64c126472b82da) (w 0x292e0cc84d092af 0x2832526c4e50ed9 0x112c42e4a0d856e 0x31c2278988949f))) (q (q (w 0x1b0623186c09313 0x24da528c4ff11e1 0x23e44c8493784e6 0x2956378882094a7) (w 0x174a52bc43f080d 0x7cc0d24a598d3a 0x13e42c741ef83de 0x2176222885c83e7)) (q (w 0x296e13a826d0fb1 0x12c252ec51d0969 0x12ca52fc07d0102 0x297c03e80810096) (w 0x297e33584b68097 0x12ba039c72b00e5 0x1cae03e80810092 0xd3e274816d069d)))) (q (q (q (w 0x2c2303c6071449 0x82417e4a618232 0x17ee2fd869a94c7 0x1fa532c5270aa5) (w 0x171c4494a6783be 0x29ae13b873a94d3 0x291a536c3e90965 0x114c4494a6f913a)) (q (w 0x29ce19c883494e3 0x29d621d8431101d 0x108453bc3cf11f9 0x29ee0a6810094f3) (w 0x29f6005800d005d 0x219a43dc9f910f5 0x189c11349f9865e 0x8a253fc2cd04de))) (q (q (w 0xa440dd4a818122 0x16ec5104a838322 0xb0c2388a36950b 0x2a1e143824c946f) (w 0xb4e169852d0b2d 0x1932432c16710c9 0x2a26394800b0012 0xc12545c131029d)) (q (w 0x193a546c2d1027e 0x19e252cc03b14b2 0x297a547c9c70cd2 0x10b44a54a9182da) (w 0x2a561f583909527 0x10b404e85e107fd 0x2a662828392952f 0x2a6e02b80550a65))))) (q (q (q (q (w 0xa7c54ec0ad0471 0x2a860b784b6953f 0x1afa551c43d0815 0x15f43584aa58afa) (w 0x183449086b8954f 0x1400185070a0a 0x142c2c74aa9800e 0x3f409681529557)) (q (w 0xce44a04aad8202 0x1a8610686a0955f 0x165a554caa90d8d 0x1bb41144ab18d2e) (w 0x8c0108a3e8ddb 0x2ad620186229567 0x183255bc2a70b19 0x13e428386230e1a))) (q (q (w 0x1c3600380050006 0x6ec0df81f50439 0x2ae60288021004a 0x111c55dc5c711c9) (w 0x2afe09d80f8957b 0x1afa560cab30cf9 0xfac1c94ac38aea 0x2b1e2b98622958b)) (q (w 0x94a564c5770c85 0x188a565c18d05d6 0x140018549135e 0x26c24d7c045000e) (w 0x26a24d7c9af0a96 0x111c56449b1887a 0x14c4d8847f095a 0x142d685a1009e)))) (q (q (q (w 0xc7a4d8c003000e 0x117c07a821b0ac6 0x26a207ac4af095a 0x35407a847f08aa) (w 0x14c0a481391362 0x26bc179806d0d62 0xc08685ad0b42 0x27451b40d5809e)) (q (w 0x35606a86c481eb 0x8f2014c02901c5 0x8c012823b0622 0x43418385b4821b) (w 0x8c012823b047a 0x1c2dd8ac8821b 0x21fa09cc0050006 0x3d435d4307854a))) (q (q (w 0xc2c256431188a6 0x14c206858d08fe 0x26be02780270046 0x18cc4d784270621) (w 0x1403886b5060e 0x18d45648003000e 0x140018007021a 0x1c636281390b6a)) (q (w 0x97436983070d4d 0x18d4362807104be 0x140018007021a 0x1c00280030cbe) (w 0x2a92038c0d50d62 0x1c435886c50916 0x3562308a7a80e3 0x436011802114f5)))))) (q (q (q (q (q (w 0x18cc35c8339152d 0x111c230845d0d7e 0x4e600380050006 0xe4a183c2a50219) (w 0x9c01083eb088a 0x26be150810c8623 0xc366852113d9 0x26c63638007000a)) (q (w 0x28724f6c19b09a1 0x14142c84a1d82da 0x11841834a7b8b8a 0x1b1c55a86b8860f) (w 0x2aa42858501002a 0xc2c685890552 0x9641108007000a 0x1c435b82cd0d62))) (q (q (w 0x13621b804c952f 0xc4255ac5270b3d 0x18dc55a86cf0a0a 0x1c0028003009a) (w 0x170c43080148623 0x21ac34b865f152e 0x1400186290c4e 0x36403886b7000e)) (q (w 0x2a5e22389a90d76 0x1400182cd0cbd 0x2a5c3634ab5800e 0x1adc12c8ab50452) (w 0x1aec04e86b100e2 0x252a54bc4471352 0x178604e842d0bc2 0x2a924a5c5070551)))) (q (q (q (w 0x26a254bc6b1152e 0x2a5c3624aa58882 0x1c00280031592 0x14042c74a978d62) (w 0x35e09680d69593 0x9c01085091589 0x9641718954958b 0xb2e1658a2c92ab)) (q (w 0x122c516c449083d 0x1c0028aa70cfa 0x2b3654b86a70006 0x21fc23f80f10959) (w 0x15dc3698aa50b72 0x11243588053159a 0x19f42458a970d4e 0xc0038005154e))) (q (q (w 0x190a029c6c5009e 0x13f426546b18ae6 0x5a61648168952f 0x1662553c47107f9) (w 0x11bc2544acd88e2 0x14402782dc959f 0x8c012823d00e2 0x2522029c0530d5a)) (q (w 0xeec1ee40718a4e 0x10cc4d786a68777 0x1400186bf0c9a 0x18e21eec427000e) (w 0x16ec55c464d919a 0x2b460fe819c935f 0x112569c14f0961 0x87256ac2f505ee))))) (q (q (q (q (w 0x92c2124ad783ee 0x2b5c0da4ad989a2 0xc0256dc1911392 0x84170824b157e) (w 0x2722180c0530046 0x14c2b986cb05de 0x19f256ec6ab157f 0x9fc3538575018e)) (q (w 0xc4e4824f0c1a 0x1b2c12b8007000a 0x199256fc0530ae6 0x14001827b05de) (w 0x2b8656f8053000e 0x7dc27e8abf0439 0x1aac0c881b50376 0x15cc3658adf15c2))) (q (q (w 0x14c0288021004a 0x14045414adf84ae 0x14c01080251507 0x1a9c18386c495c3) (w 0x18d413682730cca 0x1400180071376 0x16ec4694ae384ae 0x31c319826f0cca)) (q (w 0xc00389bb0c6a 0x14c12b824f000a 0x26be2db89ae95cb 0x2b94573c5790d7d) (w 0x95c02989c90c46 0x2b960038003000a 0x162a574c46102a5 0x19fc0a84aeb8b76)))) (q (q (q (w 0x6c418f812d01a6 0x18cc13986ab15ca 0x1c4dd8635009e 0x93c2dd80050006) (w 0x14c12b82ef049a 0x93c0638ae695cb 0x141c56b4ae780a6 0x8401281b50376)) (q (w 0x2ba407e4aed80a2 0xbdc576824b01f2 0x2bb6285863695d3 0x1adc1368ae90d55) (w 0x14c02780230042 0x1c12b89bb0c6a 0x2aca574c0050006 0x2b943324aef889e))) (q (q (w 0x26ec31a863304de 0x1c12b8adf0da6 0x14a572c0050006 0xbbc5744aef95de) (w 0x2b9c3114ae980a6 0xc57186ab15c2 0x2ba412b8007000a 0x2b7e56f86d315ca)) (q (w 0x1aaa571c45b1351 0x15cc27686cb1392 0x2b7c36380530b06 0x2ba6561864295cb) (w 0x2bc60038003000a 0x1b14578843d0819 0x1632578c0270046 0x2bd62298af38b72))))))) (q (q (q (q (q (q (w 0x2bb2578caf10d8a 0x2b8433586230806 0x1bc443086ab0d2e 0x4e42c88aa9002a) (w 0xb3436385b90d6a 0xc00389bb0c6a 0x1aec35b8adf000a 0xc32f86c515e2)) (q (w 0x2b6a09cc007000a 0x14c0288021004a 0xc09c8643158e 0x2aa62a78007000a) (w 0x2aa430689ff0c15 0x1a0431286c70d6e 0x4e432184d30b06 0x2b7c00380050006))) (q (q (w 0x2b6e4a886c69553 0x8ac0b4809d02f9 0x5b4351869f002e 0x291c19d83350d8e) (w 0x2b6c31b84fb0c46 0x1c002800302da 0xdca0b4c4d30d8e 0x17942e68039069a)) (q (w 0x1a7c00b85d30bd2 0x178c01c417d8d46 0xe9419883770b9a 0x27404f817d0742) (w 0x75c0b38653012e 0x188c19c84b51102 0x1aac28484fd0d72 0x5c55486cf02d2)))) (q (q (q (w 0x2bc435d86b70d3e 0x189445086690d8e 0x1a1c324861d0d02 0x4e432184d30b06) (w 0x2b7c00380050006 0x5a611d86ac8073 0xe601280230072 0x2b9a022c0c30089)) (q (w 0x27411286a70602 0x188c10288810ca6 0x1aac0dd8191037e 0x1a2c33485df15b6) (w 0x13ac19c85830d02 0x1b1c0298021004a 0x2bc435d86b715be 0x1400181390c86))) (q (q (w 0x2b0a0bec039000e 0x841f2838d06aa 0xc09c8643004e 0x75e01c8007000a) (w 0x1a9a112cad500a5 0x1aac04e818d008a 0x1a0431289ff0452 0x894572824f049a)) (q (w 0x14c0be863703ae 0x1b1c57886bb15be 0x18d415b81390c86 0x1400180071376) (w 0x2b1a022c6b50d6e 0x1c002800306b2 0x156c28e864083af 0x840eb838d07ae))))) (q (q (q (q (w 0x83436384e5004e 0x1c0028003002a 0x160c34385d91586 0x183456f86c709ca) (w 0xe402280151572 0x1400181390c86 0x5a201cc6b7000e 0x9401c86b902fa)) (q (w 0x110c55940398046 0x1b34290865e808b 0x1b1c00380050006 0x19a40b684b70273) (w 0x1b1c27585830d02 0x19020b4c6b915be 0x197c15a817d92b2 0x940b486ad046a))) (q (q (w 0x8c00380050006 0x13ac2c18681119a 0x2b7456f86c70d72 0x4b418f41698072) (w 0x54378860a83af 0x1b4c5758038844b 0x100c32f416982d2 0x28743558ae10c46)) (q (w 0x1b1c19c870d002a 0x14c2e38a710d76 0xc00289bb0c6a 0xce404e88ab000e) (w 0x171c3198a710d76 0x18d435c8053060e 0x1400180071376 0x5a401c86c50d8e)))) (q (q (q (w 0xc5c0d886aa846b 0x6c632f82df0dca 0x14001823515d1 0x11402942df800e) (w 0x13c0d886b4808b 0x1c31a86c700a2 0x14c12680050006 0x13c12780cf02a2)) (q (w 0x10f402289bb00a6 0x14c16f82ef1352 0x160c34086250072 0x1400182350c86) (w 0x2b7c0b484d3000e 0x19a44d8865e808b 0x8d432185830d02 0x134c00380050006))) (q (q (w 0x1aec19c8adf02d2 0x11636386b9008a 0x197a027c1f5063d 0x14600380050006) (w 0x234a0b4cabf0071 0x5a4369850b135e 0x8920b4c039008a 0x26ec31a8aeb0a0a)) (q (w 0x14001860d0d8e 0x1b9431a41b1800e 0x1a0431289bb0d6a 0x18340d8864315ca) (w 0x11402882ef02d2 0x14c00380050006 0xe601c8adf0d8e 0x11631b843f1351)))))) (q (q (q (q (q (w 0x1ac2028c0cf04a9 0x1c0028003051a 0x1ac20b4c03900a6 0x1a520d8c6ad050e) (w 0xad411e4225856e 0xc11281b0846b 0x2b7c0298007000a 0x1b1c0b486b70072)) (q (w 0xc30686b50272 0x4aa0b4c007000a 0x1a5a095c10705ce 0x1ac20d8c93914fe) (w 0x14c01c81690522 0x5a600380050006 0xb7e164816f045d 0x17342f280b90051))) (q (q (w 0x1a7c00b85e90ba6 0x111436240178d46 0x140c33e8359071e 0xce419a8637002e) (w 0xb2c0b386530676 0x1400186250456 0x1b1c0138021000e 0x225a00bc6ab013a)) (q (w 0x19f4367863706b2 0x15d426984e509d6 0x64456f86c70b06 0xa4432181690d96) (w 0x1400180530072 0x182400b4029800e 0x1aac01486810d12 0x5e0b486cb15be)))) (q (q (q (w 0x841ac844b071d 0x2422165c4ff004e 0x13a42ac81a10a6a 0x5a43658adf041a) (w 0x1b12180c6c702da 0xf5c18086cf07d6 0x186401380210726 0x18dc27f88af0cf2)) (q (w 0x1c00180050672 0x88406c819f0556 0x5a436582fb0072 0x1b1c56f801702da) (w 0x11743624307813a 0xc19c8637060e 0x67c1558007000a 0xbec01c822101b2))) (q (q (w 0x2872183c6c7002e 0xffa198c3391156 0x5b4453809d060e 0x2743638adf002e) (w 0xfac1808014802f 0x117427f839307ae 0xaac19886c50c6e 0x187434080290c1a)) (q (w 0xb7c31486250bb2 0x1400182fb002e 0x2b7c0138021000e 0x3640b486cb0072) (w 0x5e04e86c70442 0x160c34086250651 0xa24321860d09da 0xc00b8665051a))))) (q (q (q (q (w 0x2b7c0298007000a 0x1b1a00bc6c70072 0x1a0433481391302 0xa2430684ed0b06) (w 0x199414686430d8e 0x14001803900a6 0x23d2014cadf000e 0x1484320413989fa)) (q (w 0x1b1c00380050006 0xc06272858285bf 0x2a4448e84571351 0x140018ae10c1a) (w 0x19f2183c6c7000e 0x160c2ba84eb008a 0xc34183070c86 0x1b1c56f8007000a))) (q (q (w 0x1160b486cb05be 0xb7c022869710bd 0x5c33b80290cbe 0x5e0018007000a) (w 0x160c34088cd02f9 0x1b1c141860d09da 0x1ab456f82870c86 0x197c01c8053002e)) (q (w 0x8d400380050006 0x5c3568023004a 0x18944a9860a802f 0x2b7c27685830d02) (w 0xa2c35b82930c86 0x18d4147860d02da 0xe400b86a7050a 0x1c00286c700a6)))) (q (q (q (w 0x109c4d440178006 0xa65298882804b 0x1c00280250ced 0xc12012c0170006) (w 0xc4432f403981be 0x189c2ee8697156a 0x291c1fa822b0c56 0x19f416586230bb6)) (q (w 0x10dc216809d0c6e 0xa4c14686330d6e 0x14c00380050006 0x1b1c0b68025002e) (w 0x10a456086a6808b 0x1c0028003086e 0x2bca0b4c42700a6 0x11600b8427008a))) (q (q (w 0x2ae40bec5bb0b21 0x5a431b8ac50a16 0x1b1402286ab0522 0x14c00380050006) (w 0x1160128017084e 0x1c00280030d62 0x108c251838a846b 0x3ec11a86cb06b2)) (q (w 0x1a9c362867d018e 0x10d421c842b0c6e 0xc01280450c86 0x8c0108007000a) (w 0x5c2138053004e 0x1a9c51f83dc804b 0x9d413b86650d56 0x1c002800304e2))))))))) (q (q (q (q (q (q (q (q (w 0x109c02980230042 0x274c332402184ae 0x9bc31b86c50d56 0x1aec319816904e6) (w 0x140018aa515de 0x1b4c12b8427000e 0x171c53840238042 0x199433b86c5004f)) (q (w 0x14001826f085a 0x843698053000e 0x2ae2011c0230d7e 0x9b43558ac50a16) (w 0x18dc362810d0d6e 0x1a9c57186bb02d2 0x95c01086d30046 0x1c0028003004a))) (q (q (w 0x1ab2010c017084e 0x19da011c0211376 0x190c31984391352 0x1ab40118287050a) (w 0xc00b84270042 0xe0298007000a 0x93a002c5070b21 0x117453d4007819e)) (q (w 0x8604e8330802f 0x1622011c45d1409 0x219a012c50508ba 0x2192022c16b02ca) (w 0x167a029c33b066a 0xcb425a40fb859a 0x16e001805a821b 0x1baa08fc003023d)))) (q (q (q (w 0xc01941698006 0x8d600189f08067 0x1a2018c0030061 0xc01740698006) (w 0x1960018064805f 0x289a033c00300cd 0xc03b42cb8006 0xb7e0018a7c80ef)) (q (w 0x2022001c00310f5 0x1e32183c57d0af6 0x15e43c143118a6e 0x3400486328663) (w 0xca19dc7090016 0x132c2648353032e 0x7c00e84bc869b 0xfac2e484b2803f))) (q (q (w 0x2400686628743 0x23521eec7130016 0x85418c43f58b76 0x16a2acc5c50807) (w 0x17142ac831b0286 0x1566295895c8287 0x167e27e818f0995 0xede1db812300b5)) (q (w 0x251a2edc441080d 0x140444f45e58a3a 0x944568824e8c67 0x194e2ef82fc8c6b) (w 0x162a33cc51d0a29 0x1a8e283869f8522 0x13bc0b683ab13fd 0x1a9e10b85688757))))) (q (q (q (q (w 0x102a355c2bd0f29 0x59c43346ad815a 0x1ad616686ec8d63 0x1ade391848b0e55) (w 0x179235cc4470095 0x193417f46bb89ce 0x1b1628f897c8d7f 0x1c92363c52710a9)) (q (w 0x18402f806308e2 0x18629084b680bf 0x18e11d8089023d 0x1b2e19c84e71281) (w 0xef61de83c10aa5 0x165a167c2cf05f9 0x1c439943c1857a 0x1a0433487390b7a))) (q (q (w 0x111438e84eb0b06 0x1c8c040807d0956 0x122c21c86b70092 0x170435b40718e46) (w 0x1cb4038827d0e36 0x10dc4c240718e12 0x1cdc2dc86b88aa7 0x240a038c72300e2)) (q (w 0x8ba35cc03704f2 0x1964038422f813a 0x1b3e21689688d9b 0x195434b88d70e2d) (w 0x1c7438d805f0d9e 0x1cdc389845d1326 0x1b3402585750afa 0x17e03887090e72)))) (q (q (q (w 0x12c35b84611289 0x122c255407180be 0x20403e87230092 0x196439184490093) (w 0x163a02fc05f00e2 0x10f44b340718526 0x17c38f804b08a6 0x173a03ec6590097)) (q (w 0x1f4024405f80be 0x12602585f700be 0x6fc0de815b02f1 0x17e0ad81768097) (w 0x12dc15a8163046d 0x1ca203ec52112b2 0x116c0f940498092 0x7ce29f890e8103))) (q (q (w 0x12da2e7c2ef1255 0x21ac448415982b2 0x3c0ad811e8bef 0x1ade0c4824c8cb3) (w 0x1b361668a911561 0x2aba367c0c704a1 0x16ec50146d389de 0x1c262e285928dd7)) (q (w 0x74e0ea81d30341 0x26320eac2c30b2d 0xa6c11d470d859a 0xaf43504713815a) (w 0x27412e82288d43 0x1c6e16186ec8e2f 0x47c031800f0c69 0xdc13c81a68e3b)))))) (q (q (q (q (q (w 0x1c7e12c8226834f 0x1c8e14082ef0499 0x23ba165c00b0595 0x15d43ba47298092) (w 0x1cae149828f0ece 0x24006800b02d1 0x1cce489872d8092 0x2c004800d0cc9)) (q (w 0x9b449046658092 0x2400686228e6f 0xe4a39cc0490016 0x2b2a42ac38f078a) (w 0x150c2cf48658512 0x219e27b89f48b3f 0x14a112c26d0449 0x740224053803a))) (q (q (w 0x11603c8a58803b 0x7ea03cc5251541 0x12416541fb82c6 0x21ee067841e8597) (w 0x21c2448c1ff0595 0xebc1a248978266 0x1f1244fc38f0722 0xfc07e48a1856e)) (q (w 0x5560a981550232 0x107a453c18d0499 0xea41f748ab818a 0x11c440943a98786) (w 0xc443c548af8fea 0x2416f43118f1e 0x149c3dd48d38092 0x5b43af48ef8f82)))) (q (q (q (w 0x15ec3ca49038f76 0x10a448b49098f7a 0x244e0cc84ca921f 0x1b1a48ec4470839) (w 0x634495494589ce 0xcc6198878a928f 0x26124aec21b0951 0x23dc2ca49678852)) (q (w 0x2606065806492d3 0x2b624c6c5090ae1 0x534258499386c2 0x26be13587789353) (w 0x53a4d8c3550839 0x4406949bb8232 0x1ac037836313a7 0x27d6066825493e3))) (q (q (w 0x21a446c5031119 0x174c2e880950206 0xa8c2e28004810f 0x11e423d805a800b) (w 0xe7c25a40958092 0x40e10684e90ab6 0x160a501c08901a1 0x1f9c3a884f104fa)) (q (w 0x289e21384450892 0x94426688970995 0x3452248978092 0xc043b64a3f8092) (w 0x291632683c08603 0x291e0f1812305b9 0x12454e823b0006 0x12c41d8821a8007))))) (q (q (q (q (w 0x27f432143b1895a 0x12424a84930016 0x125424980088c87 0x290a321c0490c86) (w 0x2a02521c049001a 0xa3c5084a5384de 0x29c60f1817894b3 0x15d441e89931021)) (q (w 0x2b40014a7d8ae6 0x29fe08d8a9c8007 0x155a552c4430819 0x25ca0f8c20903e2) (w 0xcc2674209851e 0xb2c004800d0016 0xd5c26745578092 0x2aa627d854112e7))) (q (q (w 0x12e408983a30bd9 0x16a089c2270456 0x124438405b8092 0xf6024803c90e3) (w 0x502020c0490081 0x1244fe41418092 0x36024800c93fb 0x2a004c0490011)) (q (w 0x12403b400b8092 0xb7e02482de80ef 0x50a1dbc049076d 0x13b440340498092) (w 0x256429080dc8287 0x2ac62de8804955f 0x1e0a559c3950bd5 0x2ad60b1817112a6)))) (q (q (q (w 0x201a55cc1c102c1 0x163255fc5970a4e 0x932560c4530b8e 0x2b1617a8ac38332) (w 0x58411b81db0395 0x9ec3c1876702e2 0x20120e5c25704e2 0x1f2c0e5880f10fe)) (q (w 0x93412882ef01a6 0x1b920e5c257158a 0x1ef20edc34f113a 0x14144de4ac7856e) (w 0x2a2c2544acb88ae 0x9ac3cb4a8b8966 0x99439f426b84fa 0x1e92132c26b0e86))) (q (q (w 0x1072135c5730aee 0xb5402d4ad18882 0x7d403f4ad585ae 0x2b6e4ca882c95b3) (w 0x2b763d0843d1381 0x3e607c81170215 0x9440c8800f0db5 0x42e05180bf050a)) (q (w 0x22c07c81ab0475 0x93c17b810b0c6a 0x3c05f80a304a2 0x1124411408b850a) (w 0xbd439c8493142e 0x20241428a1105ee 0x1092051c5730aea 0xf0440840f993fa))))))) (q (q (q (q (q (q (w 0x69428e8619119a 0x2034403820d1016 0x134c01a804313e6 0x9ec2a4835d0992) (w 0xe2a01ac5750ece 0x42e1f183d505b6 0x144c2de847f0951 0x156a08bc3c30736)) (q (w 0x195c405851f0bb2 0x20341ff8a7d041a 0xcac1eb83e7065a 0x1f7c21a811707aa) (w 0x15fc07f81530216 0x1d9c2a484c909a6 0xd43f880a9011a 0x1ed447987cb015a))) (q (q (w 0x1ca41ae80f90aea 0xbdc04581970062 0x9440bd8199049e 0xd60518285118a) (w 0x6ae195832d1201 0x144c2de847f095d 0x11940d583c30736 0x1d9c13d84d30afe)) (q (w 0xe2e21385750fe2 0x3dc1c5845f1009 0x23142a484c9006a 0x2a404688f30f96) (w 0xbdc394835d01f2 0x22c0cb8031049e 0x28c14282510332 0x93c2d88575015a)))) (q (q (q (w 0x15d44024035850a 0x65c01a86da81ef 0x28c1428251118a 0xa1400986da806b) (w 0x15242a588d28717 0x13440c8838a8737 0x28c01a80c30736 0xf0e24788048717)) (q (w 0x23dc24044658aea 0x22bc425880d07fa 0x20442e085bf1016 0x1fc42bf84650b6a) (w 0x10d40d549018aea 0x3dc08587df022e 0xd7426484d30afe 0x15d43b3827b0fe2))) (q (q (w 0x64448087cb08ca 0x2b407780eb0496 0xe2c268808d0152 0xe6c2ba80c706ba) (w 0xa140518ac505be 0x3ae01a80c30116 0x12ac408846f0d25 0x3a43f8843501ee)) (q (w 0x15d43da80ad01de 0x22040b1823a81ef 0x10d42c186810cd2 0x115404a840a8217) (w 0x144c54d856c822f 0x5c42d2821905ba 0x1fc454e823b03c6 0x72c07b88070216))))) (q (q (q (q (w 0xf141e787cb0fbe 0x134426982ef06ae 0x1a40cb84cb049a 0xe6c56282df01d6) (w 0x28c01a80c3018e 0x15d42bf82850116 0x204403e8806806b 0x1a0446686690462)) (q (w 0x202c3a4827d0cba 0x203203ec575006a 0x219c106808b9562 0xa0c12387670b6a) (w 0x28c03e82388147 0x1a1c30e808902c6 0x1d241cd827d0cba 0x15cc404803501a6))) (q (q (w 0x278c045407d8aea 0x91c15a85b51022 0x202c03e823b047a 0x1a0446680d30112) (w 0x20241cd827d0cba 0xd42ba87490ae6 0x28e23888d680fb 0x1b6a075c3c506c5)) (q (w 0x3de26882490322 0xd40698089001e 0x15d42b988090736 0xe0448988d28217) (w 0x20241cd810b06ae 0x15d403e87df0ae6 0x1a5c21c87308357 0x10344f181cb8fe2)))) (q (q (q (w 0xe141bd880d057a 0x132c0f988111016 0x1ed41ab88d30332 0x15cc404839b04fa) (w 0x292c46941f38aea 0x1f7c0d581f307aa 0x20241cd874900fa 0x34c04485750ae6)) (q (w 0xe6c07b407d806a 0x6ae28184ce81ef 0x42c1e581f306c5 0x442ba874900fa) (w 0x1f601a80d30112 0x234a085c4eb100d 0x1f7c48980f706ae 0x3de1cd84d30216))) (q (q (w 0x160c0f9c8cf13c5 0x202c37e880d056a 0x17042df827f0472 0xa042da87671022) (w 0x1f43e582ef129a 0xe6c3a4857f01ee 0x3c2ba85731012 0x1f601a80d30112)) (q (w 0x234a07bc1dd00fd 0xa04118cac50786 0x1f42ba85731012 0x11441b184d08717) (w 0x11bc23887f10816 0x72a1e1c803091e 0xe141bd88d7081a 0x134426587b506c6)))))) (q (q (q (q (q (w 0x9f42ba85731012 0x2044402848f0786 0x20241cd82310492 0x34c04480110ae6) (w 0x1d241c587cb00fa 0x234a03ec0350aea 0xa0c0c88aa9158a 0x13b42728767101a)) (q (w 0x1f4403810b0fbe 0x1f62b985751012 0xf043f185c10f8d 0x147c2c18681119a) (w 0x1fbc3f487eb04fe 0x72e3a287b10ec6 0x9fc01b86210b05 0x160c47180e28463))) (q (q (w 0x1f8c1c2c27f006e 0x144c2de876b0e9a 0x5da1c5c4d30afe 0x47e08f80b300aa) (w 0x1b6c046838b0932 0x13242da841d084e 0x65c16f80770926 0x92412581990322)) (q (w 0x1f406680b7006a 0x22bc2cc43c38736 0x48c205882b0797 0x233411e82b505ba) (w 0x160c1c58681011a 0x80c4ba81c902ba 0x15fc28985650b7a 0x86c255415d89a6)))) (q (q (q (w 0x16d2101c0570232 0x95c141828102ba 0xbc4698ac505ea 0xd7c1b083590836) (w 0xf0c26584d10832 0x33405b80350736 0xa0c453415d80fa 0xf5c1fc8a24847b)) (q (w 0x11bc55184ab0ff2 0x39409d88370902 0x1a2446686490c12 0x197404686810d0e) (w 0x122c2b9883d070a 0xdc13f84f10876 0xd42b98751016e 0x6ec0ee821c8277))) (q (q (w 0x4ec3b7421d837a 0xbbc123824b043a 0xe2e03785731072 0x9340c489cf005d) (w 0xe2c09d876f0506 0x15cc41c848b019a 0x1fe4237840a8277 0x19a446689490b2a)) (q (w 0xe1432e808d0d02 0x20f43b7852704fe 0x4ec46982f5047a 0x10ec278882d0a1a) (w 0x2dc2bf87e7007a 0x20e401a875100fa 0x1ef209dc57302ba 0xefc02243858782))))) (q (q (q (q (w 0x40c4c789c7151a 0x1a6c33585d90bbe 0x8341c286970d32 0x9fc27985730d92) (w 0x22442da41038a4e 0xe1614085c1049a 0x3340c989d7005d 0x40c416438b91a6)) (q (w 0x20f43b783850fa6 0x1d4446982f5047a 0x20e403e848b006a 0x4ec1b3857302ba) (w 0x1f4245813b1362 0x4ee23888168207 0x1fe43f3882d130a 0x109c222843d107a))) (q (q (w 0x57441c807d0206 0xeec1bb41038ae6 0x151416f437786e6 0x2bc56943858a8e) (w 0xeee031823b087a 0x12bc21e81210165 0x12ba059c9bb0962 0x78c16e811b0246)) (q (w 0xf9c1dd80b30472 0xbd4177824705be 0x40c2de83850b6a 0x1f406680350916) (w 0x1f62b9815d1046 0x2242059c2d702a1 0x15cc41141038a8a 0x66403b84248243)))) (q (q (q (w 0x15d4090880500ef 0x2012090c07d04aa 0x208c0cc82cb0926 0x9542b985750242) (w 0x13dc431412180fa 0xaf423887e70b32 0x107c3de8817088a 0x202445b87f90916)) (q (w 0x20f40aec5730aea 0x1d443e9876f05af 0xe42c142df8ae6 0x186c34185df034a) (w 0x8341e086970d36 0x203428f82bd09e6 0x1d243e587671022 0x1dc3da85bd1016))) (q (q (w 0xb2c2a4848f0b6a 0x15d409082df0332 0x9540bd88f3006a 0x1f4127828304ae) (w 0xb2c2a489e48073 0xd8439641218332 0x16c401c42df884a 0x152407c8a88870b)) (q (w 0xbd41c282df10e2 0x19f207cc07d0072 0xe1600680090016 0x208c2ba80f91009) (w 0x2b3440b40f98ae6 0x15ba1ddc2bd119a 0x81426988390b7a 0x1a0417e8583144e)))))))) (q (q (q (q (q (q (q (w 0x15cc15e83bb0c72 0x20f445b87f9083e 0x21c41e285730916 0x46c0a743bb85c2) (w 0x10e41dd84248787 0x1ef439c87f904fa 0x122c2b987510fa6 0x15244f443bb916e)) (q (w 0xca1fcc1970016 0x11961af83610012 0x147c289c20d1395 0x11942124565857a) (w 0xd424583bb07f2 0xe417a807d11e6 0x4f42f543bb81f2 0xbfc08883a503da))) (q (q (w 0xf040e782af05fa 0x23342ff85df11ae 0x44615e86810d16 0xf520e7c65d0fbd) (w 0xf8c4378935073a 0x109c21c87df0fe2 0x123c2a485830cba 0x42c32e41438286)) (q (w 0x4440a183570fbe 0xee402087671022 0x1ed41c288ad04fa 0x202439086ef0f96) (w 0x3e41dd87490d7a 0x23cc01c82e105ea 0xd42b9857500fa 0x1f614189c88073)))) (q (q (q (w 0x278c10686530d35 0xaf440285bd101a 0x185c0c340f98f6a 0x160c182805d01be) (w 0x186c34185df0a72 0x83434b869b1396 0x15cc2bb89e30a3e 0x1c8404580df84fa)) (q (w 0x3e417282bd0dde 0x15d43da874904fa 0x3e4279808a81f3 0x1d9c09285b51016) (w 0xbdc2b9880900fa 0x22e01a85750072 0x8344e582bd0f69 0x202c40684f30a3e))) (q (q (w 0x15cc40485350a7e 0x124440240f98aea 0x1f43b380f90116 0xe417b85731012) (w 0x77411b408b8aea 0xc6c18b85bf15b2 0x1a044668abe81f3 0xc7c2e086fd0b06)) (q (w 0x15fc4068ad909e6 0x15d43a4876704fe 0x14fc2df85b48217 0xad416a810b0287) (w 0x4d4096824d01f2 0x22c3e588bb0502 0x15cc404807d006a 0x204401c82f70aea))))) (q (q (q (q (w 0x2564410408b8aea 0x13dc32e8681119a 0xaf451c88250fc6 0x1ee4411882b0a7e) (w 0x95c01a85730e9a 0xbdc04580cf049e 0xb5c3a840f98072 0x15cc2de85b50a7e)) (q (w 0x95c24a803501f2 0xbdc04580cf049e 0x13ac3b640f98072 0x16d42de876a8217) (w 0x15cc07c876f0a7e 0x1254067824f0506 0x3e601c82f70116 0x125406784c70849))) (q (q (w 0xdc30e81a484fb 0x160c3f782d78d0e 0x172c20f8427088a 0x13cc106827d0b6a) (w 0x211c41e87590eee 0x12540bd80cf0afe 0xb5c0e5431785ee 0x72e279820d0b06)) (q (w 0x1dc418082bd03e5 0x2b320f9c1cb0ebe 0xaf427b865d119e 0x1f0440d87eb0ffa) (w 0x2b320f9c1f30ee6 0x1d1c15e84f30cf6 0x1d0439d874b0eaa 0x172c45b81f383e6)))) (q (q (q (w 0x15fc13e83590b6a 0x15cc18b82f702f6 0x125420f8427084a 0x172c2da42d7819e) (w 0x1d442a6876f02ba 0x1ac036857f05ae 0xc5c17b8495019e 0x23cc01a80f90ae6)) (q (w 0x93c141825704aa 0xe417b808b019e 0xcbc163801c81f3 0xdcc1cf87d112b2) (w 0x1a1c466864906ea 0xdc118865d0d02 0x5a43e3808309ee 0x109c1a4835f06b2))) (q (q (w 0x107c21287db0faa 0x1d844df827d0f5e 0x1b9c38c87430fa6 0x5ec12b828301f2) (w 0x12544798255049e 0xe417b808b019e 0x86201ac0350ae6 0xe62b7856703c2)) (q (w 0x22e2a0854311a5 0xa0417588d304a1 0x17d207cc2ed0e52 0x334212415d8382) (w 0xb5e09f8a3a858f 0x2532180c1f70ad9 0x64414484fd112e 0x12cc244821a862f)))))) (q (q (q (q (q (w 0xe761af84d086e7 0x1d12028c2f700a1 0x1d621d2c439086a 0xeee5668229013a) (w 0x18941dd82cd1141 0xe942c18681119a 0x29642a584cb09a6 0x64402883f905ea)) (q (w 0xe6c1ce802e898f 0xe76028825513ea 0xb1e16384930011 0x5421385f70bc9) (w 0x108c31b860f0c82 0x15241cd85b3001a 0x133426884d309fa 0xe7417a8465058e))) (q (q (w 0xe6a2d9c19100a2 0xd7c019439b819e 0x1ebc51b87da8bef 0x10d43a18609813a) (w 0xbd452c84c70f8e 0x16cc0c8805107f2 0xadc04e86ec898f 0x206c40f874b0a3a)) (q (w 0x205440c87b70f9a 0xbd452c859f098e 0x16cc0c8805107f2 0x1441fc82f5129a) (w 0x2a5a263c1910b66 0x154417e45b38a7e 0x19242ef84b506e2 0x1a1c34583390cd2)))) (q (q (q (w 0x134c2c188070d02 0x1344265880d0692 0x152421a85750b66 0xbd43da8385056e) (w 0x253c3e5819105c2 0xadc3da42fd8aea 0x160c34086250452 0x2742d9880d09e2)) (q (w 0x93439583718e92 0x10d40c8819f05fa 0x15d43ef894f0f96 0x30c1b842fd898e) (w 0x1f2c17e82f704aa 0x131c3ef8435129e 0x223217ec1910aea 0x15244b943718322))) (q (q (w 0xbdc0648254898f 0x188628f86b48aa3 0x64417e85030995 0x1f2c31088108cf7) (w 0x30c3a4809d1256 0xbdc29f880d1016 0x131c33d854b070a 0xbf41b881910a06)) (q (w 0xe1417b82550aea 0xdc4263867b0a96 0x15d40c882fd0a06 0x19ee222882285fb) (w 0x15cc40483510842 0x6344fa467d8aea 0xd54163468985ea 0x19ec20f468b8012))))) (q (q (q (q (w 0x2024344868b092a 0x1a262ba857305fa 0x124c1aa867b0845 0x14412a82f50016) (w 0x19f434486230312 0x15d42b982fd1012 0x20b427585828cf7 0x1ef407a88168cfb)) (q (w 0x11243a88689907a 0x10d4411848b083e 0x15d4404867b0fce 0x1a2233dc57305fa) (w 0x19ec06387510872 0x15cc17e85751012 0x1d441778a5885fb 0x15cc2ba88090fa6))) (q (q (w 0x19ee17e827704e2 0x6444a786cf0e85 0x1a242e787ca8d13 0x9c413b867b0322) (w 0xbf62ba82fd04ae 0xfe433dc46509a1 0x1444628ac50736 0x17943c646898322)) (q (w 0x160c34086690f12 0x10d42d9878f09e2 0x95c0c883710efe 0x1e0c2b9878b0d12) (w 0xbf62ba803505fa 0xe7417a85af0cf5 0x233c1e045e580a2 0x95c3be873d0cba)))) (q (q (q (w 0xbd4562894d14b2 0x13c428f85e507f2 0x16cc3c7877b0f26 0x1dfc0c880510f1a) (w 0xd42ba878306e2 0x1a260c885e48cf7 0x25420582030161 0xadc43189588407)) (q (w 0x1fdc3a387fb0f66 0x80c3e488010fba 0x5842da81c90b96 0x6cc20c841b09a6) (w 0x296426884cb04ae 0x152c56289bf129a 0xfe42d9806f05ea 0xdc40288689001e))) (q (q (w 0x34a0d9c1910afe 0xbd456289bf0e56 0x297a101c00f00d6 0x2abc34b81c10bea) (w 0x172e28e82cd10c2 0x1ed428b8ab51571 0x1a5c34c86270cea 0x14d4405851f10be)) (q (w 0x4c1b1850311ea 0x20440c885b3101a 0x1b42ba894d0f96 0x67c4e4872b01a6) (w 0xd417e867b0366 0x14d42e545f5801e 0x134426988071016 0x25343e585f50c7e))))))) (q (q (q (q (q (w 0x20440c885b3101a 0xbf433d81b30aea 0x2ae415745cb806a 0x1a443138631156a) (w 0xadc40388610d2e 0xb8417787b50f96 0x6442d9880d0b96 0x19ec0d985751022)) (q (w 0x73a2e5c03505fa 0x1344265835709a6 0xe141dc85490222 0xb8417b87490f6a) (w 0x95412b872b0f96 0x20442e582511172 0x1af40c8819f0406 0x19ec0d986ef0e42))) (q (q (w 0x73e2ba82fd006a 0xdac19781f1024d 0x59c15782b105fe 0x18c42ef84b50b06) (w 0x19ac3418a5f0bb2 0x1a5c34c86910d36 0x201c041852710c2 0xd5c26981690fbe)) (q (w 0x152426884cb06ba 0xbdc3da83850772 0x1c8435e82e105ea 0x6442d9880d0dde) (w 0xd417e81b30aea 0x20e33d82cd04e2 0x140c40388a30fbd 0x1972093c27109a6)))) (q (q (q (w 0xd4c34187df09e2 0x278c2a880650d2e 0x133447a880b0282 0x27243958749024e) (w 0x67c13882cd0106 0x6442d9880d039e 0x19ec0d985751022 0x260a041c03505fa)) (q (w 0x49e2c184b5084e 0x1f2a0b4c503098d 0x6cc0c885cf0106 0x15d417e80350cf6) (w 0x6ce23784068107 0x27f40e7c18d04a5 0x31c50c828f03e3 0x103437c80b08407))) (q (q (w 0xbd417b800c8163 0x172e21e882285ff 0x80c19380110162 0xbf43fc835b05fe) (w 0x15cc04185751012 0x2a0435842ff806a 0x156416982c51106 0x1a0433488cd0c4a)) (q (w 0xb0c27582770cba 0x18fe24588228beb 0x19ee2b985751012 0x17d441646898106) (w 0x1a2420e843f0fce 0x80c3a8883d0f7a 0x15d440480350f16 0x1fe439786fb0d92))))) (q (q (q (q (w 0xc8c2b982fd0106 0x172c20e420385fe 0x80c17a89fd0b97 0x1fe42ba880905fe) (w 0x80e2b982fd0106 0x19f217fc43f1361 0x1bec364883d0222 0xd43c582770e5e)) (q (w 0xbbc3e987bd05c2 0xbfc3f3843b0772 0x1d4417b82f50e72 0x202417e87f91432) (w 0x44604185730aea 0xee62b980831045 0x20e44f184f110c5 0x173c2de87d3158e))) (q (q (w 0x188c1e881890b6a 0x10f4066841d107a 0x80c41b83b9116e 0x1fe450c875104ee) (w 0x1e2c2ba880905fa 0x44401a85730106 0xbf42e587f88223 0x20c2b985751012)) (q (w 0xd9c101811106ca 0x83c0dc41118106 0x27bc25d84d702c6 0x14844ac86970cd6) (w 0xcb41be837b105a 0x20f416680b1106e 0x1ce41c585cf0fa6 0x107420f80cf019a)))) (q (q (q (w 0x4443f3843f05fe 0xd43c5857f1432 0xbf404187f91012 0x202431f85750ae6) (w 0x20e2b985750106 0x1ef2088c6a51059 0x1fe20dcc8cd1322 0x1a5c45b8627126e)) (q (w 0x1ce44c882c3019e 0x284c2a287bd0ea2 0x1dbc17781850b6a 0x31c51642038b7a) (w 0x1a5c313811085fb 0x80c3e982cd1272 0x20c3b785751012 0x19ec01a85730f16))) (q (q (w 0xa40fd85b48223 0x93415587bd0b82 0x188c39c838b05ea 0xd441aa80cf019a) (w 0x1fe43f388b7083a 0x15fc06c84390cba 0x1dbc13a8583084e 0xbf43a840298f16)) (w 0x44441c84f30052 0x20c3b785751012 0x15cc411867b006a 0x53))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696116740),(1,8154420259462787276953),(2,1121528812863496361),(3,968378385838825631),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,9187564039926101582008),(12,145140366901257),(14,2048711556803578913924463196241926),(15,1603340847951945733),(16,30528623955072463600427033),(17,1153058409308496073),(18,1153058409979584713),(19,1121520016569147575),(20,13872987471957581570140),(21,10847144907794660253730),(22,106663500726409),(23,106663500767378),(24,106663836401810),(25,109414427410578),(26,12282404985),(28,633898146676441610717519790248),(29,1513254010252525640),(30,13423018121),(32,11275534473),(33,13423149193),(34,484580037182980155487464894869091802906628),(35,15089778950057228369924),(36,616566984871892039575342088351),(37,70124486750212318741995656),(38,102762421323924269040869396),(39,77378373754333815083688096),(40,118209782268063),(41,2048733840631423137338152290746374),(45,13691617436),(46,14942214005766452543494),(47,94569275646117),(48,13134644789265474297892),(49,7822248249101095469207),(50,106663500832914),(51,106664373272722),(52,113812473921682),(56,1121523865061089433),(57,10920940896787183771665),(58,1297054836638056472),(59,69823657405488098287272086),(60,13134563722822712467501),(61,136347026006057),(62,1040435979809628329),(63,1080961229026328744),(64,9187564043225441697945),(65,12282306681),(67,4828646273487268707177574572442548048733716484),(69,1085498917339250839),(74,123709890928812),(80,10182981059645553156114),(81,14020088496006164389947),(88,7969952814327376576658),(89,67706967192911531851628696),(90,954862087519248530),(104,819742003801809042),(105,963857191877664914),(106,75263934175139728844816520),(107,963870386621178002),(110,1715931938416320554),(111,11419330890557600533405708522262270160072559689734),(117,963885232645791938),(122,309512516130751096919064748057),(123,1080961229026295973),(124,927847638929694901),(125,14020088505352482988085),(129,132507191533726),(133,756671264898752552),(134,1603389776487841893),(137,4416032162577047676284158816876558280372125700),(138,130869614444426742494085140),(139,1013427025690697876),(143,524942193923181557990164701330),(144,77379775864512703039332510),(147,7627067488661759945879651760250936),(149,1072084487135500449676905406486),(156,1085498367583641769),(157,1035896640617816149),(160,131407143297182),(161,1085494518689046718),(167,864779649745649816),(168,1008894837821505688),(169,1008911880453079196),(170,4543794602070552273357612181078166),(172,13134568226422339723299),(174,91270404202533),(180,1040445326866325670),(187,94569275629730),(188,98967590576290),(190,1121523865061171384),(194,132506050896047),(195,49187399129987718734583328971937882120),(202,1071983718196175011),(205,819750800968704162),(206,1035923583082487970),(211,732891938021772498227228344345),(213,8781690621113876684966),(216,4612100385330790957081),(217,118761551593565),(220,15385620454114383855669),(229,23478046411305262206311801315690970001804297027609),(231,7010591510958125162646),(233,89464347849000257130405926),(234,1711436585125765173),(235,77378373754333815150731415),(236,128452316392185424108691497),(237,309519165923807309774526521385),(247,89464606297072073175277576),(248,552186244479169862766427447446),(249,2865972464312027960827062596958256138606280742),(260,65289927183393321821347976),(268,864788446912544936),(269,1080978823360118984),(270,594281343638898662748470952072),(271,1080969475564880040),(274,32644797613773472336879657),(279,93090424327065744601022489),(280,299612924825327749172348354585),(282,972895730032459922),(286,855784546662473897),(306,864791194214801465),(308,819754099503210553),(309,15436529785),(318,8818584116956870533279),(348,1153058409979633848),(351,11363460092572981370921),(354,11363460092572981239833),(355,7932991765038318731411),(357,113261375971486),(359,96718677547956825762431021),(361,1711436584655953965),(363,693273021504083733080027897864),(364,12886450356),(365,14228742341),(367,71939609662749816162336918),(382,1013431976378949785),(384,77380144857966262831538351),(387,15436791863),(392,1080990366486618164),(395,1085494516742807721),(402,1914070528260866115),(404,11363649259700249501721),(408,126458199965748),(413,927837191354384408),(414,11953868503918762827842),(417,112163609419970),(418,116561924366530),(419,116561924391109),(421,812120101569158108182561185800),(422,8781695141206379913362),(423,13134590746069744132137),(433,963883583378350274),(434,1035941177416278210),(440,1040449724912951465),(441,42540164200562607744228500713282011296),(443,6815701749346492740242112286064648),(450,963883581633183830),(461,1076487318964461719),(462,8523364140439584424098),(464,72846082657525255842046112),(466,900803496478711893),(467,128452353245149422426865732),(468,131956429430987),(469,32644723700696387932299305),(472,633897843965326329546490314912),(473,1067476271016558792),(475,130306960498860),(477,940927522753219408076852363317),(478,13577312604388730855503),(480,1711436585125814331),(481,864795043109781656),(483,8560293671679284551816),(485,1711491017931202620),(493,13134568225872584024105),(494,927841590474686518),(502,1008921229322191048),(503,1080987069898670284),(504,121510263562434),(506,136904701386921),(507,7221300421399992418324907028815908),(508,8523364136590689722526),(513,77380144655278989490192557),(522,1715904447135522836),(562,8523364145386782736542),(564,562164749229097569010686127702842412154884),(576,1711436585461702748),(588,1040453574143418569),(595,633898146602654643770208157857),(611,1044962121036144806),(619,136355549855849),(622,864790092622274615),(649,309519166034519324153791086633),(657,13134563722822712729677),(663,1966317),(664,3121521),(680,100616455315603),(681,37783101282031965672382489),(683,8781695141206715383966),(684,13134644787616005333065),(690,309519166034514820554163707945),(713,9445854489604351598745),(719,132506654728361),(729,132506654679206),(742,14351864145614343290884),(743,106115154387110),(744,14499438098204019703812),(745,14499483139698522718212),(746,14794631044877875544068),(747,14610172612439680614406),(748,3481969),(749,1121517267924459716),(750,3514709),(751,3547457),(752,27808503967444253914079257),(754,1040449723704852642),(755,68173278027813),(756,14315015698961427202052),(757,1582216129875072045039775274549252),(758,14610163604140780027908),(759,14794640053176776130566),(760,1932058535269662739),(761,14351918195407746891782),(763,1040449724778561682),(764,125731753507048062728749078),(765,3121467),(766,3383643),(767,3416379),(770,3449113),(771,695753737396680979931659051033),(772,475396481394992056504326463513),(773,106663500726330),(774,873790697559441448),(775,106663500726372),(777,10883921301251450601476),(781,3449129),(782,3481897),(783,2695465),(784,37783101309038718083309588),(786,3416373),(787,3449141),(790,3547445),(791,3449143),(792,3383611),(793,1121523315305259177),(794,8486331036854419472534),(795,900826588974825544),(798,3023169),(800,106663500726378),(801,1117015317564211320),(802,3252549),(803,3449161),(804,3481929),(805,1040449725718405270),(806,3121473),(809,15975173135897138233392),(810,3449173),(812,7822248249101296885912),(814,13872496536163998695449),(815,106663500726396),(817,873798394140835894),(818,927847088032825408),(820,3416421),(821,3449189),(822,3121449),(825,3383659),(826,3481963),(827,954869784503271508),(828,13355951676603929239626),(829,15436865657),(831,136904298913976),(833,3449209),(834,9445818463007429746864),(838,145655974531940526278660140329232427433988),(839,13134626778165701025860),(842,32644797613770723356483625),(846,13134568226422339772457),(847,1153058409375260841),(848,96718677764131257345040425),(849,1153058409979240617),(850,11363649248705603084329),(851,77380144857966264442167465),(853,819723856020742198),(854,990910679572979865),(859,855785096552456355),(860,732894659248600801855731433497),(861,13134590746069744394313),(863,14056711752231344865312),(864,1121523314298650777),(866,37783101309053563638030404),(867,4612194982366664163396),(869,34156139355745142029492244),(870,37782916828106973918961705),(873,32644723768261378398560276),(874,1121523315104096440),(875,103915124465826),(877,828761848514101396),(878,959367887847751827),(880,1121498018752151576),(882,93091900251240875556249641),(884,9187311813598091051032),(885,136903493427353),(886,4612172440176251281428),(888,37783101282013821784203305),(889,14020534401300226211899),(891,968378385838825619),(892,118761551593629),(895,123153691844717),(896,16107151469),(898,819747501359243321),(899,126458870505583),(900,9187564043775398912153),(902,14056981969857986076708),(903,927840490963058740),(905,959366237774971033),(907,11363577188362450542617),(909,4612172439626495467540),(910,569516497928940579173858312344),(911,11363487116369903132708),(913,106115154485414),(914,113261375897690),(916,113262516822174),(918,1071983718733037726),(921,8781695141206379839646),(923,30528513220560428238020649),(924,1035941175671111782),(1061,1117015867253227609),(1062,7084369445960928378933),(1063,972894630655205529),(1064,972895730301067417),(1065,3121509),(1066,8560262141533687939208),(1067,14462598659850004201478),(1068,1582191371073917402547305542893572),(1069,1008916274472460357),(1070,1040455223880638665),(1071,1711436585125814325),(1072,14020088508101866037301),(1074,869295345141883030),(1076,1878051628054650900),(1077,3481957),(1078,1008905282778734613),(1080,131404995747998),(1081,3121515),(1082,13355951676603929239594),(1083,106115154305177),(1084,1121518367436087446),(1085,999917878961954975),(1086,990910679572979859),(1087,136904298659993),(1088,13134550210373489336356),(1089,11363757331797856657444),(1090,1121528813937500376),(1091,1121528813870391512),(1092,1121496924677259414),(1093,968391031363518614),(1095,1121528813937238197),(1096,131405465313438),(1097,1153058408301600951),(1098,169328549208069),(1099,8560329686730864517286),(1100,1153058409375342775),(1101,1121502422369616022),(1102,2924853),(1103,70125667485961969869537416),(1106,55916213749946062740037657),(1108,31435797966662797806305316),(1109,999917878961758361),(1111,123159530414173),(1112,75264524646595421894131848),(1113,77380144655277889508679840),(1114,136904298913942),(1115,123709488275606),(1118,1153058409375523017),(1119,1153058409375342773),(1120,1153058409375523029),(1121,136902151168150),(1122,1040432681274646678),(1123,1153058408234655928),(1124,1121523864994226360),(1125,1121523865665339585),(1126,3416445),(1128,7121298996997744017558),(1129,113261375897751),(1130,1153058409308233897),(1131,1711436584052072507),(1132,1121500773102297238),(1133,77380144655278989020307616),(1134,13134644792563942072356),(1135,1121515067961417897),(1136,1153058409979510985),(1138,1153058408301600949),(1139,1153058408301519029),(1140,1153058409979633880),(1141,136903694753976),(1142,136903694753975),(1143,131949784834106),(1144,1071984270166909129),(1145,106115154485398),(1146,1071984270166646953),(1147,3121493),(1148,3121461),(1149,1121523865061089461),(1150,1035941177416278213),(1151,140754200231993),(1153,92362869481509),(1154,1153058408301502617),(1155,1121523864993988761),(1156,15436529722),(1157,1085495069049020623),(1158,9445818463007429755055),(1159,32644797613788317623165001),(1160,132506722296006),(1161,1071984270166646959),(1162,77379554490082916455153817),(1163,32644797613788317690273865),(1164,1035937876733141093),(1165,131954818482281),(1166,1121520017173307590),(1167,77380144830941916288123055),(1168,30528513220557679190515753),(1169,136903761928278),(1170,136903760986184),(1171,136903761100886),(1172,15906611372),(1174,70126220762173494508462216),(1175,6752323574330410852500),(1176,32644834507272614469509145),(1177,1607835650412421188),(1180,1711436584052072501),(1181,9445602261634725052576),(1182,1121528812863496373),(1183,1711436585059000412),(1184,32644834507274265884655636),(1185,279807093602264203505600733209),(1186,4612194980716792586308),(1187,869299193969500329),(1188,13134626775416519172169),(1189,616566985941798689501686956184),(1190,1040437629546848425),(1191,127006546518185),(1192,107598235323379624643567657),(1193,11363739320698083385380),(1194,11806208973589176557600),(1195,855785096552505507),(1196,1711436585059000380),(1197,107602256925269522276720733),(1198,5192891137763953309664745130393800),(1199,77378373745326066475860128),(1200,1121499673590669476),(1201,1535796199658586172),(1202,1153058409375244457),(1203,37783101282031965806698569),(1204,187475122028636),(1205,111225344864161882050142249),(1206,732894659248564768110910160904),(1207,37783101322573159686963280),(1208,1715922041469313092),(1210,1117015866313211993),(1211,11363577186163292930073),(1212,1121523864994128056),(1213,9187518998432739565704),(1214,4612172457770585071684),(1215,1153058408234393753),(1216,968380583385489559),(1218,37783101282031965873807433),(1219,13134590746619634556996),(1220,9187446923243293974664),(1221,65289853400927223680278664),(1222,77380144848943669944123561),(1223,111225344855152482161532969),(1224,1711436584052023349),(1225,71939609662749818377199799),(1226,14362140772),(1227,1121515618521899108),(1228,1004420374849577106),(1229,1121517267924459668),(1230,126455111933992),(1231,126456052383784),(1232,12214657124),(1233,15436529764),(1234,15435857975),(1235,1153058409979502793),(1236,77379554490087314971697305),(1237,9445818460806795616425),(1238,100066833260584),(1239,6715425557287482589209),(1240,999917878962151625),(1241,100067638566964),(1242,126456052482100),(1243,1153058409979224233),(1244,105561505742909),(1245,864779649745617045),(1246,136905372795096),(1247,1040435979809480854),(1248,14362787961),(1249,14361772087),(1250,14362787898),(1251,111225344864161881848815657),(1252,1040435979876753577),(1253,37783101322573159686701104),(1254,72846562326919315621159088),(1256,9445854480807251869865),(1257,963877533245440151),(1258,37783101322570960462118960),(1260,954831848063475796),(1261,116560447070292),(1262,9445854489603344892057),(1263,93095405650613500182462517),(1264,117661971939383),(1265,1711436585461702716),(1267,9445818460807802511536),(1269,65289410679062857581273238),(1270,71939609554645283163668642),(1271,13134644789265474297924),(1272,7896107292886314451095),(1273,1085498367583789254),(1275,100063947628598),(1276,137486705382805846031427771464211859816452),(1277,96718677547955176495046704),(1279,11363649248705535975465),(1280,1153058409375260825),(1281,819742003801809045),(1282,1153058409308422345),(1283,123875410563966681466545386598760192196612),(1284,1153058408301519001),(1285,1153058408100192409),(1286,96718234826099056934559785),(1287,1008922878186037335),(1288,968378385838825625),(1290,96718234826099057001693225),(1291,999917878961954969),(1292,999917329071923353),(1293,109959283810345),(1294,13134536690777708732457),(1295,1116958683990401093),(1296,1153058408234492057),(1297,68177841954857),(1300,77379480572492335946268831),(1301,869296445190012952),(1303,1153058409308299417),(1304,1153058409308414153),(1305,107598382910851810100584484),(1306,1040449724912705686),(1307,309512516130751096919064748052),(1308,1085498367583903945),(1310,77380144857966264442282183),(1311,7600842277073078861864),(1312,77380144848956864553558189),(1313,9150512897751291936888),(1314,1445724207110955067),(1315,121508921319589),(1316,66801121355896757796634760),(1317,1071983718196240559),(1318,756671265435885608),(1319,1121523315708190921),(1320,1121527164602867913),(1321,11363487116369768685587),(1322,67704458093376858415865897),(1323,990910129817329860),(1325,1116998264529788969),(1326,13134590746069945851972),(1327,1896074823731028004),(1328,810736453814493330),(1329,96718234826099057001693231),(1330,111225787599531549473415248),(1331,1080967826297438376),(1332,1121520016770474167),(1333,6198790622434048778280),(1334,77380144799410672119685280),(1335,11400551763844023001124),(1336,103915929772194),(1337,68175425773637),(1338,1117010361305341977),(1339,1035950523265114309),(1340,69521462848593782441025686),(1341,9187564034978299257016),(1343,7859141737248313286809),(1344,11363464596172608577555),(1345,9187518980837935972488),(1346,136903627645081),(1347,1121500773102297254),(1348,1008919579249197214),(1349,633893310309008307953239031960),(1350,96718677547953526690521113),(1351,107900798860221651618373673),(1352,15532644956004581548073),(1353,12544200349122673680409),(1354,72846340934460285912662152),(1356,75264524574546076341141640),(1358,959370087072440473),(1359,1121513417821560985),(1360,13134568226422339837997),(1361,1013430876867567764),(1362,968391031027605652),(1363,12544348970109601751060),(1364,1085494517682479270),(1365,1121515067961442473),(1366,554662426678488025538321612936),(1367,4612181473217049231402),(1369,145655974592827369775372087065332959723524),(1371,1153058408301404313),(1373,1121520016770474165),(1374,1121520016703365301),(1376,1121520016569147576),(1377,1040435979876753583),(1378,127005942538415),(1380,1121523315305283753),(1381,136905372639433),(1383,9445746397715736690781),(1384,1121518367436087494),(1386,112163139592373),(1387,1080969476504428716),(1388,1080961228892078247),(1389,15436791908),(1390,977398229342560310),(1397,136904768495800),(1401,136904298922168),(1402,136904298897592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475971,get4 s2475971 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475971 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2c01481b90d01 0x15cc41e8573006a 0x1c6c0468aa28053 0x20dc238851f0ff2) (w 0x208c23787bd102e 0x1dbc13a85751012 0xa401a878b0106 0xac2088c573107a)) (q (w 0xb0c0ea81b98bf6 0x33453084ac83f7 0x286445b843d1546 0x11c441187f90b7a) (w 0x44441c846f102e 0x202433d8029107a 0xa601a85730aea 0x9541ce841b0329))) (q (q (w 0xdc19e41118332 0x1b943ac42038652 0x44c32282030e82 0x12e425b81d30746) (w 0x22540b682270346 0x19a419180731042 0x1a0431286870c3a 0x1ce26984270b06)) (q (w 0x1ebc3e284711271 0x1f22089c7b30f6e 0x7cc16187cd0776 0x1d62089c0830226) (w 0x44c42387db0396 0x16f42e08445087a 0x1894466808300e6 0x134c21385830d02)))) (q (q (q (w 0x1d9421e876a80e7 0x1d7c3b4877701ea 0x109c04180730e76 0x1cc13a8a6a80e7) (w 0x50c3c740738106 0x44e46b84810efa 0x11c43c0843d0f0d 0x160c34088cd0226)) (q (w 0x1e143c9873d04fe 0x1cc3ad878d0ef6 0xc4063842709a6 0x109420e84c902f6) (w 0xfe4232839d058e 0xa42d085a30b4a 0x1e1a039c0350106 0x44c2388781116e))) (q (q (w 0x13dc2c18681119a 0x1dec3c287930efe 0x22ba089c75b0f1a 0x50c2de82ab1432) (w 0x15fc4c881d50e02 0x95c21283590226 0x33c20f8427049e 0x20c01485a50b46)) (q (w 0x22dc3dc41a3806a 0x1f020e5c4710f66 0x24e424087af0286 0x68c3db87bf0396) (w 0x95c21283590226 0x33c20f8427049e 0x20c01485a50b46 0x42c3b141a3806a))))) (q (q (q (q (w 0x1a5c34185831436 0x95c21283590346 0x33c20f8427049e 0x20c01485a50b46) (w 0x68e2f387768217 0x254c1188a2b0fb5 0x160c34086250346 0x1ddc51187c50fde)) (q (w 0x95c1ac81130216 0x93c212817b084e 0x16940678051083e 0xd404180290b46) (w 0x11bc4ef88ae80a3 0x1ee43c389910586 0x1a0446686251056 0xaac2e089750b06))) (q (q (w 0x106412b84d3018e 0x2b14489825506b2 0x14403981991496 0xa42bf85a50b42) (w 0x1cb2028c0350106 0x124c2d885ad0222 0x9f403b4073892a 0x1de2da839b04aa)) (q (w 0xb7c1fc824b0bc9 0x1dc17a82f70b5e 0xa6014805100e6 0x201a028c959100d) (w 0x14434b86270dca 0x193450640518586 0x1d9c13a80508217 0x1ed4408880b0106)))) (q (q (q (w 0x15d401a80290f06 0xd3c28e8a8e8053 0xf2c19c8970806b 0x110c224879b115e) (w 0x1e5420f87ad057a 0x1e642328495018a 0x270429f8a390992 0xbec13285810f46)) (q (w 0x9ac0c5818f09fa 0xa42bb827b0eba 0x9ec3ae84fd0996 0x15dc014826b0a7e) (w 0x20e22487a080a3 0x27042bb80c1083e 0x256c49f40c18052 0x1e8c05387a713ee))) (q (q (w 0x2522088c0290aee 0x2334088879b13ee 0x1cfc32e86810cd2 0x13ac02887ad0182) (w 0x30601485770f46 0x304088c48b0f41 0x15dc13583590f32 0x14fc26880291382)) (q (w 0xaba060c02904d6 0x19ac318806102ba 0x24fc15e86970d22 0x1eb43d382e10f2a) (w 0x1e8424585bd0b6a 0x17dc26584d30f46 0x3042bb853f09a2 0x306014826b1382)))))) (q (q (q (q (q (w 0x12b409980e91405 0x1e6c56e88b71546 0x16d43d6879f08e2 0x11bc3d0848b0b7a) (w 0x9ac29f89c10182 0x1b32060c5770052 0x134c3d187ad13ee 0x14fc2d984cb0eba)) (q (w 0xa4060877904d6 0x124c46940c18aee 0x3a624c864b092a 0x1e62089c2db0719) (w 0x14fc26984eb11e2 0x15dc3d1826b1382 0x242c165415d8052 0x9ac0c784fd1382))) (q (q (w 0x13220d1c0c10052 0x27dc2cb41cb8bee 0x109c2c18681119a 0xaf40e580cb083e) (w 0x13f40c581a30f2a 0x30402889c10a7e 0xa413587ad02ba 0x2b409340c18aee)) (q (w 0x252432e879b0e7e 0x1de434b866b0d06 0x1e644fb86cd0782 0x270429f87951472) (w 0x1eb40ae80510f46 0x15dc060875d04d6 0xa44e081110052 0x4444e040518aee)))) (q (q (q (w 0x342060c5770052 0x13f40cd800f0106 0xd8448584d1083a 0x61417983dd05be) (w 0x1e5c29f80c10286 0xa44e0826b00a2 0xd640d540518aee 0x3060568aa48107)) (q (w 0x32e19683390f36 0x27e2088c27b1429 0x4243d1868f0ab2 0xac40e181c7020a) (w 0x1a443358631055e 0xaf43cf89e30d2e 0xd643cc87ad0f4e 0x270426584d109a6))) (q (q (w 0x152c36f87110d5e 0x1e540fe82e104d6 0x1443d482f10f2e 0x281a0aec5770052) (w 0x32c3bc41a3820a 0x32e3cb827104ca 0xaf44f1864d0221 0x1ea43ca87a70f5a)) (q (w 0x1d742bb802900a2 0x1e82088c5770052 0x16d20d5c5770052 0x6ac0e5c48b0b82) (w 0x152c4e081110f2e 0x5742bb802904d6 0x61c1b780188223 0x178c30b8583131e))))) (q (q (q (q (w 0x17430d86830bb2 0x14e434b86990be6 0x147c4e5859701be 0x9ec10682bd05ce) (w 0x17043cb87950f4e 0x15cc24585b50f5a 0x7ac36f87111382 0x13cc0ae826b0a96)) (q (w 0xa402887a90eba 0x15dc3d081110aee 0x72c3d040198052 0xa4135854b1382) (w 0x1de202ec15d0aee 0x1cfc04680ad0c42 0x32c3cd865d024e 0x19ac34184b51292))) (q (q (w 0x1e543d383c10d2e 0x1e8c27287ad0a4e 0x640c780830f32 0x1e5c13589c10a96) (w 0xa402887a900ba 0x110c35640198aee 0xd8406288d280bb 0x1072041c41d083e)) (q (w 0x15dc3d0848b15ba 0x1b12065c0291382 0x1b343bc40df88e2 0x49e238879e8223) (w 0x26143cc84450f41 0x1eb43d18427024e 0x10744e080510f52 0x26143d1415d9382)))) (q (q (q (w 0x10d402887a9024e 0x9ac0ae83590f32 0xf72093c7ad1382 0x32a0aec493092a) (w 0x49c3cd83dd06c2 0x2704135801902ba 0x165419681b28197 0x6ae33488cd096a)) (q (w 0x170413285830d02 0x4b439f83b10876 0x1e8456e88b70106 0x1e6c24c879909e2) (w 0x640ae826b024e 0x1b402887a91382 0x1ea43d685270196 0x245200cc7a300a2))) (q (q (w 0x15dc00c405187d6 0xbac18f40198052 0xebc1da84b28053 0x32e2e48a6c8107) (w 0x2442093c5c91351 0x4ec41e415d89f2 0x6ce00c87908277 0x1eac0e5c57d101d)) (q (w 0x6442441d38032 0x80e2bc87a483e7 0x20f2118c3070f3a 0x1eb2125c8110af2) (w 0x5b43b842658af6 0x9ae25c89ef0f1a 0x9c600c85791075 0x9f61c3837b0839))))))) (q (q (q (q (q (q (w 0xaae56a8281046d 0x203a163c57b1079 0x2d2138c01904e2 0x2d607e80ff0232) (w 0x20d4421851d108d 0x8343e842db8e02 0x1ea42be880c85ff 0xca62bc88108647)) (q (w 0xb7602b805905b9 0x211a19ec7010b2d 0xdbe41a884314ba 0x27ba1bec2810db5) (w 0x137442643879266 0x1eac12c87d88717 0x15f41c2438b8716 0x2400c8a42871b))) (q (q (w 0xe7600480148737 0x1f4a1d1c50113d9 0xd8a1dcc7cb0af2 0x1c6c3c843bb864e) (w 0xdec1dd43cb8f86 0x3341ad803286f7 0xd6e20f841d11a6 0xeee00680090469)) (q (w 0x752212c5c51125 0x212442287910a3a 0x10d641987c31082 0xf7221fc9030ef5) (w 0x1bc17c4465871a 0x12ce15b82b08903 0x1ce225cc2b10f85 0x13ce1c284dd8af2)))) (q (q (q (w 0xc0227bc57b0e71 0xaf43be43018402 0xa1411d45738586 0x10e421587488aeb) (w 0xc2c18684b08857 0x1ed405e8740861b 0x15de2dd88e4817b 0x20442c0c57d0f59)) (q (w 0x15b6108856c8b07 0x3f22d0c16d0f25 0x35e08086dd01ae 0x10be3a4842f0e89) (w 0x934017819311a5 0xb0c1594193849e 0x172e0a483a08b63 0x13422f1c38b0365))) (q (q (w 0x1cfa2f2c54b031e 0xba13bc25f04ee 0xbfc3b645e78112 0x17d616687ae85ff) (w 0x10ac3f884330e8d 0x1ffc21687568857 0x2342215c42b101e 0x15522fdc02f0062)) (q (w 0xf3c1b246178a3e 0xb2c46982528c43 0x29d421987de8c47 0x235c3eb442f885e) (w 0x16544dc851f0f82 0x17d43bd44338b32 0x283c40245f58ae6 0x191610689d48c7f))))) (q (q (q (q (w 0x2012325c5790f69 0x214c25a464d8af2 0x5b453789fe8cbb 0x19f614682308cf7) (w 0x1a064f7885312b1 0x1a0e3e885210fa9 0x1dda343c2cd13c5 0x3744f145a18b42)) (q (w 0x16fc2b640dd8a3e 0x15f4405456d8a8e 0x1a2e2bc880a8d13 0x10dc3a7468f906e) (w 0x1d12349c7e50fee 0x1d4c0108429085a 0x1dc4405878d0ff6 0x2a4434b46b18fd2))) (q (q (w 0x1af62be87a28d6b 0x15ec3d046cf900e 0x20ec2bd87aa8dbb 0x21dc31146e78032) (w 0x1bee09683b08ddf 0x1bf63ec82cd0f21 0x49a38cc2990db5 0x15142da41278892)) (q (w 0x17ae09f85ea8e43 0x1cae13a827f0e79 0x144a05fc0bf005d 0x10ec3ee4513857a) (w 0x1821d2c3a50e8e 0x1114254443b82da 0x534028472d87d6 0x82e10582ce8e5f)))) (q (q (q (w 0xd4407c86f70325 0x28fa0c9c28106aa 0x53419042cf8012 0xb0c3df47318542) (w 0x214c169484d8f1a 0x2b5418c407980f2 0xb4e10b82950b92 0xa2435b86f70bf5)) (q (w 0xa540ba81b48bf7 0x218e0068a8890a7 0x1ab2433c1371451 0x46c11c486f88b2) (w 0x10e43fa48778232 0x14e04b80528873 0x22363e788d70f71 0x1f3a44ac2a1063d))) (q (q (w 0x208441285210782 0xbe42da48a18f72 0xbe6036806f0a8a 0x228e005800d0c1d) (w 0x1532453c2f10b69 0x1a22a6c06d00d6 0xf361e883cd0656 0x1eba240c06d0901)) (q (w 0x22b63e0875f12d6 0xaf41e082e30371 0x14e04f80528373 0xaf44b585310b35) (w 0x166e12d87908a63 0x4cc45cc01101a1 0x2822467c3651177 0x116c06b48d188c2)))))) (q (q (q (q (q (w 0x228a06bc0ad053e 0x144c3e448a38012 0x239c11848d78eca 0x24062f386da91c7) (w 0x2a1a1cec00b0739 0x15ec3d44903833a 0x24ae2bc880c922b 0x24d646980090169)) (q (w 0x1cfa46bc9d911ad 0x1e9249bc25b04e6 0xadc39b49498afa 0x254e2318a088e6f) (w 0x1e32066c0cd0c69 0x1efa4acc7890a3a 0x1d7c3bd87af006a 0x138c3b6495b8f76))) (q (q (w 0x25ce153858e92d7 0x20e24bac64d1045 0x111c1184983922a 0xc840f284a69323) (w 0x6fc0ad8a7102f2 0x1622253c217037a 0xa1c2c549a9888e 0x270632e83c09373)) (q (w 0x164e2e384610b25 0x16424e7c9db0fe1 0x276623089d7854e 0x277e3f584e10ec5) (w 0x277c27184df0ee5 0x15c434283ec89bf 0x15c6077863489c7 0x10ba1dbc1e7076d)))) (q (q (q (w 0x8841c5442f8afe 0x15fe17589468717 0x214a4a3c48b05f9 0x10dc01048538426) (w 0x129e2e484a68043 0x244a022c01f0089 0x3c06649df8a96 0x14a62948aa0819b)) (q (w 0x26f24f1c2e70965 0x1a7a4f2c50508c6 0x2c31b469f8a16 0x29ea31bc009001a) (w 0xf724f4c2a508c6 0x25a454949ed8afa 0xece1d9856892d3 0xfac48649f58ade))) (q (q (w 0x12486c5c30a0a 0x275a253c2a3094e 0xa8c4e849d78a0e 0x73e14781ce93a3) (w 0x188a4fec57d0ef1 0x3e4126849f009e 0x13e14c85c714d2 0x3e623185050b1d)) (q (w 0x118c311c50b12e5 0x281e2bc882c92e7 0x138410685371395 0x1f443b68835105e) (w 0x16dc4db44e1905a 0x283620a85989413 0xc7c18c811b02a1 0xbc01882508237))))) (q (q (q (q (w 0x283e39482508063 0x1e8c3d3851d0f51 0x25664ac878e9427 0x20e43b784f50fcd) (w 0xa4455544df89be 0x222439488d89437 0x1f8c35d88249447 0xfba512c821104e)) (q (w 0xe3e1c8838f075e 0x1e321f7c2a7120d 0x141c1f74a278a42 0x83c0c681bc87df) (w 0xa4c5078a10841f 0x9744bb4a0f818e 0x844175811a9453 0x28ae12c8a0c8237))) (q (q (w 0x1622516cab70a21 0x28ee2308ab70a22 0x5e251fc57d1021 0x843ac4a4383ca) (w 0x20d43f787930eee 0x15ec3cb4a599002 0x25ae4b5882c94bb 0x141c25389d90079)) (q (w 0x1ac441744a78b86 0x24644b587e48d63 0x1f2c2be87969233 0x170c28389d892d7) (w 0x22a621488a893b3 0x21fa530c3c50961 0x2244264487f853e 0xa444e44a69899a)))) (q (q (q (w 0x28ce51987e894d7 0x29a439488710995 0x29b615286c090e3 0x28ca1bcc3790955) (w 0xd8448e44ab80c2 0x127425085889467 0x7e40fa84ca94df 0xf3c1e984c883f3)) (q (w 0x29d62e2889894e3 0x1b0253dc87702a5 0x14fc2ab4a7d853e 0x47e08f86da8aaf) (w 0x1ec43e084f50ebd 0x155e27c85569513 0x15f440344dd89ba 0x2a4622d8ab6951f))) (q (q (w 0x201454bc57d0f41 0x436086840c9537 0x208a550c4e90d8d 0x105407d4aa58dba) (w 0x46408e840a81f7 0xb34515415382a6 0x28ae136873a882b 0x3ea10ec1910439)) (q (w 0x16dc15c40fb859a 0x2ad607d87869563 0xd3a0c7c18f099d 0x2112267c9ff113a) (w 0x14844244ab78032 0x1ee255cc8411066 0x139c41946f38de6 0x643f68845157f)))))))) (q (q (q (q (q (q (q (w 0x13c627887e4958f 0x20f20e7c2f5039d 0x2b363de878b0586 0x211c3c782c30f81) (w 0x1454439833c95a7 0x21ce15089ea867b 0x9de13b89af0e79 0x83a4d7c4ed0ee5)) (q (w 0x131a4f5c28f007e 0xff43fa4add8322 0x289651287f487fb 0x20843c3834f0ed5) (w 0x140c0c74adf904a 0x2b861438ac4831f 0x1eea089c3a90225 0x1f421d4c7b10d76))) (q (q (w 0x13c2571c7c70d76 0xb8c3e744e589ca 0x1f2a278c7b90f42 0x216c4104ae58afa) (w 0x287c3f6485b8fea 0x139455f87ec943f 0x1ec526877489cb 0x21144d7883080f7)) (q (w 0x2b8c3ea49af80f6 0x2afe1d487be949b 0x16ca0b4c19102d1 0x10e43a64ae38316) (w 0x17fe2ff84b28873 0x259246bc8d71001 0x281431f4ae78a02 0x51444a4ae9884e)))) (q (q (q (w 0x15ce2b9877a912b 0x34004800b0c81 0x1d0438b877a8c83 0x2bb61eb898e8e2f) (w 0x341ce4aef8bb2 0x235e46b87fc873b 0x1db43b1866b0d75 0xf0428986970ee2)) (q (w 0x2bde50f87fe95e3 0x9bc16684710bc1 0x2be61538ac88bc3 0xa7c22d8a7f0201) (w 0xf4c2584101815e 0x64444b4a7f8792 0x6240dd4afb9392 0x214c02d417182e2))) (q (q (w 0x6ec109817890a7 0x4d424b4afd837a 0x2bfe280858a892f 0x1d320f8c5ab03e1) (w 0x20aa580c7e3086e 0x17144704b03915e 0x13a42938a5e960b 0x18740d34b0782da)) (q (w 0x69e27a820d0c52 0x108230ec35f0685 0x22400888790c42 0x2b42310c40d0162) (w 0x23f6036813511fa 0x29e62208a7910f1 0x280a584c46f0bb5 0x122c25448fd91fa))))) (q (q (q (q (w 0x1234223841e9617 0x26a62e189a8961b 0x1f2248fc1f9123d 0xe2587c7db08e2) (w 0x1b4c3f04b118a82 0x1b4e40a87f30ed2 0xffc539ca730fdd 0x148440c4b13954e)) (q (w 0x1eb240fc815103e 0x207c36949f793ee 0x3ac0378b108da7 0x11740ae80eb86c6) (w 0x259444789a90b12 0x1eb21b1c4f90b86 0x16d2355c7970d56 0x66c0fe891f14de))) (q (q (w 0x170c27c853f0996 0x26e44b283630026 0xfea0cdc4f90b86 0x7f63fa885b1602) (w 0x2c0a1b1c65106ed 0x15f440243778336 0x16dc4608a9a8ca3 0xdde0cd84f906ee)) (q (w 0x4648080111331 0x47e36d8089023d 0xdde1bb82871561 0x8624d4c57d0e7d) (w 0x27ba10cc3ed00b2 0x2304277882510b6 0x15f44028923124a 0x16dc4de86970cd6)))) (q (q (q (w 0x20843d0876b111a 0xddc0cd84f9111e 0xdde558829d050e 0x1ab41f6c3b508f9) (w 0x223622d81010182 0x14f61cb853d0a29 0x12c4492c11d029d 0x31404549ef8952)) (q (w 0x27ea045ca351472 0x4bc53d4a35948a 0x28e614f89891422 0x291620d813514d1) (w 0x247c0fc85430765 0x27d410c80388767 0xebc1da84ae8433 0x4d443e80d294f7))) (q (q (w 0x188e22d862290fb 0x1034588c3b51335 0xcc26984cc962b 0x24165800b001a) (w 0x1ce426c88a2899b 0xfac4314b17899a 0xcc01684d30722 0x109c005800d0012)) (q (w 0x228a58bcb170c6e 0x2458b801509aa 0x133439c800b001a 0x240058234899b) (w 0x2a52451c00d084e 0x227c31b4a958a0a 0xb401984270852 0x2433b88a3070a)))))) (q (q (q (q (q (w 0xfda44fc00b001a 0x68430c86690c4a 0x183c39c816d0306 0xb3c106889f09fe) (w 0xa9c33283dd0e1e 0x95c1528293053e 0x54216833b099a 0x218c2148637152a)) (q (w 0xe6c33b88a3070a 0x340168033084e 0x24d20c1c00b0012 0x218c19d818310fe) (w 0x19dc4518385085a 0x2c0068009005a 0x218a0c1c39b084e 0x6860c1839b15ea))) (q (q (w 0x234c019888b09e5 0x2c0048427140a 0x60e0c1839b001a 0x60c2c285b9071d) (w 0x24019802d0342 0xe6c213800b001a 0x16e41cd41838a9e 0x23444f641a190c6)) (q (w 0xe1421888630676 0x340058009046a 0x60c31b839b084e 0x2a5443141838342) (w 0xcc01684310c6e 0x109c1cd8235070a 0xe74004800b001a 0x8d4232402d8306)))) (q (q (q (w 0x24005800d084e 0x60e14980308067 0xe6c016833b0066 0xb6006800b0012) (w 0x3400580090305 0x182c07a865e8067 0x3400580090e4a 0xcc19d826f005a)) (q (w 0xb2c444870f0cca 0x34004867711a6 0x110411a402d8016 0xcc26e83848067) (w 0x24005800d005a 0xb41468030805b 0xb6006800b0012 0x22c2018c4571609))) (q (q (w 0x155c27b40338a0e 0xeea016c02d07ba 0x111c43141838016 0xf741c681838306) (w 0x68646982cb1136 0x222430584cf0e1d 0xb400a88d30cc6 0x2430782cb0c82)) (q (w 0xe142be800d0016 0x560d086650306 0x24454085f10c55 0x17e2016c1090172) (w 0xb9c24280bb0bfe 0x8c211ac107027a 0x16342c482910a02 0x2400a860d0306))))) (q (q (q (q (w 0x218c2dc800d0016 0x1c3c51189ec802b 0xb2e0c1838511a6 0xcec16585e10cbd) (w 0x5422984610cee 0x3400580090e4a 0x19944318183070a 0x14244e640098342)) (q (w 0x241cd400b842e 0x364d487488013 0x126400ac3c7071d 0x60e220835909fe) (w 0x220d0c2870471 0x15ec3f342cb85ee 0x1dc414887a6859f 0xcee2dc858885cf))) (q (q (w 0x16d21c2c5790f39 0x130428082a90616 0x24742c4858d0762 0x8842dc84471466) (w 0x124c004430b8916 0x4c40aa438d892a 0xfc50b80c70412 0x8262fe869082ab)) (q (w 0xbd417b8add0011 0x3041da8002871f 0x4b400440038d5a 0xbe41cdc41f0962) (w 0xe761f584450916 0x2c2c258806b1249 0x12a21cec48b073a 0xfac1ce43bb924a)))) (q (q (q (w 0x16f424585b4873b 0xf761428a10878f 0x12541ac818f0011 0x134c4ef43f78926) (w 0x1dcc0b487ea88cb 0x154224ac4ed09d6 0x12543b980090322 0x1256422883109da)) (q (w 0x6440b485510011 0x5a624a84e500f6 0x209c41084e90ed5 0x1252260c5b9092b) (w 0xd340b484c10046 0x134c47a84651236 0xd362dd889882d3 0x1bca232c35713e5))) (q (q (w 0x1794074449585b6 0x150400444c186b2 0x118444344cd8a86 0x139612d892089bb) (w 0x96c4bb889d1439 0x19c00444eb82da 0x258a032c06500d2 0x1fb2033caa708e2)) (q (w 0xe943ab87ff086e 0xe96215835900d3 0x5da276ca7114d1 0x10e441444f383ca) (w 0x13de245841c8873 0x10e421583a5084e 0x2bc23d840a874b 0x1d5c21887ec815f))))))) (q (q (q (q (q (q (w 0x1072217c42f101e 0x12242a1c421148a 0xf2c4244551883a 0xc2618483c28aaf) (w 0x240a0a8c87702a1 0xa1c31a806b0266 0x161647b8aa68787 0x9f420680890161)) (q (w 0x245c49340b190f2 0x179628588bc84fb 0x208a2f8c57b1045 0x104411845f98af2) (w 0x2ac091840a8bff 0x48e166822e8157 0x174a117c2c30d29 0x952199c5d10666))) (q (q (w 0x282305c12f025a 0x21607280e7010a 0x22050c4531109 0x22073c3cf026a) (w 0x1072247c48f0922 0x2a45244015802a 0x1836223833a8153 0x1db2014c2110051)) (q (w 0xc7a307c7710a42 0x18a312c21105e2 0x126c2b6887d09e6 0x255c24584a3093e) (w 0xbbc47981850052 0x158c23c84ae8937 0x56c18f82ab0e3a 0x1514448819d0292)))) (q (q (q (w 0x126c24785b50286 0x46a24dc2ef049a 0x1724190411b80d6 0x4744ae4321829a) (w 0x37a24fc3b100ae 0x1ddc3b88339086e 0x1db439d87650ed2 0x150a06fc7730ec6)) (q (w 0x13fc1ac8a4f07a6 0x32401743d38896 0x1ec448b87b2805f 0xbcc18e40c98f7a) (w 0x1d9c11287ca863b 0x1c5c3d944a38f06 0x15f43c144f38f2a 0x1d2c27587f28ac7))) (q (q (w 0x20543f087690f0a 0x843a8456d8f3e 0x1ef231bc78b0ede 0x20b43e9876f0e6e) (w 0x3c0ce46418f16 0x198e06981ff0cbf 0x93c126865f1331 0x20b431b87e68cbf)) (q (w 0x19961cb8ab28c6f 0x1f321b9c3730959 0x1f243a1877d0c12 0x16244a5858c895b) (w 0x1fe432087e68c13 0xf1403689ee8c83 0x10dc256467786ca 0x1bce3e487430f8e))))) (q (q (q (q (w 0x1c3e1d8849f029d 0x1e4c3bb80211069 0x1df413c875a8e2f 0x9cc13787608e4b) (w 0x28ac39e47258e4a 0x180a392c7250e86 0xb5e16b847310d2 0x15cc3ad86450f11)) (q (w 0x4bc1d844738f1e 0xf241dd45738e1e 0x12341d843bb94fe 0x1fe21e4c06d0292) (w 0x82423546378c6e 0x1d7c01087ba8413 0x19163d987410f62 0x1c3e3b580211041))) (q (q (w 0x22bc39bc5851271 0x218458386968e73 0x23a23e5c8210e93 0xec23f9c8270b6e) (w 0x25cc51d486381e2 0x21de1538afe90d3 0x1e8243ec35f0991 0x1e1c41087e309ca)) (q (w 0x22161488ac889cb 0x2a0c49681dd02f1 0x1425384669117 0xf4e1e988f09133) (w 0x222a44dc45b15f1 0x138a445c5010522 0x5e6521817900b2 0xc3e496830f00f9)))) (q (q (q (w 0x2a0a271c0ad1559 0x13fc1e9489f82c6 0x228e2dc882687a7 0x1d52458c019108a) (w 0xa1c149878f1262 0x20e42bd858d0f52 0x64422844b1462 0x1d5414989dc91a7)) (q (w 0x13fc4dc878f1262 0x203419185791072 0x22c400c884511a6 0x1b02469c8310ffa) (w 0x234c3b946c18526 0x22c42c485e509a6 0xb6c00c88450896 0x234e19d88269163))) (q (q (w 0x23c600c884509fe 0x2114478845d104d 0x23e435248f18032 0x23de16e847c8d4b) (w 0x183446888e70161 0x1ea441385b90916 0x15e4406844b0af6 0x6442288f11072)) (q (w 0x20e42bc880d1162 0x106c4df40b191e2 0x4dc507441b8bee 0x113c4288361142e) (w 0x17dc37b841a8bef 0xa4c2278a1710a2 0x17de38689388837 0x262a2a1c35f0a85)))))) (q (q (q (q (q (w 0x113c356888d094a 0x113c46944a5853e 0x18b444187c08e1b 0x96c0b6843b0ce2) (w 0x113c482878f107e 0x20c4269841b0f52 0x211c38685010ee6 0x17de0b685f684b7)) (q (w 0x163212dc8a304b5 0x2344191470d88b6 0x96e451825b104e 0x23aa2fbc2610bed) (w 0x2b42ba488d854a 0x35c252897e8aeb 0x28e405a40d78086 0x31c1498043019a))) (q (q (w 0xa4c33f8826816b 0x24ac12d8839122a 0x3da066c25b1072 0xc640fa82370352) (w 0x22411d40f7849a 0x29ec2a68891079a 0x1f435b81a90b6a 0xc4c0fa8ad9091e)) (q (w 0x2b5416a824d11e6 0x1adc032408981ee 0x4ec3fc40f78dee 0x1d54289873a8277) (w 0x83451a41a98e82 0x1d84133879683eb 0x1fd212dc7050e86 0x3343aa43139602)))) (q (q (q (w 0x2a8c08c8372819b 0x27407d411988f6 0x113421140fb84c6 0x2c3c3e6426386aa) (w 0x1da4238876486e7 0x20e435c87d2879b 0x108e3b787510fce 0x342069c00f01a5)) (q (w 0x294032400f801e 0x1960538064814b 0x212a053c4d50a51 0x9bc09140d195d2) (w 0x108e26f84228247 0x2d204dc09b05ad 0x122420e40b58836 0x2bea16bc21b078a))) (q (q (w 0x150c4c0441b8512 0x27c412a406d80da 0xd64222855088f7 0x2640e1868c894b) (w 0x1e4411a833d155e 0x1f642fa85570eae 0x14d412b828f0506 0x1eac47a8afb0836)) (q (w 0x20cc26b807b0afa 0x1f0c36887030e6a 0x210428f881d09a6 0x1ee40788451092) (w 0x134c41484a5158d 0xcca03dc4d700f6 0xcce25b84b502ce 0x556147844d02a9))))) (q (q (q (q (w 0x271219ec8ef0b29 0xa2418c441b8916 0x4b405944d585de 0xbbc47984d511b6) (w 0x269a059c2170b7e 0x128448e44d58b6e 0x25ec27f8359002a 0x112c46f80411462)) (q (w 0xce421489328943 0xc7a1d4c7b10752 0x163a26fc14d0516 0x2884325452988b6) (w 0x14843df45438b6e 0x1d0421b8551922e 0x1eec3d887bd0a86 0x1edc3d987c508e2))) (q (q (w 0x1ec42a887bc8a87 0x1edc3d987c508e2 0x1dec2fa89208aa3 0x141c12b829f0ebe) (w 0x1f142db89bd0b1a 0x154421384370e82 0x1ec43d987bb0a86 0x18342dc8a2c8a87)) (q (w 0x10dc3dc87b50e82 0x15463d884270852 0x3222abc5b91475 0x1ecc3dd88ef08e2) (w 0x1ecc2a185510f8a 0xa1c3ca40c98f6e 0x14dc4ad85438af6 0x9428587c10f7e)))) (q (q (q (w 0x1ee422e85b90b12 0x2bca2a8c0c90f7a 0x3242a887b908ba 0x1a3647689088aa3) (w 0x1544346844b0c95 0x1dea064c0c90f7a 0x1efc29086cd0a86 0x2bd43de875f09b6)) (q (w 0x1eec06487b90f8a 0x1ebc01389088a87 0x150e06487b90a86 0x1ee22a8c5b70d45) (w 0x2424148864b95ea 0x1c22064c0c90a86 0x113c05a454388b6 0x1a3621f8122816b))) (q (q (w 0x1a8e3e284710f6d 0x1ae63d787490f89 0x1efa37bc4571409 0x8ac314886b069e) (w 0x10fc4e28aa3011a 0x221c3e0846f0ef6 0x1d7c2c682570f76 0x1ee422985890a02)) (q (w 0x18a606486a30f66 0x2bc54583af05ad 0xb5e2298abb0bb6 0x2341eb860701c5) (w 0xdc057840b1516 0x2f42188407065a 0x2aec3a082d70f6a 0x95c3af862901ae))))))))) (q (q (q (q (q (q (q (q (w 0x16343d884d30a02 0x221c23780230b12 0x1a8c3d987b908a6 0x1ee42dc87950192) (w 0x1f143a487ba815f 0x1ebc44387c10ef6 0x2bc442875f004e 0x1a8c3d987b908a6)) (q (w 0x16e447340bd8192 0x1ecc22980af017a 0x34a057c7b90d46 0x2f612688890266) (w 0xa1c16bc5a50499 0x9e44b643d791ce 0x11f401387af0b4b 0x5ec262832b075a))) (q (q (w 0xdc54487c107ae 0x1b543d886330ebe 0x1a5c30d86f90e82 0x2bc55888ef0b2a) (w 0xa1c20388fb0f8a 0x65c16b432b8192 0x239c206832b00ca 0x2f216bc0c9050e)) (q (w 0x274a05ec287032e 0xa1c12688890266 0xb5c22987b88657 0xb5c22d884e85af) (w 0x16c18a82dc85af 0x10c0f181011316 0x116c5058575153e 0xb7614386d51136)))) (q (q (q (w 0x4c05e8b110685 0x78c36a863302ee 0x4e143823b0472 0x1f4496830f15ad) (w 0x2f436b850115ce 0x8ec0f180130882 0xf416b8ab10472 0x32414386d505ba)) (q (w 0x1eec55087c48027 0x4c20286330ebe 0x2ac43e082d7065a 0x4e05780c9050e) (w 0x5de174813d0605 0xb842dc841b0b69 0xe7c55042d78a6a 0x5fc4b642e9815e))) (q (q (w 0x1142e9803710ae 0x5dc16b820b05d2 0x22b44c78a8d077e 0x19ac30d85d90bbe) (w 0x10cc34b86990d36 0x1b8c3dd88ef09d2 0x1e5405786b30e2a 0x1ebc3e0820d0e82)) (q (w 0x95c00987c50ebe 0x66c3258299053a 0x35a0bbc0c90f72 0x5dc0bfc89b14fa) (w 0x1eea009c0c90026 0x1dec3e280af0bee 0x32444d875f0026 0x5de37587af0f2a))))) (q (q (q (q (w 0x1eec3e086b90ebd 0xa4c04086eb0ef6 0x4c064889b02ee 0x2bc35a859482ef) (w 0x4c3bd87c50a4e 0xfd43dd875f09d2 0x23044e2420b8192 0x1f0427c85c514ea)) (q (w 0x232a105c0c90416 0x17d411342d788a6 0x1ebc137862d0f8a 0x1dec0bb87410416) (w 0x24e43e241778026 0x1ebc009877b015e 0x10fc0bb869b0416 0x114c19d40138026))) (q (q (w 0x32400985010f72 0x5de22988868027 0x17d4091889f09e5 0x18b432284a70f5e) (w 0x1dec3da8a930cb6 0xf43dc819b088e 0x1ecc05780c90e82 0x1ee2091c7c50026)) (q (w 0x48e091820b88c2 0x48e091845d0f71 0x17745188a930f69 0x28a4275862b0f62) (w 0xa343dd87410f2a 0x16443af843f054a 0x223c2e280050ef6 0x13e400987b3015e)))) (q (q (q (w 0x1052174c1230192 0x1dec04e87c5015e 0xba43d787b90336 0xc0e00987b30192) (w 0x1e54148843f0361 0x170c3bd85910606 0x13e405787b90336 0x1ebc09187c50192)) (q (w 0x1c43ca41b185d2 0x1c609180c909f2 0x2bc2fb8af90ebd 0x1eec3d781230f8a) (w 0x3240d8874100e2 0xddc3bd407185d2 0x1c63e280c900e2 0x241c3d889670f69))) (q (q (w 0x1ecc05780c914da 0x1c43e082a50026 0xf4c55f41238f76 0x1f0400987b30192) (w 0x1a5c33589c500e2 0x1eec09187af10c2 0x1f1411f80710f82 0xa7c105858e8247)) (q (w 0x1ec2091c1230ef6 0x3ec3bd84a10aa6 0x2bc06487bb11de 0x1c43e080130f66) (w 0x1ebc3e289c30e82 0x2af43dc40fb8246 0x1a5c19e87c48363 0x1dec04e804d0caa)))))) (q (q (q (q (q (w 0x1ecc05787b10362 0x48c3a080710026 0x2b22026c7bb01f6 0x171c00a80410546) (w 0x6c62258a3106b2 0x48c03880c9009a 0x1f12026c9c301f6 0x1c43e080af0d8e)) (q (w 0x1ec43dd833909a6 0x4c3d980c909fe 0xea43dd404d809a 0x91c45a40fb8f6a) (w 0x16e4245867f00ee 0x1ee43df80fb00ef 0x4c3d980af0192 0x1343ca80710f82))) (q (q (w 0x1ebc346877a81f7 0x8c2e38a1b11f6 0x1d0427f87b308ba 0x1343ca80fb0d82) (w 0x165434b86270192 0x1f14057807111de 0x932009c7b90026 0xed41a1404d912e)) (q (w 0x3ee0a4831c8193 0x48e21e83610839 0x2ae2105c5c11275 0x123c2da42478032) (w 0x1d4c290874e85d3 0xc5630782670607 0xc543bb82670eb1 0x18c2208328862b)))) (q (q (q (w 0x95c558883d00be 0x9e43ed85c511ce 0x1e4c46c8a8705b6 0x1d6413f8ab904e6) (w 0xc7618a89f70eee 0x95c18e82d50805 0x2ae42e282730f26 0x9e43ed82db04fe)) (q (w 0x47a18ec7590eee 0x5cc0a88635004e 0xb5410a82ab12be 0x5462e28ab100b2) (w 0x9e43ed82ef0639 0xc544fb87770eb2 0x856513878882e7 0x109402f89970e39))) (q (q (w 0x20b410a82ef150e 0x27dc2e282570572 0x2ae416d8273062a 0x5cc307830304fe) (w 0xb5402481508557 0x1104347404980b2 0x17c155871d0a42 0xae41778a870092)) (q (w 0x95c16d85c5084a 0x9cc10a827f1572 0x27dc0b983030c1e 0xc0c13c8683062a) (w 0x1a2a024c1730c1e 0xb6c2db805f92fe 0x8545588521106e 0x1f5413d826d1572))))) (q (q (q (q (w 0x12412b82db0a42 0x28e44ca41518c1e 0x5ce41682db0b86 0x10c0b9897f1329) (w 0x85455880f9105a 0x9841368ab913ee 0x183c0a887d104f6 0x546024825705b6)) (q (w 0xca20b9c97f0651 0x10c0b985c31472 0x1e4c55880f9107a 0x9841368ab913ee) (w 0x5443bb87db04f6 0x546024825705b6 0x171455881731079 0xbac176800882e7))) (q (q (w 0xb6c0b9824684c3 0x5ce0a8804904ae 0xffc04680d51605 0x95c408842907f6) (w 0x19bc2ee8a211002 0x13bc4008a731102 0x171402187ef0e1a 0x168413a8ab913d2)) (q (w 0x20d43bb81730f26 0x544024825705b6 0x9ee2e282b882e7 0x9fe1fd833915b5) (w 0x195c435895115b5 0x14843f2427f84fe 0x14843fb42ab8fd2 0x22a440542eb8ff6)))) (q (q (q (w 0xc56290816d0672 0xc54403842904fd 0x288448c881f08e2 0x1c3417589e90556) (w 0x9d455c85c504ae 0x54416d860f042a 0x171415c81730092 0xb6c10a82751572)) (q (w 0x5cc307815104ae 0x9fe2b8871882e7 0x3bc49782ef150d 0x2ac4212827f11e6) (w 0x17145588a210462 0x544024825705b6 0x1484403404982e6 0x117c1d040ef9016))) (q (q (w 0x5ce024824682a3 0x9fe41085211049 0x108420e80c509d9 0x241088568862b) (w 0x1224246831d899a 0x247412343298b92 0xca628d87010652 0x91a0a1c2f30285)) (q (w 0x162455c433d961a 0xc7419e84190032 0x172428d832906c2 0x3d440f431d8e02) (w 0x1c40b980ef085a 0x66c10a8367094e 0xaaa194c2eb0e02 0xb5c18183290046))))))) (q (q (q (q (q (q (w 0xc7438085c90b26 0xc762bc80ee85af 0x16dc416858d089e 0x3642bd86e10e02) (w 0x15f40774329905a 0x5cc07a8070867b 0x249c55e8005042a 0x5c3498579100e)) (q (w 0xc0c4168701051a 0x16175881f0652 0x5e01389a513ed 0x120b9cabd0639) (w 0x15ec4fb4005802e 0x164168005002f 0x1c0400284f905ad 0xb5e53a8218800b))) (q (q (w 0xca64168521106d 0x83c0c783830ad5 0x4cc00484cd03ee 0x2aa427d89c9118a) (w 0xa4412341f78322 0x7de28d870103ee 0x5dc54c83f10951 0x91c1f5845d0b86)) (q (w 0x83e38081f70082 0x2a6409880830689 0x11742e181770012 0x83c00c8ab9121a) (w 0x104380851b07d6 0x20e155827f03ee 0xaac04186c1048d 0x20c1a989108107)))) (q (q (q (w 0x20e155870109f6 0x20c2a084650555 0x14fc38040838e02 0x1224246800883ef) (w 0x16d42db8246841f 0xb5a1a2c1f70e02 0xf3c53781f90272 0x16dc0ae85670ad2)) (q (w 0x146c1a2824709f2 0x7dc04183670e02 0x16dc51e815c8107 0xbdc004824709f2) (w 0x146c38081f705ea 0x12440a140838106 0xae445283028287 0x1c423882c309ba))) (q (q (w 0x1834175821501de 0x16dc40f81770336 0x1c0400c8ab909f2 0x17c13541f784fe) (w 0x234200865710d6 0xa944ec804301aa 0x20dc26c833913d2 0x9340a4810280bf)) (q (w 0xbbc2bf820b05d2 0xca206ac295042e 0xfac4c6410383ee 0x3f20fcc5c9042e) (w 0x17c15540fd814a 0x11c438085c513d2 0x148417581f7103e 0x17e00c8ab9000a))))) (q (q (q (q (w 0x28344fb85510091 0xc0c04e884d0af6 0x9fc002805f0a42 0x11c40818701042a) (w 0xbac00c8ab9103e 0x140b98102800b 0x1613f80191572 0x35a024c4411279)) (q (w 0x171450585430a0e 0x40c449801680bf 0x6455c87010b8a 0x5cc220831c82e7) (w 0x40c00c8ab9000a 0x5ce2bc8102800b 0x110414982870c41 0x1c042db88e68417))) (q (q (w 0x11c421b873684d7 0xc0c31082eb013a 0xd9c002868303ee 0x85440f817301de) (w 0x4c4507426b84d6 0x214402180ff079e 0xfbc50b8293018e 0x3bc1b3870104d6)) (q (w 0x111c13f426b82e6 0x19da16bc17301de 0x2a2a18ecad1064e 0xca602b83e9076a) (w 0xca41a3848b0639 0x7dc380827f0b86 0x5cc077836704d6 0x2142194c00505ae)))) (q (q (q (w 0x9ac1948a1714ee 0x3bc1b381f705ae 0x5e081801702e6 0x2a720b9c6bf0b31) (w 0x5c123426b850a 0xb5e246887a848f 0x27da194c29b09c5 0x8544dc89a7067a)) (q (w 0x16dc12382ab0a0a 0x85600c8ab90e02 0x1a0c10a809d0e6d 0x1640f8471000a) (w 0x91c155845711c1 0x85600c8ab90e02 0x2ae40028acb05d5 0x91c15587010032))) (q (q (w 0x9fc30680ee800b 0x1456582eb085a 0x1c0400c8ab90a0a 0x1c02002c2470556) (w 0xaac002830313ca 0x1600c8ab9048e 0xe12077c5b71415 0x1d7213fc5c51442)) (q (w 0x1e741f780d70222 0x136413f87970af2 0x1e8c00280810f4a 0x1b32088c0ef0f32) (w 0x1e5c3ae86e909de 0x44415282a7053e 0x1e8c06c80050f32 0x1b34374411181de)))))) (q (q (q (q (q (w 0x364153829f0eba 0x3e64f4879701f2 0x1e9431184db0eb9 0x1a9442f427f8102) (w 0xa7c3ae86e9059a 0x1e5c07c827f054e 0x3bc3d1811113d2 0x1e82077c00501b2)) (q (w 0x1e6426c87a502ee 0x163207cc7a31596 0x1e74088c4410b6e 0x1e82101cab10406) (w 0x8c2050c5070142 0x9fe0bb85c31182 0x81c0d281ab0c31 0x2c220c0c7970302))) (q (q (w 0x233425a8595065a 0x14f42f541a58cd2 0x19d40ec812501c2 0x1a6445c8337011a) (w 0xf041b28681081a 0x1aac05b8ad1063a 0x122c3cf807105f2 0x6040d28603116e)) (q (w 0x14143cc80370462 0x1b7c357871104fe 0x170c12b87970e7e 0x1d740bb87a508a6) (w 0x3e410180a10f42 0x1e8c3d380ef000a 0x1de412b822e8143 0x1104024858d00e2)))) (q (q (q (w 0x1e942e285790f3a 0x141c460838480e3 0x1e942e280710eba 0x18b4372801280e3) (w 0x1de4277843b0ce2 0x22fc3ae82570f32 0x13e446a82b90dee 0x1e9c05085c500e2)) (q (w 0x75a038c0050f46 0x6742da80d30ac2 0xbbc461824d0cbe 0x13e42e2828d0236) (w 0x38628088f48143 0x3e622e850b0675 0xbd43be81f50ef1 0x292a092c78f05e2))) (q (q (w 0x5de149819908f6 0x1e0c2a5812513fa 0x4c011848b091e 0x1d6c4ac858d04ae) (w 0x6062dc833b0a02 0x127c1d882a3029d 0x163419d85111476 0x152c4da414f8b72)) (q (w 0x9f20d2c5b90b6a 0x6ae2388427002e 0x2034161819b0f05 0x21ac34b86bb0b3a) (w 0xce41fd86570caa 0x109c2388017124e 0x1fc4401845d0fbe 0x4c223880b08a6))))) (q (q (q (q (w 0x75e2238811002f 0x20240d584471021 0x1f7c40187f103ae 0x75e223845308ba) (w 0x1d7407a89650ef1 0x1eb439f879f0f36 0x1d942f0873a8407 0x12b43ad87770ed2)) (q (w 0x95c143828d0522 0x14238890e840f 0x9f62bc81d6845f 0x20f43fc85e10ea1) (w 0x13e424e891e84ff 0x16e429f82e90b6a 0x1f4c44c876e8557 0x88407a827f04e6))) (q (q (w 0x9fe3a887f9107a 0x16e414c849b0461 0xae65048461088e 0x40c19c89710b39) (w 0x1f4c15e82eb905a 0x1fe43f3883d0572 0x205c13f878b0276 0x118422e81d70026)) (q (w 0xaac213844708a6 0xce41c3427f84fa 0x1a5c569859c8557 0xfec48d865515ce) (w 0x7dc41883390556 0x206c23887eb107e 0x211c181c7fd0573 0x16e413f827d1072)))) (q (q (q (w 0x9fe229845d084e 0x15f43d681771585 0x111c22e848f0b5a 0xa1c38b417783ae) (w 0xc763ac88010522 0xc742c584c30499 0x1fbc0bb85b50b02 0x114c22e84610b72)) (q (w 0x75c2bc883d03ae 0xc7626182e882ef 0xc6c18f82d500fd 0x29343e4407f8292) (w 0x108c336859c867b 0x16d411c804f056a 0x274c03781ff0bce 0x6b40ad83c3033a))) (q (q (w 0xa1c46c806302c6 0x4ec1188a871372 0x117423084470b72 0x5dc13f854f08a6) (w 0x2f408f404f84fa 0x1e8a031c28711b2 0x1d7423884f50556 0x18c4e787990f3e)) (q (w 0x16e428f804f15ce 0x11742308447084e 0x15f40bb827f08a6 0x2b9c031404f83ae) (w 0x15f402788370f4e 0x114c22385b904fa 0x3d2027c1d708c2 0x1d4c3c6877104e6)))))))) (q (q (q (q (q (q (q (w 0xc72031c8190ff6 0x16e42c5824d158a 0x7fe48982e8835b 0x1dfc3ee80f50e89) (w 0x1594031427d8fc2 0x14d413e829109ea 0xa34379820703fe 0x16e40d682570b0e)) (q (w 0x114c22e8461084e 0x5dc13f801303ae 0x3d43a741ad809e 0x7fe23882ab0f12) (w 0x7fc3fb81db0f01 0x9f427a819f0ada 0x67e0cf8063040f 0x1da43b280f50e75))) (q (q (w 0x15f4101431d8eb6 0x109c12b8587033e 0x81c18e419f8026 0x1cf41338778840f) (w 0xaac3b24267926e 0x99c3b1876d079a 0x2bfc2698063040e 0x16e40d6819f0b16)) (q (w 0x114c22e8461084e 0x5dc13f801303ae 0x2b34175419f809e 0x15e43f387f90276) (w 0x109c0bb804f033e 0x13e0eb845308ba 0x1f9c3fc813b05d5 0xee412582bd0af2)))) (q (q (q (w 0x19a41e0833c8277 0x29cc1b74177919a 0x109c09d8012833f 0xbbc223845308ba) (w 0x204209dc04f1322 0x200c22e87df0356 0x4ec40484530fe2 0x250c3d1413b888e)) (q (w 0x1e6c3cc8a130ef2 0x320d5c3230afa 0x6aa0d6c44708c2 0x147436541ab884e) (w 0x202c3c18927013a 0x6b40d587df0fe2 0x114c22e84270646 0x15f400b41ab888e))) (q (q (w 0x5e09d8447147e 0x1de410180210f45 0x16e400b879b0f32 0x114c22e8461084e) (w 0x2ac412b84f90026 0x1184006813b0356 0x13bc0ff400d888e 0x5e3a587470e9e)) (q (w 0xeac3c081ff0f09 0x3d43c4402189de 0x5c01087f7102a 0x1ac4041831d04fa) (w 0x38439286f314b2 0xbd417b80090a92 0x111c213800d05de 0x13c22e846108a6))))) (q (q (q (q (w 0xe8a006c13b0026 0x18e450a40178b5e 0xaf415c817701be 0xb6c00989cf0b06) (w 0x66c573825b12d6 0x13c170813b001a 0x111c229846108ba 0x4a010c5b9084e)) (q (w 0x21ac34b819f0146 0x20e58986570caa 0xdc0bb86190b49 0x1f743a387fd0eca) (w 0x246c00980831002 0x1f6a041c6d305b6 0x1f443ea83730556 0x5ec04187c70f92))) (q (q (w 0x47c36d8889011a 0x109c0108287017a 0x246c223845308c2 0x66c22e85b915ce) (w 0x1af2010c13b001a 0x8dc0b180838956 0x246c238859d056a 0xbbc0cd82db03ae)) (q (w 0x21ac02780210532 0x2c4c32a86970cae 0x16e40068ae70da6 0x114c213813b08ba) (w 0x2c4c32b886b033e 0x246c22984270da6 0x66c22e85b915ce 0x20a051c13b001a)))) (q (q (q (w 0x160c2ce86970cd6 0x58c1f084af08de 0x8ec15a830915aa 0x1184051808d0472) (w 0x1174573891b088e 0xbbc0cd82db03ae 0xbcc004800d0532 0x13c01082f1091e)) (q (w 0xbbc4ed85b90276 0x13c22981d70042 0x1e8c2458a8e801b 0x862dc800d11ce) (w 0xbfc350863d0aa9 0x268a027c76d0fa2 0x13c4188083910e 0x842da85350026))) (q (q (w 0x239c3d18abb000a 0x163414e833b09a6 0x8641a85b9001a 0x20a027c8871349) (w 0x20e2dc800d11ce 0x15f42b9848b100d 0x12042bd882d0046 0x16e447387a310fe)) (q (w 0x3455d80830042 0x140430686ce8043 0x268c0fb8a3505fe 0x1f443d182590026) (w 0x20d441880210f12 0x1e8c006804e8107 0xb5c4ca404f8106 0x151c29f8009105a)))))) (q (q (q (q (q (w 0x143b685131062 0x163441a84d30522 0x16e43e8800d0676 0x20e29a804f0026) (w 0x10341bd84d115b5 0x9544e980d30bce 0x234419d82e900d6 0x163437085e10fee)) (q (w 0x205441a823f001a 0x1f440108789009e 0x20c2da848b100e 0x66450340a38b72) (w 0x16d424588070146 0x13c2dc808305d2 0x163414884e08107 0x15142a4883105b6))) (q (q (w 0x34041806f05d2 0x13c00982b70b72 0x20e3e880210f12 0x27ba051c10b0d0d) (w 0x1db4051883107ce 0x20d42c688d10522 0xbd417b848f0012 0x20bc009808305c2)) (q (w 0x342dc87d1009e 0x23aa010c0210f12 0x123c00683e7061a 0x13e17882f30012) (w 0xc341e2841d0d9d 0xbbc00685b90b1a 0xbc424782f30012 0x23b44d040838042)))) (q (q (q (w 0x1bc1748549105a 0x20c010800d0b72 0x37e0a480088147 0x221c011854b0762) (w 0x1e8c05185ad134a 0x842dc800d11da 0x201c47686bc8147 0x20c05185b50916)) (q (w 0x8600685b90042 0x20e00681810f25 0x202a051c7490fa9 0x42e408880d03b6) (w 0x221c12b80830afa 0x16e42da848b0b1a 0x4ee0098021001a 0x28cc3c981250011))) (q (q (w 0x22d424589590266 0x4c0068783110e 0x28cc431830a824b 0x221c2c688b50916) (w 0x5de2dc8023001a 0x4c00688870216 0x4ec2be88ff024a 0x8fc010800d0b72)) (q (w 0x4ee2be8766824b 0xcec280823f02ee 0xcec280875b001a 0x27e2092c00d024a) (w 0x26425a855902ce 0x1bb403c866b14be 0xb43bb83c10d2e 0x1da436c870b0d52))))) (q (q (q (q (w 0x1d6c15b873b0a3a 0x1dc3b3402d8026 0x224c4688761005a 0xb9c3b987630eba) (w 0x8c269850104ae 0x16e419d858d110e 0x76c3d6402d801a 0x1de403bc7a70f52)) (q (w 0x221c010802d0026 0x34092858d04ae 0xb8432941778b72 0x17d41e085b50d36) (w 0x1e3c3c98083041a 0x1faa041c0130b72 0x4c04184cf0756 0x1f5c0ed87da8107))) (q (q (w 0x4c16d80830efa 0x8c4438021005a 0x5dc449858d04ae 0x8e09285b9001a) (w 0x1e3442180a3107d 0x221c0bb88930046 0x342dc8125005a 0xc4423940238042)) (q (w 0xf8c288402d8efa 0xbdc00489ef07ce 0xeaa041c48f05d2 0x1f4c3b787e7042a) (w 0x4c2bc8637107a 0x148425140a39126 0x496404880b1022 0xa4409280a30661)))) (q (q (q (w 0x1dba051c0131126 0x15e441b883d03b6 0xb43c941778162 0x28c282802d82ee) (w 0xbd42da848b024a 0x134c12b82910106 0xcec2c6889311a2 0x16e40098021001a)) (q (w 0x99456640838046 0x19c431682271106 0x267c4da816d096e 0x8c009802105b6) (w 0x163412b84d30106 0x3419d85050b72 0x122c11840a381f2 0x1411289ac82ef))) (q (q (w 0x20c0098a5d04ca 0x12042b941818042 0x21a40bb81998b6a 0x20c01181810a0e) (w 0x28c2dc800d0676 0x8c20bbc0831366 0xa8c288804f078e 0x20c0118177009f)) (q (w 0x16e4006858d0676 0x13c2c641778146 0x20c006833b0b72 0x2522027c0230146) (w 0x60601181770106 0x40c28383ab0edd 0x4cc240883d029e 0x202424588b50b6a))))))) (w 0x1f9c02787d30302 0xcec05181770f16 0x16e40098021001a 0x11c0830046))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696116740),(1,7969961830872748826777),(2,1024109),(3,968378385838825631),(4,13825851550),(5,8892402623947866644649),(6,16711950553),(7,819744752983539863),(8,552185941841846048293374853271),(9,2039866),(10,594281344819634421196094226568),(11,616564568016399508844798394530),(12,121),(14,2048711556803578913924463196241926),(15,1603340847951945733),(16,16711950436),(17,136905171411124),(18,1153058409979584713),(19,1121520016569147575),(20,77380144655275690619691168),(21,10847144907794660253730),(22,326709291626219494973117405923411008905272),(23,873798943896756375),(24,1121528812662235329),(25,9187564022331767832712),(26,34156213169750180115161129),(28,633898146676441610717519790248),(29,1513254010252525640),(30,13423018121),(32,11275534473),(33,13423149193),(34,59152836570188007261653429549449682972),(35,15089778950057228369924),(36,9187564034429348749493),(37,70124486750212318741995656),(38,1044962119492493478),(40,77380144799411770624311449),(41,250089580155203019694128889862),(45,13691617436),(46,990910129817165977),(47,75264524561030878875525273),(48,13134644789265474297892),(49,524940984517674519506451103803),(50,959373385405841557),(51,37782916769553033279799316),(52,1117009269243445337),(54,70126220906306273830756503),(56,9187564033327756189750),(57,127008560046263),(58,1297054836638056472),(59,594266228708283043636322934825),(60,4612167960768899620909),(61,136355548954729),(62,1040435979809628329),(63,42540164200553539693632612690111561887),(64,9187564043225441697945),(66,46528578015425499835378633176240037896),(67,4828646273487268707177574572442548048733716484),(68,5192891137762883263382887425548465),(69,1085494518219350169),(74,123709890928812),(77,225331686654209989168158941192),(80,5050916748836395586628973665517720),(82,959373384130699413),(83,13134590743870720876589),(84,66801121355909952204644488),(85,972894630185246873),(87,16710869050),(88,16107774064),(89,72846045642421775199707288),(90,5050874653434450910525082240876697),(94,75264155630643657657573528),(95,873798943896707223),(96,968391031027835033),(100,121509458256066),(101,72846082657525256110481568),(102,136905304703000),(104,9445773420412878356569),(105,963859941059395735),(106,77380144799395826497921193),(107,75263491484806059574755481),(110,4612194985665601437738),(111,1013423178809458849),(112,1121527164602605737),(115,122608902586519),(116,1040449725718405294),(117,42540184500305789576100482492153725096),(119,9187564033325810032694),(122,309512516130751096919064748057),(123,7932973754488771240105),(124,136904298799273),(125,9445746381770938777759),(126,534854479429344209761427701896),(128,9187437914944326279304),(133,594275900114961559509061247017),(134,107602367898489930814128229),(136,1121528812796551352),(137,594281344819616400200514977928),(138,130869614444426742494085140),(139,1013427025690697876),(140,5192891137763731926216213077229725),(141,633898146159757123073441390744),(143,64079857656638373778096279),(144,77379775864512703039332510),(145,8523409194030192042191),(146,569517102686984773717593866299),(147,72846082666531905810735257),(149,1072084487135500449676905406486),(156,1085498367583641769),(157,117659018911784),(160,131407143297182),(161,1085494518890373279),(167,5050914272049659580687042351792286),(168,72846082657517008967696537),(169,8265114239652265730206),(170,67707778903700019390783641),(172,13134568226422339723299),(174,136905372786886),(180,1080994767956271209),(184,70124486763725866201800840),(185,37782326356634788933599264),(188,5192893615759725761635405052289186),(190,1121523865061171384),(191,9187518997331482943641),(193,616566683636700941232385892488),(194,132506050896047),(195,49187399129987718734583328971937882120),(199,8781690621113876734121),(201,64987179291726390381420702),(202,1071983718196175011),(204,42540164232749653302345163222942138520),(205,1121528813870391477),(206,1035923583082487970),(208,1121499673590669460),(209,15121510078609214046209153087049875460),(210,616562149832682852514721554484),(211,93393688858189271782424601),(212,4868194298673394116349382059630616),(216,616566683673625954576391217304),(217,16644472884),(220,4612172442925231693850),(229,136353804124215),(231,824254950418882710),(233,16644751542),(234,1711436585125765173),(236,128452316392185424108691497),(237,309519165923807309774526521385),(247,89464606297072073175277576),(248,636368585740107231664436224150),(249,2031740),(250,309519165960538668335360303145),(251,15503171693),(252,8892393616748611903657),(253,4612172441275964235802),(254,12544794893000681652316),(260,1715923141249425434),(261,616563660731806546457364209847),(263,123710025162926),(268,42540184515161372647941853069813596328),(269,1080978823360118984),(270,4868352778877179779426981237825672),(271,1080969475564880040),(279,37782732347149941859852361),(280,15436791990),(282,27506272422468054115672089),(286,855784546662473897),(291,8389501001),(304,113262651236535),(305,8191322756459869184150),(307,819754098428944425),(308,819754099503210553),(309,959370087005331609),(312,16644882646),(315,819754098429468729),(317,1121528813870129336),(341,309517352424397441532596756553),(351,11363460092572981370921),(354,11363460092572981239833),(355,15436054583),(357,113262516953262),(359,126457259556919),(361,72846082585455016682102953),(363,1013428677844066463),(364,12886450356),(365,1966189),(366,9187518997331550052505),(367,71939609662749816162336918),(372,1153052361591603374),(380,9445818455309170507958),(382,1013431976378949785),(384,9445818463005819003055),(385,5192913425218464275420280943149144),(387,15436791863),(391,5213153742139295070122232398553224),(393,1008922878186553433),(394,8560329700476840362137),(395,1085494516742807721),(398,4300316545168789663786949891522600),(400,72846082535912671599263897),(402,1914070528260866115),(404,4543794605697329718690700487499912),(405,75263528355776758612803736),(409,4382581011548450427458792370138170240649969668),(413,136904768757976),(417,112163609419970),(421,812120101569158108182561185800),(422,136904768495799),(423,13134590746069744132137),(429,67103352950426298599358622),(433,8276035240809413010766314378657800),(440,1040449724912951465),(441,116561118208064),(444,557140121178950016089791701152),(446,7121267470700773654676),(451,309517352424397441532596756548),(453,1116998272918429749),(454,14967038126),(455,8560329692228892418217),(461,633893310382795288097442087086),(462,5192893613643810496970165000257688),(466,1117019715409215577),(467,128452353245149422426865732),(469,32644723700696387932299305),(472,633897843965326329546490314912),(473,633898146455076187030410559663),(475,15906611389),(477,5192888661883874720884848080437400),(478,13577312604388730855503),(480,1711436585125814331),(483,1085498367181250750),(484,633897843965299307398567567519),(485,74960042206989475637559316),(493,13134568225872584024105),(494,968378385771700377),(502,123160134983836),(506,136904701386921),(507,8781690633209645703337),(508,8523364136590689722526),(510,12544794892993433370644),(533,1117010369560379481),(535,1117010368755073113),(538,1711504213950234744),(540,1117015867118518361),(541,107599010113662765448470569),(564,562164749229097569010686127702842412154884),(583,15101321390),(586,1711499814829981821),(587,1008928926440472727),(588,1040453574143418569),(589,5192893613642961807121289569435800),(591,633897843965326329546490314909),(592,75264487748615771623170200),(594,1044962122244219081),(601,11584848046354197815322),(604,11585672236972045205530),(608,1040449725718405289),(611,1044962121036144806),(614,132507192058014),(615,34156102462244348481675305),(618,136905372655817),(619,136355549855849),(623,77379554359468630448930969),(625,4543794605697329732208096439378056),(626,67707225415802811536867369),(630,1044962122109862046),(632,123158188703807),(635,123709555400902),(649,309519166034519324153791078441),(657,13134563722822712729677),(660,1121523864859771033),(663,1966317),(664,2535581008154782303482700324364329),(678,131957436235935),(683,9187559539076863951001),(684,13134644787616005333065),(689,117659824218164),(690,309519166034514820554163707945),(698,959367338091905177),(699,136903694753973),(703,106115154436265),(705,14362787964),(706,14056981984153784983572),(717,9150395774467387613225),(719,132506654728361),(728,11585118260682169860122),(729,132506654679206),(741,72846082657525255842046111),(742,14351864145614343290884),(743,106115154387110),(744,14499438098204019703812),(745,14499483139698522718212),(746,14794631044877875544068),(747,14610172612439680614406),(748,3481969),(749,1121517267924459716),(750,3514709),(751,3547457),(753,1116998272919437369),(754,1153058408234557609),(755,106663500767381),(756,14315015698961427202052),(758,14610163604140780027908),(759,14794640053176776130566),(760,15436873783),(761,14351918195407746891782),(763,37782658519626954576404521),(764,15436873815),(765,7932973756138441334953),(766,3383643),(767,15436529751),(770,3449113),(772,633900564638689238027324522648),(773,100616455331999),(774,136904768757975),(777,10883921301251450601476),(779,111225787599531549674766384),(781,3449129),(782,8523364148137306939589),(783,2695465),(784,5050889509017264529007674656194712),(786,9445818439364708262048),(787,3449141),(790,3547445),(791,3449143),(792,3383611),(799,1008923978503880793),(800,69521056948153921066827878),(801,1117015317564211320),(803,3449161),(804,3481929),(806,15034138727),(808,15034138679),(810,3449173),(812,7822248249101296885912),(814,1715930838636208196),(815,4665506394781947418004091710013592),(817,591804859909002772684238684311),(818,17780270328602092265278209970992627716),(821,3449189),(825,3383659),(826,3481963),(828,13355951676603929239626),(829,31133566403660103327064105),(830,1121522765415325881),(834,9445818463007429746864),(836,14362165303),(842,32644797613770723356483625),(846,13134568226422339772457),(847,1153058407294886057),(848,96718677764131257345040425),(851,77380144857966264442167465),(854,990910679572979865),(859,855785096552456355),(861,13134590746069744394313),(864,1121523314298642585),(866,37783101309053563638030404),(867,4612194982366664163396),(870,37782916828106973918961705),(871,14362787940),(874,1121523315104096440),(877,828761848514101396),(878,15033876583),(882,93091900251240875556249641),(883,16644882614),(885,136903493427353),(886,4612172440176251281428),(887,62266801009150950936789145),(888,37783101282013821784203305),(891,1153058409308397769),(892,118761551593629),(893,5192891137763953291644848659751063),(894,9150449850652828827709),(895,123153691844717),(899,126458870505583),(902,1153058408100200601),(903,8264897996493420929049),(905,959366237774971033),(908,9187347842952517140628),(909,4612172439626495467540),(911,11363487116369903132708),(912,1153054010657857726),(913,106115154485414),(916,113262516822174),(917,810731503931039785),(918,77380144799411771899830473),(919,77380144799411770624581785),(920,77379554359467530467483801),(921,8781695141206379839646),(924,4543784675576920742942819179995156),(932,4612194980714980483113),(997,8264704357102069915689),(1017,1121523315842416752),(1064,972895730301067417),(1065,61662338058802992224895112),(1066,8560262141533687939208),(1067,14462598659850004201478),(1068,1582191371073917402547305542893572),(1069,123159531028549),(1070,1040455223880638665),(1072,14020088508101866037301),(1074,869295345141883030),(1075,9445737374571684036767),(1077,3481957),(1078,1008905282778734613),(1079,990909029500231833),(1080,1044962120968954014),(1081,65289410719595254227607702),(1082,13355951676603929239594),(1083,1153058409308037273),(1084,1121518367436087446),(1086,1071984270166909123),(1087,136904298635417),(1089,11363757331797856657444),(1090,1121523315305275561),(1092,1121496924677259414),(1093,75264155491030419136331912),(1094,136903694753945),(1095,1121528813937238197),(1096,131405465313438),(1098,77378373754329416634458265),(1101,1121523315103834265),(1102,2924853),(1104,208922243235965),(1107,1153052361390301359),(1109,999917878961758361),(1111,123159530414173),(1113,77380144655277889508679840),(1114,136904298913942),(1115,123709488275606),(1116,878301993499820183),(1117,878306942912757911),(1118,1153058409375523017),(1120,1153058409375523029),(1123,1153058408234655928),(1124,1121523864994226360),(1126,3416445),(1127,569514685130579030681337397399),(1130,1153058409308233897),(1131,594275299009728496819824656443),(1132,1121500773102297238),(1134,13134644792563942072356),(1137,9445854488504840143029),(1138,1153058408301600949),(1139,1153058408301519029),(1140,1153058409979633880),(1141,136903694753976),(1142,136903694753975),(1145,106115154485398),(1147,1008927825452310684),(1148,3121461),(1149,1121523865061089461),(1150,41376886855392946000521438505370574997),(1152,7158165462447820128407),(1157,1085495069049020623),(1159,32644797613788317623165001),(1161,1071984270166646959),(1163,32644797613788317690273865),(1166,1121520017173307590),(1167,9445818460808339390639),(1169,136903761928278),(1172,15906611372),(1174,70126220762173494508462216),(1175,6752323574330410852500),(1183,1711436585059000412),(1184,32644834507274265884655636),(1186,4612194980716792586308),(1187,123709488029849),(1190,1040437629546848425),(1191,127006546518185),(1193,1153058407294886041),(1194,11806208973589176557600),(1200,1121499673590669476),(1204,37782916774056083151298585),(1206,732894659248564768110910160904),(1207,37783101322573159686963280),(1209,136902687924377),(1210,15436873942),(1212,1121523864994128056),(1214,4612172457770585071684),(1215,1153058408234393753),(1217,131956831862896),(1218,37783101282031965873807433),(1219,13134590746619634556996),(1220,9187446923243293974664),(1223,111225344855152482161532969),(1225,71939609662749818377199799),(1229,1121517267924459668),(1230,126455111933992),(1237,9445818460806795616425),(1239,136355549347945),(1240,999917878962151625),(1243,1153058409979224233),(1245,864779649745617045),(1246,136905372795096),(1248,37782916828106974120386619),(1251,111225344864161881848815657),(1252,1040435979876753577),(1253,37783101322573159686701104),(1254,72846562326919315621159088),(1256,9445854480807251943593),(1257,963877533245440151),(1258,37783101322570960462118960),(1259,9445854494552153727129),(1263,127558852468911),(1264,117661971939383),(1265,11584848044704527540250),(1267,9445818460807802511536),(1269,72846340826355751168843929),(1271,633893310382795284248077254808),(1274,633898146676441619514552549552),(1277,96718677547955176495046704),(1279,11363649248705535975465),(1280,1153058409375260825),(1281,819742003801809045),(1282,1153058409308422345),(1284,136905372377257),(1288,968378385838825625),(1292,999917329071923353),(1293,1121515067961434281),(1295,1117002666804420677),(1298,1603413423773352136),(1303,1153058409308299417),(1304,1153058409308414153),(1307,309512516130751096919064748052),(1311,14362312759),(1312,77380144848956864553558189),(1313,130304208838818),(1315,121508921319589),(1319,1121523315708190921),(1320,1121527164602867913),(1321,11363487116369768685587),(1322,67704458093376858415865897),(1323,990910129817329860),(1325,1116998264529788969),(1328,77379554490087314904637600),(1329,96718234826099057001693231),(1330,111225787599531549473415248),(1331,1080967826297438376),(1333,1121523313560445097),(1338,1121528813937238199),(1340,75264118741675603815604374),(1342,1121523314298626201),(1346,136903627645081),(1347,1121500773102297254),(1350,96718677547953526690521113),(1352,1153058408100077721),(1355,15033876567),(1357,15034138806),(1358,959370087072440473),(1360,4612194980716792545321),(1361,1013430876867567764),(1362,15436873910),(1363,12544348970109601751060),(1365,1121515067961442473),(1367,4612181473217049231402),(1368,136905372786872),(1370,554651543873905479236710760468),(1371,16644964464),(1372,16643981421),(1373,1121520016770474165),(1374,1121520016703365301),(1376,1121520016569147576),(1378,127005942538415),(1379,136355549610089),(1380,1121523315305283753),(1381,136905372639433),(1383,9445746397715736690781),(1384,1121518367436087494),(1386,112163139592373),(1387,1080969476504428716),(1388,1080961228892078247),(1391,1603404624727179377),(1392,1121523313090666671),(1393,132506654679203),(1394,117660629598263),(1397,136904768495800),(1398,111228886652534833166164009),(1399,128456079582043298905727017),(1400,33234107648955476337745723800357969979),(1403,1117009269243183173),(1406,574462515688425413388788842632),(1407,1153058409308160169),(1409,15034122333),(1411,15532721522146049171497),(1418,9187451444438664585364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475971 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ba027c5270781 0x247420f83810266 0x16e4006848b0b6a 0x21fc55d84ff0462) (w 0x16e4006833b11ce 0x7d440640838046 0x7dc2be80a38ece 0x95c118819b0026)) (q (w 0x8c473858d053a 0x2b9451f85b9001a 0x40e011800d1576 0x1e7c23882ab0f4d) (w 0x1e7439f87990862 0x61c546861282ef 0x186c0ec85df0ab2 0x1a5c34c869b0cd6))) (q (q (w 0x123c106804f03d6 0x14440cc87a9097e 0x5dc3cd87a700e2 0x1e5c39f80370f5a) (w 0x1e6438886af0eba 0x2aec00980210206 0xcec26988e710fe 0x342c6829d04ae)) (q (w 0x1c604180230b72 0xbe420f819b119d 0x122c2da891d0332 0x21fc473808300e2) (w 0x342dc80231576 0x15142af839a8047 0x53a038c48b0a8e 0x122c48e83d10a9a)))) (q (q (q (w 0x34011860d00e2 0x1bec00440838b72 0x20c2a58549116a 0x8c30680710916) (w 0x1d72041c5b9001a 0x2c1c4ce407780ee 0xb0c4c1859d0d2e 0x23b40d28077058e)) (q (w 0x11bc07889ef157a 0x4c1c084a90962 0x2410082db123a 0x95c24580210a9a) (w 0x3401180710b1a 0x3e430684ff0b72 0x122c006841f0106 0x3424580831362))) (q (q (w 0x238c016812480e3 0x3e400984d304ae 0xcec2c68025140a 0x1c4010800d0b72) (w 0x1e0c0858766805b 0x281447682570bfe 0x2744009858d004a 0x342dc802d1576)) (q (w 0x238a012c0710042 0x524154402d80e2 0xec4004860b028e 0x152c2a484c30a02) (w 0x8c2d680250a7e 0x16e4006858d0676 0xa8c1dd814e80ef 0x942ab85110a9a))))) (q (q (q (q (w 0x163419d80230b5a 0x20e03b85b9001a 0x7a404a85790c81 0x182c0ce815f02b6) (w 0x52430482d9024a 0x2425484b1028e 0x141c2ae855f0ac2 0x1dc04185470a8a)) (q (w 0x16e42d6833b0026 0x1c40118021001a 0x340164077804a 0x1a22016c0770b72) (w 0x8cc0f481c10a2e 0x12d40b1832d081a 0x1a643358675096e 0xaf457240838d2e))) (q (q (w 0x1d72041c0830b3a 0x3c63cb87a90a62 0x25425483af080d 0x20c07840f980b6) (w 0x239c03885828107 0x40e2dc8077001a 0x164041821b159d 0x206a041c49f01f2)) (q (w 0xb6c1b9847115e2 0x10b4181410b91ae 0x4c57881a90146 0x235c08580f115ca) (w 0x40c04182db0026 0x87c24782db0a5e 0x66c2a585490026 0x134c12b829d005a)))) (q (q (q (w 0x21fc473833b0b1a 0x1c401280771576 0x16e401080230a6a 0x29841d8400d801a) (w 0x1b1a010c48b083a 0xd0c206402388e2 0x1e1a012ca031172 0x1c60d9802d801a)) (q (w 0x1de24184850bad 0x932041c00d104d 0x137c18d81df15b2 0x28e177828b029a) (w 0x29d2078c5031259 0x34383410389f2 0x125a092c4ff0217 0x16d432f824f00de))) (q (q (w 0xa3417785bb0896 0x2c2037c00d11da 0x23dc4b040b1824a 0x18842ed86f902c6) (w 0x42e0858082824b 0xa7c22d810109c5 0x215c09e80848203 0xdac2ea85d30c02)) (q (w 0x263c546808582d6 0x18142ec85df00c2 0x1a5c34c869b0cd6 0x2a8449f83370672) (w 0x53e01b8279041a 0x18425a8085131d 0x1a6433586050bb2 0x21601b82790d2e)))))) (q (q (q (q (q (w 0x11d4042804f015d 0x134c0a7847108ee 0x1bd436187270442 0x14043b588211026) (w 0x2c0c42d8aa0815f 0x1f3c057874d0202 0x20ac3b587e31042 0x140402185390a76)) (q (w 0x2be08582db0162 0x20843e787490f0d 0x209c057882b0ed6 0x34412810b0a02) (w 0x57e2298aba815f 0xb7c1b0800f002d 0x1e8432880090b6a 0x16d417782f105e6))) (q (q (w 0x5e00680d90b76 0x420b5c27303b5 0x15f43d088f3017a 0xa6406c800d0822) (w 0x250404687188023 0x105c3fa885b032a 0x444028441071a 0x5c0b587870aee)) (q (w 0x3428084d31042 0x5ac3c340118026 0x109c2bb80179042 0x20c0098011001a) (w 0x109c47540118a6a 0x289433785dd07f6 0xa9458187f510b6 0x2c4008874d0dd6)))) (q (q (q (w 0x2bc006810b05b6 0x42c280800d0ed6 0x2be006882a8023 0x3441240118022) (w 0x2ec09540118022 0x2ee14c8aea8163 0x1daa095c3f70931 0xa9c04187870f96)) (q (w 0x34415800d053e 0x25b20bbc00d0f9e 0x10320c0c3750c3e 0x29444cd80c98192) (w 0x42c008853510fa 0x27ec41541878882 0xb8c121862f0c76 0x1f3c3b587a1041a))) (q (q (w 0x9240c385e70316 0x340418257016e 0x21f400984cb02f6 0x2de08580110a6a) (w 0x230405b85a310f1 0x128451240b78022 0x2dc00681770216 0x1a642ca882a82ef)) (q (w 0xb6c0bb818790d6 0x5de00680b71606 0x20a0c3cb03030d 0x5dc16d818715be) (w 0x293a0bbc00d016e 0x61c0bb8a2507ee 0x2dc085853505b6 0x61c51240b7801a))))) (q (q (q (q (w 0x294405b88c905b6 0x42c0088535088e 0x2de00880b70b1e 0x1cf20bbc01115d6) (w 0x18c00b874f0de2 0xc4c4158013063a 0xa8c14c82570106 0x5dc15280110362)) (q (w 0x5e006810b016e 0x2dc00b85bb1181 0x18e54d80178022 0x14a205bc011069a) (w 0x5ec0c041778526 0x13d426484cb0692 0x1d343b5803704f2 0x13c009418182ee))) (q (q (w 0x1d240a78477010a 0x1b0c39383f31042 0x147c409874d0dea 0x6041ec876b09ea) (w 0x1d3429d85390862 0x20ac41288050f9e 0x5dc07080170106 0x2dc29a80110216)) (q (w 0x216c36240858fc6 0x2c0c41588250fea 0x5c042863f0106 0xe3c03e406380c6) (w 0x1a5c3358ade810b 0x65c01788d9092a 0x132c489873306a6 0x4441580830992)))) (q (q (q (w 0xbe08580630a6a 0x16ac34c8aef07a9 0x1b542c588a10226 0x131c0b482db048a) (w 0xbd417b800906ae 0x14d43608041005e 0xbec031810b0022 0x1dac54b882b0106)) (q (w 0x1fd407a874c805f 0x344517878704ce 0xd3440980130dee 0x1f3c3b585bb0176) (w 0x5c0858011005e 0x29aa017c82b00c6 0x4454b80b7871e 0x4601780630216))) (q (q (w 0x3400880171009 0x108409a80248023 0x29e200bc44115a2 0x196408f402581da) (w 0x18e052840c805f 0x6439a800d0e4d 0x233400281d4814b 0x34600c881c8177)) (q (w 0x6142da85450ddd 0x2162076c28b05de 0x22aa07ac7030da2 0x1894247410b8892) (w 0x47e19684088227 0x26dc0df815b02f1 0x171410b85070066 0x2ac1f640338546))))))) (q (q (q (q (q (q (w 0x2b454e86ad081a 0x4c40a940ab854e 0x4c622d8a191312 0x3b4247814d0051) (w 0x45a0a7c2810936 0x54e056871302ea 0x1704177857f05d1 0x5d6180800882b7)) (q (w 0x12ba0bcc1910b65 0x240a480fb076e 0x2c0fc82170a8a 0x14241f589ab091e) (w 0x862e0802081f7 0x12a20c0c3e70011 0x247a0c3c3e713ce 0x64381418b89f6))) (q (q (w 0x66600686f4832b 0x28420cdc4930e41 0x6520cec28b05de 0x113418a41958332) (w 0x21720ccc50306b2 0x219c258419f8916 0x5460a68150834b 0x17040a681130e5d)) (q (w 0x4de09b88aa8227 0x34a0d4c5bf0c49 0x34e4448a8705ee 0x17a20d5c4fb0949) (w 0x2942e941ad814a 0x6ce05285ec8363 0x17ba023c0a5008d 0x17ca0ebc195014a)))) (q (q (q (w 0x215a0efc0a5032a 0x17320f5c195014a 0x65400041f5832a 0x7de0ca85d08003) (w 0x760ca80a50039 0x7fe0ca80a508d1 0x21e0ca80a5010d 0x68e0ca80a50345)) (q (w 0x14e052819500a5 0x80605281950665 0x80e05281950cc9 0x1de0ca80a500ed) (w 0x2052c0a501e9 0x6b207ac1b30122 0x7d40d6419583be 0x1dd42cd87aa8367))) (q (q (w 0xbbc2da41f584d2 0x73c32142078b7e 0x142ca41cf818e 0x1e3412f87a6842b) (w 0xbd4165421b9082 0x1dac27a8826843f 0x19420542218fc6 0x8ce47e8a78844b)) (q (w 0x7160e281c30405 0x14a211bc00d1025 0x8cc4cd4239854e 0x227421d42338bb6) (w 0x1444500423b8dca 0x8dc068423f92a6 0x14fc0c5803881a3 0xf7c1c9403989f6))))) (q (q (q (q (w 0x7740de42458682 0x2fc07e41bb8376 0x215419f81bb0312 0xfc147824500b6) (w 0xd5c1f2839080b7 0xa6c0548328817f 0x23408f40a9807e 0x47e179889481fb)) (q (w 0x934127854d0cc5 0xa341a6869f0142 0x16a4129418992a6 0x87401e80f301c2) (w 0x277c0c88885016e 0x38628085b70522 0x3ce04b809f0365 0x10220dec2bd0025))) (q (q (w 0x14dc06e41dd8712 0x212442088451076 0x876533831a81bb 0xecc4fa81af0431) (w 0x14fc558890b0996 0x6be2db800d09f2 0x244c10c835d01d5 0x16dc006853f02ba)) (q (w 0x340c440eb869a 0x1be03782ef0b76 0x60c2d3818f0081 0x16dc0068ad101d2) (w 0x115c55540e986b2 0x1404187888a8307 0xcac48041898546 0xe540e181b2831f)))) (q (q (q (w 0x261441042198732 0xfcc18988af0fc6 0x208442d8944848b 0x92623887e307e6) (w 0x139c43085270cb9 0xfcc3c3882110b6 0x119a125c7cf0fc6 0x2ac40d788e9053e)) (q (w 0x8dc12488270b6e 0x11c1b1424d87e6 0x26c295852d0c92 0xdc13c89170cae) (w 0x25fc3a6831303fa 0x1b0c2db8a090ed6 0x209c26c83f310b6 0x9243f188210c9a))) (q (q (w 0x9344118237115e 0x2a92023c7cf07e6 0x6bc22789d7016a 0x13943b5409b8b6e) (w 0x208c27c8a0110ee 0x16dc3e782cd0c9a 0x1e1c12588270136 0x8da04dc3f3008e)) (q (w 0xc4c43683f30e72 0x1f3c02387870136 0xcc387404787e6 0xce01e874d0fc6) (w 0x11c0198245104d 0x22bc12389168067 0x1f8c55888211046 0x1e1c14c83f30626)))))) (q (q (q (q (q (w 0x209a019c0470066 0xce11b80330492 0xcc227888d008d 0x8bc55888228137) (w 0xcc15287e3046e 0x208404d8805008e 0x177458183fa8067 0x216c0198a250cde)) (q (w 0xce04d83f30c7e 0x11e32881030f41 0xdfc01c80b71535 0x11c2db88e902ba) (w 0x20142fc80330a0a 0x2ad2023c03309aa 0x1dac0cc829d10da 0x95c34c85d9138e))) (q (q (w 0x25e42ca87cf0022 0x149c0198a310b76 0x22bc54d8047104e 0x5f204dc82107e6) (w 0x1dac3a487cf051a 0x26c47d80b70f0e 0x208402388270066 0x23405b86da8137)) (q (w 0x165434b865507fa 0x1e842138287017a 0x112c49184630afa 0xfcc45780330136) (w 0x11c41388210a4e 0x2d44b48786816b 0x26c49184630e9a 0x149c01983f3115e)))) (q (q (q (w 0x26e02388271042 0x19ac1ed8a1b0ed5 0x4a05ac44b0f0e 0x2d434b859d0586) (w 0x149c01987870c9a 0x248a05ac047104e 0xcc05a88fb0af2 0x208c36e83f3115e)) (q (w 0x1b7204dc8210136 0x208441188af016a 0xfcc019809b09fe 0x26c27f85f0816b) (w 0x8fc01740b78066 0xa1c2dd88f30e46 0x83438389d4805f 0x1e8401787cf037a))) (q (q (w 0x13fc3b580b5016e 0x208404d84d30a16 0x11c413803307e6 0x16ec34f806e805f) (w 0xd642db80148067 0x5627f8a310896 0x12d2017c00d005d 0x1be19c804789de)) (q (w 0x241f38489024d 0x51c06180fe8137 0x2424489ee816b 0x30e00687ce816f) (w 0x2207fc5071379 0x53a02dc05b13d6 0x17dc3c540d581aa 0x2a44077829f0ede))))) (q (q (q (q (w 0x20b401787f90e1a 0x52c394885281df 0xb4c56a88b3025e 0x40e1f383e90b92) (w 0x1e82093c5070471 0xcbc25a412f801a 0x16ec37b414b83ee 0x57601780ae829f)) (q (w 0x5f609780190f55 0x15e02b843d0231 0xc82015c1590055 0x142402d4119842e) (w 0x2a4437405b88b2 0x141e040a988b2 0xfac2de803882b3 0xfac22289ee8073))) (q (q (w 0x46e08d838c837b 0x8a20ebc1d70cc1 0xd54004410f821e 0x31c249826283ef) (w 0x6ca0fec3dd043e 0x1f0a0d9c399072a 0xd43b5422f8026 0x1f3c4108787104a)) (q (w 0x1b343e74035904e 0x8de3c388210ed6 0x4ba11fc4411629 0x15f409742458af6) (w 0xd0c1938016848f 0x5e220823f081a 0x8ca11fc02f0fe9 0x110420585db004a)))) (q (q (q (w 0x1dac33d8820804b 0x34105832d1046 0x3ba105c0130186 0x94237857b0b6e) (w 0x30c105812f0552 0x343c38111015e 0x941438244804b 0x1fd400688230222)) (q (w 0x96057802f001a 0x25d2061c04f015d 0x13c06640ef801a 0x163c02188210a0a) (w 0x2ec3c3829f0202 0x116c3e78013119a 0x343a6802f0fea 0x68452381dc8177))) (q (q (w 0x40405685750086 0x4060bb845b001a 0x141406686ff046d 0x1932088c4d3001a) (w 0x40408880430262 0x1fd425f8aa502ee 0x343a680af005e 0x286406381f08087)) (q (w 0x15e435b880500c6 0x68c25982e109e2 0x1b0c3c380a702ce 0x34454882a708b6) (w 0x156446e86910c62 0xcbc196823909a6 0x13c34b866b130e 0x226c41180130f9e)))))))) (q (q (q (q (q (q (q (w 0x25cc3f188210a4e 0x2ac006802f0fea 0x1fd422d8127019a 0x343a680af005e) (w 0x29f408080d680c7 0x4c35087f2814f 0x1dac01787f508b6 0x20452a80cc8157)) (q (w 0x9b4055812f0526 0x18e441180a70f0e 0x18c3b580bb0086 0x4c057802f0fea) (w 0x10e006874d0f9e 0x2a5c14880e115fd 0x20142fc800d100a 0x3a42f84063801a))) (q (q (w 0x1c6c04680170bca 0x10c06c88270a4e 0xa4409782571042 0x1fd4009829d0f0e) (w 0x3fc031800d005e 0x18c01787f50882 0x492040c0af001a 0x19ac25a88dd065a)) (q (w 0x15ec2cb812f0d2e 0x141c41182db104e 0x23240c18ac909a6 0xbc15e87f50882) (w 0x3643e78013015e 0x3441080630086 0x442b240638102 0x2064138013104a)))) (q (q (q (w 0x29e44480d3031d 0x2ae006815d0fe9 0x1e1c4ff816d034d 0x15f40978821014e) (w 0x10c06c87cf0026 0x209c40280630ed6 0x3bc36a87e31562 0x2082053c00d0156)) (q (w 0x186446680130186 0xdc053817b12da 0x1b5441382210fc6 0x1dac13c80ef1562) (w 0x10c00687cf00c6 0x20405740a78156 0x231c26985b70103 0x1dac05580a71192))) (q (q (w 0x29e00687cf00c6 0xaa407784f901d5 0x29c031804301b2 0x2bc01787f51596) (w 0xa1c54d40bb801a 0x2ee00680a70176 0x2ec56581af0049 0x18c057802f0fea)) (q (w 0x8840404025801a 0x1043b587cf002a 0x9402180d900c6 0xa1c0068aa5001a) (w 0x4401a4015814e 0x18c00a8025001a 0x20842678824802b 0x209c3b580130f0e))))) (q (q (q (q (w 0x343e78063004a 0x3400a8a9a804b 0x560538025050e 0x1452012c2dd02fd) (w 0x5201ac517038a 0x54208867d11d6 0x10e00a814f08ae 0x10c3f18027048d)) (q (w 0x5ac3f24027802a 0x1fac3bf8013015e 0x1fa437587450aee 0x110447582a30ec6) (w 0x10e00a80270fbe 0x4bc02188e9059d 0x1f7c22088ed0b76 0x3d2013c027002a))) (q (q (w 0xb141cc8395038e 0x19e443a82bf0456 0x199c33886730c5a 0x1dbc41b816d069e) (w 0x20e441687510f16 0x15ec00880130d92 0x1bdc475801184ae 0x1bac2bb85bb13a2)) (q (w 0x23b4097803101a2 0x9e0138457002a 0x22f4057802f13c1 0x342017c0150b76) (w 0x112c472850b0022 0x141400a84ff0b76 0x112c4758027005e 0x4600a8a85002a)))) (q (q (q (w 0x4401784ff060d 0x112c0194011804e 0xa3457588ed09fe 0x440978953002a) (w 0x1f72008c0150b76 0x46013801102ba 0x11042bd88ed025d 0x3bc00687f51046)) (q (w 0x1e1a013c15d002a 0x95c04680130e36 0x23b44758017000a 0x54220800d0dd6) (w 0x5e057801106ce 0x5400688ed152d 0xb2017c017100e 0xbc00980af0de2))) (q (q (w 0xb4006876a805b 0xbe229876a805b 0xbc0578a550f0d 0xb6009802d08a6) (w 0x1d32017c21d063d 0x1e1c3b582730dd6 0x95c560802d002a 0xb60418015005a)) (q (w 0x220c367816d0275 0x4c0ea86970c4e 0x4bc13d8257002e 0x5427c8a75000a) (w 0x158c01680af004e 0x5427c8a75025e 0xfd400b8027005a 0x2bc11f8027002a)))))) (q (q (q (q (q (w 0x284118400d801a 0x26dc447804902be 0x441b3805f0b8a 0x3414c8ab10156) (w 0x15dc00a4013802a 0x5e055800d0882 0x2b844e9812d005d 0x1942dd88f305de)) (q (w 0x5414c80bd06fa 0x9c01280170026 0x2352009c00d0156 0x4bc05e80130312) (w 0x441b3803d0afa 0x5c4028027004a 0x5400680ab02be 0x42408281b2801b))) (q (q (w 0x3436887c31082 0xed402d847e8023 0x12c42548393023a 0xfac22f848f016a) (w 0x4e01f8509051e 0x66c00ac5470011 0x340f94017878e 0x21045578832804b)) (q (w 0x20ca013c00d1092 0x340e5402d921e 0x1fb401687fe805f 0x1ee2016c00d101e) (w 0x3437340318782 0x10e06482248067 0x10a024c00d04e1 0x3426b404380ca)))) (q (q (q (w 0x17e006850e80b7 0x1432031c00d1065 0x3441d4065801a 0x20e00687568103) (w 0x1ffa050c00d0f21 0x3440740a7801a 0x2be00687ec8157 0x211205ac00d1091)) (q (w 0x343d540bb801a 0x30e0068840817b 0x1b42064c00d0fb1 0x3441440cd801a) (w 0x35e006877481a7 0x74a06cc00d14b5 0x3421540e1801a 0x3ae006843481d3))) (q (q (w 0xe2a077c00d0971 0x3437e40f5801a 0x4060068ab881ff 0x287a088c00d156d) (w 0x3457b411d801a 0x49e00683ca824b 0x1a2096c00d0871 0x341d24069801a)) (q (w 0x4c6006842e825f 0x1ea09dc00d158d 0x34052407b801a 0x53e00681ce814b) (w 0x26ba06ec00d01b9 0x340fa415d801a 0x5b600685e282bf 0x942006c00d0435))))) (q (q (q (q (w 0x4a0bbc0c7051e 0x4e28489eb0b7a 0xbf4107818d02ed 0x6ec56b89c882ef) (w 0xfc281819101e2 0x5ee00c80d681e3 0x42a0bfc0190199 0x14244f5410b891a)) (q (w 0x5c614181708307 0x3ea06ac5bd01a9 0x16fc07640fb8b7e 0x216281808481db) (w 0x2ca05fc4fb017d 0x170405140b381aa 0x6e00d80f28147 0x2c2001c4430005))) (q (q (w 0x7c10040b1890a 0x1ae035807e803f 0x48a03fc5bd0739 0x4f405840f38912) (w 0x1fe222807e8163 0xbf2044c2810111 0x26c40044123841e 0x13209ec445041e)) (q (w 0x13ec0264189832e 0x15fc06f831e809b 0x2ea06fc289042e 0x920c7c0c30a3e) (w 0x1cc4c94005800a 0x46a039c21f0a92 0x81c14085bf01aa 0x4e406b40d5833a)))) (q (q (q (w 0x46e05080f501b2 0x29209cc2730105 0x53c50c419d838e 0x69e12e80828343) (w 0x6e20083250035 0x15602c805508fd 0x5202cc27502f5 0x16fc10b86a70d0a)) (q (w 0x84c0f38730802b 0x3142268872835f 0x29404981ac818b 0x282049c0cd03be) (w 0x2960be8277034e 0x142402581e5037d 0x32c299403f807e 0xedc2e481af029a))) (q (q (w 0x382025c2170642 0x14bc12b804b0892 0x34c0b6815f014a 0x9040fd404b8032) (w 0x15640b3832f0346 0x3403084b500f2 0x139c06880cd02fa 0x75434b866b015e)) (q (w 0x8bc05a80bb0a4e 0x6403180190142 0x340cc80e0801b 0x3601980a502be) (w 0xca03cc1450189 0x16fc08f801509fa 0x3410b804b014a 0xf2006c15f02da))))))) (q (q (q (q (q (q (w 0x560da81b70a12 0xd400882bb0561 0x30c0808515019a 0x86428b404b845e) (w 0x29608080cd0a2a 0x3160ae808500b5 0x1072065c28f01e1 0x75c24340f186f2)) (q (w 0x5161728a62823f 0x278a0afc3ab015d 0xb040874107820e 0x5b600c80c2821f) (w 0x36404180cb01ad 0x3d6064826f01ea 0x364041817701ad 0x48a0bbc0c904de))) (q (q (w 0x149434e417d8306 0x5bc164871e8307 0x69e22688508333 0x69c03c886503ed) (w 0xbb418f4079818e 0x6ac03440c78292 0x16142ce41a781d2 0x8bc238809d0586)) (q (w 0x2d405380830202 0x34403881a70032 0x78449484a8834f 0x62c2b78567091e) (w 0x14fc27d845f07d6 0xe9c00d418b8b7a 0xda404f80970366 0xfec0b3816f06da)))) (q (q (q (w 0x195425d84b50802 0x167434b86990cd6 0x8bc05781250586 0x62c23881010186) (w 0x18c05080a701a2 0x69c00c80cd016a 0x25e0ba80168037 0xfe10b82a1007d)) (q (w 0xcc04fc9470091 0x8ba0bac09d0106 0x5d406880b5146e 0x27e04f808282eb) (w 0x8bc1618067013a 0x3440808175001a 0x6c05380a1016a 0xfc0fc40678032))) (q (q (w 0x224410789b0807f 0xa240638015031a 0x2e10b800b0b92 0x5611488f90b39) (w 0x2d434a82c3045d 0x5f401940c78202 0x5404e80490106 0x34423880fb01fe)) (q (w 0x28408080b5014e 0xb44a38032813b 0x31c06b809d00d2 0x2d406884710202) (w 0x20405380a100c6 0x6e033801b0032 0x1adc494818704c1 0x3a40058a4303ca))))) (q (q (q (q (w 0x142401f81f9042e 0x3412b8067084e 0x20a005c5c90036 0x2c06b82730226) (w 0x6c12b80190142 0x35c00980828017 0x2c06480d904de 0x6c00680190142)) (q (w 0x53401481228017 0x10a405581770b92 0x3400580af00d2 0x29c033801b04ae) (w 0x46a005c0190142 0x6406940138a7e 0x49a005c00b0037 0x1b1c25b802980a6))) (q (q (w 0x165434b866b0142 0x149c05380d108e2 0x18c05a800b0176 0x64005807b0032) (w 0x2184092865c805b 0x149c05080c901ea 0x18c05a800b0176 0x5ac041403f8032)) (q (w 0x253411780d70146 0x2d401f82ef0186 0x6405d80a100c6 0xfe016800d0016) (w 0x4ec0c885cf01e9 0x284005803f02ba 0x34c016800d0032 0xa446e402d8032)))) (q (q (q (w 0x1b1c2ca86970cd6 0x11c404085270142 0x2ec05a80a701a2 0x4b41a884f68053) (w 0x109c177807901ee 0x53c17e8154807f 0xfc064826f0106 0x88c06b8049154e)) (q (w 0x19ac32a88dd07b6 0x1b1c2ca81250d2e 0x11c403180810a4e 0x95c05a80a701a2) (w 0xb402d8029001a 0x6403180a10176 0x844004400b8016 0x10426680bf139a))) (q (q (w 0x13ec22881510b96 0xfac52080948053 0xb62e484fb0052 0x126201fc06d10e1) (w 0x5240d240538916 0x79c0f0856f099a 0xfac014802d012a 0x602014c45109f6)) (q (w 0x50c10b856f0b3e 0x52016c4fd0a7e 0x101c206846f011a 0x19e0c080b6802b) (w 0x20c0578a530295 0x1b6066845508a2 0x35c01484ef015d 0x15140ad40298b92)))))) (q (q (q (q (q (w 0x1e62de82ef01be 0xa606b80290475 0x27606b803902bd 0x5c17782f500cd) (w 0xcc21e894705ae 0xa200bc5bd0092 0x30c2de80b5005a 0x3cc01f83c68053)) (q (w 0x5e407088b7087a 0x5c29f84fd15c6 0x5c01480c9013a 0x2840318101045e) (w 0xa6005801b0032 0xfac24684450961 0x123a016c1490b92 0x3b4145814d0352))) (q (q (w 0x19e085809a807f 0x1a420e802d03ed 0x122c0c28067084e 0xd5413085fa805b) (w 0x16409c406786a2 0x3403c803f02f6 0xfe00d80710052 0x64064826f013d)) (q (w 0x34038801b007e 0x6400940598052 0x1cac09c80a08027 0x16401f801280f3) (w 0x8242ca40138052 0x19c20e402988e2 0x3f425e403f888a 0x7340b78095045a)))) (q (q (q (w 0x240a088a680b3 0x10f4079841d0792 0x24a004c5c10916 0xc9c2fd40678732) (w 0x76c00a841d01ae 0x2ec0058063087a 0x122c0618013031e 0x8bc161803305de)) (q (w 0x2d405080490036 0x130400440158032 0x24c4a780e08127 0x2c03181db01ae) (w 0x8bc06180130176 0x2d405080150036 0x8144e540158032 0x18c293805b09be))) (q (q (w 0x30c29b85c105de 0x8bc16180bb0102 0x54006801b0026 0x24e00c80b50142) (w 0x6c024848b007d 0x64049807901ae 0xd6a01fc015001a 0x26e245843d05ae)) (q (w 0x15e457e80ab031a 0x1adc01f8065007a 0xbbc049807901ae 0x3412b80130016) (w 0x64040801b002a 0x35c0518078807f 0x3400d803f129e 0x560098019002a))))) (q (q (q (q (w 0x24404c86750149 0x49c29b81c70d32 0x63c06180dd01d6 0x122c1178a190106) (w 0x3fc03880d10036 0x4c05d80b5002a 0x20a01fc0190102 0x36413780d70342)) (q (w 0x640648071007e 0xcc024800b002a 0x5741b8813a807f 0x432038c03f0026) (w 0x149c0058071087a 0x18c43086970cd6 0x4c05d80a1016a 0x1c600a80190192))) (q (q (w 0x14e4087839f0329 0x3344ea83050ab6 0x176434b86270a4e 0x18c406881070d32) (w 0x1a6c2ef81450d22 0x4c05d80a110c2 0x2d400a80ff0192 0xe5c03340798032)) (q (w 0x17645328679073e 0x2d443086990cea 0x32400980bb0142 0x16c2033c0150032) (w 0x7a40e085190022 0x7ac0368409012a 0x1e410280670a72 0x6c00580c30a5e)))) (q (q (q (w 0x23434c86750c4e 0x19ac29384b5065a 0x34408382d90d2e 0x8bc0a286910c62) (w 0x18c430869b0bbe 0x32400980bb0142 0x6405a801501fe 0x89c0b7816702c6)) (q (w 0x1a5c07f86270452 0x28405a806310c2 0x6406480130176 0x14d40b44011802a) (w 0x8bc11a82c5006a 0x4ec06580c30106 0x23403880ab0022 0x1a6431386750452))) (q (q (w 0x1d2443080d70d2e 0xfc00d80630a4e 0x3fc06480a1019a 0x4c05d80b5002a) (w 0x90a008c01901a2 0x185403a802b01b6 0xfc25f801f0c22 0x18bc33586ed0e92)) (q (w 0x18c408382e30332 0x43c07f81450d22 0x189c34d85df12aa 0x42405088610d2e) (w 0x32400880bd0372 0x2ec0318527002a 0x6406880b50026 0x4ec26080e0803f))))))))) (q (q (q (q (q (q (q (w 0x35c005803f003e 0x4c05d80630e92 0x4400a80c90142 0x641178019016a) (w 0x3bc17089c88023 0x15640b3832f0346 0x18c402c84b7096a 0x1a4422a866b0c4e)) (q (w 0x149c43080d30d2e 0x34400580630276 0x2d407f80cd045e 0x3d405782570176) (w 0x32413780830026 0x36406b800d007e 0x6400a80a10022 0x33c0cd88908017))) (q (q (w 0xbbc39188f301aa 0x45a006c00b0b7e 0x2b42ba826b03c6 0x51c04b40118016) (w 0x1cb402880551252 0xbe424585bd07d6 0xb5a009c5bd0916 0x2a00ac1bd088a)) (q (w 0x24bc1be401f83fa 0x1c8c479800b015a 0x2a8c4dd80f08057 0x122c45b80cf14ae) (w 0x1124010403f88a2 0x39c2764021829a 0x23cc1038ac5026a 0x146005853f0502)))) (q (q (q (w 0x132018c0310f9d 0x13600581910506 0xbbc391806b0241 0x1cc1e340558502) (w 0x170402a40598a7e 0x19e4a780558016 0x2a001c0030015 0xa5c005402b8056)) (q (w 0x1b6142800a80d7 0x2a038c2830015 0xb540054073852a 0x1e6056800a80eb) (w 0x2a048c2810015 0x23cc00540939166 0x26636d800a812f 0x2a03ec07d0015))) (q (q (w 0x8f4005409d8182 0x2860c9800a813f 0x2a051c9010015 0x22400540a58166) (w 0x2b62ba800a8113 0x2a059c1710015 0x1c8c00540b582a6 0x2a6054800a816f)) (q (w 0x2a042c0850015 0x10c00540bb8206 0x2fe06a800a8087 0x2a02ec05d0015) (w 0xb8403e400b818a 0x2bc03489168183 0x5ca062c019014e 0x270401240c7827e))))) (q (q (q (q (w 0x9416880c68197 0x1240068032818f 0x11b41568518801b 0xacc047819c819b) (w 0xe641018105022a 0x23e0bf8019019a 0x31200bc0170035 0x11c40198947002a)) (q (w 0x3440318017014e 0x16f424580810202 0x9400c800d0036 0x942388386801b) (w 0x360068048802b 0x5e00683170055 0x1ac00b800301c1 0x110c43e80428007))) (q (q (w 0x5e457180a901c2 0xc006853f09fa 0x6242698060802f 0x2b4036809902c6) (w 0x64012807900c6 0x2bc19680468057 0xac070808b013a 0x1a5c335801701ae)) (q (w 0xc031800d0062 0x9400c81010186 0x107423c861c8007 0x1154245805d013a) (w 0xc0c5801101c2 0x274c0514003801a 0x2dc0488135032e 0x29410380bf012e)))) (q (q (q (w 0x34a00bc00d0a7e 0xc600c800d00b2 0x7bc237820308d9 0x4fc0468035081e) (w 0x5fc13c80e501c6 0x11ac1728076806b 0x400e8477018e 0xcb40d180350172)) (q (w 0x12dc25a855902ca 0x4c401b84ef0696 0xe413c81d9015e 0x2c400d817901ae) (w 0x186c32386750bfa 0x1a4434d866b0c0a 0x340ac86970d32 0x404061808300c6))) (q (q (w 0xc00b80c9045e 0x9406880310156 0x10a000c01902fe 0x10f445b83c71176) (w 0x6c2be80ab00a6 0x2f4006853f0006 0x3a00bc0190002 0x2ac45b83c70266)) (q (w 0x2f400b801b0afa 0x34001853f0002 0xc5c06b40018032 0x4053800d00de) (w 0x64335800500c6 0x2bc27d80508007 0x342ca86970006 0x405380d108e2)))))) (q (q (q (q (q (w 0xe0128019000a 0x3402680390035 0x10a44be40038006 0x2bc09280310156) (w 0x34423880050006 0x9400c8001014e 0x4016801a8007 0x2ec266856e801f)) (q (w 0x464049803d0292 0x3427e8073042e 0x11c06b40178b92 0x1a5c2ce82b5002e) (w 0x21ac00280af0caa 0x6ac09283fb0cae 0x344238800d0036 0x18c0078001014e))) (q (q (w 0xc07080250032 0x12d42698870801f 0xf1c33582f9026e 0x165c05586970916) (w 0x2bc09282bd0852 0x16f40c58101045e 0x34213812f0a7e 0xc0318001014e)) (q (w 0x6400d800f0192 0x4c03f400d804a 0x19541fd80e1023a 0x8bc15e85970d2e) (w 0x32400d800d0202 0x3442388003001e 0x9400c8001014e 0x52001c1110003)))) (q (q (q (w 0x344053812500d2 0x6402d80630186 0x111427b400d8002 0x25c06780a10036) (w 0x22418c400f8066 0x42e0809105de 0x15c07c80750066 0x122c010800d087a)) (q (w 0x6400780d30b82 0x27a006c0490002 0xbdc003400f85ea 0x1240078071027a) (w 0x14dc06140078036 0x8bc23785310027 0x340648081007e 0x7c031852700b6))) (q (q (w 0x6400380d70036 0x5600080250006 0xcb42ec8aed0725 0x11c42ca86c70d32) (w 0x11140208015014e 0x16c00680c9003e 0x17c06880630a4e 0xc00380d70036)) (q (w 0x1240008019004a 0x2cc04d8048800f 0x1c03280b5007a 0x3e000800f0036) (w 0x18c05381250045 0x5600c80250006 0x32411780130a25 0x5400780d70a4e))))) (q (q (q (q (w 0x20403180d1000e 0xc00c800d00b6 0x1e0198001004a 0x19c05e8009005d) (w 0x3600380010032 0x19c006805301c1 0x400c800701a6 0x21409580e0801b)) (q (w 0x34a007c15d0276 0x4e003801900a6 0xfe40cb81c902c1 0x68c0dc80bd05ae) (w 0x18404a8163039a 0x10c335840702ae 0x1a5c1968337065e 0x107402780cb06be))) (q (q (w 0x34c21e848b045e 0x6400380af00c6 0x3440bf8005004a 0x11200bc00302da) (w 0x20c1cf8279151a 0x17642ef802b131e 0x1a5c34c869b0cd6 0x35c02780cb041a)) (q (w 0x4c0708085045e 0x32429c806306ce 0xc0128005001a 0x6e003816d0032) (w 0x41409f808f0561 0x7ac15e81b108ee 0x140b685390a76 0xc0bf802501a2)))) (q (q (q (w 0x35c06082ae803b 0x2c400e81d90386 0xcdc33a86310bfa 0x32c34c86910d36) (w 0x8bc041804f057a 0x2ac07080d30022 0x18c00d80af002e 0x64003800d0192)) (q (w 0x9400280d102da 0x1c29a800f0006 0x67c069400d8002 0x1a5c33586bb015e) (w 0x29c0318471042a 0xc00c8007001a 0x3e068802502da 0x104c242808703d5))) (q (q (w 0x60c0b281a30052 0x384042822f01ae 0x18419a800f0156 0x14ec29c85230d8e) (w 0x19ac35d80af0d36 0x18c23882150d2e 0x3440bf800d014e 0x640b68005004a)) (q (w 0x6403d8003000e 0x4a4043400d8002 0x71c01d811f0c9e 0x104411781ff077a) (w 0xe7c34d869106ce 0x7b4363833512de 0x185c0e8867510ea 0x18400686990bb2))))))) (q (q (q (w 0x11c410a86970cd6 0x640318013014e 0xc002816d02fe 0x6403d802501a2) (w 0x5c064400f8002 0x4ec00a80d30012 0x3440038001001e 0x15406940098032)) (q (w 0x400c8007010a 0x382007c00901c2 0x32428980d7010a 0x24006822f001e) (w 0xc0128019000e 0x2c070400f800a 0x2e0008009001e 0x18c405882e10095))) (q (q (w 0x1f40e181c70cea 0x9c34c86910d36 0xaf4027808301ae 0x19c06480110a26) (w 0x34c055800d00c6 0x2c09d80150012 0x5b400c80d1045e 0xc0128005000e)) (w 0x480e10002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h58 h59 h64 h114 h125 h127
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475971 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4121 u126 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1156 71),(R (R Z2142 u41 41) u58 58),Z3417⟩,⟨(R u71 (R u70 Z345 70) 71),Z1402,Z2382,Z3859⟩,⟨Z579,(R Z1611 u64 64),Z2682,Z3972⟩,⟨Z905,Z1831,(R u59 Z3062 59),Z4052⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4140 u48 48) u114 114),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1269,(R (R Z2220 u105 105) u123 123),Z3515⟩,⟨Z446,Z1418,Z2469,Z3898⟩,⟨(R u70 Z677 70),Z1639,Z2758,Z3995⟩,⟨Z973,(R u6 Z1921 6),(R u127 (R u125 Z3239 125) 127),(R Z4069 u48 48)⟩⟩,⟨⟨⟨Z188,(R Z4159 u117 117),Z188,Z188⟩,(R u59 Z1329 59),Z2252,Z3620⟩,⟨Z504,Z1487,Z2626,(R Z3922 u109 109)⟩,⟨(R Z761 u48 48),Z1730,Z2838,(R Z4018 u93 93)⟩,⟨Z1004,(R u7 Z1978 7),(R u127 Z3300 127),(R Z4086 u93 93)⟩⟩,⟨⟨(R u71 Z302 71),Z1380,Z2268,Z3754⟩,⟨Z548,Z1534,Z2654,Z3950⟩,⟨(R (R Z840 u89 89) u113 113),Z1789,Z2892,Z4035⟩,⟨(R u70 Z1099 70),Z2039,Z3341,(R Z4104 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1172,(R Z2165 u105 105),Z3437⟩,⟨(R u65 Z396 65),Z1406,Z2413,Z3863⟩,⟨Z599,Z1616,Z2692,Z3980⟩,⟨Z926,Z1841,(R (R Z3099 u122 122) u123 123),(R Z4056 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4144 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1292 u25 25) u58 58),Z2225,Z3568⟩,⟨Z459,Z1422,Z2482,Z3905⟩,⟨(R u7 Z704 7),(R u65 Z1673 65),Z2766,(R Z4000 u48 48)⟩,⟨Z978,(R u70 Z1935 70),(R u127 Z3246 127),Z4073⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4165 u126 126),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1356,Z2256,Z3656⟩,⟨Z512,Z1492,(R (R Z2641 u113 113) u123 123),Z3927⟩,⟨Z775,Z1746,(R u127 Z2849 127),Z4022⟩,⟨Z1031,(R u71 Z1994 71),Z3310,Z4091⟩⟩,⟨⟨(R u71 Z310 71),Z1384,(R (R Z2297 u41 41) u61 61),Z3776⟩,⟨Z554,Z1540,Z2660,Z3954⟩,⟨Z856,Z1807,Z2907,(R Z4039 u109 109)⟩,⟨Z1105,Z2051,Z3372,(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4130 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1198,Z2170,Z3470⟩,⟨Z424,Z1410,(R u127 Z2418 127),Z3873⟩,⟨(R u6 Z648 6),Z1626,(R Z2696 u114 114),Z3985⟩,⟨Z933,Z1850,(R Z3103 u123 123),Z4060⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4149 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1306,Z2232,Z3589⟩,⟨Z468,(R (R Z1451 u25 25) u61 61),Z2486,Z3910⟩,⟨(R u71 Z721 71),Z1698,(R (R (R Z2801 u114 114) u117 117) u126 126),Z4004⟩,⟨Z984,(R u70 Z1946 70),(R u127 (R u125 Z3253 125) 127),(R Z4078 u93 93)⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z1372 u89 89) u123 123),Z2260,Z3696⟩,⟨Z521,Z1497,(R (R Z2646 u113 113) u123 123),Z3933⟩,⟨Z787,Z1774,Z2875,Z4026⟩,⟨(R u6 Z1069 6),(R u71 Z2003 71),Z3319,(R Z4095 u114 114)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1388,Z2335,Z3783⟩,⟨Z559,(R u127 Z1569 127),Z2664,Z3960⟩,⟨Z873,Z1820,Z2911,(R Z4043 u117 117)⟩,⟨(R u7 Z1126 7),Z2061,Z3380,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z4135 u109 109) u117 117),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1210,Z2205,Z3509⟩,⟨Z433,Z1414,Z2464,Z3877⟩,⟨(R u70 Z670 70),Z1635,(R (R Z2725 u49 49) u61 61),Z3989⟩,⟨Z942,Z1869,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4065⟩⟩,⟨⟨⟨Z162,Z4154,Z162,Z162⟩,(R (R Z1318 u89 89) u122 122),Z2239,Z3615⟩,⟨Z478,Z1483,(R (R Z2565 u49 49) u58 58),Z3916⟩,⟨Z735,Z1707,Z2809,(R Z4012 u126 126)⟩,⟨Z1000,Z1958,(R u127 Z3296 127),(R (R Z4082 u48 48) u93 93)⟩⟩,⟨⟨(R u70 Z279 70),Z1376,Z2264,Z3713⟩,⟨Z527,(R (R Z1529 u93 93) u126 126),Z2650,Z3945⟩,⟨(R u1 Z795 1),Z1780,(R Z2884 u64 64),(R Z4030 u126 126)⟩,⟨Z1079,Z2023,Z3333,Z4099⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1392,Z2366,Z3827⟩,⟨Z574,(R Z1581 u93 93),Z2678,(R Z3966 u114 114)⟩,⟨(R Z896 u114 114),Z1826,(R u59 (R u57 Z3013 57) 59),Z4048⟩,⟨(R u71 Z1146 71),Z2135,Z3386,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4123 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1158,(R Z2143 u58 58),Z3433⟩,⟨Z368,Z1403,Z2393,Z3860⟩,⟨Z586,(R Z1612 u64 64),Z2683,Z3973⟩,⟨Z907,Z1832,(R (R Z3078 u58 58) u64 64),Z4053⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4141 u48 48),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1283,(R Z2221 u123 123),Z3531⟩,⟨Z450,Z1419,Z2470,Z3901⟩,⟨(R u70 Z679 70),Z1640,Z2759,Z3996⟩,⟨Z975,(R u6 Z1924 6),(R u127 (R u125 Z3240 125) 127),(R Z4070 u114 114)⟩⟩,⟨⟨⟨Z189,(R (R Z4160 u117 117) u126 126),Z189,Z189⟩,(R Z1343 u25 25),Z2253,Z3627⟩,⟨Z506,Z1488,Z2627,(R Z3923 u48 48)⟩,⟨Z768,(R Z1742 u114 114),Z2839,Z4019⟩,⟨Z1013,(R u71 Z1988 71),Z3307,(R Z4087 u93 93)⟩⟩,⟨⟨(R u71 Z303 71),Z1381,Z2269,Z3756⟩,⟨Z551,Z1535,Z2657,(R Z3951 u93 93)⟩,⟨Z845,Z1794,Z2895,Z4036⟩,⟨(R u70 Z1100 70),Z2042,Z3351,(R Z4105 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4127 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1174,(R (R Z2166 u105 105) u122 122),Z3458⟩,⟨(R (R Z417 u89 89) u105 105),Z1407,(R u127 Z2414 127),Z3864⟩,⟨(R (R (R Z630 u69 69) u93 93) u109 109),Z1619,Z2693,Z3981⟩,⟨Z928,Z1847,(R (R Z3100 u122 122) u123 123),Z4057⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4145 u48 48) u126 126),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1293 u25 25) u58 58),Z2226,Z3569⟩,⟨Z460,Z1427,Z2483,Z3906⟩,⟨Z709,(R (R Z1687 u105 105) u113 113),Z2770,(R Z4001 u114 114)⟩,⟨Z980,(R u70 Z1938 70),(R u127 Z3247 127),Z4074⟩⟩,⟨⟨(R u70 Z272 70),Z1365,Z2257,Z3658⟩,⟨Z513,Z1493,(R (R Z2642 u113 113) u123 123),Z3928⟩,⟨Z781,Z1748,(R u127 Z2850 127),(R Z4023 u109 109)⟩,⟨(R (R (R Z1054 u69 69) u93 93) u117 117),(R u71 Z1997 71),(R Z3316 u126 126),Z4092⟩⟩,⟨⟨(R u71 Z311 71),Z1385,(R (R Z2299 u41 41) u61 61),Z3778⟩,⟨Z555,Z1565,Z2661,Z3956⟩,⟨Z858,Z1810,Z2908,(R Z4040 u48 48)⟩,⟨Z1110,Z2054,Z3373,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4132 u48 48) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1200,(R u59 Z2189 59),Z3498⟩,⟨Z427,Z1411,(R u127 Z2425 127),Z3874⟩,⟨(R u6 Z650 6),Z1627,(R Z2699 u114 114),Z3986⟩,⟨Z935,Z1851,(R Z3104 u122 122),(R Z4061 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4150 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1307,Z2233,Z3591⟩,⟨Z469,(R (R Z1453 u25 25) u61 61),Z2487,(R Z3911 u93 93)⟩,⟨(R u71 Z729 71),Z1699,(R (R (R Z2804 u114 114) u117 117) u126 126),Z4008⟩,⟨Z992,(R u70 Z1947 70),(R u127 Z3257 127),(R Z4079 u93 93)⟩⟩,⟨⟨(R u70 Z276 70),(R Z1373 u123 123),Z2261,Z3708⟩,⟨Z522,Z1499,Z2647,Z3934⟩,⟨Z789,Z1775,(R Z2880 u64 64),(R Z4027 u117 117)⟩,⟨(R u6 Z1071 6),(R u71 Z2004 71),Z3320,Z4096⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1389,Z2336,Z3801⟩,⟨Z562,(R u127 Z1570 127),Z2665,(R Z3962 u109 109)⟩,⟨Z876,Z1823,(R u59 (R u57 Z3001 57) 59),Z4044⟩,⟨(R u7 Z1129 7),Z2117,Z3382,(R Z4114 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4136 u109 109),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1212,Z2214,Z3510⟩,⟨Z434,Z1415,Z2465,Z3879⟩,⟨(R u70 Z673 70),Z1636,Z2753,Z3990⟩,⟨Z945,Z1879,(R (R Z3182 u61 61) u64 64),Z4066⟩⟩,⟨⟨⟨Z163,Z4155,Z163,Z163⟩,(R (R Z1319 u89 89) u122 122),Z2243,Z3616⟩,⟨Z481,Z1484,(R (R Z2566 u49 49) u58 58),Z3918⟩,⟨Z739,Z1710,Z2810,Z4015⟩,⟨Z1001,(R u7 Z1965 7),(R u127 Z3297 127),(R (R Z4083 u93 93) u114 114)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1377,Z2265,Z3715⟩,⟨Z528,(R (R Z1530 u93 93) u126 126),Z2651,Z3946⟩,⟨(R u65 Z821 65),Z1783,(R Z2885 u64 64),Z4032⟩,⟨(R u70 Z1091 70),(R Z2033 u48 48),Z3335,(R Z4100 u126 126)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1393,Z2368,Z3829⟩,⟨Z575,Z1587,Z2679,Z3967⟩,⟨Z898,Z1828,(R u59 (R u57 Z3014 57) 59),(R Z4049 u93 93)⟩,⟨(R u71 Z1152 71),(R (R Z2138 u41 41) u58 58),Z3388,(R Z4118 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4124 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1163,Z2158,Z3434⟩,⟨(R u1 Z370 1),Z1404,Z2395,Z3861⟩,⟨Z590,(R Z1613 u64 64),Z2690,Z3974⟩,⟨Z921,Z1833,Z3096,(R Z4054 u109 109)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4142 u48 48) u117 117),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1286,(R (R Z2222 u105 105) u123 123),Z3564⟩,⟨Z451,Z1420,Z2477,Z3902⟩,⟨Z686,(R (R Z1661 u41 41) u49 49),Z2760,(R Z3998 u109 109)⟩,⟨Z976,(R u6 Z1925 6),(R u127 (R u125 Z3241 125) 127),Z4071⟩⟩,⟨⟨⟨Z190,Z4162,Z190,Z190⟩,Z1353,Z2254,Z3635⟩,⟨Z507,Z1490,Z2630,(R Z3924 u48 48)⟩,⟨Z771,(R Z1744 u114 114),(R u127 Z2840 127),Z4020⟩,⟨Z1019,(R u71 Z1991 71),Z3308,(R (R Z4088 u93 93) u126 126)⟩⟩,⟨⟨(R u71 Z308 71),Z1382,Z2270,Z3763⟩,⟨Z552,Z1536,Z2658,(R Z3952 u93 93)⟩,⟨Z849,Z1795,Z2903,Z4037⟩,⟨(R u70 Z1102 70),Z2043,Z3352,(R Z4106 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4128,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1181,(R (R Z2167 u105 105) u122 122),Z3462⟩,⟨Z421,Z1408,Z2415,Z3866⟩,⟨(R (R (R Z631 u69 69) u93 93) u109 109),Z1620,(R Z2694 u114 114),Z3982⟩,⟨Z929,Z1848,(R (R Z3101 u122 122) u123 123),(R Z4058 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4147 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1294 u25 25) u58 58),Z2227,Z3570⟩,⟨Z463,Z1442,Z2484,Z3908⟩,⟨(R u71 Z717 71),Z1693,Z2771,(R Z4002 u114 114)⟩,⟨Z981,(R u70 Z1940 70),(R u127 (R u125 Z3251 125) 127),(R Z4075 u126 126)⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1370 u89 89) u123 123),Z2258,Z3675⟩,⟨Z516,Z1494,(R (R Z2644 u113 113) u123 123),(R Z3930 u117 117)⟩,⟨Z784,Z1749,(R Z2855 u117 117),(R Z4024 u48 48)⟩,⟨Z1057,(R u71 Z2000 71),Z3317,(R Z4093 u109 109)⟩⟩,⟨⟨(R u71 Z312 71),Z1386,(R (R Z2301 u41 41) u61 61),Z3780⟩,⟨Z556,Z1566,Z2662,Z3958⟩,⟨Z860,Z1816,Z2909,(R Z4041 u114 114)⟩,⟨(R u7 Z1113 7),Z2059,Z3375,Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4133 u109 109) u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1204,(R Z2192 u41 41),Z3500⟩,⟨Z428,Z1412,(R u127 Z2427 127),Z3875⟩,⟨Z656,Z1629,(R (R Z2721 u49 49) u61 61),(R Z3987 u93 93)⟩,⟨Z937,Z1860,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4063 u93 93)⟩⟩,⟨⟨⟨Z141,(R (R Z4151 u114 114) u126 126),Z141,Z141⟩,(R Z1316 u89 89),Z2237,Z3596⟩,⟨Z472,Z1481,(R (R Z2562 u49 49) u58 58),(R Z3912 u93 93)⟩,⟨(R u71 Z730 71),Z1701,Z2806,Z4009⟩,⟨Z998,(R u70 Z1949 70),(R u127 (R Z3262 u123 123) 127),(R Z4080 u93 93)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1374 u89 89) u123 123),Z2262,Z3710⟩,⟨Z524,Z1518,Z2648,(R Z3936 u126 126)⟩,⟨Z790,Z1777,(R Z2881 u64 64),Z4028⟩,⟨(R u6 Z1074 6),Z2005,Z3321,(R Z4097 u117 117)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1390,Z2337,Z3806⟩,⟨Z563,(R u127 Z1578 127),Z2666,(R Z3963 u48 48)⟩,⟨Z882,Z1824,(R u59 (R u57 Z3002 57) 59),Z4045⟩,⟨(R u71 Z1142 71),Z2128,Z3384,(R Z4115 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4137 u109 109),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1213,(R (R Z2217 u105 105) u123 123),Z3512⟩,⟨Z437,Z1416,Z2466,Z3881⟩,⟨(R u70 Z674 70),Z1637,Z2754,Z3992⟩,⟨Z947,(R (R (R Z1903 u69 69) u109 109) u117 117),(R (R Z3183 u58 58) u61 61),Z4067⟩⟩,⟨⟨⟨Z164,(R Z4156 u126 126),Z164,Z164⟩,(R (R Z1320 u89 89) u122 122),Z2250,Z3617⟩,⟨Z484,Z1485,(R Z2567 u58 58),Z3919⟩,⟨Z745,Z1715,Z2818,Z4016⟩,⟨Z1002,(R u7 Z1967 7),(R u127 Z3298 127),(R Z4084 u93 93)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1378,Z2266,Z3716⟩,⟨Z540,(R (R Z1531 u93 93) u126 126),Z2652,Z3948⟩,⟨(R u65 Z824 65),Z1784,Z2886,Z4033⟩,⟨(R u70 Z1095 70),(R Z2035 u48 48),Z3337,Z4102⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1394,(R (R Z2379 u109 109) u126 126),Z3830⟩,⟨Z577,(R Z1609 u64 64),Z2680,Z3968⟩,⟨Z902,Z1829,(R u59 (R u57 Z3015 57) 59),Z4050⟩,⟨(R u71 Z1153 71),(R (R Z2140 u41 41) u58 58),Z3408,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4125 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1168,(R (R Z2164 u105 105) u122 122),Z3436⟩,⟨(R (R Z391 u25 25) u41 41),Z1405,(R (R Z2407 u48 48) u63 63),Z3862⟩,⟨Z596,Z1614,Z2691,(R Z3976 u126 126)⟩,⟨Z924,Z1839,Z3098,(R Z4055 u48 48)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4143 u48 48),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1291 u25 25) u58 58),Z2223,Z3566⟩,⟨Z457,Z1421,Z2479,Z3904⟩,⟨(R u7 Z688 7),(R u65 Z1670 65),Z2764,(R Z3999 u48 48)⟩,⟨Z977,Z1926,(R u127 Z3245 127),(R Z4072 u117 117)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4163 u126 126),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1354,Z2255,Z3654⟩,⟨Z510,Z1491,Z2639,(R Z3926 u114 114)⟩,⟨Z772,(R Z1745 u114 114),(R u127 Z2841 127),Z4021⟩,⟨Z1022,(R u71 Z1993 71),Z3309,Z4090⟩⟩,⟨⟨(R u71 Z309 71),Z1383,Z2271,Z3775⟩,⟨Z553,Z1537,Z2659,Z3953⟩,⟨Z854,Z1799,Z2906,Z4038⟩,⟨(R u70 Z1103 70),Z2045,Z3353,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4129,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1196,(R (R Z2168 u105 105) u122 122),Z3467⟩,⟨Z422,Z1409,(R u127 Z2416 127),Z3868⟩,⟨(R u6 Z644 6),Z1622,(R Z2695 u114 114),Z3984⟩,⟨Z931,Z1849,(R (R Z3102 u122 122) u123 123),Z4059⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4148 u114 114) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1295 u58 58),Z2231,Z3575⟩,⟨Z466,(R (R Z1450 u25 25) u61 61),Z2485,Z3909⟩,⟨(R u71 Z720 71),Z1696,(R (R (R Z2800 u114 114) u117 117) u126 126),Z4003⟩,⟨Z982,(R u70 Z1944 70),(R u127 (R u125 Z3252 125) 127),(R Z4077 u93 93)⟩⟩,⟨⟨(R u70 Z274 70),(R (R Z1371 u89 89) u123 123),Z2259,Z3690⟩,⟨Z519,Z1496,(R Z2645 u123 123),Z3932⟩,⟨Z786,Z1754,Z2859,(R Z4025 u114 114)⟩,⟨(R u6 Z1067 6),(R u71 Z2002 71),Z3318,(R Z4094 u48 48)⟩⟩,⟨⟨(R u71 Z313 71),Z1387,Z2329,Z3782⟩,⟨Z557,(R u127 Z1567 127),Z2663,Z3959⟩,⟨Z863,Z1817,Z2910,Z4042⟩,⟨(R u7 Z1120 7),Z2060,Z3376,(R Z4111 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4134 u109 109),Z35,Z35⟩,Z1207,Z2201,Z3505⟩,⟨Z431,Z1413,(R Z2430 u109 109),Z3876⟩,⟨(R u70 Z661 70),Z1634,(R (R Z2722 u49 49) u61 61),(R Z3988 u93 93)⟩,⟨Z939,Z1866,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4064⟩⟩,⟨⟨⟨Z161,(R Z4153 u117 117),Z161,Z161⟩,(R (R Z1317 u89 89) u122 122),Z2238,Z3613⟩,⟨Z474,Z1482,(R (R Z2563 u49 49) u58 58),Z3914⟩,⟨(R u71 Z732 71),Z1705,Z2807,Z4010⟩,⟨Z999,(R u70 Z1951 70),(R u127 Z3295 127),(R (R Z4081 u93 93) u109 109)⟩⟩,⟨⟨(R u70 Z278 70),Z1375,Z2263,Z3712⟩,⟨Z526,Z1519,Z2649,Z3944⟩,⟨Z792,Z1778,(R Z2883 u64 64),Z4029⟩,⟨(R u6 Z1076 6),Z2011,Z3331,Z4098⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1391,Z2339,Z3823⟩,⟨Z566,(R u127 Z1579 127),Z2667,(R Z3964 u48 48)⟩,⟨(R Z894 u114 114),Z1825,(R u59 (R u57 Z3003 57) 59),(R Z4046 u126 126)⟩,⟨(R u71 Z1144 71),Z2132,Z3385,(R Z4116 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z4138 u109 109) u126 126),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1214,(R (R Z2219 u105 105) u123 123),Z3514⟩,⟨Z440,Z1417,Z2468,Z3897⟩,⟨(R u70 Z676 70),Z1638,Z2755,Z3994⟩,⟨Z951,(R u6 Z1918 6),(R (R Z3184 u58 58) u64 64),(R Z4068 u109 109)⟩⟩,⟨⟨⟨Z187,(R Z4158 u117 117),Z187,Z187⟩,Z1322,Z2251,Z3619⟩,⟨Z503,Z1486,Z2594,Z3920⟩,⟨Z751,Z1721,(R u127 Z2837 127),Z4017⟩,⟨Z1003,(R u7 Z1968 7),(R u127 Z3299 127),(R (R Z4085 u93 93) u117 117)⟩⟩,⟨⟨(R u71 Z301 71),Z1379,Z2267,Z3733⟩,⟨Z545,(R (R Z1532 u93 93) u126 126),Z2653,Z3949⟩,⟨(R u65 Z830 65),Z1786,Z2891,(R Z4034 u93 93)⟩,⟨(R u70 Z1097 70),Z2038,Z3339,Z4103⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1395,(R (R Z2380 u109 109) u126 126),Z3854⟩,⟨Z578,(R Z1610 u64 64),Z2681,(R Z3970 u117 117)⟩,⟨Z903,Z1830,Z3052,Z4051⟩,⟨(R u71 Z1155 71),(R (R Z2141 u41 41) u58 58),Z3410,Z4120⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
