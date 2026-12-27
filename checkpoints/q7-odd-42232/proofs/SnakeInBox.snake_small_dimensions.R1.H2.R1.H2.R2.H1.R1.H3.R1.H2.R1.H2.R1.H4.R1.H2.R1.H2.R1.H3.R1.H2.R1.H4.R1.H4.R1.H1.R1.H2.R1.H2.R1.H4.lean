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
private def s2475951 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3441021) (lf 548883) (lf 548883)) (lf 89464347826477860678565896) (lf 127008023044291) (lf 59930565189677)) (node (node (lf 1433759) (lf 737287) (lf 1433759) (lf 1433759)) (lf 62126769446953) (lf 7449731143) (lf 141303956185273)) (node (node (lf 1253401) (lf 105564391079976) (lf 1253401) (lf 1253401)) (lf 66524279021593) (lf 8120901657) (lf 3326229)) (node (node (lf 2214846489) (lf 136352864600136) (lf 2214846489) (lf 2214846489)) (lf 12953575599) (lf 1603340847951945764) (lf 3457353))) (node (node (node (lf 565253) (lf 12080685108) (lf 565253) (lf 565253)) (lf 58827026571307) (lf 119311039013063) (lf 62129856929839)) (node (node (lf 1812127763) (lf 11274616849) (lf 1812127763) (lf 1812127763)) (lf 33538661720085) (lf 62127843418185) (lf 2105567)) (node (node (lf 7969822186296669536392) (lf 117659824472116) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 1117012018828214424) (lf 3178785)) (node (node (lf 1306066984232058915) (lf 14362312790) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 141300197728417) (lf 130857387475110) (lf 3408215))) (node (node (node (lf 79790579942186610048679940) (lf 1089636) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315234853) (lf 58829979639883) (lf 62129856946225)) (node (node (lf 83418980840616371454885892) (lf 737297) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228325431) (lf 120960776315028) (lf 3187075)) (node (node (lf 6241394717) (lf 12214681654) (lf 6241394717) (lf 6241394717)) (lf 68723839311931) (lf 6241820701) (lf 3309867)) (node (node (lf 99517145063587) (lf 16107044970) (lf 99517145063587) (lf 99517145063587)) (lf 42336097181763) (lf 57731139051561) (lf 3375461))) (node (node (node (lf 1679493) (lf 11274616839) (lf 1679493) (lf 1679493)) (lf 4228243495) (lf 14832738507) (lf 8892402629997261095088)) (node (node (lf 47830836387863) (lf 100065759117336) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136309) (lf 1777753) (lf 3178765)) (node (node (lf 6375612447) (lf 116561118134336) (lf 6375612447) (lf 6375612447)) (lf 105565801316508) (lf 14967038111) (lf 3244351)) (node (lf 100617059360931) (lf 954875284410613892) (lf 1117024664621465768) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (lf 128104447402149) (lf 8486466157489704943750) (lf 62129722662989)) (node (node (lf 1187857) (lf 15435874311) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 14966989007) (lf 140754200363192)) (node (node (lf 84628054252200188107210772) (lf 11275026472) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614297269) (lf 119311441764505) (lf 3277079)) (node (node (lf 4362346525) (lf 14227898452) (lf 4362346525) (lf 4362346525)) (lf 864796144030826654) (lf 1892455) (lf 3195211))) (node (node (node (lf 1613957) (lf 1089594) (lf 1613957) (lf 1613957)) (lf 58827831861283) (lf 128106595131529) (lf 61030076833839)) (node (node (lf 84672462880915) (lf 12214255633) (lf 84672462880915) (lf 84672462880915)) (lf 1387141674136010772) (lf 114912858317001) (lf 17248805055)) (node (node (lf 50029859676187) (lf 12080463924) (lf 50029859676187) (lf 50029859676187)) (lf 136901614182553) (lf 1558297154291458122) (lf 3227941)) (node (node (lf 1351717) (lf 16107044954) (lf 1351717) (lf 1351717)) (lf 9445602264933595545760) (lf 57731273498697) (lf 3359067))) (node (node (node (lf 6198790635083801870468) (lf 1089642) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686309) (lf 113813212455107) (lf 62129722499121)) (node (node (lf 117110136283283) (lf 15435874321) (lf 117110136283283) (lf 117110136283283)) (lf 105015777091735) (lf 1761367) (lf 3252619)) (node (node (lf 85837127663781805736280084) (lf 12885426234) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860077) (lf 68725718556701) (lf 3375413)) (node (node (lf 1368103) (lf 16107143280) (lf 1368103) (lf 1368103)) (lf 55530505150531) (lf 66527500509225) (lf 3506533))) (node (node (node (lf 918828892453732484) (lf 12214255623) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040468655) (lf 15906513101) (lf 991335)) (node (node (lf 100615582834835) (lf 116558433779736) (lf 100615582834835) (lf 100615582834835)) (lf 31339772715033) (lf 5973401673) (lf 3293453)) (node (node (lf 6375596055) (lf 126456722931776) (lf 6375596055) (lf 6375596055)) (lf 35738356244535) (lf 6376071201) (lf 3440961)) (node (lf 6715398561535624495238) (lf 56630151028807) (lf 61030211084331) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 1187845) (lf 1335443) (lf 1335443)) (lf 128104447385737) (lf 44535120437257) (lf 68726792429645)) (node (node (lf 663569) (lf 16107044871) (lf 663569) (lf 663569)) (lf 132504104607917) (lf 16040714439) (lf 1153058409375531192)) (node (node (lf 88520954929301) (lf 131952670539816) (lf 88520954929301) (lf 88520954929301)) (lf 101717107875993) (lf 136903762026697) (lf 3490073)) (node (node (lf 106113677910169) (lf 136353669906516) (lf 106113677910169) (lf 106113677910169)) (lf 11806208975238779502624) (lf 13208364209916567142438) (lf 3260753))) (node (node (node (lf 319495) (lf 13422862408) (lf 319495) (lf 319495)) (lf 1417261) (lf 8560262138234951729288) (lf 132507192058031)) (node (node (lf 46731190509587) (lf 12885426193) (lf 46731190509587) (lf 46731190509587)) (lf 103915996881045) (lf 1744981) (lf 16040845503)) (node (node (lf 50031738740763) (lf 12214288438) (lf 50031738740763) (lf 50031738740763)) (lf 1414164371881812010) (lf 1810525) (lf 3309863)) (node (node (lf 55528357404707) (lf 868452) (lf 55528357404707) (lf 55528357404707)) (lf 1597507) (lf 62129454243881) (lf 3318163))) (node (node (node (lf 368657) (lf 16644087928) (lf 368657) (lf 368657)) (lf 15906218149) (lf 6241787981) (lf 111225344864161882050265136)) (node (node (lf 117110136348821) (lf 16107044881) (lf 117110136348821) (lf 117110136348821)) (lf 104465954168982) (lf 122610110881943) (lf 3449251)) (node (node (lf 10805813397) (lf 737338) (lf 10805813397) (lf 10805813397)) (lf 68723839311925) (lf 1826911) (lf 3506485)) (node (lf 88858040197222780681601030) (lf 55531042054213) (lf 136904835915977) (lf 3391851))) (node (node (node (lf 647199) (lf 12885426183) (lf 647199) (lf 647199)) (lf 8781505959783715651750) (lf 8707854109071898132676) (lf 843831)) (node (node (lf 118209782161559) (lf 126454038577176) (lf 118209782161559) (lf 118209782161559)) (lf 35737953542169) (lf 5973385289) (lf 3244303)) (node (node (lf 12819112095) (lf 12885917760) (lf 12819112095) (lf 12819112095)) (lf 35738356211743) (lf 12986931216839938277408) (lf 3424579)) (node (lf 26940786663461) (lf 113812943986883) (lf 1630362445917274154) (lf 3473785)))) (node (node (node (node (lf 1089541) (lf 10201636888) (lf 1089541) (lf 1089541)) (lf 8560118005452542083208) (lf 99135754527527676485877768) (lf 15906472108)) (node (node (lf 1712273) (lf 1015815) (lf 1712273) (lf 1712273)) (lf 8855301943827497320592) (lf 5436465225) (lf 1711436585126035516)) (node (node (lf 119307280507017) (lf 12080070708) (lf 119307280507017) (lf 119307280507017)) (lf 106115288703129) (lf 1117012018962530504) (lf 3440925)) (node (node (lf 864779649745617040) (lf 126458199326806) (lf 864779649745617040) (lf 864779649745617040)) (lf 106115691389105) (lf 130857454854342) (lf 3473749))) (node (node (node (lf 1368199) (lf 14362386518) (lf 1368199) (lf 1368199)) (lf 3288703013) (lf 50033081294923) (lf 16040911023)) (node (node (lf 46732801155093) (lf 14227767313) (lf 46732801155093) (lf 46732801155093)) (lf 101167217803412) (lf 1531274456545656852) (lf 17248952513)) (node (node (lf 1946378261) (lf 117659958689846) (lf 1946378261) (lf 1946378261)) (lf 1548349) (lf 6241869853) (lf 3506473)) (node (node (lf 55528894308389) (lf 15435907174) (lf 55528894308389) (lf 55528894308389)) (lf 13356277955) (lf 62129454227529) (lf 3473761))) (node (node (node (lf 1417361) (lf 1105937) (lf 1417361) (lf 1417361)) (lf 3288719403) (lf 7315628109) (lf 132507192074417)) (node (node (lf 7822230220957885309060) (lf 1015825) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1515577) (lf 122060287959190) (lf 3383707)) (node (node (lf 14832345237) (lf 16107044922) (lf 14832345237) (lf 14832345237)) (lf 68723570810909) (lf 6376054863) (lf 3473719)) (node (lf 127004935774371) (lf 112713432342723) (lf 136905372803241) (lf 3309935))) (node (node (node (lf 1695889) (lf 14227767303) (lf 1695889) (lf 1695889)) (lf 62126769446959) (lf 7449747535) (lf 8121032761)) (node (node (lf 118209782210711) (lf 10201563160) (lf 118209782210711) (lf 118209782210711)) (lf 66524279119897) (lf 48933972287513) (lf 3522835)) (node (node (lf 14966841503) (lf 13422592072) (lf 14966841503) (lf 14966841503)) (lf 11732412989545260630046) (lf 1585317652275527712) (lf 3342661)) (node (lf 89464347826477860678582308) (lf 127007486189767) (lf 62129722712141) (lf 3219847))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473789) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824421) (lf 127008023109831) (lf 68726792478797)) (node (node (lf 1695903) (lf 1106010) (lf 1695903) (lf 1695903)) (lf 91880723694654925561987088) (lf 7449862223) (lf 141303956054201)) (node (node (lf 18143619768341) (lf 109962437656616) (lf 18143619768341) (lf 18143619768341)) (lf 106115288719541) (lf 66526426767385) (lf 3162391)) (node (node (lf 4362346527) (lf 13422788680) (lf 4362346527) (lf 4362346527)) (lf 12953575583) (lf 1603338648727093284) (lf 3490121))) (node (node (node (lf 1122437) (lf 12214255621) (lf 1122437) (lf 1122437)) (lf 58826892337187) (lf 128107132035271) (lf 62129856897103)) (node (node (lf 1234000593027235859) (lf 11275477032) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1387141674337476644) (lf 7583965261) (lf 2105535)) (node (node (lf 7969822190145161576584) (lf 12080332852) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288604825) (lf 52233044189259) (lf 3211553)) (node (node (lf 11208532131) (lf 819290) (lf 11208532131) (lf 11208532131)) (lf 141300197630113) (lf 1908841) (lf 3424599))) (node (node (node (lf 79791760533807327459983364) (lf 15435874309) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315365933) (lf 58829979607107) (lf 62129856913489)) (node (node (lf 99516071190675) (lf 1187930) (lf 99516071190675) (lf 99516071190675)) (lf 34638307581975) (lf 118761551593620) (lf 3195139)) (node (node (lf 4093878293) (lf 131953610063926) (lf 4093878293) (lf 4093878293)) (lf 33539064504365) (lf 8389369933) (lf 3178801)) (node (node (lf 99517413531813) (lf 16643981418) (lf 99517413531813) (lf 99517413531813)) (lf 46734143692867) (lf 66528037642313) (lf 3391845))) (node (node (node (lf 1417373) (lf 11275395112) (lf 1417373) (lf 1417373)) (lf 7449600047) (lf 15906480331) (lf 9445818464107209818288)) (node (node (lf 47832447000599) (lf 10201022488) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558569) (lf 5973401685) (lf 3195149)) (node (node (lf 2080595991) (lf 117660629778496) (lf 2080595991) (lf 2080595991)) (lf 105565801250972) (lf 122609909481630) (lf 3309887)) (node (lf 127005338427555) (lf 1630279) (lf 1080992019110232232) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 1105925) (lf 1204359) (lf 1204359)) (lf 101716705222823) (lf 1646665) (lf 62129722662957)) (node (node (lf 139273) (lf 15436144742) (lf 139273) (lf 139273)) (lf 132504104607919) (lf 16040730831) (lf 140754200232120)) (node (node (lf 84628054252196339615170568) (lf 11275108392) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288719529) (lf 136903762043081) (lf 3375385)) (node (node (lf 4362346521) (lf 126458065109076) (lf 4362346521) (lf 4362346521)) (lf 1581121) (lf 7449944167) (lf 3342667))) (node (node (node (lf 1105927) (lf 12885426181) (lf 1105927) (lf 1105927)) (lf 10994520702001000833058) (lf 8560262142083443769540) (lf 13503521126143398363182)) (node (node (lf 1220629) (lf 12215001142) (lf 1220629) (lf 1220629)) (lf 11363464596172608667668) (lf 132505178595529) (lf 1958111)) (node (node (lf 32437539397651) (lf 131953475846196) (lf 32437539397651) (lf 32437539397651)) (lf 7084382990303170461848) (lf 1558297154291458074) (lf 3162407)) (node (node (lf 24741763391523) (lf 16643981402) (lf 24741763391523) (lf 24741763391523)) (lf 9445602264933595480224) (lf 57731273498665) (lf 3391835))) (node (node (node (lf 7379382255801213173892) (lf 16107044869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12685025453) (lf 5436448843) (lf 62129454063665)) (node (node (lf 99516339658901) (lf 15436226662) (lf 99516339658901) (lf 99516339658901)) (lf 101717107859607) (lf 6376054807) (lf 3260675)) (node (node (lf 10805813403) (lf 13422362682) (lf 10805813403) (lf 10805813403)) (lf 68723570860061) (lf 14832795852) (lf 3391797)) (node (node (lf 56627600613411) (lf 16644014200) (lf 56627600613411) (lf 56627600613411)) (lf 55531042021443) (lf 136905372803303) (lf 3539301))) (node (node (node (lf 253969) (lf 12214919222) (lf 253969) (lf 253969)) (lf 12819226791) (lf 14832738501) (lf 991319)) (node (node (lf 118207768879251) (lf 117657945423896) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136297) (lf 8120901719) (lf 3326221)) (node (node (lf 6375858207) (lf 12885770304) (lf 6375858207) (lf 6375858207)) (lf 35738356244527) (lf 6376005665) (lf 3473729)) (node (lf 8486285992611741450374) (lf 56630687899719) (lf 61030076604459) (lf 3408249)))) (node (node (node (node (lf 1597587) (lf 1089553) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 57729796874249) (lf 68726792429613)) (node (node (lf 1187977) (lf 16107233392) (lf 1187977) (lf 1187977)) (lf 132504104607913) (lf 16040845519) (lf 208915598770268)) (node (node (lf 101715094462613) (lf 136350717116456) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297257) (lf 119311307448473) (lf 3522841)) (node (node (lf 106113677893785) (lf 14228095060) (lf 106113677893785) (lf 106113677893785)) (lf 11806208975238511067168) (lf 131407277777095) (lf 3375445))) (node (node (node (lf 581639) (lf 14227767301) (lf 581639) (lf 581639)) (lf 3288703019) (lf 8560262142083443769480) (lf 16175194319)) (node (node (lf 46732801122323) (lf 12886089792) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163456660) (lf 1531274456747122756) (lf 140753462083774)) (node (node (lf 50031738707987) (lf 105565330604086) (lf 50031738707987) (lf 50031738707987)) (lf 1414164371881811994) (lf 6241869909) (lf 3408169)) (node (node (lf 55528894275619) (lf 16107044964) (lf 55528894275619) (lf 55528894275619)) (lf 4765294659) (lf 66527500754985) (lf 3375457))) (node (node (node (lf 630801) (lf 1015813) (lf 630801) (lf 630801)) (lf 15906349229) (lf 7315529805) (lf 13577312605488510795824)) (node (node (lf 6641530511650192507012) (lf 16107315312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101167352037526) (lf 119311441649815) (lf 3482023)) (node (node (lf 12684894365) (lf 819258) (lf 12684894365) (lf 12684894365)) (lf 68723839311917) (lf 6376087639) (lf 3522869)) (node (lf 88859811120685952419553286) (lf 55531042086981) (lf 136904835915945) (lf 3441003))) (node (node (node (lf 9961593105864873607174) (lf 12886007872) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 1695823) (lf 712759)) (node (node (lf 100615985488019) (lf 10201415704) (lf 100615985488019) (lf 100615985488019)) (lf 66524816023605) (lf 8120901717) (lf 3260687)) (node (node (lf 14966595743) (lf 116561655005256) (lf 14966595743) (lf 14966595743)) (lf 34638576148527) (lf 1585318752055656480) (lf 3457347)) (node (lf 31339370061861) (lf 118210990497987) (lf 1941613) (lf 3506553)))) (node (node (node (node (lf 73733) (lf 11274616837) (lf 73733) (lf 73733)) (lf 8560118009301034123400) (lf 99135754527527676485861384) (lf 1957999)) (node (node (lf 1204243) (lf 1106044) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 62127843434569) (lf 1711436585126035516)) (node (node (lf 6789122479188201341064) (lf 105565196386356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184565) (lf 977398781112287384) (lf 3490077)) (node (node (lf 864779649611399312) (lf 14362165334) (lf 864779649611399312) (lf 864779649611399312)) (lf 141300197744817) (lf 130857454854310) (lf 3490133))) (node (node (node (lf 1630343) (lf 737285) (lf 1630343) (lf 1630343)) (lf 4094042157) (lf 50032947060803) (lf 1080995317645164718)) (node (node (lf 46732801187861) (lf 14228267092) (lf 46732801187861) (lf 46732801187861)) (lf 103366241058964) (lf 12544200349672429617172) (lf 141303956250817)) (node (node (lf 4093878299) (lf 12214550582) (lf 4093878299) (lf 4093878299)) (lf 35738222026805) (lf 68725718605909) (lf 3522857)) (node (node (lf 55528894341157) (lf 131956831289446) (lf 55528894341157) (lf 55528894341157)) (lf 13624713411) (lf 62129454227497) (lf 3490145))) (node (node (node (lf 1679505) (lf 1187975) (lf 1679505) (lf 1679505)) (lf 4228259887) (lf 100344827939109294114947140) (lf 141303419314353)) (node (node (lf 1237015) (lf 1187964) (lf 1237015) (lf 1237015)) (lf 35737953558581) (lf 118761685827734) (lf 3178761)) (node (node (lf 14832607389) (lf 16643981370) (lf 14832607389) (lf 14832607389)) (lf 106115557138605) (lf 6376054815) (lf 3359035)) (node (lf 100617059377319) (lf 117111478853827) (lf 132506789159081) (lf 3375473))) (node (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (lf 35737416605737) (lf 6375989323) (lf 8120901689)) (node (node (lf 6715326495144419672198) (lf 98967321215016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953443865) (lf 66526426865689) (lf 3178773)) (node (node (lf 8191210140627843104918) (lf 126457259802696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691372719) (lf 57731139018789) (lf 3227975)) (node (lf 89464347790445215167578120) (lf 127008023060679) (lf 62129722712109) (lf 3375485))))) (node (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (lf 101716168335525) (lf 7896134315035445444742) (lf 68726792478765)) (node (node (lf 1695919) (lf 819207) (lf 1695919) (lf 1695919)) (lf 91882494582086001678942224) (lf 14027448523) (lf 136904835801273)) (node (node (lf 84626873552489231146975240) (lf 116559507521576) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 101717107974313) (lf 119311441764553) (lf 3211543)) (node (node (lf 35736342732825) (lf 117661971955796) (lf 35736342732825) (lf 35736342732825)) (lf 12819292335) (lf 1603340847750348836) (lf 3539273))) (node (node (node (lf 1220741) (lf 12214902838) (lf 1220741) (lf 1220741)) (lf 58827831877675) (lf 128107668906183) (lf 62129856897071)) (node (node (lf 10134659219) (lf 12080021521) (lf 10134659219) (lf 10134659219)) (lf 1387141674337476628) (lf 7583965257) (lf 17248936159)) (node (node (lf 7969822190145161560200) (lf 12080414772) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184553) (lf 51133398212635) (lf 3277089)) (node (node (lf 11476967587) (lf 15435874394) (lf 11476967587) (lf 11476967587)) (lf 7121298999747529801888) (lf 62129454243941) (lf 3473751))) (node (node (node (lf 79791760605864921497911300) (lf 15436128358) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11611234469) (lf 12175256455500821782594) (lf 62129856716849)) (node (node (lf 117108257235091) (lf 819217) (lf 117108257235091) (lf 117108257235091)) (lf 11437260579666835849238) (lf 120960574849172) (lf 3219847)) (node (node (lf 6241361941) (lf 136351656640566) (lf 6241361941) (lf 6241361941)) (lf 33539064504349) (lf 8389369885) (lf 3211569)) (node (node (lf 774711505958748292) (lf 1015914) (lf 774711505958748292) (lf 774711505958748292)) (lf 55530236715075) (lf 66528037642281) (lf 3424613))) (node (node (node (lf 1679517) (lf 12080021511) (lf 1679517) (lf 1679517)) (lf 11879702695) (lf 14027432133) (lf 9445818464106941382832)) (node (node (lf 84023517546408279781031942) (lf 105563317338136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737953558553) (lf 48934106603593) (lf 3244301)) (node (node (lf 4228112411) (lf 12885639232) (lf 4228112411) (lf 4228112411)) (lf 103915929829532) (lf 6376104025) (lf 3350935)) (node (lf 127005875298467) (lf 56629748359235) (lf 1117024664621220008) (lf 3506545)))) (node (node (node (node (lf 1335431) (lf 1089543) (lf 1335431) (lf 1335431)) (lf 128104984289447) (lf 44535120453701) (lf 68727060930637)) (node (node (lf 270353) (lf 868359) (lf 270353) (lf 270353)) (lf 106114751766697) (lf 13893198023) (lf 136904768684216)) (node (node (lf 84628054252200188107210760) (lf 126455112319016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288719513) (lf 119311441666201) (lf 3408153)) (node (node (lf 87045020344130017658339344) (lf 14227947604) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11806208975238779568176) (lf 7449927751) (lf 3457357))) (node (node (node (lf 73735) (lf 12885991488) (lf 73735) (lf 73735)) (lf 96218878664867) (lf 7969930299079227113608) (lf 16175194343)) (node (node (lf 29138736029715) (lf 475153) (lf 29138736029715) (lf 29138736029715)) (lf 103916265447589) (lf 941365585509941392) (lf 1958079)) (node (node (lf 50031738724379) (lf 136351522422836) (lf 50031738724379) (lf 50031738724379)) (lf 9150449853405299277976) (lf 12765570287955624935450) (lf 3211559)) (node (node (lf 29139809902627) (lf 1015898) (lf 29139809902627) (lf 29139809902627)) (lf 9445602264933327044768) (lf 66528037642343) (lf 3440987))) (node (node (node (lf 7379454313395251101828) (lf 16107217008) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906250925) (lf 5167996997) (lf 13577312605488510992464)) (node (node (lf 117108525703317) (lf 868369) (lf 117108525703317) (lf 117108525703317)) (lf 105015642742935) (lf 12617996333166656798742) (lf 3326211)) (node (node (lf 10537361557) (lf 14227767354) (lf 10537361557) (lf 10537361557)) (lf 35738221977645) (lf 14832795804) (lf 3424565)) (node (lf 56628003282983) (lf 46734412161093) (lf 132506789404873) (lf 3424615))) (node (node (node (lf 385041) (lf 475143) (lf 385041) (lf 385041)) (lf 16040452263) (lf 15906480325) (lf 991287)) (node (node (lf 100615985504407) (lf 10201284632) (lf 100615985504407) (lf 100615985504407)) (lf 66524279136281) (lf 5973401625) (lf 3162383)) (node (node (lf 86441664369572614550798358) (lf 131954281152576) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356244511) (lf 6241787937) (lf 3522881)) (node (lf 8486322024707295297670) (lf 98530627489893313900199942) (lf 1630363545496281162) (lf 3424633)))) (node (node (node (node (lf 1597603) (lf 1187973) (lf 1597603) (lf 1597603)) (lf 8560118009301034123428) (lf 99135754527527676485877828) (lf 16108069068)) (node (node (lf 1319057) (lf 16643981319) (lf 1319057) (lf 1319057)) (lf 7084346957107568115856) (lf 8781650092566125297862) (lf 208915598770236)) (node (node (lf 119307280507029) (lf 11275305000) (lf 119307280507029) (lf 119307280507029)) (lf 136901614297241) (lf 136903762026649) (lf 3162395)) (node (node (lf 725166411895472272) (lf 14362034262) (lf 725166411895472272) (lf 725166411895472272)) (lf 11806208974138999439392) (lf 128108608413863) (lf 3391829))) (node (node (node (lf 1122439) (lf 14228168788) (lf 1122439) (lf 1122439)) (lf 3020251173) (lf 8560262142083443753096) (lf 16175194287)) (node (node (lf 29139004497941) (lf 13422362641) (lf 29139004497941) (lf 29139004497941)) (lf 103366442524836) (lf 1531274456747122708) (lf 17249018097)) (node (node (lf 10404224882845128286226) (lf 109963377180726) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1414163272302936090) (lf 6241869901) (lf 3424553)) (node (node (lf 29140078370853) (lf 16643981412) (lf 29140078370853) (lf 29140078370853)) (lf 5033730115) (lf 57731273269289) (lf 3408225))) (node (node (node (lf 9887797121271134814212) (lf 1089660) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8707709976289488486564) (lf 6241755205) (lf 13577312605488242360368)) (node (node (lf 7822122132367603810436) (lf 16643981329) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 855785096552431766) (lf 122609976533143) (lf 3514795)) (node (node (lf 14832378013) (lf 15435874362) (lf 14832378013) (lf 14832378013)) (lf 68723839311901) (lf 6376087631) (lf 3359031)) (node (lf 96218610196643) (lf 97926090784102505085681668) (lf 128108608430249) (lf 3457387))) (node (node (node (lf 1302673) (lf 13422362631) (lf 1302673) (lf 1302673)) (lf 35737416622121) (lf 5436465227) (lf 2039929)) (node (node (lf 118208171532435) (lf 131951596797976) (lf 118208171532435) (lf 118208171532435)) (lf 31339638497305) (lf 5973385241) (lf 3293455)) (node (node (lf 12819095703) (lf 117661166649416) (lf 12819095703) (lf 12819095703)) (lf 34638576148511) (lf 1585318752055590944) (lf 3178821)) (node (lf 26940786647049) (lf 127007083520195) (lf 62129722712165) (lf 3539321)))) (node (node (node (node (lf 172037) (lf 11275378728) (lf 172037) (lf 172037)) (lf 8560118009301034107016) (lf 128106595147973) (lf 62129856929895)) (node (node (lf 1543675923) (lf 10200743953) (lf 1543675923) (lf 1543675923)) (lf 33538930286629) (lf 7583965263) (lf 1711436585126035516)) (node (node (lf 7969714099905612644488) (lf 109963242962996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973658265) (lf 1117012018962530456) (lf 3522845)) (node (node (lf 1335331) (lf 131955757547606) (lf 1335331) (lf 1335331)) (lf 106115557171377) (lf 127558852591782) (lf 3539285))) (node (node (node (lf 1122313) (lf 1089626) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 58829979623499) (lf 1974385)) (node (node (lf 83417800140907063963435012) (lf 14362001425) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846777897163456660) (lf 119311307415701) (lf 141303889133760)) (node (node (lf 2214830101) (lf 12214632502) (lf 2214830101) (lf 2214830101)) (lf 35738222026797) (lf 6241820749) (lf 3162411)) (node (node (lf 88253503491431971867082756) (lf 136354877866086) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 111063963566275) (lf 66527500738633) (lf 3514795))) (node (node (node (lf 1286277) (lf 10200743943) (lf 1286277) (lf 1286277)) (lf 7449485359) (lf 14027432139) (lf 9445818464107210014928)) (node (node (lf 30238247673875) (lf 92369177608216) (lf 30238247673875) (lf 30238247673875)) (lf 31339772813353) (lf 999917878962077846) (lf 3211529)) (node (node (lf 1302559) (lf 1015866) (lf 1302559) (lf 1302559)) (lf 106115557138589) (lf 52232909938719) (lf 3391803)) (node (lf 127005338443943) (lf 117111747289283) (lf 136904835670185) (lf 3408241))) (node (node (node (lf 1433735) (lf 14362001415) (lf 1433735) (lf 1433735)) (lf 62125695672361) (lf 7449731147) (lf 1693419987324829752)) (node (node (lf 7895918115861830975622) (lf 100066832859176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524816023593) (lf 8120901705) (lf 3227925)) (node (node (lf 1318945) (lf 13422641224) (lf 1318945) (lf 1318945)) (lf 106115691372703) (lf 59930162274341) (lf 3408201)) (node (lf 89464347826474012186542088) (lf 118211393151171) (lf 68726792478821) (lf 3391869))))) (node (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (lf 92919941079177) (lf 8486430125394151096454) (lf 68727060930661)) (node (node (lf 927837191354318982) (lf 1106020) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783081) (lf 14027448519) (lf 140754200363224)) (node (node (lf 84628054144109948558278664) (lf 117659019165736) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 101717107974297) (lf 136903762043093) (lf 3227927)) (node (node (lf 2214830105) (lf 14227816532) (lf 2214830105) (lf 2214830105)) (lf 12819292319) (lf 13134568226422339960868) (lf 3162443))) (node (node (node (lf 1351813) (lf 475141) (lf 1351813) (lf 1351813)) (lf 58827831894059) (lf 128106595147913) (lf 61030076833871)) (node (node (lf 10403094675) (lf 12080783412) (lf 10403094675) (lf 10403094675)) (lf 1387139475112755220) (lf 101553901283135817486237712) (lf 17248936127)) (node (node (lf 1269787) (lf 126455917625396) (lf 1269787) (lf 1269787)) (lf 136902151184537) (lf 52232909840411) (lf 3506467)) (node (node (lf 93469629776035) (lf 868442) (lf 93469629776035) (lf 93469629776035)) (lf 9445602264933595545776) (lf 66527500755045) (lf 3539287))) (node (node (node (lf 110512261243017) (lf 868357) (lf 110512261243017) (lf 110512261243017)) (lf 12684992683) (lf 12175328513094859710530) (lf 62129722695761)) (node (node (lf 99516339626131) (lf 1187940) (lf 99516339626131) (lf 99516339626131)) (lf 105015777091751) (lf 990910679573102740) (lf 3227907)) (node (node (lf 6241624093) (lf 12214829110) (lf 6241624093) (lf 6241624093)) (lf 68723570860085) (lf 68725718556749) (lf 3309873)) (node (node (lf 810742502000967812) (lf 136355548954736) (lf 810742502000967812) (lf 810742502000967812)) (lf 46734412128323) (lf 62129453998121) (lf 3457381))) (node (node (node (lf 1679533) (lf 12080701492) (lf 1679533) (lf 1679533)) (lf 12819243183) (lf 14832771277) (lf 9445818463007429755056)) (node (node (lf 87421443301523) (lf 109961363914776) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023607) (lf 48934106603545) (lf 3260685)) (node (node (lf 4228112407) (lf 12885721152) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 6376071249) (lf 3408193)) (node (lf 127005875364007) (lf 47834058006599) (lf 61030211084363) (lf 3539313)))) (node (node (node (node (lf 1597575) (lf 1106053) (lf 1597575) (lf 1597575)) (lf 128105521160359) (lf 48933703852101) (lf 68727060930605)) (node (node (lf 401425) (lf 1106026) (lf 401425) (lf 401425)) (lf 132503030833321) (lf 14966972615) (lf 1153058409375531192)) (node (node (lf 84628054252200188107194376) (lf 11275157544) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136902151184567) (lf 136903762043033) (lf 3424537)) (node (node (lf 106113677910173) (lf 131955623329876) (lf 106113677910173) (lf 106113677910173)) (lf 11806208975238779568160) (lf 61029808136231) (lf 3178833))) (node (node (node (lf 188423) (lf 13422362629) (lf 188423) (lf 188423)) (lf 11678351531) (lf 8560226109437932765320) (lf 132507192058063)) (node (node (lf 46730922074131) (lf 1187898) (lf 46730922074131) (lf 46730922074131)) (lf 103916265447573) (lf 1080978823360118928) (lf 1827007)) (node (node (lf 50029859659795) (lf 12080611380) (lf 50029859659795) (lf 50029859659795)) (lf 33539064422427) (lf 1558296054712582170) (lf 3227943)) (node (node (lf 55528088969251) (lf 15435874404) (lf 55528088969251) (lf 55528088969251)) (lf 9445602263833815416992) (lf 62129454243913) (lf 3473755))) (node (node (node (lf 237585) (lf 16643981317) (lf 237585) (lf 237585)) (lf 12684992677) (lf 5436448837) (lf 13577312605488510992432)) (node (node (lf 117110136316053) (lf 1187946) (lf 117110136316053) (lf 117110136316053)) (lf 104465954168998) (lf 122610110881991) (lf 3416479)) (node (node (lf 12684861595) (lf 14362001466) (lf 12684861595) (lf 12684861595)) (lf 35738221977629) (lf 14832730268) (lf 3473717)) (node (lf 56628540153895) (lf 55530505183301) (lf 132506789404841) (lf 3359083))) (node (node (node (lf 647185) (lf 1105978) (lf 647185) (lf 647185)) (lf 16040583343) (lf 15906611405) (lf 843863)) (node (node (lf 118208171548823) (lf 10201366552) (lf 118208171548823) (lf 118208171548823)) (lf 35737953542185) (lf 48934106505241) (lf 3211535)) (node (node (lf 10805829783) (lf 136352327729216) (lf 10805829783) (lf 10805829783)) (lf 35738356211759) (lf 1585318752055656528) (lf 3547567)) (node (lf 1384489) (lf 98531217821735768159698950) (lf 1630363545496281130) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 10200743941) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 99135754527523827993837576) (lf 16108069036)) (node (node (lf 1450129) (lf 16644104312) (lf 1450129) (lf 1450129)) (lf 8855234388183685070992) (lf 1712209) (lf 208915598639164)) (node (node (lf 101715094462601) (lf 100067638165556) (lf 101715094462601) (lf 101715094462601)) (lf 106115288703145) (lf 136903761928345) (lf 3277083)) (node (node (lf 864779649745649808) (lf 14362116182) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115691421881) (lf 131407143297191) (lf 3424597))) (node (node (node (lf 1237127) (lf 14362001413) (lf 1237127) (lf 1237127)) (lf 7315234859) (lf 1663051) (lf 16040911055)) (node (node (lf 46731190542357) (lf 13422960712) (lf 46731190542357) (lf 46731190542357)) (lf 103366442524820) (lf 1531272257522401300) (lf 17249018049)) (node (node (lf 10604478619) (lf 116560447045686) (lf 10604478619) (lf 10604478619)) (lf 1414164371814563866) (lf 8389369947) (lf 3457321)) (node (node (lf 55528357437477) (lf 1015908) (lf 55528357437477) (lf 55528357437477)) (lf 1450199766641705027) (lf 66528037642341) (lf 3440993))) (node (node (node (lf 1286289) (lf 1187847) (lf 1286289) (lf 1286289)) (lf 1433647) (lf 7315497029) (lf 13577312604388730732592)) (node (node (lf 7822230220957683957892) (lf 16644186232) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465886920854) (lf 122060287959238) (lf 3547567)) (node (node (lf 12684861589) (lf 868410) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 6376087583) (lf 3424567)) (node (lf 100616656707747) (lf 97926681079912863791333380) (lf 136905372803273) (lf 3285391))) (node (node (node (lf 1433745) (lf 13422878792) (lf 1433745) (lf 1433745)) (lf 62125695688745) (lf 6376005711) (lf 8121032793)) (node (node (lf 118209782145171) (lf 136349643374616) (lf 118209782145171) (lf 118209782145171)) (lf 66524279119913) (lf 66526426865737) (lf 3473683)) (node (node (lf 14966579351) (lf 13422510152) (lf 14966579351) (lf 14966579351)) (lf 11732417495893667069982) (lf 1585318751787155488) (lf 3227973)) (node (lf 57727649128457) (lf 118211393167559) (lf 68727060930667) (lf 3187075)))) (node (node (node (node (lf 303109) (lf 12080021509) (lf 303109) (lf 303109)) (lf 1400875) (lf 110514274869385) (lf 62129856929871)) (node (node (lf 1812111379) (lf 10201735192) (lf 1812111379) (lf 1812111379)) (lf 31339638464533) (lf 5436448841) (lf 2105583)) (node (node (lf 7969822190145161576596) (lf 116560312827956) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280873) (lf 1117012018962432152) (lf 3408159)) (node (node (lf 2885984291) (lf 136353804124246) (lf 2885984291) (lf 2885984291)) (lf 141300197728441) (lf 1071984270166769830) (lf 3359063))) (node (node (node (lf 40134926082057) (lf 819205) (lf 40134926082057) (lf 40134926082057)) (lf 4094009381) (lf 50033081278531) (lf 62129856946257)) (node (node (lf 83418980732527781374738436) (lf 14362484822) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1499191) (lf 120960776315076) (lf 3162371)) (node (node (lf 4093911069) (lf 126456051843126) (lf 4093911069) (lf 4093911069)) (lf 35738222026781) (lf 8389369941) (lf 3195179)) (node (node (lf 88255274378863047984037892) (lf 15436054630) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1613893) (lf 66527500738601) (lf 3539297))) (node (node (node (lf 1417349) (lf 10201653272) (lf 1417349) (lf 1417349)) (lf 7449468971) (lf 13758980293) (lf 9445818464107210014896)) (node (node (lf 47830433718291) (lf 98966247473176) (lf 47830433718291) (lf 47830433718291)) (lf 31339772813337) (lf 122060220711062) (lf 3227913)) (node (node (lf 2214846491) (lf 109964048269376) (lf 2214846491) (lf 2214846491)) (lf 105565801316524) (lf 14967038159) (lf 3522875)) (node (lf 127005875314855) (lf 918844288368394372) (lf 1117024664621465800) (lf 3441009))) (node (node (node (lf 1695879) (lf 14362402902) (lf 1695879) (lf 1695879)) (lf 62126769446957) (lf 6375989319) (lf 141303956185305)) (node (node (lf 7896026205551422750854) (lf 11274764328) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524816023577) (lf 5973286937) (lf 3277077)) (node (node (lf 35736342749209) (lf 131954818023496) (lf 35736342749209) (lf 35736342749209)) (lf 12953575607) (lf 1603340847951945796) (lf 3424585)) (node (lf 89464347826477860678582280) (lf 127007486173379) (lf 59930565189709) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27364c884e3133d 0x273427984eb1309 0x169c2db89ba939b 0x26bc2d689b2939f) (w 0x16944e345ad939e 0x273e2d689b5137a 0x274617082e71235 0x274e27584fd12e9)) (q (w 0x130a4eac2f31265 0x3c426d49d7819e 0x276e368880093b3 0x1bbc03949dd8d26) (w 0x1b0c3fc86ee93bf 0x135a4f0c00300e6 0xd4434a49e387f6 0x1d524f3c60713cb))) (q (q (w 0x1fdc37047559012 0xc4f4c0550d7e 0x1afe35f800293d7 0x154362c6c50dc5) (w 0x69a377c6ef0dc7 0x6ec4f449ed8352 0x1b4c3e349e98006 0x9be137808693df)) (q (w 0x1fec3e7c8090f9d 0x27ce2fe85ec93e3 0x27d60ec85d30b39 0x21a4fbc5f50bdd) (w 0x9ba4fcc6390922 0x1fdc3ba426f8922 0x96411549fb8f0e 0x27fe28384d893fb)))) (q (q (q (w 0x160a500c35b00d1 0xd1c1514a0387a2 0x281e2e8859c940b 0x136a504c30905a5) (w 0x160c41f4a0b8a0a 0x1dea506c021003e 0x283e378877b8fd2 0x1a22508c3fb0b39)) (q (w 0x285618d8a138d76 0x1e0a50bc7f10cf9 0x286639c87838daa 0x1a2a505c3fb1415) (w 0x741534a1b861e 0x1b643ad4a1d803e 0x1d6e50e881e8db3 0x1cba50fc30f0d11))) (q (q (w 0x14dc34b472f8fd2 0x288e4f7874e9443 0x1e52512c31f0d19 0x28a63be8a278ffe) (w 0x1e6c515c7bd0ea1 0x1f8c3cc4a2d854e 0x28c625b8a2f8f8e 0xb4a519c6d50f35)) (q (w 0x1b5c3a94a35860a 0xc2c1bf82d48ea7 0x28e618182d0946f 0x1a2251dc50b0d0d) (w 0x141c3434a3d8636 0x29061bf82d0947f 0x2902521c1df05a5 0x141c3454a45861e))))) (q (q (q (q (w 0x2926283868c948f 0x292e36787fd0d2d 0x1fac526c7ff0ff9 0x294618582d4949f) (w 0x1a22529c53f0975 0x295e2e98a55864a 0x1a5a39bc6d30e6d 0xc241684a598682)) (q (w 0x297614983ac94b7 0x297e30385a50b01 0x1da2530c5dd1449 0x1c52531c7ed0fde) (w 0x1b443f647158fee 0x299e2eb868694cb 0x1fcc534c7bd0e21 0x29b63ff87c294d7))) (q (q (w 0x1d2a537c31b148d 0xc6c345474b8ffe 0x29ce3a5876694e3 0x1a1a53ac3090d15) (w 0x1adc3454a778b96 0x201253dc30f14f3 0x29f63cd86970daa 0x21a53fc6d10f6d)) (q (w 0x77c51a4a8184d6 0x2a161a38a209507 0x28e2543c3fb0b31 0x12443324a8986fe) (w 0x2a3653687329517 0x1e5a547c1df0b35 0x276c3a64a9193b6 0x8400f85829527)))) (q (q (q (w 0x2a5e5498696952b 0x1cea39ac7ef0e69 0x1fd40fe873b8dae 0x2a6e184868c9533) (w 0x1ed254ec3b9080d 0x15da54fc7950ffe 0xd1c1994aa1894a 0x2a9616183929547)) (q (w 0x294e010801d14a5 0x12da52ec31714b9 0x2832553c6cf0f2a 0xa041004a0d8b46) (w 0x2aae190868a9553 0x1e8a3cfc8090f3d 0x143c34647a38fde 0x2abe1908688955b))) (q (q (w 0x20fa558ca270fd5 0x19f2559c8470bfa 0x154c2b94ab19562 0x2ade3178598956b) (w 0x1e0255cc3f709b9 0x75c16947818fc6 0x2af60ea82189577 0x136a55fc5cd0b35)) (q (w 0x18b42cc4ac18a12 0x2b161fc85989587 0x2b1e1c086350d65 0x2b262d485ab1205) (w 0x2b244bd85c11219 0x25fc2e089109593 0xbd401f810e9597 0x20c42e08840959b)))))) (q (q (q (q (q (w 0x2b2e56589b2959f 0x16c04c86190ccd 0x18c43324ad180b2 0x171c2dc890a95a7) (w 0x240c2dd897895ab 0x7a2565cacb15aa 0x10042cc859d0c62 0x3e40434ad5802a)) (q (w 0x166426f86310c5e 0x2ada56ac40115aa 0xfec4c04ab78806 0x26d431e85b9139e) (w 0x2b6618582ce95af 0xae256dc1df0435 0xd7a56ec1a30596 0xf821afc36100c6))) (q (q (w 0x1e1a1b0c3bb08be 0xbd415343bb8fee 0x27aa22fc0b90372 0x4b40998443087a) (w 0x894114852b0a52 0x15fc51784b28f0f 0x1f12570c3d115bf 0xa924eec57f13ba)) (q (w 0xd4434b4ae38172 0x2b9e1bf83ac95cb 0x2ba64028a330969 0x22aa575c66711a5) (w 0x19ac45f4ae795ce 0x2bbe2fe869295db 0x15fa35fc6c10d7d 0x16e4578c0b91462)))) (q (q (q (w 0x2bd61e8857e95e7 0xc044514af78b7a 0x2e425a4af98baa 0x2bf60ef8ad895f7) (w 0x77c4554aff86fe 0x19b44554b018436 0x280a582c37f1607 0x1b8402a4b078372)) (q (w 0x2c262ea85988dc3 0x2c2e179833b0545 0x1022586c6691195 0x142c587c1ed002a) (w 0x87433488d70626 0x216c2ed8217085e 0x25c049807900ee 0x22fa588c5890132))) (q (q (w 0xe3a589c5070cde 0x19a446b4b158676 0xf4445d8b13162f 0x15fc1df8b11116e) (w 0x12da588c7c30352 0x22ec44f8b198172 0xc7c2888517114e 0x15ec10e88d7116e)) (q (w 0x24c2d185a70b52 0x2c6e0d484e1012e 0x22ca58ec0b50549 0x25417982e115ce) (w 0x176458b4ae7812e 0x2c6c58885f30cce 0x2c463ca8099012e 0x24c10e867f162d))))) (q (q (q (q (w 0xdc41c94b1b812e 0x1a0c58b4b1f8306 0x2c460d48b111636 0x8742178313161d) (w 0x216c28585dd042e 0x25c049807900ee 0x2c4c45d4b0f8132 0x162458788b707a2)) (q (w 0x6a42bf8b17077e 0x234c2fa85a50f86 0xe52587c8cf1622 0x1982588c23f0472) (w 0x16c02c862d0c32 0x2c0a589c099012e 0x173c58dc21703be 0x2c3c46580970126))) (q (q (w 0x1a5446d4b218352 0x1bbe37780729647 0x1bba592c18b0729 0xfec2174b278c3e) (w 0x2ca604c80930baa 0x2782361c7f90d85 0x34c084809b02d2 0x187c29884c50156)) (q (w 0x19342bc857704f2 0x2054252818b0cae 0x215c408808900ae 0x422595c89f09c2) (w 0x2caa596c185016a 0x1b543db87df0e22 0x1fcc0d988bb0da2 0x229c57b83c50fda)))) (q (q (q (w 0xc4445b867d1166 0x175416c830b060a 0x22ac0ef82170426 0x15f459088d30cda) (w 0x25c04983bf0af6 0x1f0c0d488cf09c2 0x234a590cb0f1196 0x168c2e7857f0bea)) (q (w 0x17d42db857e9657 0x2c845958b1a965f 0x6a446780970126 0x2c6e58788cb0f86) (w 0x22dc2888b191175 0x1e54270857f0b72 0xf4445d4b218f86 0x2cae2858507116e))) (q (q (w 0x2cac598c673117d 0x2c4c46985f51642 0xca445588a7113e 0x85c10e81df063e) (w 0x232c58d88d70ba6 0x233c04b8093161e 0xce45914b0f8352 0xad258dc309056a)) (q (w 0x19cc4554b218672 0x1ff40d48b1b1647 0x22fc2be81b9114e 0x2c6e58788a31656) (w 0x232c599c5cb1625 0x2cde4698b358cde 0x236c59cc5fd0d29 0x2cf658988d29677))))))) (q (q (q (q (q (q (w 0x17d45754b3f9196 0x2bae04c80970be6 0x170445b850b1661 0xc244558aeb0afe) (w 0x2bae46786830d0a 0x12dc5a0c0ab0571 0x15fc2fa8b369687 0x144445b85c1119e)) (q (w 0x2d0e2708b431176 0x15fc5a2c5fd11b5 0x22fc28588b70b82 0x233c58d8aeb1686) (w 0x229c3e187950352 0x2bae58788a30372 0x17fe2ff83d30afd 0x236c2fe8b210d29))) (q (q (w 0x229c3fe81a9119e 0x2c6e58788a30372 0x15e2590c2d90cf9 0x30403981450932) (w 0x1b0436486fb0de2 0x9d407287030e0e 0xce41c7839502ce 0x434055809d0576)) (q (w 0xc0c459818b021e 0x215c4088089057e 0x51601f82d9114e 0x59e29883bf0989) (w 0x1edc38881451605 0x1fcc36886d50ed2 0x141445b8b210fda 0x235c2df84e10962)))) (q (q (q (w 0x51644f88bf1146 0x1a4a360c5410969 0x236c364c5fd0a7e 0x6a446781451176) (w 0x2c3c45181b90ffa 0x2c0a0a2cb1b15d6 0x229c58d8145060e 0x228c57588d70372)) (q (w 0x2cec4674145961e 0x1c461e7857e8e07 0x512587c1f10719 0x51657588d70cd6) (w 0x22ac0ef830b0425 0x24c334866d1196 0xc0433e4aeb812e 0x22ac54480f1113e))) (q (q (w 0x6e42df88a70cda 0x19ac45f8aeb1146 0xc0c1d74aeb8352 0x24c0ef82129637) (w 0xb6417e88a3012e 0x19b445586691196 0x168c2db8b3c9643 0x19a44658b210cfa)) (q (w 0x1fac57588b30352 0x2bae27081450d9e 0x142c1898b23117d 0x16e445188b7043a) (w 0x168c04b80930b76 0x2c4e58988ca9643 0x22fc28588b70b52 0x168c59088d3166a))))) (q (q (q (q (w 0x2c8657588d70352 0x872591c6711625 0x2cee04b80930626 0x229c08783091681) (w 0x228c0dc803f05f6 0x138459188ab1676 0x514367870d0352 0x227c0c5850b116e)) (q (w 0x235c59a88bf0a1e 0x2d040874b2395d6 0x6e401f82fb114e 0x2c8c2ec86851146) (w 0x143c45b889f0316 0x138459a88bf0a16 0x514367870d0352 0x195a342caeb11ae))) (q (q (w 0x2cf61408b23894a 0x174445f866f1195 0x12943264b438a16 0x174c465861d168f) (w 0x2d0c45b8b3d1146 0x2bc445d4b438bea 0x19cc45f85071656 0xca445588a7113e)) (q (w 0x24c10e8b3b063e 0xad2578c4e1012e 0x22ac19c8b3b8612 0x62c33982fb072a) (w 0x142c28b88bf113e 0xa0459e88a7116e 0x2d0c57888a30372 0x233c34288d30bea)))) (q (q (q (w 0x1b3c3ee87670352 0x2c8457588d7028a 0xdfc35b83ac828b 0x25c04a86731156) (w 0x276e4ed87c48d0b 0x17f429f857f0d36 0xad445d833911b6 0x1a1445f85071656)) (q (w 0xdfc45546858636 0x174c1d688cb0ce2 0x228c192821d0cfe 0x22cc34288a70372) (w 0x2540498b21028a 0x235c0d488cf012e 0x2a4434d414595d6 0x28c651885848d0b))) (q (q (w 0x1a1629f86850969 0x1604578c5b9166d 0x2ce440086d10f8a 0x1a1445d8511116e) (w 0x233c27088db0bfa 0x2c8619c80ab028a 0x233a36bc6d70ed9 0x22ec518876d968a)) (q (w 0x2c8445f85071656 0x28c6055814509c2 0x168c2df821d1145 0x1c0a590c0970126) (w 0x16043e286d11002 0xce415882af1642 0x22dc5948aec8e07 0x169c2de88a31196)))))) (q (q (q (q (q (w 0x1b4c3e385810b7e 0xbe425e82ab0e9e 0x205438188a701b2 0x404055814500ae) (w 0x2d1451888d70672 0x62c55042ab919e 0x1c0e51784ba8da7 0xe923e3c1e50b39)) (q (w 0xbfc45588b306fe 0x1fac33e866d05b2 0x2542c087c30d9e 0x169c59f47c3812e) (w 0x1f0c518c5a30b6e 0xb641768b008f87 0x230a550c0970126 0x1b4440086930a6e))) (q (q (w 0x236c2c08b018f8a 0x14fc3814b21828a 0x141c59588bb0b0a 0x1ad4469470389c2) (w 0x22ec28888b70b72 0x20043688797096a 0x22da594c4e10d26 0x14fc45d851115e2)) (q (w 0x51438188bf1652 0x2bc618f86888e07 0x22dc451851101b2 0x199c46985b90b76) (w 0x235c59085a30e06 0x1db446d86190f86 0x15c40a81010556 0x26404b805b00b2)))) (q (q (q (w 0x366055814509c2 0xaae36887970969 0x138429f8ae90d25 0x142457688d68da3) (w 0x17f436888bb0a2a 0x2ac06c889f11b6 0xc4c56d40d9919e 0x232c2dd88a30da3)) (q (w 0x2cd433788ab11a6 0x168c04b80930ce6 0x25c04986d08e07 0x236c2fe8b208da3) (w 0x15ba381c703119e 0xf4425947c38aa6 0x2ca6140864e9643 0x7fa595c18b0ae5))) (q (q (w 0x29fc3f64b358502 0x2c8c36a87e48fdb 0x29fe07881228dab 0x6e41518a231405) (w 0x1f363f787cc966f 0x15ba3abc7ef0ead 0x2d0e2788b3f894a 0x2caa5a2c0b9054d)) (q (w 0x142c3464b4989ea 0x174428584329697 0x2d3604c809307f6 0x2aaa507ca0f00e5) (w 0xefc2164b4f8a1e 0x2d4e0dc858096a3 0x2b025aac3bf0985 0x1b543dd4b5781e2))))) (q (q (q (q (w 0x2d660558b548dab 0x2d6e25284fd0add 0x153a5aec5d31145 0x48a5afc05b00ae) (w 0x29343da4b61862a 0x2d962b9869716c7 0x33c0924b6786a2 0x201c3a982a296d3)) (q (w 0x44c05280fa96d7 0x1a4a5b6c07510b6 0x2b42367c6cf0ffa 0xd1c34b4ad1812e) (w 0x2dc618783ac96df 0x1adc04b809506fe 0x2dd60d4858096e7 0x24c190851516d1))) (q (q (w 0x19b446b4b77812a 0x2dee4f885ee96f3 0xa925bec5f50b01 0x17dc3494b7f8e9a) (w 0x33c06480fa9703 0x1eea5c1c07510b6 0x2a8445147bb8f7a 0x1fb433e4aa18602)) (q (w 0x1ca3f6c18b0ae6 0x2bac2c046f18de2 0xa92575c8cf0bea 0x19f23cdc79b1456) (w 0x2ac425a4a2b8fd6 0x2e1625284149563 0x19f25c3c7e30fc1 0x293c33e4b898a06)))) (q (q (q (w 0x2e36532867c9717 0x2e3e4f385031715 0x2cfa5c8c5fd119d 0x1e1c2f74b3f89d2) (w 0x2e565c3876a9727 0x12ea586cb0d11ad 0x181c57a4b9787a2 0x2e6e07888aa9733)) (q (w 0x1dfa5cec50513c5 0x1fbc5bf477f8fde 0x1aec5384b7f9002 0x2e8635d8a76973f) (w 0x1f12387c7ef0e1d 0x276c2c04ba38fde 0x2e9e2dc8693174b 0x1934367c6cf0fb9))) (q (q (w 0x1e5e3f787969753 0x1a4c5d5ca910965 0x2ebe30383d1175b 0x1fbc1df87c50afd) (w 0x2ec62d2857e8f8b 0x12ca5d9c2810cad 0xf4420a8bb59452 0x28bc2c14bb78b4a)) (q (w 0x18b44694bb98966 0x9401484c49777 0x2efe3378996977b 0x14444bb4bc18a0e) (w 0x288c1514bc39356 0x1bb63fb86ec978b 0x110421e82270ddd 0x2a3654681fc978f)))))))) (q (q (q (q (q (q (q (w 0x2d4a5e4c66f1315 0x198a5e2c1b9178a 0x141c2604bcb88ce 0x23f4338890c979b) (w 0x26bc338893c979f 0x2f4e33889ae97a3 0x2f560dc83d11771 0x2c825ebc50b14cd)) (q (w 0xa42614bd989e2 0x19c449a4bdb804a 0xe45404bdd92f6 0x1ffc3ca84b29503) (w 0x249c33889168f2b 0x2b7e2788ade97bf 0x12b25f0c5d915e1 0xd044b5446988d2))) (q (q (w 0x3b41684be392ae 0x55c06a4be586fa 0x12ca5f3c2b9056a 0x17dc3264be989c6) (w 0x2fae252861d0b5e 0x13625f6c6b50d0d 0x2fbe0a8819702e6 0x2fbc091842709b5)) (q (w 0x4225f7c31501e2 0x4fc2b94bf18316 0x20043db85450d2e 0x2fd60f282d697e7) (w 0x2fde335866d1271 0x24c45fcc673129d 0x2ff62dd8b2897f7 0x16025ffc1df059d)))) (q (q (q (w 0x1bb43a14c0183e2 0x300e11c828300e6 0x185630a80670c2d 0x1a5430bca4d0fb9) (w 0x1a3a603c64f180b 0x181c6034c098bba 0x30361f984d69817 0x136a607c5f71319)) (q (w 0x142c3474c1187e6 0x1ff434a4c138bba 0x19cc49b47fd8ffe 0x305e29b8692982b) (w 0x30662ee85170d1d 0x1dda60dc0ab0549 0x1b143a247778fd2 0x2e02362c28300aa))) (q (q (w 0x1b0c0014c1d8a6e 0x3016602864c8d87 0x261260fc5d90d11 0x1f8c3dc4c218ce6) (w 0x14dc4c347e18fc2 0x30962fb86949847 0x1ba602a87b10dd1 0x309e05a83590549)) (q (w 0x1faa376c6ed00e5 0x1ffc3e847fd8ffa 0x1d363f7874c8fa3 0x492614c6711315) (w 0x1f8c3ea4c2b808e 0x197c24586668fab 0x30b620185a08ccf 0xe3a617c0470245))))) (q (q (q (q (w 0xd82618c18b05e2 0x9c0e243618052 0x71e01381c6838b 0xf821efc02907bd) (w 0xe40f543e18052 0x7b601c81ec83d7 0xa620cbc095032d 0xdc07f4299812e)) (q (w 0x7a601c81e881ff 0x3ea07ec03701f9 0xec13740fb806e 0x65604a819484df) (w 0x12a119c23313f9 0x2540cd404b806a 0x12601a80488337 0xa520ccc0950331))) (q (q (w 0x25c14b4295812e 0x35e01280d6852f 0x34a06ac02501a9 0x26425740d3804a) (w 0x12b604c84ac895f 0x101a026c0350099 0xec20244078076 0x102601d8408880b)) (q (w 0x2a72368c5d30da1 0x26423449fd8076 0x2f600e80bc88d3 0x129a022c01b0089) (w 0x6c02044a78122 0x10e00d80428083 0xf5a1eac02107a9 0xcc1f743d78042)))) (q (q (q (w 0xfb601983ec87df 0x7420e9c03103a5 0xbc07241d18062 0x6fe00f81be81cb) (w 0xa0a0dec01f0379 0x740604283811e 0x2fe00e80be8183 0xa120c6c08d0319)) (q (w 0xec4fc4285811e 0x2a7616c8ae693f3 0x2d4a563c6b9158d 0xc345f24ae78b56) (w 0x30661948c1897cb 0x2e62596c2f11659 0x3c56a4b998b5e 0x2b862d48ae095ab))) (q (q (w 0x2cda5d3c607174d 0x1b1c0014b378b82 0x1b2e36580028d8f 0x152001c6cd0005) (w 0x1b9402a46cd8dce 0x15637580548dcb 0x1ca373c6f300e5 0x1bdc05140738dea)) (q (w 0x28e37c80a28dd7 0x522379c7190291 0x1c740a446f58e36 0x5b638f816c8293) (w 0xeda0d0c7270341 0x1dcc1db46f78ee2 0x116e3c6845a876f 0x116a1dbc7e3076d)))))) (q (q (q (q (q (w 0x1ef437a445b8fc6 0x1be63b787128deb 0x28a389c76f0ebd 0x1dbc0a440a38ede) (w 0x1c6640487a88293 0x1eaa38dc7ff0eb9 0x1fbc37b471d8ffe 0x1c7e3fb872a8def)) (q (w 0x1cfa393c7f70e79 0x1fe43c4472b8ff2 0x1b7e3f486de8e7b 0x1c1a37ec7e90df9) (w 0x1fa439447078fd2 0x1b1e3f486c68e53 0x1b2a39fc7d70f21 0x1f5c36646cb8fae))) (q (q (w 0x1b9e3eb86e68d9b 0x1c02039c7b100e5 0x1d9400147018eca 0x1563b280548007) (w 0x5a01bc037002d 0x202c00b407f80fe 0xae01580168ebb 0x5a01ac035002d)) (q (w 0xec00b40398072 0x1ee03d80168077 0x5a03ec07d002d 0x216c00b475f90b2) (w 0x1dbe44180168ecb 0x5a3b8c86f002d 0x221c00b477390c6 0x1e3644580168f13)))) (q (q (q (w 0x5a3c8c85f002d 0x21dc00b47a990ce 0x1ec644780168f57 0x5a3dec897002d) (w 0x21ac00b47d79136 0x1fa643980168fc7 0x5a3f7c87b002d 0x224c00b47f790fe)) (q (w 0x2e0058086802f 0x21a006c00d010d 0x203c043400f801e 0x1160168044810f) (w 0x10a020c02d0081 0x22c0224043805a 0x1060458040808b 0x12a021c08b0085))) (q (q (w 0x8c024404b8046 0x136011804c8093 0xaa3aec0190eb9 0x8c01a402b901a) (w 0x1d7e409875e806b 0x21a3b2c8150ec9 0x20f43b74087902a 0x1dc641487708edf)) (q (w 0x1e223b9c81d0ee5 0x21143c647899082 0x1e4640c87908f1b 0x1eaa3d4c8210f51) (w 0x21243d847ab9062 0x1ef642887bc8f63 0x1f8a3ebc8550fad 0x20b43f447e3904a))))) (q (q (q (q (w 0x1fbe41a87ee8fd3 0x5a3fbc8390fed 0x16dc5754017909a 0x1a1627186848ff3) (w 0x16023ffc5ab1789 0x14dc4a84809836e 0x62c17d83949017 0xda4171838c901f)) (q (w 0xbbc0dc82a2902b 0x21562e8868c907b 0x93c0e248598a22 0x217e15c82b710b7) (w 0xc5447748638192 0x16944864867927a 0x21be0dc8a0490d7 0x21ce46f8315122d))) (q (q (w 0x21de01d80390b41 0x21bc43dca930d29 0x23da43fc3470c0e 0x2492441c99f09da) (w 0x2dbc443c6930c0e 0x218e00888629117 0x23aa447c5370edd 0x248a275c4eb0a02)) (q (w 0x222c34a83470a6e 0x225e07b82d09127 0x5662618159097d 0x56444dc54f097d) (w 0x181c29b89a295d7 0x15ca445c88b1126 0x181c4d8489389da 0xb8c4704bc58bee)))) (q (q (q (w 0xb9446e4c3385f6 0x132619cc3311fa 0x17144da404d8126 0x13ac4414c358b76) (w 0x23dc27f898089d7 0x13f428088e69107 0x5dc07e48839106 0x9c01282b8986f)) (q (w 0x129401f84189873 0x27042fe89b29877 0x15fc3c44bc5978a 0x30fe2fe857e987b) (w 0x17b206cc0d9118d 0x14dc4d34c418c3a 0x31160c585749887 0x23d44788beb11cd))) (q (q (w 0xec01b84da988f 0x1742a78bbc9893 0x17342cc406180c2 0x31360f185a09897) (w 0x24f2627c1730329 0x2372628c9410bfa 0x2382629c2ed05d6 0x314e62988fd0602)) (q (w 0x3156068835d056d 0x266462bc61d0bdd 0x1bba62cc99b133a 0x25b262dc4a3093a) (w 0xe3262ec9010b76 0x10ca62fc3690682 0x3a630c489091e 0x26aa631c55f0ac2))))))) (q (q (q (q (q (q (w 0xcec41e4c658a6e 0x23ec17088fc98cf 0xbac17b891698d3 0x154c4c242eb98d2) (w 0x154c4904c69930e 0xf4c2594c6b9246 0x1a2229ec53d18db 0x1f3c5c94c6f862a)) (q (w 0xc9c3454b938e32 0x2c006876e98e3 0x268a461c8c3001e 0x1a1a639c9970aa6) (w 0x129420c4c758ba2 0x31e637e86e498ef 0x27aa638c51518e1 0xc543454c7b8266))) (q (q (w 0x160263fc51518fb 0xc544724c818b46 0x1a22641c68b061e 0x1b2c37f4c858b96) (w 0x9dc32a40bf817e 0x321e33989428d97 0xe32348c3270d21 0x12d2644c28105de)) (q (w 0x13a44b94c8b8a66 0x2a7c2594c8d89c6 0x2704252897c991f 0x324e0af89e09923) (w 0xa8a64ac281101d 0xd0e1a18c97836a 0xc3464cc0f105a1 0x327624f856e9937)))) (q (q (q (w 0x72c4f04c9f8a6a 0x3c426c4ca1839a 0xa9a652c5091947 0x29b43a5858316b2) (w 0x16fc2e4897896b3 0x232444486ee994f 0x32ae0788a0a9953 0x392656c3b307dd)) (q (w 0x32c63788caf8e0e 0xcbc2964cb3821a 0x13d457d432f8be2 0x129427f856e996b) (w 0x32e62e08a02996f 0x32ee05c8a2d1969 0x1a2a65ec3d11369 0x6e42c34cbf8a1e))) (q (q (w 0x1824251864c9983 0x33162df89b69987 0xe2663c03f0835 0x23e2664c00f0016) (w 0x2ec1524ccb861a 0x60c1c74ccd868a 0x29cc1524ccf8676 0x334e05c8c3119a3)) (q (w 0x32fa66ac51718e9 0x20e440c8cbf864e 0xc9c18788e099af 0x336e2858c7499b3) (w 0x23ca66ec3d10b0d 0x320a66fc99b197e 0x209440c88310a2e 0x33861e384b29907))))) (q (q (q (q (w 0x338e045808f0401 0x33960f284031991 0x339e28683fb09b5 0x143c63e4ce981e2) (w 0x33b63cd84b499d7 0x7f2669c33b19a5 0x1afc36f81cb0086 0x2ec05986e10dca)) (q (w 0x72e0dc89b68087 0x2c84566856d0835 0x2e427a803f07a2 0x29a4519874f0f02) (w 0x284072456d8ea2 0x1b8467086c28143 0x33c62e68a8699df 0x1052679c3d1082d))) (q (q (w 0x62c46f4cf587c6 0x33e605b810e99ef 0x33be3768cef13bd 0x130267dc0b30969) (w 0x6b44f54c1b9836 0x33fe151834319fb 0x23aa680c0f10241 0x15da681c5070a2a)) (q (w 0x150c64e4d058932 0x20143dd8572993b 0x342600687bc9a0f 0x160a685c00d0ee5) (w 0x5540924d0d8b56 0x308e29f8c229a1f 0x2c007800d0f51 0x62c1c74d11914e)))) (q (q (q (w 0xf9c20c4d138682 0x8dc19843e78932 0x2c7211bc3490d2a 0x6e44624345868a) (w 0xb463b8874963b 0x32b420d4c778066 0xb3a656c03f0832 0x328c4784d1583c2)) (q (w 0x7f40dc88849a2f 0x168268cc02d0062 0x11442b94d1b83ce 0x1b9c39244518aee) (w 0x16dc4854725831a 0x347e096852a9a3b 0x128625085f90c99 0x129459f81410aed))) (q (q (w 0xcec6184d2189d2 0x347e29c8d1e9a47 0x34961dc841d07bd 0x15dc64f81810ddd) (w 0x322619d8c889a4f 0xbd41a283430dc5 0x34ae38c87b29a53 0x2d824f1c50b13c5)) (q (w 0x21525b0c0f10a1e 0x174454348558a2e 0x334e1788cd29a5b 0x316a697c1b91365) (w 0x2d8c2b74d318122 0x14dc69acb6f1a67 0x34e62d1868c9a6f 0x12fa69dca9316dd)))))) (q (q (q (q (q (w 0x115c3264d3d8a0a 0x5842bc4d3f8946 0x1b5c3df4d418ade 0x1b7e36f86e49a87) (w 0xe4a6a2cd0716dd 0x1a4a6a3c2fb0316 0x183c34a4d4996c6 0x32743704d4b8692)) (q (w 0x195a5f9c7b717e6 0xd2c34b4c9d84fa 0x13fc6564d4d8a8a 0x353e2e5868c995b) (w 0x354617b82ef12dd 0x16026a9c5f50afd 0x2c746714d559746 0x355e5c3864c963b))) (q (q (w 0x16ec6acc1b916f9 0x2b8e1788ae29ab7 0x14a2389c713100d 0x19326aec7fb0e32) (w 0x92c14b4d5f8c0e 0x358e17c88dc9ac3 0x244045841b1169 0x359e5118d0c9acb)) (q (w 0x267a6b4c3d1136d 0x27f2277c50309de 0xda6b5c4db091e 0x28026b6c00d001e) (w 0x1d341514a0198aa 0xa926b7c35105e2 0xc4c10c4d71815a 0x5ac4ef4d7383be)))) (q (q (q (w 0x32fa6bbc47f1aeb 0x14ec6764d798d6e 0x1b8c6bb4d7b868e 0xc241674d778066) (w 0xd5c30986949afb 0x27a60d989e886af 0xe526bfc44d07a9 0x1f726c0c355030a)) (q (w 0x36165fe8d8394da 0x2bea6c3c1b91aa9 0xee42044d8989ce 0x36362998cb49b17) (w 0x186603280630c31 0xc846c7c0cf056d 0x364e0dd85809b23 0x65a6cac6731071))) (q (q (w 0x350c1c74d9782e6 0x20e433988249a87 0x644076811a9b33 0x1a326cdc0250046) (w 0x2ebc4184d9d8bba 0x142ec85dd002e 0x367e29f8009000e 0xd442bc8b630d39)) (q (w 0x15ca6d1c18b1b43 0x36960c58afb153e 0x5bc0cb4da789c6 0x20526d4c1250242) (w 0x200434a48158502 0x21ee43d82a49b57 0x340601280231a01 0xa626d6c3290d15))))) (q (q (q (q (w 0x9c10c821d04ca 0xa9a6d7c05f0046 0x65a2b6c1b90ada 0x8c092812101de) (w 0x8726d8c05d004a 0x5f408d4db38526 0x36de33588389b6b 0x36e601180271b65)) (q (w 0x15e26ddc6690f19 0x2ef43f74dbd830e 0x1c00285310a7e 0x19b43de4bbd8012) (w 0x76c1bd82d49b7f 0x370e31c80869b83 0x13626e2c553167d 0x4fc1c64dc78a1a))) (q (q (w 0xdb4667413f8726 0x9c18d82b8999f 0x2e46bd4dc9804a 0x37243d482df1b97) (w 0x19b44288cd709ea 0x18441a8d990992 0x1a7c3eb88290ede 0x20940048007000a)) (q (w 0xae41cf82ba9b33 0x1aca6e6c025004e 0xae415d8dcd072e 0x36fa1cbc025004e) (w 0x1c00280090d6e 0x138c27a8cd69b9b 0x2e43398cd69b9f 0x18441a8dcf1af6)))) (q (q (q (w 0x1ea433688510ede 0x1c0028009072e 0x210266bcdcd1052 0x31c427088351b3e) (w 0x206440e868b0d12 0xb8416f82dd10a2 0x1ea466b8d9f85b2 0x1c0028009072e)) (q (w 0x1c00287d71b9a 0xe5e6cc88250012 0xc9c1d4817d1a89 0x20d46e78dcb1032) (w 0x1ea43eb8061111e 0x24003876f1b92 0x20a41b28d9f000a 0x17435b8dc90f52))) (q (q (w 0x243eb855100be 0x20946df8005000e 0x140038009072e 0x335e1da844480c3) (w 0xe0c043855f1b29 0x20941cb80610702 0x21242fe8c3c80c3 0x21040048007000a)) (q (w 0x30f62ec8db8872f 0x1a3a65cc1b91971 0x2e9a6ccc6bb0bae 0x2e42b64d9f8372) (w 0x2e5e27c8b968adb 0x2e4273879b15f5 0x1e6e2838bda89cf 0x15646824afb9b2a))))))))) (q (q (q (q (q (q (q (q (w 0x2bee57d88248ab3 0x2e429f84f519d9 0x2bec3f74ced86a2 0x1c00287d719da) (w 0x18441682db0012 0x86440e4afb904a 0x1457d8dbe9a0b 0x2bee4128009000e)) (q (w 0x3fa6dcc5d30d19 0xda458a4dc982de 0x6d467e4b1585b6 0x1d9c5268ae499fb) (w 0x141b487709b9b 0x20b44128009000e 0x18dc6e14dcf80c2 0xa8c58782c49b87))) (q (q (w 0x201c3a687570dae 0x14fc57282db1002 0x1e6c19488350ee6 0x20940048007000a) (w 0x20b41a88afb1032 0x47406d8dbf00c2 0x2400380051b62 0x206441280250046)) (q (w 0x36fa587c06115f6 0x373c5878db18a1e 0x2400380050fae 0x65c57d8819104a) (w 0x102587c06100ba 0x19a43de46df8dbe 0x373e2e7859a9b7f 0x8c08e8d9709b1)))) (q (q (q (w 0x2c3c077805d004a 0x36c40308afb1032 0x20940048007000a 0xe3257dcafb1032) (w 0x2c3e1a682a30472 0x19521a6c34d192d 0x36c61408c97894a 0x20964128afb1b29)) (q (w 0x1a5a57dc53b0969 0x1741b14d958a76 0x9c15d806100be 0x1864128821004a) (w 0x129a412c3c313d5 0x1d9a6e8c57908ee 0x375634a8dd3949a 0x1adc6d74dd7871a))) (q (q (w 0xa041a88c069bb3 0x377613581ea9bb7 0x377e1c28387010d 0x137a6f0c2670531) (w 0x84a6f1c5a1059a 0x37960ef8bff1bc2 0xd9c1668db50721 0x36d603080250046)) (q (w 0x21146f3c37f17fd 0x20746f4c0610cd2 0x37b63d482f71bd7 0x206433580f10fed) (w 0x2ffc16887730602 0xb640048007000a 0x37be0308669108a 0x1417e837f0fd1))))) (q (q (q (q (w 0x37bc0308009000e 0x173c6f482989be3 0x77c109821904ce 0x21146f78df1103a) (w 0x17c01180270cd2 0x35ca6f7c2d900c2 0x8c0138d738ba6 0x154c3b74df180c2)) (q (w 0x37ce0048007000a 0x166464185a31405 0x19bc1f188451b86 0x20e435b8df3099a) (w 0x1fa440c8d9b01e2 0xafc17782f50372 0x2461c87a91082 0xb4406d8007000a))) (q (q (w 0x2952641c2d900c2 0xbc43f48d9b8d6e 0x30e43d480f10f22 0xb4400380050012) (w 0x37626e1c06105b2 0x19bc41c4dd98d6a 0x2ffc3c68dc31beb 0x1400382d900c2)) (q (w 0x14fc2594dc38012 0x1adc3444df787a2 0x37ee0b781949bf3 0x20746e1820d075a) (w 0x1ea402e879105ea 0x1c00280091872 0xdfc16782d10d6e 0x1f5a6e1c06105b2)))) (q (q (q (w 0x172c41480171116 0x20e433788451bf2 0xdfc1688dc301e2 0x1840048007000a) (w 0xb646f788511872 0xb440788df49117 0x17646f04dfd80c2 0x8c01382130432)) (q (w 0x65c08d4dff80be 0x37fe1c38dff059a 0x18402e80250046 0x20646f8878d1bfa) (w 0x20b417782f1103a 0x214461c87a91116 0x1400482d91bde 0x37fc40e488b800e))) (q (q (w 0x94011882d05de 0x30e43d4806100ba 0x1c002800905b2 0x38062878d009bff) (w 0x1e441788dc30fd1 0x37bc4288c390f52 0x1c002800905b2 0x380670080609b87)) (q (w 0x37fe030837f1bfd 0x20746f88dfd0f19 0x2400380051906 0x21446e18dff05b2) (w 0x20045d187a31bde 0x14545ed488b9116 0x1e343cd8df49907 0xbd440e8dc39be2)))))) (q (q (q (q (q (w 0x30e43d48c830f22 0xb640048007000a 0xb6461c8dec9bdf 0x222c3f78def0f7a) (w 0x37b60048007000a 0x1ea46f682f31059 0x1fbc6f787bd1872 0x1c00282d91116)) (q (w 0x34046db488b8012 0x14246db4ded80c2 0x2ffc40e4ded9bda 0x19f433485bf108a) (w 0x37be445884100c2 0x1ea4416888f15c9 0x293400380050012 0x30e46f787d70fd6))) (q (q (w 0x223e0028009000e 0x19f42d185bf1a09 0xd44618876914ca 0x223c1b382cd0fae) (w 0x21040308023004e 0x30e43d4882d1116 0x140038ded0f22 0x77c40e488f8012)) (q (w 0x19f433485bf108a 0xd44618876914ca 0xb4416983670fae 0x1ea4445884100c2) (w 0x1c00280091872 0x37b43c8882d111e 0x2400280070f7a 0x34166db87bc911f)))) (q (q (q (w 0x20143dd8df30ae5 0x2dbc3b84ded8316 0x145de8ded1be7 0x1e6c41c8009000e) (w 0x30e43d4882d0fae 0x1c4478c830f22 0x2b92447c009000a 0x8c6d44bbd96c6)) (q (w 0x1f5a6f6c05d004a 0x20b44458df599da 0x30e43d4888f106a 0x37fe00380050012) (w 0x2fa43cb88011be5 0x20c41e887d70a7e 0x38046f685171072 0x223c41a8dff1032))) (q (q (w 0x2461c87a91082 0x379241cc007000a 0x18402f8023004e 0x1441c87bd1b76) (w 0x379631e8009000e 0x37943b98c670ee1 0x1fac3a58841105a 0x20e43de85a30cfa)) (q (w 0x222c0048007000a 0x37b658388409bcb 0xa9c1a680b90085 0x6e4409880d0032) (w 0x34341e983cb1082 0x37b43d585cd0f1a 0x2400380050372 0x105a021c5a31082))))) (q (q (q (q (w 0x1afc02083e587ca 0x6437186e10dba 0x10236ec813101a 0x338420d86bf0db6) (w 0x2ec36e845308b2 0x6cc55380b30172 0xf442bf8a030482 0x176c2e788310f1a)) (q (w 0x37944268043103a 0x20d4416880d0032 0x289c5368841111e 0x1e0439b87eb0e96) (w 0x1ef42d1867d0fe2 0x2400380051072 0xae441040199116 0x9c01280190083))) (q (q (w 0x10e07680868033 0xa8440c8db51bf9 0x9cc5018aa70172 0x8640ef821d0f1a) (w 0x29b436b8ded103a 0xf4433e87eb0fea 0x18401180270b7a 0x20d4416888b1082)) (q (w 0x1441c87bd111e 0x21e00c8009000e 0x12ac21783f71b6d 0x20e43de80290046) (w 0x640048007000a 0x1b766ef80608543 0x2e40ed80431031 0x1d2c63382a5103a)))) (q (q (q (w 0x37bc16882cf0fd6 0x21c3d582a10dba 0x223c41a888b00c2 0xcec41c87bd1082) (w 0x140048c390f52 0x10e414882d000e 0x1c00283fb1b75 0x17d43d842a18012)) (q (w 0xa8421784970cae 0x21042db80290046 0x1c00280170502 0x1fc45c38db70012) (w 0x222c42085b70cfa 0x10c00b8daf0ee6 0x1441c87bd0032 0x664168009000e))) (q (q (w 0x6441880870081 0x340200cc025004e 0x17f43eb40238a12 0x2400380051092) (w 0x6e42c080299082 0x16f433e87eb14da 0x106418888b1082 0xce4021cb390f61)) (q (w 0x10441082b30fae 0x240038005004e 0x19f43f58a4d004a 0x222c42088310b7a) (w 0xeb2020c0191bd6 0x21fc3b8408782de 0x37e400c42a1802e 0x1b7629f8bae8567))))))) (q (q (q (q (q (q (w 0x10602082b310a1 0x1e42159cb990fad 0xfac3fb8e011632 0x1f245198783082a) (w 0x140048c390f52 0xacc42083d1000e 0x30f43c68017094a 0x1c00280091be2)) (q (w 0x32e442042b39082 0x12cc299876e901b 0x1dcc40687c91466 0x1ea42d183d10566) (w 0x1c00280091872 0x146e142b39082 0x3f23b7c009000e 0x1416782d306fa))) (q (q (w 0x172c14b480d80c2 0x2040b781eb075a 0x1c00280fd059a 0x2034520806100be) (w 0x320c5ed867f0ede 0x1415987ef0f36 0x640308009000e 0x2072159c0411062)) (q (w 0xd9443783a5041a 0xacc682476f8fae 0x1e6e0048007000a 0x20a2011c02300c1) (w 0x210402f805d0ede 0x1c00280090f52 0x3e40ca8061059e 0x30e4030805d05a2)))) (q (q (q (w 0x1843cd837f0046 0x19f43f5874b0032 0x1c00282b30f7a 0x222c02085a30012) (w 0x29b41cb87d68047 0xacc3de867d0fd6 0x168c0048007000a 0x20d41e8888b0082)) (q (w 0x8e42088310046 0x2400380050fad 0x1766f480188083 0x21442ee8dd914a9) (w 0x17600c802300ba 0x1ea46fc85d70541 0x143b988411872 0x1ea202fc009000e))) (q (q (w 0x1d2c61c882910de 0x17c3de8def0fd6 0x1041bf805d0ee6 0x2400380050046) (w 0x64445884100c2 0x1eac2828bda8033 0x10607c82d68047 0x1c002830f1b7d)) (q (w 0x17600c80610012 0x17e41083091b7d 0xaea150c33b0ffd 0xa8402f42b38672) (w 0x1840048007000a 0x17441680191116 0xfc1f2405d9082 0x20a4014805c80bf))))) (q (q (q (q (w 0x2400380050ee6 0x9ec0db81f880bb 0xf964008ae4872f 0x6402e83131b7d) (w 0x24003800500c2 0x140038df480bb 0x117a3b7c88b0012 0x16fc33e87eb0e96)) (q (w 0xc3c18587bd0ee6 0x1c002876f0fd2 0x6444580610012 0x2d4c420476f9082) (w 0x19f43f58a6d0052 0x210418587730b7e 0x1843f4830f0f7a 0x2400380050032))) (q (q (w 0x173c54740299116 0x142fe87b08f37 0x20364208009000e 0x361a409c5b70cf9) (w 0x14445ed481d8b76 0x37c43b98d87159e 0x21040048007000a 0x16f401187f69053)) (q (w 0x20a43de867d0cd6 0x24003800514ca 0x211440688411116 0x20044f2402380ba) (w 0xa43eb880d0046 0x24003876f0fde 0xd4c34a4023800a 0x293402140298c26)))) (q (q (q (w 0x1dcc2df867d0fd6 0xc243de8841060a 0x18401188211116 0x1c00287d70032) (w 0x9401382b30012 0x1dc2011c0231042 0x19f43f5874b1616 0xc543de888b0b7e)) (q (w 0x1dcc0dc830d105a 0x206418387a90622 0x210403080190046 0x660028009000e) (w 0x2812011c4e117b5 0x8c3f740259a76 0x640028009000e 0x1fdc18a8e008047))) (q (q (w 0x1427a84e31032 0x640308009000e 0x13cc3de40278046 0x1c0028023004e) (w 0x1a3a002c0190012 0x2618980078bb2 0x27aa00cc0e30211 0x27a2011c1b7035e)) (q (w 0x1a72013c3d30796 0x11dc6ba404386a2 0x186303858080bb 0x1a2159c77507ad) (w 0x145f34069800a 0x1ea600288768edf 0x312201dc0050075 0x1401c480d800a)))))) (q (q (q (q (q (w 0x1fe002807e8073 0x1ea01bc005006d 0x1403e407b800a 0x20660028cc880fb) (w 0x35b2410c00519c9 0x145004829800a 0x20b613f86ee800b 0x19cc418c6711331)) (q (w 0x20e630e8928906b 0x15ca420c66f1241 0x1e42422c1890a82 0x227c006800f0016) (w 0x212654f84b48f23 0x16641fa81e50075 0x7c2c3484d8b36 0x3c3f140218042))) (q (q (w 0x161e455800d0016 0x1b12428c6b714ad 0x21de6a685431a96 0x1aec445c291074d) (w 0xea40c78068911f 0x24fa0c7c6bb111e 0x1844388488f990a 0x173c0ee859a8e23)) (q (w 0x11bc0ad806893d3 0x290628384be9403 0x122553c5f515e9 0x2892567c31f0642) (w 0x37741684af58ba6 0x17d42f64b1985a6 0x2f9e189868897b7 0xa4c32f4c398bb2)))) (q (q (q (w 0x10cc6c58434987b 0x320e06784c09893 0x3fa664c1b313d5 0x33860928123014a) (w 0x3444672c35110f5 0x48c08e831d0156 0x24c03b807500f2 0x13c4570411d812a)) (q (w 0x360c2bf4d018a7e 0x341625283d10c9a 0x1f74686ca4d1701 0x2a9a69dcbeb0a7e) (w 0x14fc5c04d4b8b72 0x35d66e9838e9adb 0x2df6467814516f9 0x2eb26c5c0c90989))) (q (q (w 0x181c4ee4bad8bee 0x36be1a882a493bb 0x16026dac3d1116d 0x34f42044db78bfa) (w 0xb5c10782d09b77 0xae4052876e841f 0x370e14083949b7f 0x376623b84830c99)) (q (w 0x1a526eec3530719 0x6a40fe4ddf8682 0x37a627c8bae9bcb 0x2aa601f82fb1551) (w 0x9e44164deb8b8e 0x37b618a868c905b 0x49409180a501ad 0x37be04a809300ae))))) (q (q (q (q (w 0xf362a383cd0965 0x2a826f8c5230bd9 0x7b41094af995f2 0x2e0c34681c70ba6) (w 0x541dc84db16da 0x29042838bcd07be 0x24c03b805900b6 0x71a5b6cb5f012e)) (q (w 0x2e0e10e821b0346 0x85c10d831f038d 0x37ce04b809300b2 0xad26fac1a30389) (w 0x2ce42c083390352 0xbc46764dfd8bfa 0x37fe2838b5899db 0x22da700c5331641))) (q (q (w 0x13f445d889f1956 0x15e2655c4f30a02 0xe52229c45908a6 0x353a11ec23d0486) (w 0x15f45914d4f8a2a 0x1dfc5c38201198e 0x15dc3db87b90e6a 0xbec0c58281094a)) (q (w 0xf822bec5c1007e 0x2afa701c4330772 0x2d3446b4abf8c5a 0x3816339866d117e) (w 0x22cc451885111ad 0x381e17282e905da 0x204a704c3bf0869 0x35646884e0b8a02)))) (q (q (q (w 0x351c1b382cf0612 0x1f7c3f38ba30dae 0x186c46785f50c9e 0x228c2cd82810b76) (w 0x2dcc36885d11166 0x234c03b807500f2 0xfec5764e0d957e 0x1fe45a88b2e95db)) (q (w 0x234c04c8093119e 0x1fac5368aed157e 0x234c70688d71c16 0x383446b8af9157e) (w 0x72470288ab15f3 0x228c6f388b296a3 0x379e16c830105fe 0x2ac706c339056d))) (q (q (w 0x1b5c084838f1c1f 0x62c3f987f514d2 0xdfc46988b31c16 0x86c16785cf06ce) (w 0x24c51a830501b6 0x22dc27f81c9012e 0x22ba708cde716a2 0x38561b38e139a46)) (q (w 0x104437281bb0b05 0x224408857708a2 0x34fc3714e178b7a 0xe545888415050a) (w 0x2c2c241847f08ee 0x5ac1bc80730676 0x1cbc3a187611c2e 0x74c39687310e3e)))))))) (q (q (q (q (q (q (q (w 0x4345968e1304c2 0x1b5c70a82d701b6 0x2e1c3c08a690f76 0x1fcc3fa8a6d0e96) (w 0x62c5c487eb0fe2 0x162442b80891022 0x16f415f84ff0392 0x34446f38b51116e)) (q (w 0x1dc03a88a31c22 0xdfc56c41d380f2 0x7240e988b306f3 0xd0446d41d39146) (w 0xb5c1b3838f115e 0x29a436b810d01b6 0x62c5c487f30fea 0x379c2de84ff0392))) (q (q (w 0x2d4445b81d3007e 0x1c7e43788da88ef 0x34446f3874b115e 0x7241bf82cf0606) (w 0x1dc03a84771166 0x13fc51581d300f2 0x2d4445b8de70b7a 0x236c3038bb283a7)) (q (w 0x129420c877f0fbe 0x166c1f185cb11a6 0x22cc27f81c90b42 0x228c01f85c116e6) (w 0x22dc0e988d70da2 0x514260447796a2 0x43c10088bb0156 0x2e8c38787351a96)))) (q (q (q (w 0x129414086550fbe 0x186c31688d3119e 0x170417d803f08ee 0x1b4445988a30316) (w 0x2d7c0e988d716e6 0x74e5a888b709fe 0xefc46b8a411661 0x352c6638e0b1176)) (q (w 0x13fc5d1877f14ca 0x542024201894a 0x174c5b6859d1be6 0x382c45188bb11ae) (w 0x2e8c53282011a96 0x12942fa864d0fbe 0x186c31688d3119e 0x22dc0e48b5f00f2))) (q (q (w 0x74c4558e0716a2 0xfc5ae88d68403 0x1dfc53284191c16 0x74c4558e0709fe) (w 0x8042d083e30b36 0x2d4445b84a50392 0x17d4600865688ef 0x10643be8a6d119e)) (q (w 0x234c25284ff007e 0xf8c2cd85d31146 0x22dc0e482010b42 0x234c23b87df16a2) (w 0x11de0e988ab16f2 0x166c23b85cb16f1 0x74c45581c90402 0x16e45dd859a83a7))))) (q (q (q (q (w 0x2d4445b81d30b46 0x2ccc46941d38392 0x8062de85b911ae 0x11de5af8145097d) (w 0x22ea396c9ef142d 0x15fc57b83bf08ee 0x2ccc46b82010b02 0x26431686630be6)) (q (w 0x228c180872d012e 0x26404b86650b9e 0x235c316820109fe 0x13fc6fb44779666) (w 0x1b3437f80c08e63 0x22440885430a8a 0x1d8457788ce8ec3 0x7f404e81b90e62))) (q (q (w 0xfc1cb810d021e 0x62c46d84ff03a6 0x1cdc3f58a4d144e 0x2e243f98a690fe2) (w 0x235c35c88b305fe 0x11de10084771666 0x173c398ca8f1605 0x2ccc46b84771146)) (q (w 0x1cc445144778c5a 0x16641f18419007e 0x2e1c3c0864d0c36 0x13fc5508b890fe2) (w 0x236c30384a50402 0x22aa398c47711a6 0x1cc42f2866d15fe 0x1cc633a840b08ee)))) (q (q (q (w 0x15e43b0c5371185 0xbfc5c487f30f76 0x236c39888b30316 0x13fc03b807500f2) (w 0x11dc46984a50402 0x15fc1e280228e63 0x3742a188770b02 0xb143498d4d04ba)) (q (w 0x1d544008b230c9a 0x1d243a689ef170e 0x215c04488110e9e 0x5145384749894a) (w 0xfc38f81fd114e 0x381c35b820103a6 0x1cc446b8b731156 0x1a544008735115e))) (q (q (w 0x229c18d83af0672 0x22bc46d87490e3e 0x74c04b809506ce 0xe2c23b88d30402) (w 0x2dcc4558e070d6e 0x1cc446b88511146 0x6e45468d588e3f 0xeb4467831b1a22)) (q (w 0x25403b807500f2 0x214445186b7012e 0x1d243b6871e8e93 0x381c42888a3007e) (w 0x8040e98b731156 0x1cc446b847711a6 0x90c1318d768e3f 0x195c32a8143079e)))))) (q (q (q (q (q (w 0x331c20c880f1a8e 0x1e0c3b587df021e 0x1ce439b873514d2 0xfc140857d03fe) (w 0x13fc044881105f6 0x233a3a4c18b094a 0x14fc4ee47558bea 0x364262487787a2)) (q (w 0x10141dc80d9897e 0x2ac2604a1780f2 0x2e8c3878b7d0212 0x166430d864d0fbe) (w 0x2db445f80e3142e 0x1d5446d88771176 0x174c36888ab1c0e 0x22cc0c587491146))) (q (q (w 0x129439888d70e3e 0x13fc100847711a6 0x74e0e98b5f0816 0x1b44100ce051155) (w 0x277223bc1d3116e 0x11dc45185bb0ec2 0x234c03b807500f2 0x24c21a83bf1666)) (q (w 0x174428888db0132 0x22da23bc1d3116e 0x362100c1d30402 0x4dc05446d187b6) (w 0x1d9443180c90596 0x1c7e03a80570da2 0x17cc31685cd0cc1 0x25c6ac858111a6)))) (q (q (q (w 0x344439681b90132 0x77c45185bf0e3e 0x80457c8de703ca 0x11dc46b8501119e) (w 0x2d7c03b807500f2 0x10d2100c1d3116e 0x174445f87031c06 0x264049805b169a)) (q (w 0x15fc3fc8e0888ef 0x382c2fa87eb14da 0xf8421a47038b6e 0x166454383f50a3a) (w 0x16e04c809300b6 0x74c45b820108ed 0x234c38188ce886b 0x24c550805b0c5a))) (q (q (w 0x74c45b81010132 0x16e21a88d70402 0x234c1df8b2f119d 0x440d1876e8403) (w 0x1476303869288ef 0x26404987f90859 0x2bb445b470391ae 0x1c7e21a88d703a6)) (q (w 0x234c46b82010e05 0x382c3f58a6d0e3e 0x173445188d30602 0x10d446b805b0baa) (w 0x316a02dc1d3116e 0x27dc05b8239044e 0x155c57d864f0c9a 0x2e4c3cb8b870faa))))) (q (q (q (q (w 0x13d440088030ff6 0x12fc29b88bb0d26 0x2df44618b5f0c3a 0x204403c88af119e) (w 0x215c044807700ea 0x16942bf83bf00c2 0x16c46588db0c0e 0x22602d8b0c80c3)) (q (w 0x168c2eb8db50afd 0x22435a8b9115a2 0x22ec03088d311b6 0xefc6dd842c8113) (w 0x15fc1df80d883a7 0x22402d88cb0b52 0x36646d88cf0bfa 0x232c100c6b5162d))) (q (q (w 0x10d603088d300b6 0x2b442d181d30afd 0x36445b86d1086a 0x16c04c809300f2) (w 0x17f4044806111a6 0x5145af88db119e 0xe5412d82848113 0x32045684093871e)) (q (w 0x22410088db1722 0x16c465806111a6 0x16e46d8b911602 0x22ea030cad111a5) (w 0x13842798c2b019e 0xb3a044c31d012a 0xd941d7409983ae 0x25c04a805900ae)))) (q (q (q (w 0x5161868b0281b3 0x36602d889f01b2 0x74e1a88d871b55 0x19b445f8b9b0239) (w 0x227c33e866b09c2 0x1ff40e988a300b6 0x2a7406c88b306a2 0x1dc03a80791a22)) (q (w 0x22ea06cc8db1722 0x1a4c19c853f1b1e 0x47602d889f0d2a 0x2e443f58201949a) (w 0xebe02d889f063a 0x22627e8089116d 0x227c04483af0cf9 0x3c4169408980b6))) (q (q (w 0x22fc21ac1df075f 0x227c334866b1196 0x22417388ab00b6 0x22602d889f063a) (w 0x13cc5af8c831175 0xc1c08e46d189c2 0x1fac3368a4d1156 0x22445182fd0cfa)) (q (w 0x227c3688b911166 0x2c141d6408980b6 0x236c06c80890632 0x16c44f8097012a) (w 0x16dc030408991ae 0x18646b80890b46 0x2c4a044ca3111ad 0x80206cc8d70cd2))))))) (q (q (q (q (q (q (w 0x19f445387eb060e 0x173c45182fd03a6 0x22ac46588bf1956 0x227c33686690cd6) (w 0x22cc04488d700b6 0x2e4406c80610d72 0x2a22044c8db11a6 0x19ac45588bf01e2)) (q (w 0x235c02d889f0cda 0x184044863d0d7a 0xd9458283a481b3 0x25c04a805900ae) (w 0x22431e86bd11ae 0x1af40a280d900c2 0x16c44f80890c7a 0x234a02bc06111ae))) (q (q (w 0x16635a88db13ce 0x106a030cdd31029 0x2c8c2528cdd03ea 0x1e6446988a313de) (w 0x2ccc2e9877d0fba 0xf4446587950966 0x145c29f88b715c2 0x2aac45d85a309c2)) (q (w 0x16c44f8b77155e 0x22646d876d00ae 0x145c45d86dd116d 0x16c44f84e10a2a) (w 0x16ec5d2409580ae 0x22cc45180430372 0x37bc29f83270652 0x1db402d889f1176)))) (q (q (q (w 0x1dc03a80891a22 0x234c02b809500f2 0x2ac672409791b6 0x1a2c26088b305b2) (w 0x234c04a809718e2 0x15c5af805b113e 0x22468888db0eda 0x25e03c807700ea)) (q (w 0x1a2c05582d9054d 0x1d4c0dc8b5f0982 0x2ccc4658ae70f96 0x2b4402b85d91146) (w 0x1d40448d11012e 0x3663b6807900ee 0x1db406c8d011175 0x2b442eb88b711b6))) (q (q (w 0x15c04b8b331196 0x14546fb88ba81b3 0x1f2451980d909c2 0x232c45188b715ce) (w 0x2ccc56885d90bae 0x236c0448d11012e 0x227c03b807500f2 0x2263b6805700b6)) (q (w 0x200404bc81d1145 0x34446f780430652 0x227c03b807500f2 0x1adc459876d00b6) (w 0x14fc35a88d3012a 0x15c04488db1176 0x232c30e88ce81b3 0x2c8c5fe88b70ba2))))) (q (q (q (q (w 0xc8434685a30eda 0x236c04a805b113e 0x22cc35a88d30502 0x1b3c02b80890d6e) (w 0x236c45d853f0eda 0x3404465411d81b2 0x228c2ee85d3116e 0x364190868d023a)) (q (w 0x1db402d889f1176 0x236c35a88d3012a 0x22ca06cc0570112 0x344404486b700b2) (w 0x227c02b80d916ee 0x1e403b807500b6 0x15fc1df84be80b3 0x227c194868d0b46))) (q (q (w 0x2543b68b5f00b6 0x22446d86b511a6 0x20045d1805701b2 0x164400809700b2) (w 0x234c06c8b771a22 0x15c3b680890d6a 0x1d403c805b113e 0x1adc638405780ee)) (q (w 0x16e35d869080b3 0x1d611f823b03f1 0x2daa03bc3470d29 0xc7415c407986a2) (w 0xd0440a4089819e 0x2e416f82a4812b 0x3661a3887a812f 0x1dbc6df80111631)))) (q (q (q (w 0x3c418382d2823b 0x80616d82a2828b 0x14fc5f4423b86a2 0xc0c1bf82ce847f) (w 0x1b3e37c879c8d23 0x206202bc057118d 0x15c54046d1801a 0x241c33589128dbb)) (q (w 0x1ea2381c3150622 0x15c005800f001a 0x1fa2398cac50e3f 0x15c006800b001e) (w 0x1d565d789348e93 0x1e323b0c2ef166d 0x15c006800b001e 0x2860b180a08ecb))) (q (q (w 0x37020b1c3b51afd 0x24402e476d8616 0x1fa631889e880bb 0xd321f3c4e907cd) (w 0x13a42ac434d85de 0xa8617782a08ab3 0x32a23f6c2ff0fd9 0x23439247f99086)) (q (w 0x1ff60188ca08e4b 0x8a013c01f004d 0x17042b64023803e 0x20462dc88768adb) (w 0x153240cc5b91a09 0x364a2a5c54b00ca 0x14043f6454d8c02 0x15b617a856c8fdb)))))) (q (q (q (q (q (w 0x1b4240ecc230d25 0x33b447046d180ae 0x9b436848579266 0x227e023821c90ef) (w 0x9ba451c1b91975 0x11941f048a782ea 0x1f5a1f0c4310866 0x15c006800f0016)) (q (w 0x22be19d895c9157 0x6640a880470241 0xbc45f84199832e 0x76c16748b38172) (w 0x22ee27a8da4916f 0x1176242845d095d 0x12164958839124d 0x20e602b800b1051))) (q (q (w 0x22fe2d485a512fd 0x16e41e884f11709 0x24945728966918f 0xb941b48d129197) (w 0x245c46f8919119f 0x181c4a948d39236 0x6e447f48d792b2 0x19c449848db92a6)) (q (w 0x1f0a50bc95513d3 0x15ac37a47c389c6 0x4cc0588d1f0696 0x1cf43618233088a) (w 0x96469889df0e56 0xf2c0cf8235093a 0x17fc2c0864d0c9e 0x2e8c40285fd13ba)))) (q (q (q (w 0x1fec38c8b871002 0x200c3ea89f713e6 0x166a222c53f15de 0x76410c46f583ce) (w 0x1cf60ed8ad88e57 0x2772420c841124d 0x13945d74a2b877e 0x2a0607a807a9463)) (q (w 0x245a546c4031bc5 0xfdc26b4a9d85da 0x2b1600980fc9543 0x2842568c0f705ad) (w 0x4ac0514a118baa 0x28e37186c30162 0x1e19286bb000d 0x1062095c44f0afd))) (q (q (w 0x3ea1f4c3e90932 0x185c3264aed814a 0x1674453859a95f3 0x342a453c05705a6) (w 0x3ea580c057001e 0x2c0e26b84df0a1a 0x1e5c25983d11215 0x240c29d8d951002)) (q (w 0x19ac4838cf11212 0x2c16334890d0c5a 0x10bc21585170091 0x377a215c0570ba2) (w 0x56c1b14b0d9ba6 0xae40028b13849e 0x1ef2002c0571b1e 0x15842af800d18c6))))) (q (q (w 0x17f457047bd80ae 0x15842af800a962f 0x34223dec0570f7a 0x35c2596c057001e) (w 0xc4464c4b3185e2 0x26fc54689a09667 0x125a6c6690cd6 0x54c6c74005819e)) (q (w 0x2d7628484c296a3 0x97e13c825f0ca5 0x1b7253fc31114fd 0x18b455f859907f2) (w 0x3401d859e96bf 0x15c368800b001e 0x16d7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725355524),(2,8154420259462787276953),(3,1121528812863496361),(4,9445854494552153841833),(5,927837191354343568),(6,927837191689978000),(7,927848737300267152),(11,1080970574069645424),(12,693273021577830176428665282580),(16,1603340847951945733),(17,2048711556803578913924463196241926),(18,4612100382032457539620),(19,2048733840631423137338152290746374),(20,1711436584656052269),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,968378385771577503),(33,14020088505352482988085),(34,145140367032329),(36,92369178460297),(37,109961364504713),(38,13423149193),(42,15089778950057228369924),(43,145),(44,136903493427353),(45,9187564043775398912153),(46,14462675240287337824262),(47,6652887872659006068985712259440665),(48,115154353575221052337217577),(52,112161730035856),(57,14942214005766452543494),(58,89464347849000257130405926),(59,1711436585125765173),(60,14056981969857986076708),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,77378373754333815150731415),(68,959366237774971033),(73,6491123774564741343056225133461536),(74,96718677764131257345040425),(75,11363577188362450542617),(76,855785096552456355),(80,1252047979033092119),(81,4828646273487268707177574572442548048733716484),(94,10182836931263069331474),(95,1703885825068828578298268649308164),(96,10182981059645553156114),(105,810733705035423890),(106,954848893111279762),(107,954862087519248530),(108,4612172439626495467540),(114,10256777044239291965458),(125,819742003801809042),(126,963857191877664914),(127,963870386419851410),(142,569516497928940579173858312344),(149,13134568226422340067405),(159,11806208975238511067165),(162,968374537346662553),(164,130869614444426742494085140),(172,118761551593629),(177,1459212463790161989),(179,117107921231941),(182,125731753507048062728749078),(198,10625612834976808796184),(199,5050916740070539588201202387771536),(202,88521290514584),(203,105563922088092),(204,534850852578098393427893010582),(205,105563922071704),(208,1927563732809187363),(222,10773132750418941878306),(223,10773348923201055662114),(226,94569275629730),(227,98967590576290),(229,68173278027813),(232,10846928735012546469922),(233,37782916828106973918961705),(244,819750800968704162),(245,1035923583082487970),(246,1035927981531652258),(256,11363487116369903132708),(263,1049443179064270998),(281,1342104578082299938),(283,14020939695025891532845),(285,11363757335096324431908),(286,11806407135271382786080),(287,1531292598621872196),(303,111225344855139287015219243),(311,1076469725167599760),(321,11215908654132681343016),(322,11216124826914795126824),(330,864788446912544936),(331,1080961229026328744),(332,1080969475564880044),(336,32644797613773472336879657),(341,1896066026564132884),(345,14315123802947623362626),(373,819754099503210553),(407,60154584790417697446583052991124185147),(417,11363460092572981370921),(418,11363460092572981239833),(422,1387144422915153961),(427,1711436584655953965),(431,12886450356),(432,14228742341),(444,106115154387110),(459,732891939054790170753278222374),(471,968375087236694169),(475,1914070528260866115),(477,3187019),(486,12544348968460132917321),(490,11953868503918762827842),(491,11953940561512800755778),(495,112163609419970),(496,70125667485961969869537416),(498,1891580569146892341),(499,12101532534548770398216),(500,99135754595086069345624072),(502,12027664488512367419458),(503,12027736550504854511682),(514,963883583378350274),(515,1035941177416278210),(516,1035945575865442498),(533,75264155603631956639121576),(538,8523364137141049565337),(546,170159961037239700674280823109346566127620),(552,1585318751787130912),(553,1585326998124339232),(557,128452353245149422426865732),(558,16107839691),(559,11363649259700249501721),(564,130306155331784),(571,7822248249101296885912),(578,1080990366486618164),(592,111225344864161332294426697),(595,12396716465226540220488),(598,114912791199944),(599,131955422773452),(627,27808503967444253914079257),(629,136353804386393),(631,1117010361305341977),(654,1711436585461653596),(670,1531279404549447757),(677,1810644),(678,13134563722822712467501),(684,1585314902892421152),(694,3726625148993387438105),(702,279804977723825454275004538905),(707,927841590474686518),(726,131956831363177),(767,13134563722822712729677),(778,1966317),(779,3121521),(780,1941661),(819,9445818463007429746864),(834,4612172455021604470804),(840,106115154485414),(863,14351864145614343290884),(864,1531272257522081812),(865,14499438098204019703812),(866,1541621601013594069809542570573828),(867,14647012050793696116740),(868,1711436585059000405),(869,111225344864159681416126505),(870,14794631044877875544068),(871,2793753),(872,113261375971486),(873,106389641513634774116737049),(874,13023910282177444126768),(875,3547457),(876,3383611),(878,113262516822174),(879,188180185631259202587132502020),(880,14315015698961427202052),(881,14499483139698522718212),(882,14610163604140780027908),(883,14794640053176776130566),(884,14942204997467551956996),(885,1909540537132810259),(886,14351918195407746891782),(887,1582216129875072045039775274549252),(888,14610172612439680614406),(889,126940605530679197676290068),(890,1071984270166646959),(891,1896056129751384131),(892,3547417),(894,3252501),(896,3350805),(897,963872037365030952),(899,3252503),(903,3449113),(904,13134644787616005333065),(905,3121467),(906,3186971),(908,3383643),(909,3416379),(910,3416411),(911,1071983718733037726),(914,193137990638882247014594314246),(915,3186987),(916,3252517),(917,70126220762165797121712264),(918,1607851594404790328),(919,3252519),(920,8781695141206379839646),(922,3449129),(923,3481897),(925,3547433),(926,869299193969500329),(927,3285329),(932,927847088032825408),(933,3416373),(934,3449141),(937,3547445),(938,4056932568687735245241479412228150),(939,3449143),(941,169336870731781),(942,106663500726277),(943,106663500726289),(944,30528513220560428238020649),(946,1035941175671111782),(950,869295345141883030),(951,7822248249101095469202),(952,106663500726330),(953,873790697559441448),(955,3252549),(957,3252551),(959,3449161),(960,3481929),(961,3514697),(963,57491281268285738268900803298793144324),(964,106663500726372),(966,1035934577795940454),(968,927837191354384408),(970,1878051628054650948),(971,3449173),(973,1085498367583641769),(975,3383639),(977,3449175),(980,1071983717927633042),(981,900826588974825544),(984,106663500726378),(989,3514721),(990,1117015317564211320),(993,12986922209090860654672),(994,1896123752266924133),(995,1044962120432017571),(998,3449191),(999,3383659),(1000,3416427),(1002,3481963),(1003,106663500726396),(1008,3023201),(1009,873798394140835894),(1012,132506654728361),(1014,4464580491882179076121),(1015,954869784503271508),(1019,963876983758012502),(1020,569483248557709473859642834972),(1022,2089281327771039405301756061679620),(1023,32644797613770723356483625),(1028,13134568226422339772457),(1029,8389369914),(1030,972895730032459922),(1031,11806208974138462511129),(1032,563012082606973001),(1033,13872496541113680330808),(1034,96718234826097957422948393),(1036,4169459615997776011337),(1038,208921437380716),(1040,571993285255278369058466283664),(1042,115708633899865784369771796588578694283268),(1044,7600842271575050961040),(1046,18776927656597554358921924727409786884),(1048,126458199195703),(1050,15436791863),(1052,113261375897751),(1054,11363649248705603084329),(1056,126458199965748),(1058,12986931214640713572381),(1060,1589821251902939156),(1062,8781695141206379913362),(1064,136904701386921),(1066,1121523314298650777),(1067,58035154640960899204431925),(1068,1121523315104096440),(1069,103915124465826),(1071,828761848514101396),(1073,959367887847751827),(1075,1121498018752151576),(1077,8486258940773246214184),(1079,93091900251240875556249641),(1081,9187311813598091051032),(1083,131405465313438),(1085,4612172440176251281428),(1087,37783101282013821784203305),(1089,136352864862297),(1091,14020336212679246708788),(1093,77380144655278989490192557),(1095,77380440019353652018593846),(1097,12986931216839870775321),(1099,968378385838825619),(1101,972894631192199324),(1103,70125113957525223174865049),(1105,30528771529015707428003865),(1107,8560329686730864517286),(1109,113261375897724),(1111,68174083498037),(1113,84628054382822721121886230),(1115,855785096552505513),(1117,3468402263756720480281),(1119,1080973868778971237),(1121,113261375897690),(1123,12101573074642400780358),(1125,14020390286112150290524),(1127,11806479192865622122521),(1129,96721149938648736873816116),(1131,131949784834106),(1133,92362869481509),(1254,136353804877913),(1255,136355549855849),(1256,864790092622274615),(1257,117661166936153),(1258,7084369445960928378933),(1259,972894630655205529),(1260,972895730301067417),(1261,3121509),(1262,4612194982366664163396),(1263,14462598659850004201478),(1264,1582191371073917402547305542893572),(1265,1121523315708190921),(1266,1711436585125814325),(1267,14020088508101866037301),(1268,12214657082),(1269,1541626551262151142884897198227460),(1270,93469629767717),(1271,3481957),(1272,3121515),(1273,13356005719799457685578),(1274,1121523314097201315),(1275,13355951676603929239594),(1276,1076487317890515088),(1277,2711877),(1278,1035941177416278213),(1279,1121518367436087446),(1280,1067474620406661264),(1281,13134550210373489336356),(1282,11363757331797856657444),(1283,1121523314298765478),(1284,1121496924677259414),(1285,1040449725718405270),(1286,23892664325),(1287,12064521930267762491398),(1288,1040449724912836774),(1289,1121528813937238200),(1290,1121528813937238197),(1291,15436529722),(1292,2695465),(1293,1153058408301600951),(1294,169328549208069),(1295,1153058409375342775),(1296,208915598630972),(1297,2924853),(1298,1121523865061073065),(1299,3416405),(1300,2793801),(1301,7268580177124371767388),(1302,1535758262815981588),(1303,2924885),(1304,37783101282031965806698569),(1305,3514709),(1306,824258248953872534),(1307,869295344739205270),(1308,869299193969549462),(1309,1153058409375523017),(1310,1153058409375342773),(1311,1153058409375523029),(1312,1121517267924459716),(1313,1040432681274646678),(1314,136902151168150),(1315,1153058408234655928),(1316,1121523864994226360),(1317,229256563753020),(1318,3416445),(1319,3121529),(1320,7121298996997744017558),(1321,1531292598688980997),(1322,1153058409375342761),(1323,1153058409308233897),(1324,1711436584052072507),(1325,1121500773102297238),(1326,77380144655278989020307616),(1327,13134644792563942072356),(1328,1121515067961417897),(1329,3088705),(1330,3449209),(1331,1153058409979510985),(1332,3514649),(1333,3088665),(1334,3416421),(1335,9445854480258301436085),(1336,1153058408301600949),(1337,2629941),(1338,1153058408301519029),(1339,1153058409979633880),(1340,136903694753976),(1341,136903694753975),(1342,187475121897532),(1343,65289927183393321821347976),(1344,968380583385489559),(1345,1040432131384615062),(1346,1711436583984914485),(1347,1071984270166909129),(1348,106115154485398),(1349,77380144830929271837483184),(1350,71939609662749818377199799),(1351,1071984270166646953),(1352,3121493),(1353,3121461),(1354,195720049893381),(1355,169882935853116),(1356,113945095673670252974342152),(1357,1121523865061089461),(1358,6715425557287482589209),(1359,2892117),(1360,999917878962151625),(1361,11585118262331840045082),(1362,792301272253495174285400211479),(1363,107598567391804996419493961),(1364,732894659248600801855731433497),(1365,1153058408301502617),(1366,1121523864993988761),(1367,1153058409375244441),(1368,36573843380489414056017940),(1369,8389500933),(1370,12986922209090927779872),(1371,1085495069049020623),(1372,8191327264457946112150),(1373,828762948092846230),(1374,70124486727690471777525896),(1375,132506654941350),(1376,968391031161823382),(1377,132506722296006),(1378,963877533245440151),(1379,132506050896047),(1380,1035937876733141093),(1381,131954818482281),(1382,693273021061307823869334331412),(1383,1121498024188706953),(1384,968378385771577491),(1385,77380144830941916288123055),(1386,596757225156486620375187521680),(1387,9150553443889283211369),(1388,869299193969451174),(1389,70126220762173494508462216),(1390,6752323574330410852500),(1391,32644834507276464907952196),(1392,32644797613788317690273865),(1393,11363577191111565156377),(1394,1711436584052072501),(1395,13134568225872584024105),(1396,1715922041469313044),(1397,118761551659204),(1398,819742003801809045),(1399,1711436585059000412),(1400,1153058409375244457),(1401,2292179710789748355117882213310489),(1402,1121523315305259177),(1403,13134626775416519172169),(1404,14056927951404959334480),(1405,12544348970109601751060),(1406,1040437629546848425),(1407,127006546518185),(1408,7600842277073078861864),(1409,67103315993896003271114898),(1410,596737878432208109293231636520),(1411,107598235323379624643567657),(1412,1071983718397690025),(1413,11363739320698083385380),(1414,1445724207110955067),(1415,96725429056287803458363437),(1416,11806208971939237896224),(1417,121508921319589),(1418,11806208973589176557600),(1419,309517352387503953385177653321),(1420,8486331036854419472534),(1421,77378373745326066475860128),(1422,10920940896787183771665),(1423,11806208971939909074975),(1424,12544240884268300673097),(1425,13577312604388730675248),(1426,11806208974138999439385),(1427,153826075057111709574152350216366183202820),(1428,111225344864161882050142249),(1429,12986931216839938154521),(1430,9150512897751291936888),(1431,13134626778165701025860),(1432,11363487116369768685587),(1433,968378385771602073),(1434,732894659248564768110910160904),(1435,30528513220557679190515753),(1436,1711436585059000380),(1437,1121499673590669476),(1438,111225344855152481691770921),(1439,12987016786332638437449),(1440,101167217803285),(1441,12987016786332638421065),(1442,11363577186163292930073),(1443,13577312605488510992457),(1444,12986931216839736827929),(1445,1121523864994128056),(1446,71939277553789301444018297),(1447,1153058408234393753),(1448,7859141737248313286809),(1449,13134568226422339837993),(1450,118761551200325),(1451,968391031162069145),(1452,1032507282617047744531914989604),(1453,12987052825575152123977),(1454,968391031027605652),(1455,8892375605648637288606),(1456,9187446923243293974664),(1457,3121505),(1458,4612109407375801679904),(1459,37782400265222567697489952),(1460,65289853400927223680278664),(1461,8781695141206715383966),(1463,1711436584052023349),(1464,77380439803184168507408544),(1466,1603372184301797477),(1469,1715931938416320554),(1471,1715904447135522836),(1472,1711436585461702748),(1473,70124486750212318741995656),(1475,3481969),(1476,13872496536163998695449),(1477,1715937985461682232),(1478,1896081970556502072),(1479,20771641885507237042620306820044333081),(1481,562164749229097569010686127702842412154884),(1482,3023169),(1483,102762421323924269040869396),(1484,107599010140683813457141833),(1486,1040453574143418569),(1487,1121528812863496373),(1488,1121528813870317761),(1489,3449189),(1490,1715930838636208164),(1491,4612194980716792586276),(1492,37783101322573159686963280),(1493,1715922041469313092),(1494,37783101309053563638030404),(1495,37783101282031965873807433),(1496,13134590746619634556996),(1497,111225344855152482161532969),(1498,1481734860846047300),(1499,2292167331389503088785119655829574),(1500,31435797966662797806305316),(1502,1589839394113069109),(1503,14362140772),(1504,1121515618521899108),(1505,977398225181556808),(1506,16107151469),(1507,145655974531940526278660140329232427433988),(1508,126458064986196),(1509,77380144857966263704068272),(1510,1121517267924459668),(1511,126456052383784),(1512,15436529764),(1513,15435857975),(1514,257522056942901639629588832297),(1515,1153058409979502793),(1516,1531279404817883209),(1517,13355951676603929239626),(1518,126457260458056),(1519,126456052482100),(1520,1153058409979224233),(1521,105561505742909),(1522,106115154305177),(1523,1153058409375260841),(1524,1531274456680013892),(1525,13577366650333239763017),(1526,136905372795096),(1527,41376947705098241533884248910615191696),(1528,84628054292745778893078548),(1529,8519572712786587280351088701734916),(1530,1040435979809480854),(1531,14362787961),(1532,14361772087),(1533,14362787898),(1534,111225344864161881848815657),(1535,1040435979876753577),(1537,1582186420220897392641389430439942),(1538,37783101322573159686864956),(1539,37783101322573159686701104),(1540,9445854480807251869865),(1541,37783101322570960462118960),(1542,999917878962102467),(1543,954831848063475796),(1544,972895730502492310),(1545,9445854480257496055977),(1546,116560447070292),(1547,208915598770267),(1548,1153058407294771353),(1549,93095405650613500182462517),(1550,1711436585461702747),(1551,1153058409979248809),(1552,117661971939383),(1553,14228103261),(1554,1711436585461702716),(1555,11363757330148387692569),(1556,126458064961591),(1557,65289410679062857581273236),(1558,1071983719337287846),(1559,65289410679062857581273238),(1560,11806208975238779543577),(1561,819747501359243321),(1562,136347026006057),(1563,1004420374849577106),(1564,1153058409979240617),(1565,812122821762932697843678650393),(1566,77380144857966264442167465),(1567,13134644789265474297924),(1568,13355951675504417628234),(1569,8389476445),(1570,12986931216839401283609),(1571,911196412949619837479378837528),(1572,574473699433001613256558190728),(1573,1085498367583789254),(1574,1071983718196175011),(1575,122606352302232),(1576,100063947628598),(1577,819747501359702073),(1578,959372835851509917),(1579,13355951675504417628202),(1580,109416642148224890183532586),(1582,8855301938875063902272),(1583,96718677547955176495046704),(1584,8560293671679284551816),(1585,1004420927491260560),(1586,136347831435357),(1587,11363649248705535975465),(1588,117661972029524),(1589,117659824545844),(1590,12544240884268300673101),(1591,1153058409375260825),(1592,1153058408100274329),(1593,14362116191),(1594,1153058409308422345),(1595,12101964894408326971399),(1596,10219838514597906743300),(1597,123875410563966681466545386598760192196612),(1598,1153058408301519001),(1599,1153058408100192409),(1601,990910679572979865),(1602,1153058409979633848),(1603,131953610063959),(1604,96718234826099056934559785),(1605,1531273906991308820),(1606,116561655046231),(1607,1589821251902939204),(1608,131954817974353),(1609,12961311711837531472388524946470518788),(1610,11806425149670160670745),(1611,13577312605488242303024),(1612,968378385838825625),(1613,968380035508920473),(1614,111225344855152482161369129),(1615,12986931216290182438985),(1617,999917878961954969),(1618,999917329071923353),(1619,109959283810345),(1622,54504960150234700186573878032471498777),(1623,14647102133782165250066),(1624,1744480360882367976155257424183302),(1625,209528913945801783260717840284587160114570061013909510),(1626,1531274456545533977),(1627,12987016786332638322713),(1628,13134536690777708732457),(1629,3394583746320766631961),(1630,1116958683990401093),(1631,1153058408234492057),(1632,107598382910851808959569961),(1633,13577312605488242532429),(1634,68177841954857),(1635,812120101089506725772176728089),(1636,137486705240789364724719626792226586148868),(1637,869296445190012952),(1638,11363577187812761837597),(1639,11806208973589243666463),(1640,1445688469493293076),(1641,3136239260595223175193),(1642,1153058409308299417),(1643,12175256455500821782597),(1644,1121502422502916120),(1645,1153058409308414153),(1646,107598382910851810100584484),(1647,9445854468156492005400),(1648,534854781291855223646099546248),(1649,10920940896786378424337),(1650,4612172442925030350868),(1651,1040449724912705686),(1652,1040449724912951449),(1653,1153058408234410137),(1654,562996687028002841),(1655,254426609642326730393683722865885989214686525366779908),(1656,1085498367583903945),(1657,812120101569158107083049582600),(1658,99139259480963673854910532),(1659,810731500172902433),(1660,693273021504043187489242030088),(1661,12544200349672429494291),(1662,12629004730224578821920678820347691012),(1663,28134754036781940612997284530088870303296359809028),(1664,4612172463818771439689),(1665,1121515618521759768),(1667,1715923141249400864),(1670,1878069771674411100),(1671,66801121355896757796634760),(1672,927840490963058740),(1673,96718677547956825963823129),(1674,855785096552505507),(1675,69521425955105633880293400),(1676,10920940896787183771655),(1677,1071983718196240559),(1678,756671265435885608),(1679,1558297154224087069),(1680,12987016786332302778397),(1681,11806208975238712434713),(1682,128106796474565),(1683,263406258423247665805147031770259453726347576322605060),(1684,7971749568271073798052581579292676),(1685,2892123),(1686,1121527164602867913),(1687,1080925486777180197),(1688,279798931323641768027426439172),(1689,1715923141249400912),(1690,37782400265222568704172085),(1691,37782400260718969076801589),(1692,136903694680169),(1693,4612194984016065765449),(1694,990910129817329860),(1696,1585317652275527711),(1697,13023694084103609974816),(1698,37782400265222567294836768),(1699,11806208975237974138905),(1700,194072191795292),(1701,13134590746069744394313),(1702,208915598368797),(1703,9187564043225441697945),(1704,1116998264529788969),(1705,13134590746069945851972),(1706,1896074823731028004),(1707,15680241429891399876688),(1709,13134590746069744132137),(1710,1715923141249425482),(1711,111225787599531549473415248),(1712,1080967826297438376),(1713,6198790622434048778280),(1714,12101964889459450740753),(1715,11400551763844023001124),(1716,68175425773637),(1717,69521462848593782441025686),(1718,1711436585461702741),(1719,15532721495754548740121),(1720,11363464596172608577555),(1721,9187518980837935972488),(1722,14056711752231344865312),(1723,1927017100693637863179502787624964),(1724,136903627645081),(1725,309512516130751096919064748052),(1726,1121500773102297254),(1728,96718677547953526690521113),(1729,3023205),(1730,107900798860221651618373673),(1731,15532644956004581548073),(1732,12544200349122673680409),(1733,990909029164687507),(1734,1531273906789720089),(1735,959370087072440473),(1736,1121513417821560985),(1738,1711436583985127484),(1739,122608432717980),(1740,9187564034978299257016),(1741,136904768495785),(1742,1121515067961442473),(1743,37783101282031964866912297),(1744,309517654213071934027091845152),(1745,309517654213071934027091845145),(1747,28413151353713249351016473),(1748,65289078637662383513960584),(1750,1153058408301404313),(1751,11363757335096391540756),(1752,111225344864159680946511913),(1753,72846340790327503502999688),(1755,13134644789265474297892),(1756,1121523315305283753),(1758,12986922207441122992153),(1759,7822248249101095469207),(1761,96718234826097957221507104),(1762,12987016785233059700809),(1763,999917328266371222),(1764,963870386621178002),(1765,309512516130751096919064748057),(1766,1445724206037213237),(1767,1085498367583527078),(1768,7140240110045216009737335701307424),(1769,3121473),(1770,176480005750844),(1771,37782916652445147639250992),(1772,13577312604388730855503),(1773,309519166034519324153791029289),(1774,96718677547956825762431021),(1775,1711436585125814331),(1776,1080969476504428716),(1778,89466598545432033404174344),(1780,37783101282031965672382489),(1781,89464679944441726964629529),(1782,1121523865061089433),(1784,109411845445267746416468059),(1786,94569275646117),(1788,136904768495800),(1789,88521156264087),(1790,940942031044051750304210550885),(1791,8458381363849932271854512301842468),(1792,12544240883718544859209),(1797,13872496541113680068633),(1798,101167217672253),(1799,101167216959509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475951,get4 s2475951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18bc5b6c3f90b3d 0x115c3724b738b9a 0xa8c15385830286 0x1a602b806896ef) (w 0x12a137c05704dd 0x15c024404b80ae 0x27e602b89f88093 0x2fba56ac05715a9)) (q (w 0x15c6314b7980ae 0x3e02b800e96fb 0x32005c0570015 0x15c410400d80ae) (w 0x20a602b88289043 0x2802567c057159d 0x15c0c74a0180ae 0x169c2df890c80af))) (q (q (w 0x242c2d989ae831f 0xae4175418f831e 0x17f45bd45a785b2 0x10f437745b39672) (w 0x7045858920970b 0x87c0d34b918352 0x1a5430389969737 0xad25f7c3411777)) (q (w 0xa046a34c018382 0x318e5268a2098b7 0xe14640c1e7059d 0xad4123822e9943) (w 0x248448381c1034e 0x69e16c82f305fa 0x267427083d11759 0x31f44c28c23132e)))) (q (q (q (w 0x69c4cf8c7f0b96 0x266c1fc896312ea 0x1c7c1bf80fd1342 0x328416782d30d46) (w 0x69e2cd85a105b2 0x8be6ad8a2310dd 0x91e28885d717d9 0xbb617f82ed1265)) (q (w 0xbb447282e711c1 0x19a4336893e85cf 0x1444189868c85db 0x141c26b4ca98bba) (w 0x341635d8bd69957 0x34261ae835b00d1 0xa5a685c53b0a5d 0x2efc4d74d3f84ca))) (q (q (w 0x46c0a581369ab3 0x77c008885e826f 0x30c074830705a6 0x4dc10382b88297) (w 0xe1c0a58b190152 0x3a406182d305a2 0x65a09bc3070022 0x46e15e811b02a6)) (q (w 0x2ac25a85331349 0x19f43f58a270236 0x243402682fd0b92 0x25ec01c81d70346) (w 0x137c270850d07fa 0x3c40a281371946 0x32944c5837f12d2 0xe1c1c287650abe))))) (q (q (q (q (w 0x19ac4cc83071932 0x298c33e411b8cd2 0x81e5be84de8297 0x1ccc5268ddf1341) (w 0xa044cd81ff0bea 0x134625899d132e 0xffc2cc85a3007a 0x19ac48382fd0c6e)) (q (w 0x32c0cb812294c7 0x253c544896314c6 0x1b741ff82070cd6 0xe1c09b81e50072) (w 0xb4c0e481e705a2 0x298e08d83071486 0x322a28cc6750a31 0x204c3f58995144e))) (q (q (w 0x1464625899d132e 0xbf431b8a6309c2 0x2a244b18a43120e 0xffc10389850156) (w 0xe416883870dba 0xb4c0f3813703ca 0x19ac067811b060e 0x27342998ab08a33)) (q (w 0x204e33589850cea 0x290c0f2851910bd 0x146608d830705a6 0x298e183801510bd) (w 0x2ac631b86391071 0x2ac42d081df14c5 0x298e08d851901da 0x111c11181ab0341)))) (q (q (q (w 0x1c8c1dd86bf0dc6 0x4cc225818d0e42 0x14a42b785730262 0x1c643da852b1a3e) (w 0x12d43c98a271466 0x15444e689950a66 0x21f445e88370cea 0x636335898508e6)) (q (w 0x267425a8a911701 0x1ae44cd8c23139a 0xe2c0c686b31342 0x63633589850cea) (w 0x168c0d0c8131329 0x241c17e83ff0b32 0x241c0c689630cd6 0x33c0e482cd03be))) (q (q (w 0xffc53185a10156 0x3c44a781010762 0x32844148ab10cd6 0x3b409b83070236) (w 0x19ac0d0418d8a32 0xae20d0c0ab019e 0x1fac5368a030352 0x198a0d5c4f70cfa)) (q (w 0xa541b185e50c32 0xae412781c10d46 0x265c0d589851b1e 0x121c4ba81a70342) (w 0x16842d1837f07f2 0x1fc0f2859b059e 0x2ac46508829031a 0x46c28c80ed01e2)))))) (q (q (q (q (q (w 0x19ac33a8307026e 0x26846fe89968237 0x1fac5268a6d055a 0x266c47582ff1712) (w 0x43209bc66b0236 0xc14483803f0316 0x13bc17f80db031b 0x4dc15b41a18cea)) (q (w 0x1fcc53480a50342 0x3f447582ff1712 0xae209bc66b0236 0x29406d8137031a) (w 0x29a433a84ef01fa 0x23ac17f8b890fe6 0x101209bc11b0cd6 0x77c42f418d890e))) (q (q (w 0x440d0c5a10596 0x2ac408d80fd014a 0x69e33586691332 0xfe421186f51071) (w 0x19a44cc8ab1034e 0x6ae335813712ea 0x261440084fb1719 0x26741a084c3184a)) (q (w 0x26844cd8425083a 0x20e40f3859b157e 0x2ac417f894f07f2 0xab633586691332) (w 0xab424a8d1b1071 0x23ac09b89750356 0x19ac33489991562 0x4de08d80fd014a)))) (q (q (q (w 0x167a0d0cab10341 0xab420241ab8baa 0x23ac09b81a7091a 0x3f405280130cd6) (w 0x16f44cb41378236 0x6841fc8838834f 0x168c0d389750dea 0x293c61241a19562)) (q (w 0x13ac4ce83390cfa 0x1ae418082b71336 0xc0c35989071342 0x4dc4b1837f15fa) (w 0x2ac447586750342 0x4433586691332 0x4de08d80fd014a 0x1a5a0d0c249052d))) (q (q (w 0x19f43f58a4d1c1a 0xc0427589950a6e 0x2bf418189071342 0x2664475867506fe) (w 0x3f4052866b0cd2 0x14dc4ca42ad8236 0x26842a887ed0847 0x23ac1568963026e)) (q (w 0x20e209bc11b0cd6 0xc140ef8b731942 0x16fc2db8907133a 0x4dc4cb81a712ea) (w 0x4de334866b1332 0x1fac156ca4d182d 0xc042fb84258cfa 0x260c4bb897d12fe))))) (q (q (q (q (w 0x19f2225c8e71206 0x1236180803f1532 0x2fc4277c6f9100d 0x24042fe8c1705fe) (w 0x242c48789151212 0x29ac085451991ba 0x1c86180803f0cfa 0x23942fe82fd0849)) (q (w 0x23bc47c88ed11e6 0x1fac2fe82ac884b 0x25e44c1897712fa 0x109418087210cfa) (w 0x19d42f286b90a32 0x18c0e245198b46 0x2e74390c76f01aa 0x138442f80ab0a32))) (q (q (w 0x157c2cc86b309ae 0x77c0f288291042 0x46c16582cd03ce 0x2ac409b80f701b6) (w 0x260c59c897c8e47 0x2c1448a481392f2 0x308c34b4a63920a 0x29ac0c5897094d7)) (q (w 0x298c212803f021a 0xd8c0ad84c11026 0x293453482bb0672 0x14643f587f30156) (w 0x220c11681a50cfa 0x19d42f2865b04e2 0xc1418186b30b46 0x20e4650838505b2)))) (q (q (q (w 0x100c1fd84d5006e 0x166c2d084d30802 0x36c08d8ab10e46 0x22da0d2c13701ee) (w 0x92414c422d860a 0xda138c21b0432 0x20e407b81e1181a 0x18d431988288533)) (q (w 0x14666318766884b 0x17961a08d13134a 0x1464689465b937e 0x17945a645198682) (w 0xbfc4aa83670d5a 0x1796334837f12d2 0x17922d6c5ad0cf9 0xe1441485e58abe))) (q (q (w 0x46c478813701ee 0x2552391c669034a 0x52c62d465b8cb6 0x23c20a5c5010b8a) (w 0x19a40d2811b0cb6 0x288429b8d068cb7 0x1b6c02248138682 0x155420981f70dda)) (q (w 0x19f42b98579072a 0x29943dd86d7021a 0x200440288070e1e 0x26fc1a08a210a6e) (w 0x232444480db134a 0x62c33489550a02 0x196c1b6836b116f 0x6944aa811b11e2))))))) (q (q (q (q (q (q (w 0x80c15e465b8cd2 0x9940318151052e 0x18e1d483a7032a 0xef43b784bd0571) (w 0xdc1fe844909ae 0x20a40eb82030abe 0x6541d682651a7e 0x18c1ad835d1a12)) (q (w 0x18e18182cf01ee 0x80e4dc8c1d1349 0x26ec2d687eb149a 0x46c4df88f10a02) (w 0x65214bc1a50cd2 0xe9c1d6835d86ba 0x157c41c85ad84ca 0xa5c35c84250d66))) (q (q (w 0x196c4b48303059e 0x4dc07b811b0cd2 0x1aca14bc723034a 0xef2212c6b9084a) (w 0x1126224849508ca 0xad40d48db7135d 0x20045d184491a12 0x18c34f89b90406)) (q (w 0x157c1fe84251376 0x75c4df8829006e 0xb3c4b4890d045a 0xb6433c82ff0602) (w 0x23c409b80f7052e 0x19a40d287230236 0x4de04e80e480c7 0x1bc4086810f0e0e)))) (q (q (q (w 0x15cc1ca855503ee 0x29943dd86d70cfa 0x200440288070e1e 0x1464510836d06d6) (w 0x232444489550682 0x69629b85010316 0x25a448689bf134a 0x19b4335820391e2)) (q (w 0x1cc44ba42978cd2 0x10962d185c9156e 0x11260f3882109bd 0x2004510834112c5) (w 0x2684275867d14ca 0x253c4ca8907084a 0x18dc35986bd0892 0x19d414b81e70da2))) (q (q (w 0xb5c544811b0cd6 0x18c168830505b2 0x168c29b87ec852f 0x258c4ca85991342) (w 0x18dc2af848f11d6 0x80c2a881e70da2 0x19a4336866b052e 0xb6416b8a890236)) (q (w 0x80e03182d1060a 0xa5e36e855f0891 0x109626f84030e3d 0x5a32dc6af0405) (w 0x2c0400687910296 0x18b4103800b0e92 0x196c212826f0c6e 0xa5c1698a3505b2))))) (q (q (q (q (w 0x80c1c283670236 0x265214bc0631512 0x196e4a789a10a32 0x3c005800d0fed) (w 0x258c17f865a8cf3 0x46c335829711d6 0x80c1b380631512 0x26642f2876480c7)) (q (w 0x19a4335806311e2 0x18e10183850236 0x79400686371859 0x100c005803a8407) (w 0xa0460342978802 0x9640bf86ee8bcb 0xe341c7814108b2 0x29646ef82370662))) (q (q (w 0x1fd4526871b0dae 0x25d20a0c3410fd6 0xc145ff42379712 0x196e28c894e88b3) (w 0x13ac33e8a4f1441 0x23ac17f83410cea 0x32ca391c66b129e 0x15cc1ca855503ee)) (q (w 0x201c38787bb0dae 0x288429b8801100a 0x25d4426809b0316 0x1c8c2d18677034e) (w 0x26541a0865b06d6 0x22f40ae866d129e 0x266422c890710fa 0xbfc03183870cd2)))) (q (q (q (w 0x69e08d866b11d6 0xa046038341129d 0x266c4ce85c50bee 0x19a44cc861b0c5a) (w 0x116448381a70cd6 0x18c1c386691332 0x92415a41a78cd6 0xea41d286b91a7e)) (q (w 0x1fac5268bba85ff 0x26742e284eb0cfa 0x23ac48383010cea 0x1ae4359465b8cd6) (w 0xce432d86778c5a 0x5dc0b782cf05fe 0x69c4b18a390606 0x19a44cc84590236))) (q (q (w 0x268403183870cd6 0xefc6c541a78cd6 0x100401f841700f6 0x33c426f898307c6) (w 0x14cc3f889930f02 0x18b43f6867d0a62 0xb644df8cc517ea 0xe1c2b080f905a2)) (q (w 0x69c03186691026 0x26c65742ff8316 0x10043d586f1021a 0x137c2e4809103ee) (w 0x19f42bc880f19e2 0x1c3c53287bb0dae 0xdac4008805100e 0x14dc5108bf50c5a)))))) (q (q (q (q (q (w 0x19ac0d283410a32 0x6960c586690cda 0x43404d82751961 0x100401f807b03fe) (w 0x29a467884df1306 0x19f43f887f30e6e 0x23646628bf50c5a 0xbfc2aa81a5137e)) (q (w 0x574334866d0cd6 0xb4416c82d70392 0xe1c0d3856101f2 0x268a0d2c18b00c6) (w 0x2e243f58a4d1672 0x33c44d389770b92 0x26944d6862d0682 0xe1c07c82d105b2))) (q (q (w 0xd042778a2083ef 0xbc0168899021a 0xb640c581f7034a 0xe1c0d380f905a2) (w 0x239a0d2c66900c6 0x2994678867d0b92 0x18b41a08a211002 0x69447888f911da)) (q (w 0xb4416c811b0cd2 0x18c1c381a701f2 0xaec19c8a20834b 0x1fac0d480c9149a) (w 0x17245c4848d00f6 0x137c4a585210802 0x18b44a884d919e2 0x2554471895d17ea)))) (q (q (q (w 0x46c3348675034a 0xb4416c82d70392 0xe1c0d3856101f2 0x138426c41a580c6) (w 0x69c07c8561034a 0x16f448541a580c6 0x2004532867d03ef 0x33c42708a211206)) (q (w 0x23fc48484d90682 0x69448689150c5a 0xb4418282d90cd2 0xe1c0d3856101f2) (w 0x165c26f41a580c6 0x1aca17fc56101f2 0x19d417f85978d7a 0x165a32dc561070e))) (q (q (w 0x20c33a865b0c76 0x6941c385610102 0x69c07c82d71512 0x8a0d2c063070e) (w 0x259c59c83c50696 0x1e0420c8417089e 0x2e243f587f1149a 0x26c2e4803f091a)) (q (w 0x10041fd87a912be 0x25c44b584e107c6 0xbfc4a484d909be 0x23944b4890117ea) (w 0xc140d288711162 0xb5c16881c905b2 0x69c07c85611512 0x46c3348063070e))))) (q (q (q (q (w 0x1974126829480c7 0x18c441c411b8cca 0x20e416941a58c5e 0x1b74181837b034f) (w 0x3dc26f424d86fa 0x1af60c28cf88cb7 0xefc391c4370779 0x1fb63e88b2f17b6)) (q (w 0xc2c2e788a715f9 0x10042d047f383be 0x204e3bd86e48fef 0x102414c351071d) (w 0x13dc4734a35870e 0x2e447c4a6389f6 0x22ba54ccd95054a 0x29343a58a9906a2))) (q (q (w 0x168c531867d0fd6 0xe1459986390b36 0x22be0ef8a350406 0x2b4455887f7006d) (w 0x2a531ca3505ae 0x2a9a54cc65b0abe 0x1ec400b84e10e5a 0x3c26e87ab0f12)) (q (w 0x173c31b8ab10d62 0x2a642ce85a10b46 0x28d45318385052e 0x3e455846b183be) (w 0x2afe200803a8e5b 0x2e44a48d7b12e1 0x257c27b88e51603 0x80c1c28b33115e)))) (q (q (q (w 0x22be35881df146a 0x17d419d80b910f5 0x25944d489ad11da 0x22bc4d189a712a2) (w 0x80c1c28b330fd2 0x2bf435881df146a 0x1ac451a8203070a 0x18b46e746b183be)) (q (w 0x1054324838c915f 0x29b43c086d70afe 0x1fac3f887f507a2 0xf8c2d1867d132e) (w 0x22bc2d0859b133a 0xcec31b84f70cd6 0xd9c1c2894f0cf2 0x19ac57f896303be))) (q (q (w 0xa9419d894e882b 0x170c33e87eb0e96 0x23ac05c88af133a 0x105416787030c93) (w 0x258c27b81df03de 0x1ac4335897515fe 0xb5c0768648882b 0x2bfc4b18415070e)) (q (w 0x19ac358897509ee 0x77c508441583be 0x1ac631b8b6c8c93 0x1fd61c380f305ad) (w 0x166a582c5f719c9 0x2cbe0ef84150baa 0x2b644b18b051341 0x266c07688eb0172)))))))) (q (q (q (q (q (q (q (w 0x19e41c3862d133a 0x17543588b2f0c72 0x19ac20a864903be 0x18e433c838705ae) (w 0x175432486b1165e 0x105633581df082a 0x23c44b485331175 0x14342a8876d134a)) (q (w 0xfcc26d84df040e 0x2cbe33586691332 0x2b461c281db15a1 0x2d3600583f71531) (w 0xc2c4b48ced137d 0x2664599889711e2 0xe1c3358669082a 0x10544cc8ad1169a))) (q (q (w 0x322a5a6c66b0cd2 0xa943a889a51466 0x23c419d84fb0172 0xb4c4b4831112aa) (w 0x2d343c681d7146e 0x2cbe3348415165e 0x2d3600783fd040d 0x2d341c281db05ad)) (q (w 0x19ac33484151332 0x12dc1e889ae96db 0x2e415287511466 0xc444aa88f10676) (w 0x75c51b82d312d2 0x25ec27b8b6d0f1a 0x1e363348415165e 0x2db64d785bd0cf9)))) (q (q (q (w 0xd44152874b0fd6 0x23c44b480b9137e 0xe1c1688b330616 0x13dc33589990f1a) (w 0x19a420a8b2f12f6 0x25546e589a48f1b 0x9643fc4b73937e 0x2c3c1988ccf071a)) (q (w 0x1b6436b83cd199a 0x201c4b487970e9a 0xd9c1bf88010ff6 0x2554599834716de) (w 0x11cc2af84d90a42 0x4c2588675080e 0x25ec27b878d0a7e 0x10543358999165e))) (q (q (w 0x158454c4b0f8cd2 0x2c3c4df465b8cb6 0x26643c68ad10cb6 0x196e3358669082a) (w 0x2dca3c6c2870425 0x196c07888f109f6 0x19a420a866b1332 0x23c41bf8b32882b)) (q (w 0x19a4335899912d2 0x13ee20a82f905e6 0x77c57f83af11c9 0xebc1bc8962875f) (w 0xbcc17c84fb03be 0xebe335841505b2 0x80c20ac2970b41 0x28d45218ca10e5a))))) (q (q (q (q (w 0x2a9c49444fb83be 0x19f43f58a6d124a 0x13dc457892b0b86 0xb640ef8649123a) (w 0x2484334892709f6 0xebe3358063075e 0x298c1c286ad0829 0x293c6ef4415946a)) (q (w 0xb6448d88df1712 0xe146508afd1666 0x170c2fb84150406 0x22bc4958919125e) (w 0x24740ef8a351252 0x18c33589210c92 0x19260ef841489f7 0x2bf42d084d50b2d))) (q (q (w 0x22bc1c2863917ea 0x19d451a86490406 0x1c0c07e464983be 0x2041c28ca117ea) (w 0x27b46aa465b8022 0x279c2d98801043e 0x2e6a10fc5f506a2 0x1f544a785ef1722)) (q (w 0x279440088030e9a 0x2a3c30d899b0bee 0x267400a84050baa 0x258c4d081df115e) (w 0x3f4041866b15fa 0x19240f78bff0e06 0x87a4f6c01109f6 0x168c4cb899b0c36)))) (q (q (q (w 0x258c4f687c70b42 0x77c457899d15fa 0x13ec324866b1342 0x2e445cd8330843f) (w 0x20043fd874d0db2 0x258c19d899713ce 0x87c1b3837f129e 0x26840ef88af133a)) (q (w 0x87e27d86490cd6 0x166c1fc85a3046d 0x11cc31b81410b42 0xe1c475894f0cf2) (w 0xb64381896306ce 0x87c1698a3705ae 0x77c0f7865b1342 0x192443e88bd106e))) (q (q (w 0x97c649421f8cd6 0xccc1c7840f078a 0x15fc33e81b30662 0x35545c386d90dae) (w 0x1fec4038ba314ca 0x181c4f388011006 0x1ea44ba89970136 0x166c1ff83f90b46)) (q (w 0x19e423986370b42 0xd9c1c28387129e 0x267443e88bd106e 0x192433581df115e) (w 0x8de27d835105e6 0x17544cb8b8f12e9 0x2e2212fc2f30b46 0xfd453289750b86)))))) (q (q (q (q (q (w 0x30943fa807b1002 0x1674547899b13f2 0x2ffc38188eb04be 0x7bc1798351046e) (w 0x77c457899d043e 0x13ec324866b1342 0x15fc2708b54843f 0x175435842378cfa)) (q (w 0xde410f896284bf 0x87e335864903be 0x2df4207c1db05a9 0x3c4652831109f7) (w 0x130c0ac80d28c93 0xe141c3800e81a7 0x16f45328b888cb7 0xd1c51089af1002))) (q (q (w 0x25ec4df8955134a 0x192447882f907e6 0xebc4c583fd0cb6 0x87c493866b1332) (w 0x332232dc0630cd2 0xd5c1a28a051ae2 0x29b4526874b0e22 0x16f417c8b890fd6)) (q (w 0x1d1c0494703868e 0xe5405a86e90c96 0x19f422885771622 0x1eec36b82a50546) (w 0x2014403874d14ca 0x62c28082f91002 0xde4510896908a3 0x7bc2a88b7d03b6)))) (q (q (q (w 0x192447888c91086 0x19ac4cc83af1316 0x249c4aa8347134a 0x87c33489bf00c6) (w 0x25ec38189ae8c97 0x255432584d70a0a 0x249c32488f1137e 0x210c335899900c6)) (q (w 0x87c4c588c91112 0x196c1d88669075e 0x6a42d182188c97 0x1d3453282a30cfa) (w 0x14140258d230ed2 0xb3417988f109c2 0xcec65284d70592 0x25545be820712d2))) (q (q (w 0x192c1b3838506fe 0x266403189270cb6 0xebc10f898b0cd6 0x1414550464b8cd2) (w 0x26fc0a08b6c8cb7 0xbe446488891086 0x25541b38063124e 0x140c239837f12d2)) (q (w 0xe143b2865b12f6 0x262c65288f1070e 0x19a43358999075e 0x127c3fc4141843e) (w 0xdac1a285791622 0x1d343dd86d70aae 0x201c228818b0a32 0x25a40128801100a))))) (q (q (q (q (w 0x1ae41a385371442 0x18cc35989bf134a 0xbe433488c91086 0x3092381c4730a06) (w 0x1fac52689bf068e 0x1c0c4dd85c31712 0x329447882f903de 0x19ac4cc83af1316)) (q (w 0x5044dc8063124e 0x87c4aa821f0cd2 0x5ac6a241418cd2 0x269429b8519116e) (w 0x249c17c89bf12aa 0x25a40c584df00c6 0xebc4c58ca511e2 0x87c334866b1332))) (q (q (w 0x1d9412b81db06f2 0x140c3258141080e 0x262c652840b11e2 0x19a410f8999075e) (w 0x101c26f41418cd6 0x102c0a0808301f2 0x19ac334821f1332 0xa2410b41418c96)) (q (w 0x30fc2c289cf0352 0x17f459c88011746 0xefc20f841d135e 0x26fc1a880d31372) (w 0x1d9414c837912d2 0x135c26c80f901ee 0x5044bd85050cb6 0x18c4938675194a)))) (q (q (q (w 0xebc10f898b1332 0x1a5a0a0c66b0cd2 0x26fc1a8853708a2 0x2ccc1bc88f112d2) (w 0x1d944d2838503b6 0x5042a885610abe 0x249c4cc88431192 0x19a433581ef043e)) (q (w 0x27bc2c1414180c6 0x29345b78954842f 0x1ae41458664843f 0x17144b489bb0c6a) (w 0x19f40c584970b46 0xa2628085730ade 0x1bc43fc843b0d8d 0xa6646488891086))) (q (q (w 0xa6421f843919fd 0x23244448843199e 0x27c09c81ad12aa 0xa94151852b0a52) (w 0x1fec3a68719069a 0x25a41a88ae51002 0x1fac14488f11936 0x14dc10f87670f6a)) (q (w 0x269412b8385137e 0x15442b0855f0eca 0x243417b866b1332 0x18c33489270282) (w 0x13842808d168513 0x1fac10f89be8533 0x243417b818f0cfa 0xa6403189270282))))))) (q (q (q (q (q (q (w 0x19a433589990512 0x87e43f89ae831f 0x26fc0c785371349 0x1c4c199418f8cd2) (w 0xa661a380770513 0xb5c53184d51899 0xfc1ea434d83ce 0x21bc47c437988be)) (q (w 0x2ddc3bb837911c6 0x160c2c0807508ae 0x28740dc82a303fa 0x254c54289b680eb) (w 0x1d658e80751346 0x25444ab8c1d12b1 0x29b41d8807486f3 0x1d2c3f88737149a))) (q (q (w 0x168c270867d0fd6 0xebe29d8ae480eb 0x23fc4848a851229 0x19f43f58a4d00ea) (w 0x1d62d184e10282 0x50403a82f71ac5 0x246c33b892a80eb 0x107629b8a591702)) (q (w 0x107e33e87eb149a 0x248c49788df0602 0x1d447d89291232 0xe407884e10b46) (w 0x137c26b85990392 0x80c14b8a631532 0x63c34f86a10d46 0x107a03ac0630282)))) (q (q (q (w 0x248c497891d0b92 0x107e47d89291232 0x19dc1968ca51845 0x19d45b78077178a) (w 0xb6426f83fb083e 0x3e426c84e105a2 0x5040c786a30d42 0x19dc4ac443980c6)) (q (w 0x14dc5728b811292 0x107c21c895112ae 0xb4416c84df07f6 0x1a8407c84d909c2) (w 0x18c0a0818f0d46 0x329c0fb89028873 0x10e44008a650cfa 0xb4416c84df07f6))) (q (q (w 0x1a8407c84d909c2 0x7de0a0818f0d46 0x25c20e5c1cb1229 0x72c585848d1996) (w 0x260c33e87eb0e96 0x7dc48a8cc512ba 0x138416c83fb083e 0x136416884df0392)) (q (w 0x1a8435180f9146a 0x72e0318141031e 0x7de47c8c3b1391 0x1076494841d1245) (w 0xd1c2988c1b1845 0xde61bc841d16de 0xde40fbc1f71229 0x1fc4526874b0f02))))) (q (q (q (q (w 0x220c33e844b0fd6 0x168c078832d0cee 0xf8c1fd84d305b2 0x346c65086f505ae) (w 0x1a7c0e5807503ce 0x63c33a86a30d42 0x1c7a03ac0630282 0x157c35786ab069a)) (q (w 0xbfc22441cb8ac2 0x1acc196c72d05ae 0x80c1668414869b 0xe141c386ad084a) (w 0x1d40e5834d06f3 0x2ce44cb4075831e 0x1d344378996831f 0x63e1a3818f1002))) (q (q (w 0x63a1a6cdd31911 0x266c0a0890705ee 0x1d4490894f1342 0x3612031c66b00c6) (w 0x376a03acd5b0bea 0xf445d541418bee 0x142449b8c2314d6 0x24c426c89470682)) (q (w 0x24d414b856101de 0x2fdc3168cf10b32 0xe2c173867b127a 0xbb40ec81dd0b9e) (w 0x18c33682fd11fa 0x10562af86d0831f 0x23f42e7818f0b35 0x18c176862d05fa)))) (q (q (q (w 0x157c41c418f8cda 0x10765ce8a0b0ac2 0x10ba20ac5610829 0x2a1c49a436186c2) (w 0x2fdc31685a30b7a 0x18c336893d05da 0x19f427084d6883f 0x10e60318bf714ca)) (q (w 0x7a221dc4fd1715 0x10ec60b443f84d6 0x251c6788c51126a 0x2fdc0c7841f1276) (w 0x19b403182ed0c5a 0xc040988724831f 0x347c295847d0ae6 0x2e4c3dd867d0a52))) (q (q (w 0x1fec4028a650e32 0x24f46288aef1002 0x14dc43488a91046 0x18c3368941128e) (w 0x1fa447e89310b92 0x161c49d84fd04ae 0x63c2a885610abe 0xbb43168cf1126a)) (q (w 0x107e336806317ee 0x24dc21c88010d91 0x3ec08a85090b4e 0x7a449e80110346) (w 0x168426b85a30b9e 0x25042128403156e 0x19dc56383830b0e 0x24cc4a3862d083e)))))) (q (q (q (q (q (w 0x18c5fb82ed031e 0xfec0d5418f8cda 0x107e0678b5c8357 0xefc1e88439926e) (w 0x11260968c7a8877 0xbcc173843b122d 0x112419942f39266 0xb6415e83391262)) (q (w 0xf2c155867d0156 0x22a441184f307a6 0x299429b89dd10d2 0x16040d487fb0db2) (w 0x181c60b88011746 0x24f40c78943128e 0x382a155c0630cda 0x24dc20f88e118a6))) (q (q (w 0x6dc0d789170556 0x2e8c532858116a6 0x277460b83bf1002 0x23f42e2893d0c0e) (w 0x251c29b818f1286 0xaae336806317ee 0x1fac5268b811281 0x24ec29b818f1286)) (q (w 0x1c9221dc0630cda 0xaac49d413d827a 0x2382155c66d00c6 0xefc48b84f30872) (w 0x15fc6ad867d1c16 0x17145fb8ba314ca 0x18c0c789430bea 0x1a54400893d0cda)))) (q (q (q (w 0x25044a383410bee 0x250c47e82fd1262 0x10e63368063031e 0xdde039876306ed) (w 0x14a4295844102ca 0xaac12b88691152 0x24ec21c89470a6e 0xdda225c0630cda)) (q (w 0x2502228c16b1bb2 0x2e1c38c84510896 0x22a460b88030ff6 0x23f42e2825710d2) (w 0x251c0c789430556 0x18c336893b0872 0xaac303893c8557 0x18c0c78943128e))) (q (q (w 0x58460142ab8cda 0x13f45ad8b230af2 0xf41094161894a 0x6a43bf82d90832) (w 0x10ec5d388010cfa 0x14dc60b84a509fa 0x6ac49a85b71276 0x2fdc4a38607050e)) (q (w 0xf8c0c78943127a 0x77433686390b42 0x10e603182ed0556 0x2ac0678b05122d) (w 0x24dc5c4823711c2 0x29942bf8af705e6 0x25046ef88011746 0x16dc4a386071262))))) (q (q (q (q (w 0x6ac49a893d046f 0x2fdc31c82ab03ba 0x250c21c893305da 0x6ae3368063031e) (w 0x1b7a155c5091905 0x251a179c1890316 0x3bc41c44398c0e 0x10ee26b84d90806)) (q (w 0x251a225c1c30579 0x8dc5fb445f93ba 0x19b4499818f1286 0x19b4031893d00c6) (w 0x193c30d85a0846f 0xa0417689410bea 0xbf433e87f1170e 0x63c4a185c509e6))) (q (q (w 0x2382246c66d00c6 0x10b41b3850d0296 0x125c30d83bf0b2e 0x19d45d9864f0afe) (w 0xf420a87eb14da 0x24f424681c903fe 0x1cdc14083fb170e 0x13cc17e867d0fe2)) (q (w 0x8dc49a841d126e 0x24cc1768bf70356 0x63c4a188fd0b8a 0x24f421c866d00c6) (w 0x19b4031818f1286 0x3d607a84de807b 0x382c3f58a6d0fd9 0x3bc47082e7127a)))) (q (q (q (w 0x28440ec87e3040e 0xf44a0818f1286 0x161c2b080f50c36 0x24d41fd81ab0c6e) (w 0x2fdc176866d046e 0xf42ea8a8700c6 0x2fdc1768237126a 0x245a01ec66d00c6)) (q (w 0x14ec49d40f583a6 0x2ac40ae84448297 0x17544a085990c36 0x2004532867d18a6) (w 0x52c5d78693126a 0x138443488a91046 0x251c49e86070b6e 0x81e0c7894305da))) (q (q (w 0x8de28688111269 0x24f411b820709bd 0x63c4a18bf7128e 0x24f2103cbf709ae) (w 0x63c4a1814b175e 0x81c1fd893509ee 0x52e4a38bf705da 0x81e2af85610b0d)) (q (w 0x187c31081f302c1 0x1eec33e864d1646 0x20145d38a65170e 0x305c29b88011006) (w 0x12941c589411276 0x21a445484fd007a 0x24dc5ce89350b86 0x6ac10382ed0296))))))))) (q (q (q (q (q (q (q (q (w 0x181c0c7894317ee 0x24f40c78943128e 0x52e0e0872a807b 0xf6031866d0079) (w 0x18e14985cf0435 0x6042b981690219 0xdcc1ba89de82c3 0x194033836482d3)) (q (w 0x6ae2e58ac2831f 0x267a103c03d1259 0x8de01e89450ce6 0x24fa173c03d1395) (w 0x24d44a1894117d6 0xdd6337893e85db 0x123641a84399272 0x13de4c284f511d5))) (q (q (w 0x13dc27184ed11d1 0x13f667688ee89ef 0x26ea281cc4711e5 0x19bc4df45a78cde) (w 0x251a2e4c9a10b8b 0x19ae4df864b8ce2 0x243a336c31f1801 0x160c61f89290372)) (q (w 0x19ee29f89888b07 0x19f601e866f1379 0x25b44958cd311e9 0x19f44cf46ab92b2) (w 0x348c478467d807a 0x1b7e4aa8969124e 0x484091815101ad 0x2604274899e81af)))) (q (q (q (w 0xe14006412393a6 0x17d44e44703870e 0x1c7e5e289b7138a 0x1012395c28112cd) (w 0x19cc4ce4737899e 0x26823b1c9430e8f 0xd4449247a98cde 0x19c1b147e992ce)) (q (w 0x319c48a406580ca 0x1fae4ae892f12e2 0x27223f6cbc50d29 0x1fc64db89c51aa6) (w 0x275245bc30310bd 0xb6c4b749d193a2 0x19e24e8c9d1128a 0xf459649d38ce6))) (q (q (w 0xc7415b49d58016 0x258c337896893db 0x256c06c892c93f3 0x256406c892a9423) (w 0x3dc1fe803a946f 0x2032527c4d71072 0x286a531c00f0016 0x236c48c4a658d76)) (q (w 0x274e4e9858691b7 0x247a54cc0850711 0x249c48e89291a76 0xcec1994aa19256) (w 0x2b0e5e48984954f 0xaea0fbc1f71305 0x30944c74ad19a12 0x2bde34b853f131a))))) (q (q (q (q (w 0x1d922f4c5e90661 0x19c43b24afd8cde 0x2c2e68482bc960b 0x259a587cd09056d) (w 0x246a596c95314b2 0xcc2597c3470682 0xae2389cb6f0e26 0x2e044ab4b33860e)) (q (w 0x2d6e18282b896ab 0x221e5b788871255 0x1c4a5b6c6b714e1 0x18746ed4713965e) (w 0x25042fb894296e7 0x2e26339894696ef 0xb844924b8b9342 0xc6c15b4b8d927a))) (q (q (w 0x1a5c5778be2971f 0x6e44974b91965a 0x218c6e481209737 0x13d44c84863824a) (w 0x78441c4bab91ee 0x2eee16882cf006e 0xad25e4c9d1040d 0x7742d04bf18386)) (q (w 0x2dbc4954bf78c72 0xbe44704c0192b2 0xda44b042f985c2 0x303605280369807) (w 0x24da395c72b1215 0xda44a14c039806 0xd444a44c1b92da 0x25a46e1890c985b)))) (q (q (q (w 0x241464a89609877 0xc1415a4c4d91d2 0xdc01c8a5098a7 0x257429f894c94a3) (w 0xae41ce82ba98c7 0x31ee2fb864e873b 0xb52645c48f080d 0x25b2649c6d11072)) (q (w 0x2f8c2fb895914b2 0x20e264dc6970d26 0x30b448c4ca781da 0x2b944a44caf965e) (w 0x32c634b8b2f1232 0x2612659c53f1391 0x3236646897509e2 0x24fa662c4e31771))) (q (q (w 0x253a664c96906d2 0x276c2bf4ccb8cde 0x6e46b38c66999f 0x25a4633892699cb) (w 0x26e267cc9af121a 0x2ce267fc9410ce2 0x263268bcc3f13b6 0x17f44b54d1b8a7e)) (q (w 0xd446124d3b92ce 0x32ce659898e9a7f 0x30925cdcb9b1229 0x266a5bdc5f716f6) (w 0x124c3314d538ce6 0x19bc4cd46638912 0x24126b3c9b91ac7 0x24da6b8c91f0372)))))) (q (q (q (q (q (w 0x15b447c4d7b8a7e 0x260c4c98915136e 0x364e28a8c829aff 0x2cfa6bfcd7f125d) (w 0x361c4004da58f76 0x36d6339893c9b57 0xbd40124dbb932e 0x256449588f50372)) (q (w 0x370648889c91366 0x370e01d803709b9 0x25ca6e4c74d0475 0x19c44a24dcf894a) (w 0x324a6edc03d137a 0xd444964be597ca 0xc6c42f4c9392de 0x379e31986b29bc7))) (q (q (w 0x237a6abc4a51aad 0xcc26f7c2f70602 0x3a401b4df3868e 0x17961a085e481d3) (w 0x32464e08c910c99 0x36da6fbc3f30075 0x29346fe4e038372 0x6242bc4e0594da)) (q (w 0x9ee13d8ddc9c0f 0xfcc12688971775 0x422126c30307ee 0x23c1c9410981b6) (w 0xd1c4ab4bbb811a 0x276c1ab4ddd9252 0xfac20c43578a9a 0xfae048808b117a)))) (q (q (q (w 0x1536048808d0af1 0xc2c04c889714a1 0x29462898c8293b7 0x38260a88153056d) (w 0x84a0eac1d50f19 0x9a125c24f0496 0x35044ef478d8166 0xda6a0c6250c7e)) (q (w 0xc8c1d64e0b81d6 0x377c36489609c1b 0x318c33d8d1b0bfa 0xe24359467b9722) (w 0xe2604180850c66 0x1e22631cc671209 0x22d268dc00d001e 0xe92708c8c907d6))) (q (q (w 0xe0c4554e13851a 0xc5c5874e158702 0x181c1a0896c961f 0x385e349869711ae) (w 0x2d564438b551801 0x300604180810c75 0x38664b6833b1255 0x24dc48b8cb511c1)) (q (w 0x93c0a780689c37 0x2a660418a98829f 0x38764cc861d1339 0x252270fc18b11e5) (w 0x38864ac88ff1652 0x302e13c86251815 0xd046ef83690511 0x1f6e3e787da8513))))) (q (q (q (q (w 0x2ec3c64e238c9e 0x334e1b48cd28f1b 0x19e2712c2dd1259 0x4c07d4e278cde) (w 0x333e66786c89c53 0x33c190851510c5 0x38ae0d48b4090c7 0x346a5f4ca9117d1)) (q (w 0x17944b04d1b8016 0x303442f4e2d920a 0x38c60f58d7c9c5f 0x2672719c6711285) (w 0x19cc47e4e358cde 0x303e6078e2c9c6f 0x38b616e82f511c1 0x160271ccb531219))) (q (q (w 0xcec3b04e3b9b06 0x38f628b8c7c8ec3 0x263a71fc0f71631 0x2ff448d46ab8d56) (w 0x266a720c92511f6 0x24844b1890700ea 0x16d44854e43932e 0x391e2d58db69c8b)) (q (w 0x352724c3290d19 0x53a053c0a7029a 0x29c15b82b900ca 0x3562d48d16814f) (w 0x2b0a0a6c4fd1249 0xc24325414f8a1e 0x21fc48244fd925e 0x392e4c4891f131e)))) (q (q (q (w 0x2392726ce331375 0x1a22727c2db05be 0x30544c24e518612 0x23941b488e0982b) (w 0x393c17288de9ca7 0x395e194868e9cab 0x39665b78a911b11 0x396e4bf85b11205)) (q (w 0x396c2da85af1221 0x397633789629cb7 0x257c40cc5f51031 0x45458c4e5f92d6) (w 0x398e0c185729cc3 0xe141384e658ab6 0xe52733c09903ae 0x227a734c08d011e))) (q (q (w 0x94c500489f8646 0x335e2268cd69403 0x274239bc48f0e6d 0xdec39e49d18536) (w 0x39561c58e548e7b 0x2d7a0f3c1e71041 0x14cc3e148218b9a 0x22ce27a88b28f87)) (q (w 0xbca02fc5b500bd 0x1694605401b8036 0x2d7e28b8b7885e7 0x6a5bcc6390de9) (w 0x4471f401b811a 0x15f627f857c9817 0x1b02389c29b0e25 0xdb455346c18176))))))) (q (q (q (q (q (q (w 0xaa417781be9c7f 0x1afc39480b3054a 0x2fb20dfc6e10dca 0x2372154c5d70a2e) (w 0x39ae19d8ae318ce 0x2632736c5dd17cd 0x6cc05f4e6f8c3a 0x2fe16d8201054a)) (q (w 0x2c007800d0f55 0xc9c28b8d988f57 0x11a6234865e9b33 0x2b8c4774e718cca) (w 0x176472b4e7392ce 0x30261928c089ceb 0x245a207c311081d 0x62c6834e778ce6))) (q (q (w 0x39ee33989409cf3 0x39f628b85d70d19 0x145c724c5dd1c91 0x3a0633789ae9cff) (w 0x243a741c2790c9d 0x3a165d9864d0c3a 0x1b8a6c2cd8515cd 0x61c2b94e079c0e)) (q (w 0x15142a1882c9d0f 0x129441686549d13 0xdbc13c83929d17 0x3a3e1a88c949d1b) (w 0x2ff264bc5af192d 0x18746034e918c2e 0x26dc4d885b10502 0x3a4e4d789671216)))) (q (q (q (w 0x2f8274acdd3101d 0xc9c28d4e978d6a 0x2dfc34b4e998d0e 0x3a760a981949d37) (w 0x3a861d68e9f874e 0x3a8e01b803905a5 0x2aea752c6dd05a5 0x397c4b34abb81e2)) (q (w 0xb8c47d4e5f92da 0x15f44874ea785b6 0x3aa64e0897d11e6 0x2452755c3131825) (w 0x24bc4b889c900ea 0x171c4bd4075938a 0x396e72d89bb121a 0x296a756c3131b39))) (q (q (w 0x24da757ca090dba 0x3ac64b088e905ca 0x12ba759c3211559 0x3ad6219843108ca) (w 0x23a275bc3291559 0x239a75cc4f109fe 0x3ae675c897309ea 0x304640680fb1821)) (q (w 0x259a75dc5fd1251 0x176475b4ebd95de 0x3b060ed821a9d7f 0x3c418a8ea51931) (w 0x3b0e2858d9c9d4b 0x307a762c1ed0435 0x2d1260fc3250d76 0xdc26f4ec785be))))) (q (q (q (q (w 0x23143774ec98076 0x1bba765c83f110a 0x1bbe423888d119a 0x3a825e5c46f1795) (w 0x69a145c28b06f6 0xc3c752828b0da2 0x177475b41a78d76 0x1c7c74989b29d43)) (q (w 0x35ec748869c9d27 0x251c499894311fa 0xb6c74d4d7b8ce2 0x3b3633889329d23) (w 0x39144d74ecf92d2 0x24ca722cac912f2 0x3b4e4b18ed18ce6 0x2ee276ac5b11651))) (q (q (w 0x2e947494ed789ca 0x167234ec71f0d3a 0x167201cc4050072 0xe2248c59b0922) (w 0xe62e9840513ea 0x2e962ce88770b31 0x25f276cc31317fd 0x9bc2cd4cdd99ba)) (q (w 0x2152137cba50dba 0x36dc66e4edb864e 0x39ce739898899bb 0x23d4488856d12fd) (w 0x1d44db4edd9366 0x9a4132859a80eb 0x123c249859884d3 0x45e08b80489dbf)))) (q (q (q (w 0x1662770c6bb143d 0x263a771c63707fe 0x185c5d94ee5989a 0x3ba670481969dcf) (w 0x23e2775c32110a9 0x25c448a89830afa 0x3aa6754896a9ddb 0x217a5b5c62d16d5)) (q (w 0x171c47f47218e42 0x2462777c94b12b2 0x23fc4ab895d0282 0x2ffa0a0c94912b2) (w 0x3bc60ef8313114e 0x2bf45b5c5cb16d5 0x3bce3b388ce95fb 0x3bd628885dd0d0d))) (q (q (w 0x255277bc3510545 0x14546d64cf999f2 0x3be661c848c9b5b 0x1d3436b8ef711a5) (w 0x2982469c801100e 0x21fc4b34ef78a22 0x3bf633788ea9df7 0x3a2277fc5bb13b9)) (q (w 0x15dc2bc8b230ab6 0x12943da87dd0ab2 0x2dfe5bf80428ab3 0x65c0a881550981) (w 0x5565d18a5e82a3 0x3a420cbc7e91d25 0x250c4958e8986a2 0x3a4e17788dc9d23)))))) (q (q (q (q (q (w 0x9c2780c87f1201 0xd445bf4f0383be 0x3c1635a8c8496ff 0x3c1e49a867312e9) (w 0x167a1c7c189071d 0x288c6ad459f83ba 0xf44e34f0998ce 0x26d42fe89ca9e17)) (q (w 0x2c8c48e4f0d9386 0x1fac4db4f0f9256 0x1fae3a58a4d1722 0x27244e28bdb136d) (w 0xe9410282549e23 0x16e44da4205851a 0xf44c089c704ab 0x170e2e189789e27))) (q (q (w 0x26fa207c385081d 0x87278ac927068e 0x3382147c28f0386 0x10ba1cfc39f0742) (w 0xef2217c5e10092 0x113c2b745e187ea 0x604698445588aa 0x3c5678a895499c3)) (q (w 0x660c582e50031 0x1fb62f689f10fd9 0x237a4f8c323185d 0x252217cc2f9153a) (w 0x259a54ec8e3164a 0x23bc485872b101e 0x181c4954b259366 0x3c5e2df8910985f)))) (q (q (q (w 0x2c764528b1d1141 0x7861c281e105ad 0x263a16bc1df0d61 0x17542cf4f199b9e) (w 0x3c6e1848ca08b3f 0x2c8a78ec6731269 0x31744b34f1f9b06 0x265c2dd890698bb)) (q (w 0x3c8e548823e9e43 0x36da792c3e30999 0x3c9e1e585bb0046 0x3424129815306c9) (w 0x182129c3a7075a 0xcf41c640618682 0xcf65dd882d0dc6 0x3a2a1b0c45d06c1))) (q (q (w 0xfcc58143658942 0x252c6a5895288bb 0x16de2db85c28943 0x25344a988c71295) (w 0x1176009845c8b87 0x2602463c67312c5 0x9544c04b03997a 0x347448942558b6e)) (q (w 0x3c5c4d945b7986a 0x239a61ac5b7138e 0x12844ab4cbd8316 0x255c1b489408943) (w 0x97e0ef825e9a3b 0x1b2a0fcc1a903f1 0x28bc2ff46cb8c42 0x4fc19e453d8a7a))))) (q (q (q (q (w 0xcf605b84b4827f 0x28be44f81a303d9 0x1b7a2e1c5c312b1 0x3bc6e346df9992) (w 0x4fe09f89de9b8f 0x23a2745c1d9115d 0x249a279c50109e6 0x2a9a280c9bf16de)) (q (w 0x2ff447f4aa78e36 0x303e60789929e2f 0x254a578c5d315e1 0x374c34c4f179e2e) (w 0x2414794c341012a 0x264c4a68937131e 0x37266e488009e57 0x3232725ce4b1299))) (q (q (w 0x3832796c4e118ea 0x2cbc48c4e0d8322 0xcec66681be965f 0x2c00687b0837f) (w 0x125c5d947b1801e 0x3c9c2bf4f2f970e 0x263a798c5f70bfe 0x2e8c6a54c0f981e)) (q (w 0x2004487890b1206 0x2642799cddf0bca 0x8ac2f84b039606 0x24c403b89169e6b) (w 0x254403b89229e6f 0xa046e6838c9e73 0xca46dc4f3b86a2 0x106c00d85789e7b)))) (q (q (q (w 0x1e6451387810f6a 0x14545a881248037 0x3152092c0d10642 0xdac6a3441b8636) (w 0x77c453427584ea 0x4c07f4b5197fe 0x75c10c44098812 0x3cfe01b80ff0382)) (q (w 0x7b404280810811 0x342422580688813 0x10cc218819308ca 0x112e19180471856) (w 0xa1c10d86dd0749 0x7b236ec0850102 0x1b7410d83a5059a 0x143428b867c83db))) (q (q (w 0x308c29989ac874b 0x145c57f82368dbb 0x86a7a0c3a50a1a 0x1a27a1c1dd050e) (w 0x10c42328d091c26 0x30ac1fa80cb0866 0x39c0ba819100f6 0xc8c023814b1e82)) (q (w 0x2a1c07f40e78baa 0x10cc061848b151e 0x39c41c83f90896 0xc8c02385d51e86) (w 0xa340f640e79e82 0x30341ec8d0900d2 0x3cfc1fb83e083db 0x540e08abd001a)))))))) (q (q (q (q (q (q (w 0x3fc1438ec087b3 0x10c41f883f31072 0x4441ec8c0d03da 0x11c06780c30196) (w 0x3fe0738f410646 0x3ac1f984d51d91 0x86c0e081db0812 0xc8c0238287113e)) (q (w 0x3ae7a0844b01ce 0x3ac41c83f70cf9 0x3d0407f844b14c2 0x3b424640eb81ce) (w 0x3ae07580ef01ce 0x19f2076c6dd0969 0x39c07580ff8bba 0x4440788dda8223))) (q (q (w 0x39e07585dd01ce 0xc8c06581931855 0xfd43b6848c81d7 0x136c2b14111801e) (w 0x7040ea800c8327 0x27c40c8819283ab 0x158c0ea8df701ce 0x11c19181210186)) (q (w 0x64e07389f10322 0x17542ee8a891bb5 0x39c023819318c2 0xe8c3368ec48327) (w 0x17747568c19073e 0x64419180470cfa 0x7b604280e713e2 0x1a40e1828d113d)))) (q (q (q (w 0x17541fc84330952 0x2ae40f680eb008e 0x370a0f6c19301ce 0xea143c4dd07e6) (w 0x7b40ea82870222 0x30c0c989f10322 0x39c02383230242 0x119414780688223)) (q (w 0x3fc62484311d6a 0x3d0c00783e081ff 0xc8c09080cf0baa 0x39c4f88191008e) (w 0x44407f811103da 0x64c0f681d5050e 0x3ac4f880c30322 0x39c19180470242))) (q (q (w 0x11c517821a8187 0x341c60b40eb8646 0x26b42998ab481ff 0x30a088c9931342) (w 0x2a0c11b4121874a 0x145c28680e70242 0x7640e340c38186 0xa4c1918063113e)) (q (w 0x812061c0470186 0x944122824f0706 0x227c36881910186 0xc8c7a1829300c6) (w 0x5dc2b14063808e 0x25fc700898e8187 0x39e27085170a2a 0x2c840738b69131d))))) (q (q (q (q (w 0x15cc400817d0f2e 0x13a429b8553182e 0x19bc4dd8eeb12fe 0x26ec7758315009a) (w 0x46413841218cde 0x36e40ef8a430ba6 0x26ec78d812110a2 0xc5438f89c90cde)) (q (w 0x37f44e441218f6a 0xc54536868d0b46 0x48451380e7149a 0x64e2e98ef08243) (w 0x1a22090c1211381 0x1aa427d41d58ba6 0x26b4299899283db 0x14cc4d142059846))) (q (q (w 0x14e474342459312 0xa3635d8a66850f 0x6e42dd86071aa9 0x27fc64584da873f) (w 0x130c06980a50026 0x5dc4fe8caa81a7 0x35ac4ff43a38106 0x2fc403443a58a0e)) (q (w 0xf862988a4087b3 0x2c521f8ccf51955 0x2bb2204c33b19a2 0x30b443d43a38746) (w 0x1764512443381b2 0x1196367810e8897 0x2b4a245c3410d31 0x2cac4b144a984d2)))) (q (q (q (w 0x18bc08d44fb91d6 0x1b766b489828cdb 0x269a43dcafb096e 0x227e4d189ad0bfa) (w 0x19b24fecc51128d 0x19b6202818d010a 0x24ec512c6731329 0x28fc5c58537145f)) (q (w 0x290e2e582050d6a 0x299e7178013186d 0x29642f80a50e41 0x3c12211c4231341) (w 0x290e5218a838612 0x2cb255cce2b021d 0x2af64b388ef1cf2 0x15ca569ce1f12d5))) (q (q (w 0xcc258ac18b191e 0x19cc4984331844e 0x15cc3da8a4d14b2 0x3c141848a430316) (w 0x172c50a8ed109da 0x23ca596cf050612 0xc844778a4315de 0x19cc4704bf19e0a)) (q (w 0x3c141908309165a 0x239c59088e8965b 0x2f5c51f84e10f2e 0x2fc435a8bed1002) (w 0x290c2e588ef11d6 0x25825f8cf050642 0x28fc4b3895f1642 0x15cc27d818b17ae)))))) (q (q (q (q (q (w 0x200440287970f76 0x2e445f684e10d6a 0x3c141908b2d17e2 0x290e2e58a151486) (w 0xa52596caef134d 0x39c414ac4ad00ce 0x9bc040811b0842 0x18b435981ab1532)) (q (w 0x172c50a86b517da 0x1544782831f0612 0x11ac2a7426f9486 0x49420f8c830843) (w 0x163c64b44ad8a2a 0x1dfc5c38b350832 0x15e43db87b90e6a 0x16bc252803f0316))) (q (q (w 0x4ec1ca458f8502 0x154c49d413b8312 0x14ac23d84469487 0x6000809f1a16) (w 0x189e22086270bd9 0x339c67880ef0349 0x2c365868c5e834b 0x261c4d68205175d)) (q (w 0x30ae40889ac97e3 0x2d8464c81711dd1 0x79405241718642 0x30b618d8d7d1472) (w 0x2e922fdc5fb1939 0x11a2624c4d502ee 0x9a625482690c62 0xa5673882950235)))) (q (q (q (w 0x3922234c6dd0965 0x11ac5e64c518a2a 0x3c12645c4c318bf 0x13b433c4c8f863e) (w 0x3400784e1101a 0x20344e94c978016 0x2c006800f09c2 0x327618a8ea293a7)) (q (w 0x275464b879113a6 0x274e007800d0016 0x3c006800b1939 0x1dc46e587d6992f) (w 0x3c006800b1186 0x325c3c882f113a6 0x1b445048d110e92 0x3c00587ef1072))) (q (q (w 0x141c40647d7801a 0x203457e8678901b 0x2c006800f0fae 0x1f5c1878ea28faf) (w 0x1f5e007800d0016 0x2c12146c5110519 0x161e3eb858716d6 0x298a3ebcbaf1a35)) (q (w 0x1f5c4554a63801a 0x161c00b89d30faf 0x230c299850b0f56 0x3c005880d0fde) (w 0x1f5a406ca63001a 0x5c4e988c30a66 0x34005800f0b0e 0x20e475788628faf))))) (q (q (q (q (w 0x3c006800b006a 0x3c243b84035901a 0x5c02c87b10e92 0xd468887890b0e) (w 0x34007800b03de 0x2c3eb87ef0f22 0x1f8a01ac00d001e 0x356c3398d111512)) (q (w 0x161c00b88391746 0x19e4006800b001e 0x6045934791901a 0x327c32685fb0d96) (w 0x1edc3ef8d1f0aee 0x1d243b887910f5a 0x1ec42a985f50afa 0x1d7401580351186))) (q (q (w 0x203433c89d30ebe 0x5c3c485b9094a 0x34005800f0b0e 0x5c01c8772802f) (w 0x2c007840b101a 0x20347134017801a 0x5e00b87650057 0x1eac0158a070ec9)) (q (w 0x2c01d86d1002e 0x5b2005c00d001e 0xdb42ae80e1154e 0x2752006c13102fe) (w 0x14cc65d400f8016 0xae0c28092802f 0x25f201ac61d1da9 0x15e201cc9790bea)))) (q (q (q (w 0x305a01dc18b09fe 0x318475a416d8c0e 0xfec2e88b9d0303 0x1b4c4bd41858a0e) (w 0xada2c3c8f11376 0xf4447346798612 0x1b4623684be8d97 0x35c23a4ce6f131d)) (q (w 0xcec1518e731cd6 0xe1c007475d8536 0x1d96338897a8ebf 0xe523b8c67112d1) (w 0xc4c4a047738c82 0x169449f4789921e 0x24e23c8c943127a 0x14dc5d447ab8cde))) (q (q (w 0x157c00747ad894a 0x5cc0cc47b18ac2 0x11c65180f114fe 0x1f5e38c87fa8333) (w 0xe141c382d7001d 0x107c235800485af 0x18b467840059906 0x1fbe1838c988fc7)) (q (w 0x15841fd859f001d 0x168c5bc480d8abe 0x244412f897e9073 0x1fd22dec5bf0b7a) (w 0x16f4488800f03be 0x16f64e389b30b7e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,57495804322383866304505198210952896531),(1,15089733908562725355524),(2,7969961830872748826777),(3,1121528812863496361),(4,9445854494552153841833),(5,136903023509662),(6,27506272422468054115672089),(7,13825851550),(11,3357690258173347528729),(12,84628054391829920510844948),(13,464162430310304853234579246152192750878760),(16,1603340847951945733),(17,2048711556803578913924463196241926),(18,4612100382032457539620),(19,2048733840631423137338152290746374),(20,1711436584656052269),(21,53175285961234361082316596293316878361),(26,111225344855154132972478505),(27,106663500767378),(28,109958746972232),(29,12986922203042607013913),(30,121),(32,968378385771577503),(33,14020088505352482988085),(34,145140367032329),(36,11275534473),(37,13423018121),(38,13423149193),(42,15089778950057228369924),(43,616566984871892039575342088351),(44,136903493427353),(45,9187564043775398912153),(46,14462675240287337824262),(47,812119798858020294168645279769),(48,115154796513254352259309609),(49,596757225156414555084433989785),(50,13758890173),(52,13691617436),(57,14942214005766452543494),(58,8855301945476361715822),(59,1711436585125765173),(60,14056981969857986076708),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,77378373754333815150731415),(68,959366237774971033),(73,6491123774564741343056225133461536),(74,96718677764131257345040425),(75,11363577188362450542617),(76,855785096552456355),(80,1252047979033092119),(81,4828646273487268707177574572442548048733716484),(82,64079857656638373778096279),(83,7822284279548522750104),(94,10182836931263069331474),(95,28135032820598249706795323529964865252462692450308),(96,10182981059645553156114),(97,122609909481623),(105,5050889509017264529007674656194712),(106,37782879930115227409481788),(107,534854176828936405283429826696),(108,4612172439626495467540),(114,10256777044239291965458),(115,841874491201744118217410650203),(116,873798943896707223),(117,4706088541220902511881684694409369),(118,1531340427444789268),(122,3691844244061663582164337337745449),(125,819742003801809042),(126,963857191877664914),(127,37782916783066031588048928),(132,84630378686081858195890196),(136,12987471714768336388128),(139,101716101095561),(141,633898146676441610717519790248),(142,569516497928940579173858312344),(144,5050914257843157575931107167920215),(145,136353804779609),(146,9187437914944326279304),(149,13134568226422340067405),(155,10256777044239291965461),(157,11806208971939439157275),(158,193137990638882247014325854214),(159,239462750985441303003824925570871986357007157758574596),(160,72542633537342354236440634),(162,968374537346662553),(164,130869614444426742494085140),(165,70126220762172394527023240),(166,6641512482404987215937),(167,9187514495932891865172),(168,972894630386606238),(170,15532721522146183782436),(172,118761551593629),(176,871594415858877994689385144328),(177,1459212463790161989),(179,117107921231941),(180,118477608298068373619736582),(182,1711436585461653595),(184,75263565235754107149688968),(192,72544109470549429364244616),(194,75264487748615772428640392),(198,963885232645791938),(199,13758865588),(201,136904701305001),(202,88521290514584),(203,72544035543941752653062244),(204,534855084150544475001609068697),(205,105563922071704),(208,1080961229026295973),(210,1085494518219350169),(211,75264524570041376665165982),(213,136905372786886),(222,10773132750418941878306),(223,230482097533652512476831973162037199041240364193202180),(226,94569275629730),(227,98967590576290),(229,127008560046263),(232,10846928735012546469922),(233,37782916828106973918961705),(234,1153058409308160169),(240,100617059328150),(243,8523364145387386757278),(244,819750800968704162),(245,1035923583082487970),(246,636368585740107231664436224150),(251,6653224621669094652942195207372870),(252,89466598545432033873960998),(256,11363487116369903132708),(257,8523364136590689722526),(258,1736797),(259,16644472884),(263,1049443179064270998),(267,1914087023015657508),(271,569490201172561443875008716841),(278,855784546662473897),(279,309519165923807309774526521385),(281,1342104578082299938),(283,16644751542),(285,11363757335096324431908),(286,11806407135271382786080),(287,1531292598621872196),(290,14227898461),(291,136905372639433),(293,6973698017312745242760),(294,64987179291726390381420702),(297,77379997130867645116514480),(298,136352864542825),(303,1040445326866440361),(308,77380144830941916154101935),(311,1121528813870030973),(312,594281343638898662748470952072),(314,11806208973588639588377),(317,96718677547956825762406441),(321,11215908654132681343016),(322,11216124826914795126824),(323,12986931216290182045721),(324,4612172442925231693850),(325,633898145016018457556510032024),(326,1121528812662235329),(327,72846340749793457857699976),(330,5192893617573409665995122121490600),(331,8523364145386782736542),(332,4612172441275964235802),(336,32644797613773472336879657),(340,136905372541081),(341,990910129817165977),(342,229256563884123),(345,14315123802947623362626),(363,8560329692228892418217),(371,2031740),(373,819754099503210553),(374,111230030877639142330572854),(377,37783101291044111387164719),(380,819754098429468729),(383,8818584116956870533279),(406,8818584120807308902583),(407,60154584790417697446583052991124185147),(408,11585037197538614534191),(414,12544200349672429297689),(417,11363460092572981370921),(418,11363460092572981239833),(422,115154353575222151848828969),(427,4612167960768899620909),(430,7121294492298068082840),(431,12886450356),(432,72544109421002686637588616),(434,33615797800456506078112534585438493007266933948420),(442,126456051720246),(443,193137991266166129909121024006),(444,1040453574143238327),(452,9445818455309170507958),(455,11806208975238779568157),(459,732891939054790170753278222374),(462,869294245764432020),(463,15532721522146049171497),(465,41376886855392946000521438505370574997),(466,75264118741675603815604374),(471,14020088496006164389941),(475,1914070528260866115),(477,3187019),(486,12544348968460132917321),(490,11953868503918762827842),(491,11953940561512800755778),(492,7527118359970660556956),(495,112163609419970),(496,1121514519011033181),(498,1891580569146892341),(499,12101532534548770398216),(500,99135754595086069345624072),(501,99139812883294132015538193),(502,12027664488512367419458),(503,12027736550504854511682),(504,54503398696883225119286178855812407364),(514,963883583378350274),(515,1035941177416278210),(516,19647221536770241075609620),(519,824254950418882710),(522,122609976328359),(525,1121513418157105309),(526,1040449725718405294),(527,968391031027835033),(528,14832672924),(529,14362058838),(530,71939609662749816162336918),(533,75264155603631956639121576),(535,5030631862445380626379100524970136),(537,7084112733635275563028),(538,8523364137141049565337),(540,126458199982134),(541,8523395679932774727833),(543,860287595661549730),(546,170159961037239700674280823109346566127620),(548,15121510078609214046209153087049875460),(549,1121528812863398057),(552,500914421643819637591693636143115571167238),(553,1585326998124339232),(554,1585318751787130949),(556,1040435979809628329),(557,128452353245149422426865732),(558,8191322753160931885214),(559,55010294225056178566103094),(562,103064173001323283021463560),(564,12544686758223864856661),(571,7822248249101296885912),(578,1080990366486618164),(581,14020088505352482988091),(582,15436791990),(584,127558852665510),(592,1603391426090672186),(595,12396716465226540220488),(596,9445818460808339390639),(598,9187446939737377677448),(599,131955422773452),(627,27808503967444253914079257),(629,136353804386393),(631,3121433),(633,116558434082905),(635,117661972496473),(637,871574472272491419320879611990),(638,1121498020363165748),(640,14020561422896446799931),(641,111230030877639140317306904),(652,37782289463146641447387161),(654,1711436585461653596),(670,3948071661666334056525),(677,1810644),(678,193520221224977),(684,38000436521003960573037936006262968011532949045252),(694,3726625148993387438105),(702,34155881069794665024528409),(705,107601039530241995842560068),(707,7140002461224858981835270160842817),(711,2292167328669272353134623198617625),(715,9150666055327289966782),(719,8781690621113876734121),(723,131956831289431),(726,5192774760820757434078369334673560),(729,4612181473217049231402),(731,136350717059177),(734,614090803557945510553447170153),(737,12102145092825689669690),(738,15436054615),(740,15436791932),(752,1040442578087477443),(754,309519166034519324153791078441),(756,94904772507883941151604795),(765,111225344850648882533998633),(767,13134563722822712729677),(778,1966317),(779,3121521),(780,1941661),(787,13355929156956256428111),(804,64987621995568111633637529),(805,12214829159),(813,999917329072120009),(817,9445818463006825767088),(819,9445818463007429746864),(821,15436529788),(822,42540184500305789576100482492153725096),(827,1085494518689046718),(828,1121499673590669460),(829,208921437929597),(830,16644882646),(834,4612172455021604470804),(840,106115154485414),(846,4868347815329110187191894901489700),(853,72543371461155098035355710),(856,1044962121036144806),(862,693273021504083733080027897864),(863,14351864145614343290884),(864,1531272257522278429),(865,14499438098204019703812),(866,1541621601013594069809542570573828),(867,14647012050793696116740),(868,1711436585059000405),(869,7379382232158222983192),(870,14794631044877875544068),(871,2793753),(872,1067474072463122637),(873,106389641513634774116737049),(874,13023910282177444126768),(875,3547457),(876,3383611),(878,109959484973125),(879,792351145461640695515882242107),(880,14315015698961427202052),(881,14499483139698522718212),(882,14610163604140780027908),(883,14794640053176776130566),(884,14942204997467551956996),(885,1909540537132810259),(886,14351918195407746891782),(887,32039412254162035220398108),(888,14610172612439680614406),(889,126940605530679197676290068),(890,1071984270166646959),(891,1896056129751384131),(892,3547417),(894,3252501),(896,3350805),(897,113262516953251),(899,3252503),(903,3449113),(904,13134644787616005333065),(905,58033051441885882312204330),(906,3186971),(908,3383643),(909,3416379),(910,3416411),(911,1966189),(912,64079857656638373778096274),(913,108864806084683),(914,193137990638882247014594314246),(915,3186987),(916,3252517),(917,864783495015989297),(918,1076487318964461719),(919,3252519),(920,8781695141206379839646),(922,3449129),(923,1004422027338637506),(925,3547433),(926,106115154436265),(927,3285329),(931,131955757547575),(932,1080980466251391060),(933,3416373),(934,3449141),(937,3547445),(938,4056932568687735245241479412228150),(939,3449143),(941,169336870731781),(942,6247507102536009623906158868103221),(943,113262516953262),(944,30528513220560428170911785),(945,131955758121072),(946,126457259556919),(950,869295345141883030),(951,7822248249101095469202),(952,126456722620471),(953,792315781392715601670683688992),(955,3252549),(957,3252551),(959,3449161),(960,3481929),(961,3514697),(963,57491281268285738268900803298793144324),(964,1121498019154804776),(966,250089580155203019694128889862),(968,1080990366620786742),(970,1878051628054650948),(971,3449173),(973,1085498367583641769),(975,3383639),(977,3449175),(980,14362312807),(981,117659958829110),(982,37783101322573159686955081),(984,14967038126),(989,3514721),(990,1117015317564211320),(993,1585317102452645968),(994,1896123752266924133),(995,1044962120432017571),(998,3449191),(999,3383659),(1000,3416427),(1002,3481963),(1003,3121499),(1005,3023211),(1008,3023201),(1009,132506655056073),(1012,864790092891062333),(1013,1878106609810735196),(1014,72540161358351517690183740),(1015,968378385771700377),(1016,1603413417061580868),(1017,1085494516742807721),(1018,100616455315603),(1019,1071983719337189542),(1020,569483248557709473859642834972),(1022,2089281327771039405301756061679620),(1023,32644797613770723356483625),(1028,13134568226422339772457),(1029,8389369914),(1030,8781690633209645703337),(1031,11806208974138462511129),(1032,563012082606973001),(1033,12064512921968861904900),(1034,96718234826097957422948393),(1036,4169459615448020197449),(1038,208921437380716),(1040,1085494517279744158),(1042,115708633899865784369771796588578694283268),(1044,96718677547956825762471968),(1046,18776927656597554358921924727409786884),(1048,126458199195703),(1050,15436791863),(1052,127005875363945),(1054,11363649248705603084329),(1056,126458199965748),(1058,12986931214640713572381),(1060,1589821251902939156),(1062,8781695141206379913362),(1064,136904701386921),(1066,1121523314298650777),(1067,58035154640960899204431925),(1068,1121523315104096440),(1069,103915124465826),(1071,828761848514101396),(1073,616558824954601489610138919048),(1075,1121498018752151576),(1077,8486258940773246214184),(1079,93091900251240875556249641),(1081,9187311813598091051032),(1083,131405465313438),(1085,12544686740081654538260),(1087,37783101282013821784203305),(1089,136352864862297),(1091,14020606458894264008763),(1093,77380144655278989490192557),(1095,77380440019353652018593846),(1097,12986931216839870775321),(1099,968378385838825619),(1101,972894631192199324),(1103,893018),(1105,30528771529015707428003865),(1107,8560329686730864517286),(1111,132506654679206),(1113,10330559522983360274454),(1115,7121267470700773654676),(1117,3468402263756720480281),(1119,1080973868778971237),(1123,117660629598263),(1125,14020390286112150290524),(1127,11806479192865622122521),(1129,7728073482979138322497494090973220),(1131,131949784834106),(1133,98967321264165),(1254,136353804877913),(1255,136355549855849),(1256,1116998272918429749),(1259,972894630655205529),(1260,972895730301067417),(1261,7932973756138441334953),(1262,4612194982366664163396),(1263,14462598659850004201478),(1264,1582191371073917402547305542893572),(1265,1121523315708190921),(1266,1711436585125814325),(1267,14020088508101866037301),(1268,12214657082),(1269,1541626551262151142884897198227460),(1270,846776247090618516),(1271,3481957),(1272,65289410719595254227607702),(1273,13356005719799457685578),(1274,1121523314097201315),(1275,13355951676603929239594),(1276,126458200064064),(1277,2711877),(1278,12214706230),(1279,1121518367436087446),(1280,15906611389),(1281,13134550210373489336356),(1282,11363757331797856657444),(1284,1121496924677259414),(1285,1040449725718405270),(1286,23892664325),(1287,12064521930267762491398),(1288,74960042206989475637559316),(1289,1121528813937238200),(1290,1121528813937238197),(1291,15436529722),(1292,2695465),(1293,1153058408301600951),(1294,169328549208069),(1295,1153058409375342775),(1296,208915598630972),(1297,2924853),(1298,14362034231),(1299,3416405),(1300,2793801),(1301,7268580177124371767388),(1302,1535758262815981588),(1303,14362787930),(1304,37783101282031965806698569),(1305,3514709),(1306,118209782268063),(1307,72542190567755819241635860),(1308,869299193969549462),(1309,1153058409375523017),(1310,1153058409375342773),(1311,1153058409375523029),(1312,1121517267924459716),(1313,100061934182454),(1314,136902151168150),(1315,1153058408234655928),(1316,1121523864994226360),(1317,229256563753020),(1318,3416445),(1319,549710667369892238125945831575),(1320,990909029500231833),(1321,1531292598688980997),(1322,1153058409375342761),(1323,1153058409308233897),(1324,1711436584052072507),(1325,1121500773102297238),(1326,77380144655278989020307616),(1327,13134644792563942072356),(1328,1121515067961417897),(1330,1121528812863496375),(1331,552185941841846048293374853271),(1332,3514649),(1333,208921437380668),(1334,3416421),(1335,9445854480258301436085),(1336,1153058408301600949),(1337,2629941),(1338,1153058408301519029),(1339,1153058409979633880),(1340,136903694753976),(1341,136903694753975),(1342,187475121897532),(1344,968380583385489559),(1345,1121528813870047413),(1346,1711436583984914485),(1347,1071984270166909129),(1348,106115154485398),(1349,77380144830929271837483184),(1350,71939609662749818377199799),(1351,1071984270166646953),(1352,3121493),(1353,3121461),(1354,195720049893381),(1355,169882935853116),(1356,113812339941558),(1357,1121523865061089461),(1358,96721149803474771046236208),(1359,2892117),(1360,72544035634024741122056244),(1361,11585118262331840045082),(1362,792301272253495174285400211479),(1364,732894659248600801855731433497),(1365,1153058408301502617),(1366,1121523864993988761),(1367,1153058409375244441),(1368,131407142961303),(1369,8389500933),(1370,12986922209090927779872),(1371,1085495069049020623),(1372,5679530305664064955387258519887880),(1373,7932928714643200041113),(1374,58034047714705543401275480),(1375,1040449724778561682),(1376,968391031161823382),(1377,126458200227924),(1378,963877533245440151),(1379,132506050896047),(1380,1035937876733141093),(1381,131954818482281),(1382,693273021061307823869334331412),(1383,136901614280841),(1384,918840439003709588),(1385,105563317682209),(1386,72846340961485183151268008),(1387,9150553443889283211369),(1388,869299193969451174),(1389,70126220762173494508462216),(1390,6752323574330410852500),(1391,32644834507276464907952196),(1392,32644797613788317690273865),(1393,11363577191111565156377),(1394,1711436584052072501),(1395,13134568225872584024105),(1396,1715922041469313044),(1397,118761551659204),(1398,819742003801809045),(1399,1711436585059000412),(1400,1153058409308135593),(1401,2292179710789748355117882213310489),(1402,1121523315305259177),(1403,1711499814024224828),(1404,14056927951404959334480),(1405,12544348970109601751060),(1407,127006546518185),(1408,475396481394992056504326463513),(1409,1117009269243183173),(1411,107598235323379624643567657),(1412,1071983718397690025),(1413,7527140877968797368468),(1414,37782916652443498103365680),(1415,918840439003750548),(1416,11806208971939237896224),(1417,121508921319589),(1418,28413151358216849179811865),(1419,309517352387503953385177653321),(1420,8486331036854419472534),(1421,77378373745326066475860128),(1422,10921283231934937759761),(1423,11806208971939909074975),(1424,12544240884268300673097),(1425,13577312604388730675248),(1426,96722920871109212194504764),(1428,111225344864161882050142249),(1429,12986931216839938154521),(1430,1711436584656273498),(1431,864790092890742836),(1432,11363487116369768685587),(1433,824258248618221716),(1434,732894659248564768110910160904),(1435,30528513220557679190515753),(1436,1711436585059000380),(1437,1121499673590669476),(1438,111225344855152481691770921),(1439,12987016786332638437449),(1440,101167217803285),(1441,12987016786332638421065),(1442,11363577186163292930073),(1443,13577312605488510992457),(1444,12986931216839736827929),(1445,1121523864994128056),(1446,968381133946601622),(1447,1153058408234393753),(1448,1044962119492493481),(1449,13134568226422339837993),(1450,1711499811876741212),(1451,968391031162069145),(1452,1032507282617047744531914989604),(1453,824258248953856148),(1454,968391031027605652),(1455,616564567426117209834797605013),(1456,9187446923243293974664),(1457,3121505),(1458,4612109407375801679904),(1459,37782400265222567697489952),(1460,65289853400927223680278664),(1462,136903694753973),(1463,1711436584052023349),(1464,77380439803184168507408544),(1465,2535581007550282500193285631811625),(1466,1603372184301797477),(1467,1080963974516547638),(1468,127558852468911),(1469,4612194985665601437738),(1470,122609976500398),(1471,37782916774043986577235988),(1472,1711436585461702748),(1473,70124486750212318741995656),(1474,145655974592827369775372087065332959723524),(1475,3481969),(1476,12214829143),(1477,14362787964),(1478,819754096348921913),(1479,1121502422705283220),(1480,208920095203420),(1481,562164749229097569010686127702842412154884),(1482,3023169),(1483,102762421323924269040869396),(1484,107599010140683813457141833),(1485,810740300225749029),(1486,1040453574143418569),(1487,1121528812863496373),(1488,1121528813870317761),(1489,3449189),(1490,1044962120969011358),(1491,4612194980716792586276),(1492,37783101322573159686963280),(1493,1117009266021957721),(1494,37783101309053563638030404),(1495,37783101282031965873807433),(1496,13134590746619634556996),(1497,111225344855152482161532969),(1498,1481734860846047300),(1499,2292167331389503088785119655829574),(1500,31435797966662797806305316),(1501,1441187619047669777),(1502,1589839394113069109),(1503,14362140772),(1504,1121515618521899108),(1505,977398225181556808),(1506,16107151469),(1507,145655974531940526278660140329232427433988),(1508,1116998272919437369),(1509,9445818464106203160752),(1510,1121517267924459668),(1511,126456052383784),(1512,15436529764),(1513,15435857975),(1514,257522056942901639629588832297),(1515,1153058409979502793),(1516,1531279404817883209),(1517,13355951676603929239626),(1518,126457260458056),(1519,126456052482100),(1520,1153058409979224233),(1521,105561505742909),(1522,62266801009150950936789145),(1523,1153058409375260841),(1524,1715922041402204228),(1525,13577366650333239763017),(1526,136905372795096),(1527,114855848632865400885354555),(1528,7821928449542120472649),(1529,8519572712786587280351088701734916),(1530,1040435979809480854),(1531,127006881996969),(1532,14361772087),(1533,14362787898),(1534,111225344864161881848815657),(1535,1040435979876753577),(1536,131957436235935),(1537,7822284278442500808763),(1538,37783101322573159686864956),(1539,37783101322573159686701104),(1540,9445854480807251943593),(1541,8486470648993630453907),(1542,106663500767381),(1543,594275299009728496819824656443),(1544,534855084150499426909029597330),(1545,9445854480257496055977),(1546,117661972742228),(1547,208915598770267),(1548,1153058407294771353),(1549,8855301946572114747451),(1550,1711436585461702747),(1551,136905372475561),(1552,117661971939383),(1553,14228103261),(1554,1711436585461702716),(1555,11363757330148387692569),(1556,126458064961591),(1557,508962289270562889),(1558,5050891983687605519822213774377112),(1559,8855247872040303894580),(1560,11806208975238779543577),(1561,819747501359243321),(1562,136355549347945),(1563,1004420374849577106),(1564,1153058409979240617),(1565,6490940583621243767063377816780832),(1566,77380144857966264442167465),(1567,13134644789265474297924),(1568,13355951675504417628234),(1569,8389476445),(1570,12986931216839401283609),(1571,911196412949619837479378837528),(1572,8560329704325131124887),(1573,1085498367583789254),(1574,792345705295389363894032695356),(1575,122606352302232),(1576,1121513418693877913),(1577,846777347407683748),(1578,959372835851509917),(1579,13355951675504417628202),(1580,109416642148224890183532586),(1581,11806425149670294888473),(1582,1080969474960334912),(1583,9187446939738988650644),(1585,762635143466794743196744638517),(1586,136347831435357),(1587,11363649248705535975465),(1588,117661972029524),(1589,117659824545844),(1590,12544240884268300673101),(1591,1153058409375260825),(1592,1153058408100274329),(1593,14362116191),(1594,1153058409308422345),(1595,12101964894408326971399),(1596,10219838514597906743300),(1597,111225787599531549674766384),(1598,1153058408301519001),(1599,1153058408100192409),(1600,1040435979876753583),(1601,990910679572979865),(1602,1153058409979633848),(1603,131953610063959),(1604,96718234826099056934559785),(1605,9187451444438664585364),(1606,117661972889689),(1607,1121528813870031017),(1608,111230030742481670519996520),(1609,9150449850652828827709),(1610,11806425149670160670745),(1612,968378385838825625),(1613,1711499812682047580),(1616,127005942538415),(1617,999917878961954969),(1618,999917329071923353),(1619,927842140230459543),(1620,1121513418693992617),(1621,1121518367436087494),(1622,54504960150234700186573878032471498777),(1623,105565196886077),(1624,1711473423597674588),(1625,131955623329885),(1626,1531274456545533977),(1627,12987016786332638322713),(1628,13134536690777708732457),(1630,900803493190180897),(1631,1153058408234492057),(1632,107598382910851808959569961),(1633,13577312605488242532429),(1634,31435797966662248050491428),(1635,812120101089506725772176728089),(1636,8486367065097252626491),(1637,14362140730),(1638,11363577187812761837597),(1639,37782916841619424484696132),(1641,3136239258945687298073),(1642,1153058409308299417),(1643,1486237360290619461),(1644,1121502422502916120),(1645,1153058409308414153),(1646,881473758874343951555439009828),(1647,9445854468156492005400),(1648,2292112845403273377191477546893316),(1649,10920940896786378424337),(1650,31133566403660103327064105),(1652,1040449724912951449),(1653,1153058408234410137),(1654,562996687028002841),(1655,254426609642326730393683722865885989214686525366779908),(1656,1085498367583903945),(1657,812120101569158107083049582600),(1659,810731500172902433),(1660,11364230282884576247910),(1661,12544200349672429494291),(1662,12629004730224578821920678820347691012),(1663,15436529770),(1664,4612172463818771439689),(1665,1121515618521759768),(1666,1121528812796453057),(1667,1715923141249400864),(1668,112163139592373),(1669,12765709898993914953754),(1670,1878069771674411100),(1671,66801121355896757796634760),(1673,96718677547956825963823129),(1674,855785096552505507),(1675,4612167960768899743804),(1676,10920940896787183771655),(1678,100062672199743),(1679,1558297154224087069),(1680,12987016786332302778397),(1681,11806208975238712434713),(1682,128106796474565),(1683,263406258423247665805147031770259453726347576322605060),(1684,7971749568271073798052581579292676),(1685,2892123),(1686,1121527164602867913),(1687,1080925486777180197),(1688,279798931323641768027426439172),(1689,1715923141249400912),(1690,37782400265222568704172085),(1691,37782400260718969076801589),(1692,136903694680169),(1693,105561505767488),(1694,990910129817329860),(1695,14020088508102268690485),(1696,533621239656033187857368292448110534328326),(1697,13023694084103609974816),(1698,37782400265222567294836768),(1699,11806208975237974138905),(1700,194072191795292),(1701,13134590746069744394313),(1702,208915598368797),(1703,9187564043225441697945),(1704,1116998264529788969),(1705,14362165303),(1706,1896074823731028004),(1707,15680241429891399876681),(1708,15436791908),(1709,13134590746069744132137),(1710,1715923141249425482),(1711,111225787599531549473415248),(1712,1080967826297438376),(1713,14362165351),(1714,12101964889459450740753),(1715,15436791914),(1718,1711436585461702741),(1719,15532721495754548740121),(1721,9187518980837935972488),(1722,14056711752231344865312),(1723,1927017100693637863179502787624964),(1724,136903627645081),(1725,39881140219807437750224043920356843580),(1726,1121500773102297254),(1727,7822320306145646018684),(1728,96718677547953526690521113),(1729,3023205),(1730,279807698323495990642088517673),(1731,15532644956004581548073),(1732,12544200349122673680409),(1733,990909029164687507),(1734,1531273906789720089),(1735,959370087072440473),(1736,1121513417821560985),(1737,1121517267789979801),(1738,1711436583985127484),(1739,122608432717980),(1740,1121528811856863385),(1741,136904768495785),(1742,1121515067961442473),(1743,37783101282031964866912297),(1744,309517654213071934027091845152),(1745,309517654213071934027091845145),(1746,15827815373683909386313),(1747,28413151353713249351016473),(1748,65289078637662383513960584),(1749,14056905430107817418793),(1750,1153058408100077721),(1751,11363757335096391540756),(1752,111225344864159680946511913),(1753,72846340790327503502999688),(1754,12214632535),(1755,13134644789265474297892),(1756,1121523315305283753),(1757,14362787940),(1758,12986922207441122992153),(1759,7822248249101095469207),(1760,8855247895682689663068),(1762,12987016785233059700809),(1763,999917328266420377),(1764,14056981969857918967844),(1765,309512516130751096919064748057),(1766,1445724206037213237),(1767,954873079749312593),(1768,7140240110045216009737335701307424),(1769,3121473),(1770,176480005750844),(1771,37782916652445147639250992),(1772,13577312604388730855503),(1773,16644882614),(1774,98964435976253),(1775,1711436585125814331),(1776,1080969476504428716),(1777,9187347842952517140628),(1778,89466598545432033404174344),(1779,1153054010657857726),(1780,37783101282031965672382489),(1781,89464679944441726964629529),(1782,1121523865061089433),(1783,810731503931039785),(1784,109411845445267746416468059),(1785,11585118262331840045098),(1786,94569275646117),(1788,136904768495800),(1789,88521156264087),(1791,8458381363849932271854512301842468),(1793,107599010113662765448470569),(1794,126037305911864475790409829),(1795,65305464928922044192751604794296238084),(1796,101167217778845),(1797,968380583385440407),(1798,77378373754329416634458265),(1799,101167216959509),(1800,99140403674553777119756305),(1802,113262651236476),(1803,14020606465491333849180),(1804,8855301945472603103291),(1805,102766516906484831129141302),(1806,8855473100950074122326),(1808,911196411547523149598492000314),(1809,13392845164751415476272),(1810,9150395774467387613225),(1812,878301993499820183),(1814,819738698890780713),(1815,7158165462447820128407),(1816,616563659809334224336228516002),(1817,131953610063975),(1818,131955757547623),(1819,100066833129512),(1820,881482827404411051613337985077),(1821,1661887643107762212),(1822,1153058407294886041),(1823,11584848044704527540250),(1824,911181903994965917928767979572),(1825,64684615709847264802226262),(1826,126457260343401),(1827,107599010113662215692558372),(1828,1121515067961319577),(1829,72543371407105303624974392),(1830,131956831862896),(1831,864774695164502069),(1832,1153058409375260853),(1833,7084369463003761303576),(1834,810731500172943415),(1835,9445854489604351402137),(1836,37782326455726625052336153),(1837,1080990367829262441),(1838,117660629917760),(1839,8855337980866557812800),(1840,569518009086215090313098371221),(1841,12986931216839938154527),(1842,12986922207441593049119),(1843,594281343638898667696273252488),(1844,1441187618913452049),(1846,1153058407294886057),(1848,77380144857964063674138800),(1850,9445854494552153727129),(1851,100067638435892),(1852,14056842373115092148249),(1853,12214681687),(1854,1121528811856789657),(1855,136902687924377),(1856,15435858007),(1857,111225344864161882050142255),(1858,911174647967914303350725279809),(1860,4612100385330925314068),(1861,132506654679203),(1862,96718234826095758131191840),(1863,96718677764131256942272537),(1864,594266231623165875646714355732),(1865,6198790591647723200536),(1866,14056711751131027808281),(1867,136905372377257),(1868,633900564306638848497622196409),(1869,4612100382582213353492),(1870,103914654646424),(1871,633883637795502613714926026904),(1872,1121514518205505689),(1874,9187446935889221238937),(1875,810740296265965623),(1876,594271672232269676022179078238),(1877,9445854480257496047785),(1878,1121515067961434281),(1880,7822284278447064383545),(1881,1121523864993964185),(1883,1121523864993865881),(1884,116561655562329),(1885,810716659719118900),(1886,14020390255874372501568),(1887,1121528812796190873),(1889,1121514518205628585),(1891,11363577185613537116185),(1893,30226023524740091458338844),(1894,105565330923584),(1895,126456723587136),(1896,105565330792512),(1897,117660630564928),(1898,111225344864161881983033385),(1899,257522056942897136029961584676),(1900,1121523313560445097),(1901,1121523314298724505),(1902,72542928631195542101860405),(1903,127558852796623),(1904,1121528813937238199),(1905,127558852665539),(1906,792354168514104524436404863036),(1907,115154353768900026979328041),(1909,1121523314298626201),(1910,495234050352284236247110295646),(1911,1080973873006846010),(1913,15348254055017856032793),(1914,1153058408100339881),(1915,1121513418693976233),(1916,9445854494553093619881),(1917,475406758186701406196835196969),(1918,117657945563160),(1919,4612194980716792545321),(1920,3894638629537421891186809117278261),(1921,4868352778877179779426981237825672),(1922,136905372786872),(1923,117661167435848),(1924,34156102462244348481675305),(1925,16644964464),(1926,16643981421),(1927,911196411842725096873592782896),(1928,1630435014825853002),(1929,136355549610089),(1930,126455917625405),(1931,111227374019521888762994746),(1932,1080980472223924305),(1933,1121523313090666671),(1934,109963377303624),(1935,13171484234767120539696),(1936,963862686818181206),(1937,1715940183344062532),(1938,12618469214426132832278),(1939,32519805381012908415419984993208384177039665659910),(1940,309519165960660268824035516457),(1941,594275298640793614245316689985),(1942,9445854489054461722713),(1943,128456079582043298905727017),(1944,3969702805299427304236673657772283389913726982),(1945,33234107648955476337745723800357969979),(1946,7342970121430263846237767754678306),(1947,14020345250115876651062),(1948,1711466822836781146),(1949,309519165370242859625922076713),(1950,1121523315305160857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77c12f87f5001d 0x9562de82550b6e 0x62c38f80ff1391 0x3fe4d48df912da) (w 0x154c0c5853716cd 0x24ac47a89c909da 0x232a12fc9a9133a 0x16ec48a45bd82da)) (q (w 0xd4441e45bf936e 0x62c72088ef11ba 0x15bc2b986430c8e 0x20143a68b870f76) (w 0x154c2de88011006 0x268c2dd89088b7b 0x23bc2dd88dc8c8f 0x14dc27685bc8feb))) (q (q (w 0x16fc3238f210fea 0xc3c18a8c5d04be 0xe1c07982d114b6 0x2134543873104aa) (w 0x168c54788391596 0x2b946e98e8e84ab 0x23ac49089070b7b 0x287a2dfc9a10846)) (q (w 0xfe462548398d6e 0x2d5429b8f38909b 0x2fdc20e48ab8e3e 0x18bc00748c387f6) (w 0x14ec4d546318c62 0x143c34748cb9322 0x288c65c49d3864e 0x27560dc82dd168a)))) (q (q (q (w 0x2c3c500846d0989 0x3a500c317056e 0xf6203ec07f00fa 0x1fe18b8c551a12) (w 0x185418b8f050a3d 0x17841de84bf157e 0x1fc236846f08c6 0x70415b80c91b1e)) (q (w 0x1f21ecc317056a 0x7041ec807b80f6 0xc5c15b82b50192 0x18542e78db280fb) (w 0x280406782b10096 0x118c18b807b0bc2 0x1f603e807f08da 0x18542e782930429))) (q (q (w 0xc5c03e81d90382 0x1fc236846f1b16 0x13641fd852080fb 0x3c642b7407f89be) (w 0xc5e010883e8563 0x2eaa1eccedf1749 0x312426b446389e6 0x28444e5446d89b6)) (q (w 0xe0c1c0800e89e7 0x14866ae8c168a3f 0x2bc412483f8a6e 0x2bec25983cd016e) (w 0x38240ca482589f2 0x2040ba8e309403 0x2bea503c3091632 0x3b45614a639522))))) (q (q (q (q (w 0x28ea076c797191a 0x129401d4a7f8bba 0x2bf633888f0954f 0x237c48d8aa71239) (w 0x2bf44704b059256 0x2c3e3f0856e95fb 0x26ca593c66f12e9 0x36525a2c97f17b2)) (q (w 0x1e5c526887b1c1e 0x26925aac7b70f6a 0x56c2604b678cde 0x2f5c27b40cd819a) (w 0xd1c3ff4b6b9d72 0x1b0c1e486e28fff 0x43c04e80c08793 0x2d8c6e240c1821a))) (q (q (w 0x3a5d5cc17174b 0x353a5fbc48f02ee 0x6345454c4b8652 0x350c553418d880a) (w 0x2a2e2e98eb6880b 0x15da62ac50f1309 0x148e553818b0a46 0x1ea62ec5c71b61)) (q (w 0x19c44d240c7818e 0x325e65e895e98c3 0x343a64ec18109ad 0x33842b740cb8196) (w 0x17e409f4c9f8ae6 0x2e1c3b48b23163e 0x4fe1b487590eae 0x10160c582e50809)))) (q (q (q (w 0x23a22fcc6d5154d 0x17f448546cb8d96 0x5bc50046d5921e 0xa2e040828a8eb3) (w 0x32ee48e8d4b123d 0x18f448e85c71e1d 0x3bc1954cbd8502 0x1a3426e872d1562)) (q (w 0x336c2e883fb0d4a 0x124c236472d8a16 0x142c2e883fb13c6 0xde079803688db) (w 0x25544a58ae11299 0x241c150896281e7 0x19cc49042a19242 0x2a6054807a8927))) (q (q (w 0x23aa668c66f1219 0x27544c34ce19b1a 0x25dc484892311da 0x318449d4ce79346) (w 0x342673b892099eb 0x248a673cce71275 0x2652537c99514de 0x15b44784d0f96ce)) (q (w 0x25ea688c927121a 0x1d844aa4b27964e 0x249c4d78969121a 0x25dc6c6891c8ec3) (w 0x346e25883d10d96 0x9b46a1c01103d5 0x350c61b426d81fa 0x25ea61bc2d1059e)))))) (q (q (q (q (q (w 0x237a688c9af1a22 0x23bc46e88e518ce 0x357633789949a87 0x238a6b4c70f0219) (w 0x11045c24d6b89fe 0x238c6c68918970b 0x249a6b8c951129a 0x362e47889a51b1a)) (q (w 0x23cc4d38d8d1251 0x23d400b892a9b63 0x393c48d4db39352 0x2a7c5534dc39caa) (w 0x136c0bb8c10953f 0x142c1f9831309ae 0x4e00a80131d86 0x2632608ca330e71))) (q (q (w 0x352c4734db19b62 0x14cc6c68b4511de 0x24ac65d89249ba7 0x37de2fb87ac9977) (w 0x239448d8b0112c9 0x334c4ae4b0192c2 0x23e44a3892f1326 0x2a9c4c14cd392e2)) (q (w 0x37f64e4897111f2 0x24bc5978b631b29 0x814491891f160a 0x1b2e36588ee965f) (w 0x1d864c5876112f5 0x38066918c8911b9 0x23944af84f91601 0xbec47d4b0192c2)))) (q (q (q (w 0xbc44804e099236 0x237a704ce0905ea 0x382670488e51d26 0x24ac4ac84f91b95) (w 0x384e4d4897f11ea 0x3ae465a86cb0965 0x1f5e3eb852a8d97 0x308c531ca6315c9)) (q (w 0x279c1cf88009c3f 0x2eba715c93d1c4f 0x3c7c6ad4e3189e2 0x393e2e382810bea) (w 0x166272ac32903a9 0xc4c6dc4e6b8802 0x39ce5ca8c5c9cdf 0x2bce1e884f915e5))) (q (q (w 0x35cc56d8249038d 0x11b62368a86838f 0x24e26b9c5151e79 0xbc44994a439486) (w 0x370e6e188e1122e 0x71e2e98313038d 0xe6e56d839b08b1 0x36a2225c5070895)) (q (w 0x155c68f4e77819e 0x1c9c37680550466 0x502743c7750ef2 0xf5422285570f0e) (w 0x2dec17984431d0e 0x310430e84a3180e 0x22843138e8506a2 0x2404487890d10c2))))) (q (q (q (q (w 0x6e40d981bb1212 0x1c6440187d5170e 0x15fc2c083170ff6 0x1a4c4008ba3032e) (w 0x121472041418e3e 0x1a4c4018b870282 0x36344c741418e3e 0x367428b851111ea)) (q (w 0x25fc60b88010f2e 0x8cc2f843d59352 0x1d0c4d987270366 0xdc41b78285170a) (w 0x2d441483951622 0x62c1a888cf0402 0x23d44b689431d22 0xb6419483250626))) (q (q (w 0x1f5436b89c107aa 0x200440188070e9a 0xa6c4d48537182e 0x2344448884b03de) (w 0x200460b89c88403 0x3b0c2998b450f2e 0x8ce495898f063e 0x14cc1e885c115bd)) (q (w 0xae45af876e850b 0x302c5d185810352 0x19c434989431002 0x168c2e889bb1392) (w 0x25fc2858b6d0d1a 0x24ac4c78533050a 0x8ce11989111366 0x26ec2e883fb0861)))) (q (q (q (w 0xc2456789430ce2 0xf44e382330a16 0x174407f436f9256 0x138c18489bb11ea) (w 0x1d8c2a9866f0242 0x14cc4d9836f133a 0x24ac01e89c7131e 0x26cc2bf8b53077e)) (q (w 0xdbe2e8846c81ff 0xf564e48cb30d25 0xf544008ba301fd 0x62c55a899c81ff) (w 0x298447a8ec309c2 0x8044958e7f063e 0x102c4d4803d138e 0x11b618a88548863))) (q (q (w 0x26ec2b9818b11ea 0x1d8c337855309c6 0xf44e3898f133a 0xf411989c68edf) (w 0xfec4dd42339352 0x1a044a18c9d0ce2 0x24ac1198309159e 0x20143dd876f0a16)) (q (w 0x32cc35b896d07aa 0x8ce01e89c71352 0x8cc1a8883d1365 0x1d343dd84311222) (w 0x32cc4b68801100a 0x271c35b83d51392 0x3fc4884233807a 0x8cc3438a7f0b46))))))) (q (q (q (q (q (q (w 0x26a401e89c70a16 0xc5412f40ff8e3e 0x20e44b6868d1536 0xf44e385d10ec6) (w 0x2bec7078a6a8467 0x1edc3da8797149a 0x1a0c12f85731392 0x62c270803d138e)) (q (w 0x154c4c7853311ea 0x36ca1eac99d1352 0xf54728892b1a5e 0x8cc28b88f505f6) (w 0x3fc3b1883912da 0xf44e385d1131e 0x45c50544319222 0x144442c8233030a))) (q (q (w 0x45e01e89c70862 0x8cc65483d51cd9 0x21444b68e7f0ec6 0x8ce08b803d138e) (w 0x2724495871f0401 0x45c119850b15ea 0x45e205803d138e 0x1d3436b883d1649)) (q (w 0xd445728801100e 0x2a6c346892b062a 0x250c2858ead1222 0x26ec337899d0ce2) (w 0x14dc35b896d022e 0x26a401e89c71392 0x8ce549883c8403 0x385a1eac35115ca)))) (q (q (q (w 0x1942a744318a6e 0x2cec52081590edf 0x391c61f81a9077e 0x10c44008ba31382) (w 0x168c4d983d51256 0x27244b685370402 0x3ab448889a90d6e 0x271c33889430a16)) (q (w 0x26ec337899d007a 0x14dc1ea4201822e 0x24ac4b689c907ab 0x80453a8a1b1366) (w 0x142c75689111352 0xf44e386711286 0x45c4dd866f133a 0x26ec337899d01fe))) (q (q (w 0x13545fa40ff822e 0x16546be4117957e 0x225c0f287208403 0x10c618481931afa) (w 0x100c65181791d49 0x45a0bcc50f13b2 0x328c4ec8179112e 0x2a1a08bc3150a1e)) (q (w 0x2b920bcc5d10e5a 0x2a5c151407980f2 0x1354697891089ab 0x25b416d853706a2) (w 0x250c4e489a90d6e 0x3adc759892b022e 0x2562390c50f0d0e 0x380c3e58753140a))))) (q (q (q (q (w 0x24ac4e082dd0372 0x45c4a1850f1556 0x174c48889b30b46 0x1e2396c9c90e42) (w 0x12b449548298372 0x1d345a28c67131e 0x256470b88010f2e 0x1cb435b896d0a6e)) (q (w 0x26cc488804d1392 0xdbc4d487210ba6 0x26cc09087628e43 0x1cb6390899d1256) (w 0x1d346338f3d1221 0x25643968ae51002 0x272435b896d0a6e 0x2d12396c9b31352))) (q (q (w 0x296441ec8010f2e 0x1cb428b8515131e 0x14dc35b896d12b2 0x1d8a396c9a91392) (w 0x20f45724a6b8e42 0x2aac347892b0ba2 0x263c18a89a90a6e 0x24aa41ec72d18fe)) (q (w 0x2d14090879707ca 0x263c41e85171366 0x1cb4390899d18fe 0x1a2a090c9a90a6e) (w 0x174434743e58a2a 0x29aa41ec5170e43 0x1c845a241218242 0x2bbc400879701ce)))) (q (q (q (w 0x1644c789b31382 0x14dc090896d064e 0x39e4e4872d1352 0x14a409c83b513d5) (w 0xb8c41441218a56 0x1cb61938a788e43 0x26ec71a80f10749 0x2cca414c0ff01ce)) (q (w 0x39c2d349eb819e 0x365c0268b608b4f 0x123c2038a7903da 0x3c465189d902b2) (w 0x3fc07385a7133a 0x20a463f83150a2a 0x13425688628b4f 0x26ec2d38e329053))) (q (q (w 0x5c406b45a781ce 0x3c418a804d1816 0xce459d892a81af 0x20040d48d9515ca) (w 0x2d141e887971772 0x3fc4bf84f11366 0x26a44c789c90a76 0x1cb44b685a30b4e)) (q (w 0x169e07389bb1c66 0x169c3388ded1285 0x38d22d3c0e71376 0x39c4dd85a70a1e) (w 0x169e2a989a881cf 0x218e44b809900f5 0x32d244bcd6b1295 0x14644b04a6b8a7e)))))) (q (q (q (q (q (w 0x264c4c3894d11d2 0x23d42f288dc952f 0x2ba460b4abf91c6 0x2b7e4d08995130a) (w 0x25b460d85191351 0x2ba64e4895911ea 0x239448082e91265 0xda428c4aef9866)) (q (w 0x2cce79589609623 0x257a12fc25f12d9 0x23e25a9cb471652 0x2c8a5fac9710316) (w 0x2df426b4c0b8c2e 0x23f459e893496fb 0x25946e48042967b 0x30ce49189ad1276))) (q (q (w 0x25c44b18f23182d 0x23d607388f49967 0x37142bb853717e9 0x97a697c553094a) (w 0x19bc4bd4d6b81ce 0x26b42a989a09b2f 0x37262998e629b67 0x2dfe17280b916fd)) (q (w 0x383e1fb850d09b9 0x385e484853b1209 0x303a2c7c2fb0b1d 0x303e4c5894d0e92) (w 0x25ec4dd8aa912d1 0x3f2554c90d11e2 0x4407d40fd8022 0x26e04d807a8023)))) (q (q (q (w 0x1ea062c0c500f5 0x32403d40f781ee 0x32679689cc80f7 0x2dca00cc4ed0031) (w 0xb6c20440fb8b62 0x2dce1778f3a8813 0x2aa25b5c4b116d5 0x1b7c4aa4aa99cb6)) (q (w 0x1d761c5875c8dbf 0x35a469cdc311a5 0x13a42ac40d7822e 0x48600e81208ab3) (w 0x3792719c4a51391 0x2bc1e182b90ffa 0x2bec25981610156 0x1e5c38787350f76))) (q (q (w 0xfc27f8801100a 0x119623284b48ffb 0x25ec4df88111315 0xc2c5a84de5935e) (w 0x2d41128bc69c83 0x24b400687ed0b66 0x25bc65784f311ee 0x186c16c8311060a)) (q (w 0x25145478b511c82 0x26d44e785b70ce6 0x256c427889511aa 0x270c2fb89ab0b46) (w 0x364cf89c71396 0x1b0c37881690661 0x155c4d540b58d8e 0x2bec2b4814882d3))))) (q (q (q (q (w 0x2e14361834b0162 0x110c112822713be 0xcd2058c5270882 0x9520a4cb850696) (w 0xd240a4432d865a 0x25141b98149866a 0x2c419b8367065a 0x213c44a88d50a4e)) (q (w 0x15444e589c31356 0xf1c1f183b68163 0x138436186e309ae 0x17b2196ccef13be) (w 0x894113832d0906 0x342c099812d0be2 0x213c44a88d50162 0x271c4e589c30bee))) (q (q (w 0x2c62a887d51356 0x17c431085270291 0x5a405882290bde 0x213c44a88d5139e) (w 0x264400689ab12b6 0x1f544008797100e 0x1fec38c86d91006 0x270c2fb88cb0d26)) (q (w 0x1662058c9c71396 0x168c5c9861b15ae 0x17dc46a8895109e 0x5264e189c71396) (w 0x1e1c0a48c571379 0x1fec3ea87190162 0x235446586931006 0x26ac4ad884f112a)))) (q (q (q (w 0x271c4e589c30bee 0x230c2db40b1801a 0x3405889cf1e26 0x6cc1e4400d938e) (w 0x662058c5810afe 0xe9a0a4c3110a1a 0xd720b4c37f0616 0x2a240b48a5d02de)) (q (w 0x66614986b906fe 0x154c4a786b517ad 0x129c39f87168617 0x37242b7813508ea) (w 0x14ac294809f0272 0xf441e9894b0616 0x1c643dd8afb0966 0x20043fd88050f2e))) (q (q (w 0xc2e4a6853b0c7a 0x409a8071088d 0x254a000c52b0a52 0x14a41da80010bfa) (w 0x90c37083bb0e2a 0x12cc3498457115a 0x14cc25a86970286 0xfec64e4001904e)) (q (w 0x142c53080490ba2 0x4d630e895680e3 0x235c4ae414392b2 0x90e4ac89531b0a) (w 0xf40d48b3b12b5 0x1f7c19c8ba314be 0x257446b8f17180e 0xa040a182431232)))))))) (q (q (q (q (q (q (q (w 0x254c4ac85a503de 0x1e543ee8b228287 0x16e41e8860b04fe 0x974376424389e2) (w 0x12945a386571bb2 0xcc635a8a3e865b 0x62c2b98553129e 0x2f644a68d7311c6)) (q (w 0x20143dd87970a6e 0x200401e895b0ba6 0x225c625894c866b 0x254429b833517b2) (w 0x200401e895b0f2e 0x202c01d43359296 0xf8c2e18d7311c6 0x16e4602861b0b32))) (q (q (w 0x174c19a8959094a 0x20143dd877f06a2 0x2794400803d12b6 0xcde4a5891912ba) (w 0x252c4ae8beb12ad 0x25644f38803170e 0x27a21aec95512ba 0x39fc14d8d711952)) (q (w 0x200447f879706ba 0x25644ae89e71c4e 0x107c4a6435d92aa 0xefc3378bd9129e) (w 0x246473f8bb11296 0x1e5c4a988d706ba 0x25644a489551746 0xdce4a8895d0a6e)))) (q (q (q (w 0xdcc400816d12a5 0xdce4ac895112ba 0x176419486b50d11 0x1454346437386e6) (w 0x1ad465f8cca874f 0x2b842fe8956876f 0xedc47184f9078f 0x14ec4a9894b12aa)) (q (w 0xede4a8894d12ba 0x14ec4a583c712a9 0xf1e4a8894d12ba 0x23fc48c8caf166d) (w 0x1a2c2ec82d90642 0x238c4ae86b517da 0xedc1e384e109f2 0xede4a5894d12a6))) (q (q (w 0x3ca1e3c4f11295 0x25344a988d70a76 0x25341db83c712ba 0xc2449840f392a2) (w 0x2dac18543b78ce2 0x32c41ae86b50552 0x25444a6853b1232 0xedc185c94912ba)) (q (w 0xd76079895312aa 0x326c0c585531a0d 0x142c2eb88e3129e 0x1a2c34484e10a2e) (w 0x62c55a43b79292 0x145c28588e3129e 0x4d471043c789c2 0x2e1c3dd83c714c2))))) (q (q (q (q (w 0x326c2d28803100a 0xedc35a895911ae 0x254c4a4835d0616 0x257429d80f312aa) (w 0x285a09ac951129a 0x142c665430b94f6 0x3cc4aa81350616 0x4d646d8ec681e7)) (q (w 0x27a2185c55113fd 0x19bc4a7850714f6 0x27a21aec95501e6 0x25244aa88ff0286) (w 0x35a4400414386ba 0xede4ff8b9101b6 0x36c05583a50985 0x1edc387810d021e))) (q (q (w 0x141c1db85510ae6 0x62c01f866f129e 0x2554471889705f6 0x252c1ae894911fe) (w 0x257429b80f3048e 0x24621dbc9510286 0x31fc55589310e42 0x257429b83b70a2a)) (q (w 0xd744a481430d6a 0x23fc4a880f312a6 0xd762838bf88287 0x332a1dbc6b51871) (w 0xf26189868b0a0e 0x5b422bcb63154d 0x257447185370907 0xf2435b894906e6)))) (q (q (q (w 0x32a44a583b712b2 0x3cc4a88143142e 0x16a079c95512a6 0x5f45b041438a2a) (w 0x293438e800086e7 0x2d0c3db87b50f2e 0x35a000c4f10a66 0x389c4ae40d78a1e)) (q (w 0x1b3c08543c99292 0x144463a44a7896e 0x13ce2e38bb2896f 0x16de4a8853712b9) (w 0x2cea2e1c50717f5 0x5d407e460b8352 0x1c561678a090d87 0xc2438bc6a3059d))) (q (q (w 0x11842a7473f94ea 0x56439f8595077a 0x118607984bf1536 0x118403d81e50e2d) (w 0x3cc1848a750986 0xc240f2871488c3 0x28240ba8ac48b2b 0x32da0bac309059e)) (q (w 0x255c4ae85f71a92 0x141c4a789510aa6 0x25642db88e308c2 0xc2442c894b1e0a) (w 0x14544eb446181e6 0xe84032446188c2 0x93c0928b6900d2 0x31fc4f58d91009a)))))) (q (q (q (q (q (w 0xc2442c8d730a2a 0x165462f83de8743 0x216457a81c5002a 0xc2415c82b7049e) (w 0x2b6c1cd8de0838b 0x216c2e98af108b2 0x93c0e285070b2a 0x118478282b70572)) (q (w 0xc2442c83a10096 0x3bfc4ae41c581e6 0x12f457a88ff12a6 0x256423083bf038a) (w 0x16dc07983091e0a 0xa0446b85f8838b 0x171c35b895d1292 0x3c144ac88e30b6e))) (q (q (w 0x93e07988591296 0x93c47f85c315e9 0x1a2a127c0f3038a 0x714498824f06ba) (w 0x4345528b34849f 0x1efc38787350dae 0x225c01f8aa70f6e 0x253c0c2894b1dde)) (q (w 0x3cc31e82810ce6 0x238c0c588ff0b6e 0x2564137895c86bb 0x71449880f306ba) (w 0x252418f8acf05b2 0x1b8a127c24f0636 0xe544ef83530256 0x20a2095c4791d1a)))) (q (q (q (w 0x11866b9835d9dd6 0x71607981c5049e 0x25742db872112a5 0x35cc47f81c51232) (w 0x1644a4893101e6 0x25641e488fe849f 0x353c02c891912a6 0x3cc6b9824f062a)) (q (w 0x36ac349424f838a 0x24644ae86070b6e 0x254c47f85bb038a 0x2fea1e4c0f310a2) (w 0x172c35d8ee1147e 0xf2607983c912b2 0x1d4c4ae8caf0545 0x238c1e4894905e2))) (q (q (w 0xa8e0e28919049e 0x24642db8ae512b9 0x201c1e48949038a 0xa8e0e288db0546) (w 0x254c19b833511ad 0x15445ce433592ba 0x19cc698894f188a 0x309c0dd824712b2)) (q (w 0x32a449888d306e2 0x2a74618825b066a 0x201c3a687bb0dae 0x21b45728801100a) (w 0xbc42db80f3104e 0x254c12788e31292 0x257465782a31232 0x24620e2c3c9038a))))) (q (q (q (q (w 0x2534079826f19da 0x254a127c95d038a 0x2e42db8797172e 0x3cc2e58a151232) (w 0x255a151c1c5129a 0x25344ae89530d92 0x25241518801038a 0xa8e471894b049e)) (q (w 0x3cc19ac26f1961 0x284a19bc95d0b6e 0x1e5c4008337064e 0x7144a683d1047e) (w 0x254c4ae80f30b96 0x252c151850f129e 0x307c09a89308547 0x32d43ce87531dc2))) (q (q (w 0x93c4a48a151232 0x238c4a680f30b96 0x71415185b70a2e 0x336c6c4894e826b) (w 0x27543a8894b1466 0x254c47189311d8e 0x23fc46d8327061e 0x1aec00389190d1e)) (q (w 0x7144a685b7142a 0x1e09a80f30b96 0x93e003824f1291 0x3cc2e58ded1261) (w 0x3cf447f42a3826a 0x4d44ae85b70e42 0x238c15189531292 0x1e00380f3049e)))) (q (q (q (w 0x3cc003826f1231 0x28c44a7400792ba 0x3cc76d8aad1296 0xc9c0e2894d0b6e) (w 0x4d64a9800712b2 0x2534079836f0941 0x2fec0038959038a 0x25244f388011746)) (q (w 0x1c4ac8953026a 0x209ac95d057e 0x25344ae89510aa6 0x252c0038959038a) (w 0x24647598eeb129e 0x252a000c0f3026a 0x2dfc48c80711bd2 0x16dc079895311ae))) (q (q (w 0x1c4ac81c5129a 0x25244ae8bf911c6 0x20444ae41358002 0x1c4ac81c5129a) (w 0x36e2127c9531296 0xfec64e8049064a 0x3cc12782a38a16 0x2fe409a8001000e)) (q (w 0x16dc4ee895c8003 0xf442d1800712b2 0x3cc2e8894b12a6 0x600081c5129a) (w 0x28b209ac0b91c3d 0x246446d8d710172 0x238c16c83090626 0x4498824f08da))))))) (q (q (q (q (q (q (w 0x7160e2894d01e6 0x20e434683c71291 0x20143dd8951038a 0x16dc4ae88d70d26) (w 0x17440008931000e 0xb3a000c0f3049e 0x11ac1ef40f3914e 0x18fc7038d40838b)) (q (w 0xf4786424f8c46 0x23cc2fe88ee866f 0xf2636a82e9078f 0xf2448a82e911f1) (w 0x36fc28387a88793 0xb6478289bf1bea 0xbec4b886bb14ea 0x24bc52d8d7d0e3e))) (q (q (w 0x23e41808f0d05ea 0x11e61e489fd122a 0xb6423c835b1115 0x3c3435d82f5125e) (w 0xbec4b8871f0602 0x2c6a23cc8f9122a 0x1aec1ad82911402 0x25c41bf84788523)) (q (w 0x27f448a88f905f6 0x3aec49244798792 0x37d45e0811c8943 0x12841bf8d7d14ca) (w 0x1aec16c8c85135e 0x1c7c17a83c913fa 0x1b541e383011e1a 0x15c14844bd88f2)))) (q (q (q (w 0x359a02bc06706b6 0x12f408e85fd0a0e 0xdfc6be80571bea 0x1c7c35d8a65190a) (w 0x12841808f0d05b2 0x11e41e386d505ea 0xbec69d83c913fa 0x15e23c86d5078e)) (q (w 0x1ad4033cb4f1ac5 0xa462fe89b90e3e 0x33c28a81251b51 0x12847828290824b) (w 0x25ac17e82ef1e1a 0x15c16c871f0bfa 0x5c45df42918daa 0x3c1473e804d135e))) (q (q (w 0xbbc78689fd0942 0xa444b382fd05c6 0x15c16c871f0daa 0xc065a787a88523) (w 0x26fc02681710f51 0x27f44978f051cfa 0xbf417182ef1e1a 0x1c7c148891512e2)) (q (w 0x26fa148c05705b2 0xbf635d8f050602 0xc061bd837d001d 0xb6438f82fd066d) (w 0x12ca17ec29100ae 0x264c4d084e5040a 0x280c3e48a33197e 0xf942e089930dba))))) (q (q (q (q (w 0x3c346cc86bb1306 0xbf44978b9b05ee 0xb6438f89b7122a 0x321217ec29100ae) (w 0xf446ac435b8d76 0x2c1c6ac437b8966 0xdee1bd879913de 0xdf64be85fd12f1)) (q (w 0xf264c685fd1311 0x6e41e88ed71335 0x13941bd44798bfa 0x227c29d8479132e) (w 0x36641be8cbf1c8a 0x1aec16c83e50792 0x1b5425082f71e1a 0xbf402b82910e3e))) (q (q (w 0xbdc78686bb190a 0xa4416c871f0942 0x378a17bc2fd0daa 0xdfc6be42fd9cc2) (w 0xbf4544811515ba 0x32fc2468f0514ca 0xb6438f86bb1e0a 0x15e17b829100ae)) (q (w 0x4564cd85fd132d 0x3b2a02bc057066d 0x1bba148c6050bfa 0xbde14889b10c26) (w 0xf6217ec6310cc1 0xdee26d84d701de 0x45223cc3830ced 0x1a2c28784bd8cde)))) (q (q (q (w 0x219c5e286b5135e 0x16de4d781010ce2 0x16da2e1c6730229 0x27f2318cbc504de) (w 0x11e414a463f8ce2 0x105631687e3082a 0x27f41238ee10529 0x45427386730792)) (q (w 0x994243800f082a 0x197432f85990b36 0x15c2f985cb0c5a 0x227c29b84a1068e) (w 0x3a0220acbc50d6a 0x11e625084d50372 0x3a042fe866f1371 0x12841a3847889cf))) (q (q (w 0x13d46e544798a6e 0xa341e383c90cbb 0x2f1232fcbc51b32 0x39241e34661848e) (w 0x3a6c33083c90172 0x198629b83470a16 0xf2238acebf1789 0xf1c27f8dcb0662)) (q (w 0x1764330837d0e2a 0xbc41e34331978a 0x27f2198c7150662 0xcc408a8673076e) (w 0x34ea198c89f178a 0xcc65e28331183e 0x19864d785fd1371 0x9d4694805d1a89)))))) (q (q (q (q (q (w 0x62c691803b09fe 0x172c1be85b7078e 0x1d9c00f8bc50bae 0xe2c14d87eb0f6a) (w 0x221451088010e9a 0x6e44d88603118a 0x15c44f853709aa 0x1c5619886d5068e)) (q (w 0x1ad423c8a3f0229 0xa6c5e285b70eba 0xf1a38bc0570daa 0x1c5438b829b082a) (w 0x6e451088010e9a 0xd1c02b853709aa 0x1c5e198889f0daa 0x1c545e2851517d9))) (q (q (w 0x143c5f6473f8e2e 0x6fc221852918e6 0x1c5438b873f0792 0x26c444288c50c06) (w 0x6e40d6874d0e32 0x20043fd801f0482 0x227c29b8a2109aa 0x15c36a8347178a)) (q (w 0xc9c6fc401f8662 0x13fc6e583c8837f 0x197c08a837d147e 0xf1c20a889f08f2) (w 0x15c36a829b037e 0x7c69d86bb0662 0x16dc1e34241978a 0xd1c2788b371b96)))) (q (q (q (w 0xdf419880570daa 0x2f1412085cb0bae 0x21bc5118582882b 0x29941df89fd17a6) (w 0x139c08a850701a6 0x168c00f8d3b0536 0x9042eb86d50b96 0x4041988057178a)) (q (w 0x90402c83c68483 0x227a00fc01f1a76 0x7e00f83c9082a 0x2a0c120c4a10002) (w 0x26c2198c337178a 0x34ea20ac6110c06 0x7c2508a151622 0x3c342e5833113fa))) (q (q (w 0xf1c16c8bc5007a 0x7c2508f05155e 0x172c35a889f000e 0x11e65e2803d1e1a) (w 0x1982273c51514ed 0x7c250458388f2 0x11e42db85fd00ce 0x3c345e286bb0b06)) (q (w 0x304443d4067807a 0x7340d480ab03fa 0xce417b82b5056e 0xfc3fe8a211a9a) (w 0x1b5402b8e450a9a 0xc6c74b837d16aa 0x13d408a84a117ae 0x15542ab8553003e))))) (q (q (q (q (w 0x160c23c8ab3082a 0x1aec0038067078e 0x14ec5e2803d1e1a 0x2db2033c89f0792) (w 0x7c08a84a10a0e 0x227c00380670aa6 0x7e5e2803d1e1a 0x3c32033cb9f01a5)) (q (w 0x111a2dbc03d0482 0xeec36a849900be 0x2fcc5f085290ade 0x1e5c38c87810f6a) (w 0x337c3c98799144e 0x13c433783d117b2 0x1aec2c18ab3082a 0x227c29d801f178a))) (q (q (w 0xf478685b70792 0x17e2fe88cd0c26 0x2f1435d85d71479 0x180e01e8f0d0b6e) (w 0x2ac0ce88b713f9 0x289c57d88250ce2 0x227c29d85831566 0x231444283c909e2)) (q (w 0x18c41e389b10c0a 0x2f84301837d00be 0x3c342db8bc50d76 0x6a408e4605807a) (w 0x73433881fd13fa 0x5841f4828705ee 0x1c34399877d0f6a 0x1b5402b803f0c0a)))) (q (q (q (w 0xf1c50a8be10b46 0xdf4278805f0c62 0x14ec2db831b0c06 0x11e420a83c9113e) (w 0xf478686bb0b06 0x2e7a00fc01f178a 0x1764414405f8a0e 0x50e35d8c7f0286)) (q (w 0x1aec2c18a1b0c7d 0x73601e8f0d178a 0x7c0e685070979 0x7e2c1803d1e1a) (w 0x34a0e6c66f0b05 0xbde28383150612 0xfa65e286b514e9 0x15c72287fd0cf5))) (q (q (w 0x15342aa8e970daa 0x12841848b550ae6 0xf1c611818b026a 0x1384283850f0792) (w 0x160c23c8ab3178a 0x454205801f1a76 0x90202bc89f039a 0x160c31f805707d2)) (q (w 0x4d66ba869680af 0x39da02bc057066d 0x170c4fe41cd863a 0x175c2508e5117ae) (w 0x2f1435a805706fa 0x298a120c03d1e1a 0x7c69d82410172 0xf2200fc89f0a76))))))))) (q (q (q (q (q (q (q (q (w 0xf4786801f048e 0x7e02b837d178a 0x7c12384f50791 0xdf45e2803d1e1a) (w 0xaa45e2401f80ae 0x15c1be801f078e 0x247200fc03d1e1a 0x25e4481895f03a6)) (q (w 0x90635a8c7e80af 0xcde35d8cbf0f55 0x3afc41480f511f9 0xcdc499866f1272) (w 0x7c6a7893f0b52 0x3d61208935127a 0x23f443985c103a5 0xc9c19483211266))) (q (q (w 0x40400f893501ea 0x21ca07ac241127a 0xca419088fd03a6 0x24cc73e81d38202) (w 0x16ac47e43379b32 0xdf66a7893f18a2 0x21cc1a8823313c9 0xdf4194832111fa)) (q (w 0x3d46cc8933066e 0x7c0808241127a 0x16ac137893e81eb 0x290a119c32b11fa) (w 0x15cc06d855113fe 0x104c38787bb021a 0x305c6d08801100a 0x24ec27f818b0a6e)))) (q (q (q (w 0xc7c48b8247126a 0x238400f82d90466 0x8ce499893d01ea 0x24d42d486b5111d) (w 0x1a32120c233127a 0x8cc2d182410a22 0x141c35a868a8467 0x3c141ba89390483)) (q (w 0xdd6283848c866f 0x2c41da83451e69 0x1d1412d87270d7e 0x30c404983950e86) (w 0x1b5c2bf8b310366 0x2e8c3a68d550faa 0x27944008803100e 0x245c1a8818b06ae))) (q (q (w 0x18f400f81ef063e 0x208c4548941127a 0x24cc07a88e110d2 0x24e19b82d90466) (w 0x15fc34983bf07c1 0x1eac058ca6d149a 0x15cc185893884b7 0x36c49d85370cde)) (q (w 0x96c38687b5021a 0x24d212dc03f09fe 0x9bc49f825b048e 0x24c19588fd0316) (w 0x24cc119833705b2 0x24f407a88e1003e 0x8ce5368e028127 0x1c48b82d90ffd))))) (q (q (q (q (w 0x24e4283805f0d16 0x1e49f86bb0cde 0x23f42ec8a3f0f55 0x1e49f86bb000e) (w 0x1f2c3a9886f0001 0x245c2e08e0304b7 0x28f447e82d9126a 0x172c52b8c85096e)) (q (w 0x250404986bb000e 0x21a003c01f127a 0x7ac35980fd0cb2 0xdfc52282cf186e) (w 0x172c35d830f0516 0x307c5328507010f 0x24e07a80071dc2 0x261a185c5d3151d))) (q (q (w 0x372a19bc8ed0172 0x23cc494890f05ea 0x239a1bec9a7131a 0x25dc48e89731b96) (w 0x24146e588dc878f 0x245a1e4c8fb1212 0xf8671688df05d2 0x241a1a6c34d1a7d)) (q (w 0x17f415043e98ce6 0xa864cc899b1342 0x377a20ac6711275 0x17dc07d44798c0e) (w 0x1a41ee80f681f7 0x99c10981c30382 0x130a034c1db045a 0x70e5768e2907be)))) (q (q (q (w 0xa6c4878e27032d 0x76e31e85890716 0x65c2d28b990281 0x241470b88011746) (w 0x18f40ed80fb184a 0x16241a8838b0536 0x23d46c6892a8283 0x142c24941979352)) (q (w 0x17e20edc5d10d1a 0x249449786070a6e 0x171c782892b1246 0x2474782892b0502) (w 0x2f7c46f891b03b6 0x81c195891711f6 0x84e134829483b7 0x34843a1855b0659))) (q (q (w 0x8e412e86c50506 0x2e1c3dd864d0cae 0xcb62528803100a 0x1b121eec55312c9) (w 0x193432b823904ba 0x62c2fb8da08943 0x26e44bd84ff094a 0x2a9a25ec8f1124e)) (q (w 0x23cc4be8929177a 0x14dc1898dc08ab7 0x39c16c89a915d2 0x175456d45838536) (w 0x170e4fd84468b6f 0x26fc4e4861d1389 0x25a42768e648c07 0x1dd45b688f10dda)))))) (q (q (q (q (q (w 0x262c0b1851113d6 0x102c2a98685107e 0x269429b88891192 0xae40558b3b0672) (w 0x2d7c47846058612 0x2db44b48281101e 0xce430289990a16 0x24341848b3b0572)) (q (w 0x1b5c40287bb0bba 0x26944d7816d100e 0xd5461d46058ba2 0x2ecc58f8d310312) (w 0x210c4b482e30502 0x1232308c90d1112 0x24fc3088b6d0a16 0x12140d481b70c0a))) (q (q (w 0x2e1c36b8e031b6e 0x200440188071746 0x269429b816d13ba 0x187c31089af121a) (w 0x180c2ee85a30c3a 0x33fa302c71f0ba2 0x2d7c4cd46118ba2 0x23cc4f5898d0d0a)) (q (w 0x243c4b58281101e 0x2ac59d83390bba 0x36fa309c3090572 0x29ec54485110a2e) (w 0x24a430883090c26 0x1b5c2c08ae70352 0x5b440088071746 0x26c44dc890f134e)))) (q (q (q (w 0x180c2ee85a30c0a 0x30a302c71f0ba2 0x1acc61b82d1010a 0xc3c1bf86b70a16) (w 0x181407f40c394f6 0x160c184892a8c0b 0x13443378e1c8b07 0xdfc35b86b3041e)) (q (w 0x2cea308c61b14f6 0x29040ac81a90ede 0xefc6db850701a6 0x19bc68b8ba3133a) (w 0x2c5c1a08801131e 0x26cc308896d1936 0x13fc72680010bc6 0x25fc4dd89a90a6e))) (q (q (w 0x168c07388f51382 0x25aa0acc6030c0a 0x26c462189a70906 0x25ec30e897c8907) (w 0x184e30e84828c23 0x25a460b853708ad 0x31222bc613134a 0x2aec0788ca503da)) (q (w 0x121474482ed0c27 0x26645ae841f0156 0x2e1c3dd83bf1b8a 0xf94401880513ba) (w 0xca46f28c170a6e 0x26bc4d2896911e2 0x180c308871f08ae 0x3a24309894085db))))) (q (q (q (q (w 0x2d7420f80ab090a 0xefc1f2866f1336 0x310c40889dd0e92 0x26c44b588f30652) (w 0x180c22b82ed0c3a 0x2662176c71f0c22 0x29e41e7832d0a0e 0x14dc0b689dd174e)) (q (w 0x232444489a51bca 0xe2c30889af1086 0x266c2838a788c27 0x2e9c3a483cf065a) (w 0x310c408816d13ba 0x211c46689b1134e 0xc94309861d111a 0x178c0f782ed0716))) (q (q (w 0x184430185a30e3e 0x163a0acc60502b2 0xc8409242ed89fe 0x2c7c09d8d30865b) (w 0x45c2958b3d05c6 0x21d45d98c8d0ace 0x21ea09dc2811646 0x6a40db813b1682)) (q (w 0x373c4bb89791b6e 0x1b5c18b8bb31646 0x2e8c3cb8b870e32 0x200440187fb100e) (w 0x134190832d103a 0x185c279413b8502 0x239c0b68613894a 0x2cf2318c8ef11da)))) (q (q (q (w 0xce46988b3b06e2 0x203c6c081a9036e 0x1b5c6db8bb318b6 0x200c4038ba3170e) (w 0x20bc4bc816d1002 0xbec2fc887512ee 0x4ee140813b0c62 0x32b4318c557141d)) (q (w 0x1eec4728dc5196e 0x2004402832d0efe 0xa140b684a512c2 0x25944af88b110e2) (w 0x1342c4813b12ce 0xa463c80c08277 0x1f7c3ee870f149a 0xbec0c5803f09fe))) (q (q (w 0x268c47684a509e6 0x230441d896512ee 0x15142a1853f065a 0x13409d8c230a6e) (w 0x35dc0fb40298536 0x15940db85390a6a 0x23e46f58dfd18b6 0x1dfc3dd86d71dda)) (q (w 0x1f943f3832d0e6a 0x129427989930fbe 0x26dc4c18971050a 0xa442988d9135a) (w 0x2372060c71f009a 0x201419687bb154e 0x14dc408816d120a 0x2424481890b1202))))))) (q (q (q (q (q (q (w 0x30602680c1122a 0x174c2d1861f0c42 0x267209dc1590c0a 0x36c2a885a713fe) (w 0x1c3c3dd810d0ae6 0x14dc4c78801100a 0xfc27f8285182e 0x26a44b682fb0316)) (q (w 0x27244bf89111366 0x302c5c041f791ea 0x24ba2b2c0570a8b 0x18fe4db89831c9e) (w 0x246a2b2c2810aca 0x259c4b8895f1b3e 0x14dc4b845658aca 0x393c491465992ca))) (q (q (w 0x18fc02b85371346 0x3a2202bc5650cb2 0x45c5ae8b3d0156 0x2a9c6e288dd120e) (w 0x24141df8b870f76 0x20444ee8803100a 0x240447d8537182e 0x245448489031216)) (q (w 0x7dc09d856580ae 0x1c7c2e986050b46 0x1294773413b82b2 0x243c4d3896b02da) (w 0x27044e289b112fa 0x174c30285a30276 0x14aa09dc1590e3e 0x4c42ab85370e32)))) (q (q (q (w 0xd2c37441f78002 0x36dc388869b036e 0x1cc0fb87c10ff6 0x2244000862b0fb2) (w 0x7de29b88d11096 0x1c743e8832f0d35 0x120420c877d149a 0x14dc24c85550882)) (q (w 0x165453386b2865f 0x250c240c37f1512 0xc6c283899d0ce6 0x126608086b716da) (w 0x380c6f986d90f81 0x89c13184991256 0x13fc4c7832f03ee 0x16244d989a9050a))) (q (q (w 0x7de01f861b0002 0x15341d9863107dd 0x331c63b8dc5196e 0x20143bf87bb0832) (w 0x129429b8b811002 0xbd4117432f807e 0x16242d1832e845f 0x1adc24043ef89fe)) (q (w 0x19cc49d44818636 0x29bc26484810933 0x268c1178bf11246 0x187c31084ff07de) (w 0x174c2d1810103ee 0x7de30d80010d6e 0x23b44088059130d 0x2d3c4c243ef9346))))) (q (q (q (q (w 0x237a315c91f11d2 0x18ac02c8d0316da 0x20140dc87bb1b8a 0x1adc0b68285174e) (w 0x155c09e462b8a6e 0x1eec2b7857910f6 0x200440284f10f2e 0x23bc02c881d1312)) (q (w 0x129429b862b110a 0x188409ec3ef0716 0x18140fb88f50c3e 0x7de09d81590e3e) (w 0xf2c2a984490a55 0x2d3c4b9897507a6 0x20bc43a86b700b2 0x2dc79843d3916a))) (q (q (w 0x3c721f7cafb015e 0x25cc28389750902 0x13841e988e707de 0x24740d781b716da) (w 0x1e5c38c8d5b1b6e 0x277440087fb1746 0x22d44bc853702da 0x7dc43a897f12ee)) (q (w 0x5642e986050b46 0x6de30d813b0002 0x237425084ff1b79 0x2e1c3dd8059079e) (w 0x20144828ba713ba 0x204425285371006 0x2424481890b02da 0x6dc40d88a11222)))) (q (q (q (w 0x1c7c2e986050b46 0x6de09d838b02b2 0x141c4d084811711 0x2e8c6ad892f16da) (w 0x7de02c8915136e 0x13fc2a98d211a4d 0xd141e7881287a7 0x1d4c6638cad07df)) (q (w 0x356c5ac87cb0efa 0x29ec4978b9b07c2 0xf4c4d0850716da 0x236444c88530bf6) (w 0x13fc0008915136e 0x1edc3ef805911f2 0xa144c983d383ee 0x260c30f86211c66))) (q (q (w 0x26b44db89c9122a 0x18142d1861b036e 0x56438f85d30b12 0x141c4cd41b78276) (w 0x1eec5ec8dc5131a 0x1a4c40088050f2e 0x25f44d38b6d1886 0x21fc00044819382)) (q (w 0x120449485fb85ea 0x2632240c9c11362 0x23cc02c8c431c62 0x26c44be890f0902) (w 0x4ec0db89c1138a 0x56438f85d30c0a 0x26c430e89b28277 0x18746b14159935e)))))) (q (q (q (q (q (w 0x32b41a183ee836f 0x1f2c3c18753198e 0x13fc2528d5b0f92 0x1206308897e87df) (w 0x262a302c5331689 0x18744b4462b8e92 0x13ca318c96d12d6 0x28fc6a9463f970e)) (q (w 0x36040bf86ee8cbf 0x1904306860f0ee6 0x2b8c06c874b0ece 0x2ba20bfc0b905e2) (w 0x19064a1896d05ca 0x1a62330c31b1bf1 0x1d9c526871b0bd2 0x25b460d8341119e))) (q (q (w 0x14dc47a89591286 0x19844e089c91352 0x1e5c30245e98276 0x142c4c78c9b1002) (w 0x27244d485371492 0x17a454d83090cc2 0x122c4ac46d58276 0x293438e85290bce)) (q (w 0x26742a985730f6a 0x17a454d84e10daa 0x23d4330896d0316 0x4ec4e089c90a6e) (w 0x20e464345e99352 0x97e073899d04be 0x451f865d131d 0x19044d488f50d6e)))) (q (q (q (w 0x23d4073894305be 0x17a412f89c91256 0x160c52446418276 0x20e44b68ced131e) (w 0x17a4495825f0c82 0x97e09d88f51392 0x1ed22f4c80d1739 0x20440ac46419a1a)) (q (w 0x310a36ac62b0cbb 0x269238acae51a7e 0x1c5e62185370c3a 0x142c2408e5b065d) (w 0x188409d868d09c2 0x187448689a50c3e 0x389c0ac471b84be 0x3ab466485188e4f))) (q (q (w 0x12f417880010a16 0x97c4d28717090a 0x4ec75b88f10c62 0x3b0c22b8480897b) (w 0x17dc25e825f063e 0x115e12f861d11e2 0x201c36b809512a9 0x56204ac93f04be)) (q (w 0xc2404a815982da 0x24342de84850e36 0x269438b88f108ae 0x256318825f0c3a) (w 0x243412f87270c61 0x20146d2848088af 0x266440e85170aa6 0xc8475983a70d1a))))) (q (q (q (q (w 0x269438b813b090a 0x12f612f89b90bee 0x97c09d83a70da9 0x1b5473f86108dab) (w 0x97c25e84570652 0x2934245895488af 0x13b42a985730f6a 0x23c404a818b1332)) (q (w 0x26e44d285f708ae 0x256318825f0e2e 0x269c3da8a4d02b1 0x18aa0acc25f0c3a) (w 0xb7c74d80b90cbe 0x20e46ee84851282 0x1c5c09d86b70cc2 0x32a468e445784be))) (q (q (w 0x5fc28c890f0c56 0x189431182f10b7a 0x18c4553897d134e 0x2f8c000871702b2) (w 0x97c30e88f308ae 0x144454d8cfe82ff 0x1e24761890e897b 0x154c467880f1336)) (q (w 0x15e42b986d70c8a 0x18ac57b84f5100e 0x2f8c0bf8485097a 0x2b4c4d3813b0002) (w 0x115c3188aa712fa 0x1874479871702b2 0x3acc0db415984be 0xe9c18a8cfe82ff)))) (q (q (q (w 0x5040bf8484836f 0x18c409d8159036e 0x12020a0c25f0c3a 0x18ac0a08e7f0cba) (w 0x187409d8159036e 0x4ec0ac81bf04be 0x1a3c28b86108283 0x25435b83270daa)) (q (w 0x5660a0825f0276 0x19cc4c58a3f1c39 0x1d340ac88f1012e 0x3c5449f85011002) (w 0x198441c8001090a 0x5044dc80950d6e 0x180c12f813b0e2e 0x1c4241897c812b))) (q (q (w 0x23cc12f8095138a 0x310c543855a812f 0x25c4e2896b0c36 0x25e12f80950276) (w 0x27146218d1d16e5 0xca4190890f1252 0x97c4b58097022e 0x184c49a4097812a)) (q (w 0x41b488fd1e6e 0xe345ca8cbc8283 0x5662fb8281069a 0x1b6405a83c108b5) (w 0x57c099812d105a 0x200c3fd85eb0452 0x1c4c14c8135161a 0x23ec29b84a51a7e)))))))) (q (q (q (q (q (w 0x2184484890311fa 0x5040ac881b1142 0x187c16c8001195e 0x186c04a8d2d022e) (w 0x97c2fb83210652 0x393c4db40b5812e 0x2d44c1892f122a 0xca4190809704be)) (q (w 0x2d630d80951a5a 0x24042fb85c700ad 0x97c05a897112be 0x34b41948321012e) (w 0x2cd202bc61b012a 0x3ca205ac4191432 0x71426141418bee 0x39ac6968bcd02b3))) (q (q (w 0x141c04a813b0c36 0x171c09f82c482bf 0x238446e8e530502 0x239440b885d11ce) (w 0x1da462d413f913a 0x5fe1b482c50eae 0x24d429b85c70bf1 0x5fc4a3893b16ee)) (q (w 0xda4202417f8502 0x240c47e83410a6e 0x5fe0bf89151212 0x24042fb85c70051) (w 0x4fc0bf897112be 0x57c60681d90656 0x188416c80db0596 0x15c12f80970c3e)))) (q (q (q (w 0x42cd81c91a5a 0x25409d861b1cd6 0xa435089fe8053 0x302014c13b147e) (w 0x188404a80711596 0x15c12f80970c3e 0x36344c9413f863e 0x1a4c4d6892f11f2)) (q (w 0x1f244f78a331006 0x6044f1415f840a 0x9542b283fb0a16 0x4ec30d80490656) (w 0x1c7c04b809504be 0x278a0bfc057027e 0x373c6d14181901a 0x3ae44c988e912c2))) (q (q (w 0x20043498dfc836f 0x6fe51387970f6a 0x32ec0df86cb036d 0x1c7c0af817f0302) (w 0x25c04a825f0c36 0x4fc014820500ae 0x77425a8b328053 0xb440bd81bf052e)) (q (w 0x66c35182050e3e 0x29c05480ab018e 0x13842cd8a4908ee 0x34b473587370a1e) (w 0x1a2430d859909a6 0x15e04a80290276 0x10cc0db8dd3066d 0x6fc6e18cd31b62))))) (q (q (q (q (w 0x81459782d102be 0x1a2412f86a30e3e 0xa452480570276 0x1664269850f1a5a) (w 0x1a3404a813b0c36 0x23ca014c13b0052 0x15e4b5897d154e 0x25e09d8df90051)) (q (w 0xcbc477887f11bd 0xf1c1be86210c3e 0x339c6bf80010792 0xb642c4825f1d72) (w 0xa8c1928acb0636 0x25c193813b061e 0x28fa04bc0950052 0x4ec01480970d6e))) (q (q (w 0x25e2fd89ac8053 0x2714310861f07a5 0x2e9a063c5890c36 0x129404b80c70a6e) (w 0x6e4565809504be 0x268c19789b6812f 0x26c427f86210c3e 0x2542c4825f012e)) (q (w 0x20e468440979596 0xa409d80970cc2 0x4ec41c8f06812f 0x20e471b40c78052) (w 0x4ec04b8907027f 0x23e204bc0c70052 0x188430f85f5027a 0x25c47988ef11ba)))) (w 0x4bc0c704be 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2039866),(1,15089733908562725355524),(2,7969961830872748826777),(3,9187564033327756189750),(4,9445854494552153841833),(5,136903023509662),(6,136355548954729),(7,13825851550),(8,819744752983539863),(9,9187446933141247565976),(11,3357690258173347528729),(12,10330568530182749233172),(13,464162430310304853234579246152192750878760),(15,1024109),(16,1603340847951945733),(17,2048711556803578913924463196241926),(18,4612100382032457539620),(19,2048733840631423137338152290746374),(20,136905305546863),(21,53175285961234361082316596293316878361),(26,111225344855154132972478505),(27,873798943896756375),(28,109958746972232),(29,12986922203042607013913),(30,121),(32,968378385771577503),(33,14020088505352482988085),(34,145140367032329),(36,11275534473),(37,13423018121),(38,13423149193),(42,15089778950057228369924),(43,106392851688491550117806172),(44,136903493427353),(45,9187564043775398912153),(46,14462675240287337824262),(47,9187564034429348749493),(48,115154796513254352259309609),(49,596757225156414555084433989785),(50,13758890173),(51,41377109999037694595296610847871738008),(52,292678230243485161132489076659893600182408),(56,75264487748615771623170200),(57,14942214005766452543494),(58,8855301945476361715822),(59,1711436585125765173),(60,4612100385330992422948),(61,959373385405841557),(62,8744797139563191902377),(63,74961924211786391649190038),(67,616566985941897773091602628760),(68,959366237774971033),(73,9187564033328494387254),(74,136905305669743),(75,616566682972510056090136936559),(76,855785096552456355),(77,13020446739),(80,1252047979033092119),(81,4828646273487268707177574572442548048733716484),(82,64079857656638373778096279),(83,7822284279548522750104),(84,873787398487720084),(88,1032517256329337447074457518181),(90,153824911597259526984904775104351481151496),(94,10182836931263069331474),(95,28135032820598249706795323529964865252462692450308),(96,2776769486674822017679983106288635707403124782),(97,616566079136794050882308472984),(98,959373384130699413),(100,1153048512562888793),(101,66801121355909952204644488),(102,972894630185246873),(105,5050889509017264529007674656194712),(106,37782879930115227409481788),(107,616559127149243975961626869913),(108,4612172439626495467540),(114,10256777044239291965458),(115,136905305038960),(116,873798943896707223),(117,4706088541220902511881684694409369),(118,15533194455639710564372),(121,1044962119492493478),(122,9187564033325810032694),(123,968380584794800279),(125,37783101309059609408217129),(126,963859941059395735),(127,16107774064),(132,84630378686081858195890196),(136,12987471714768336388128),(138,117656133673046),(139,1121523315238166681),(141,633898146676441610717519790248),(142,569516497928940579173858312344),(144,3858156880803727915336147895655687836254994438),(145,136353804779609),(146,75263491448778362067296392),(149,9829165247124141455664202245118702802626939278084628655219210764192628740),(154,37782326356634788933599264),(155,10256777044239291965461),(157,136905305694319),(159,9187523489935053742120),(160,309519165923766780676616413225),(161,75264524561030878875525273),(162,968374537346662553),(164,7933005280785607237785),(165,70126220762172394527023240),(166,6641512482404987215937),(167,9187514495932891865172),(168,972894630386606238),(170,15532721522146183782436),(172,8154433775210545561748),(176,871594415858877994689385144328),(177,1459212463790161989),(179,117107921231941),(180,9445602263833748308137),(182,1711436585461653595),(184,75263565235754107149688968),(186,75263528355776758612803736),(188,75264155635157153627930792),(192,9187550532426693943465),(194,75264487748615772428640392),(198,633898146454999612642135916720),(199,13758865588),(201,136904701305001),(202,88521290514584),(203,12544907498383186198613),(204,8892199938873548415128),(208,1080961229026295973),(210,1085494518219350169),(211,75264524570041376665165982),(213,136905372786886),(222,10773132750418941878306),(223,103069781460128006520275036),(225,534854479798351159825108500631),(227,75264155491030419136331912),(229,127008560046263),(230,534854479355543726516199432328),(232,10846928735012546469922),(233,41375974065238602427810568990454456374),(234,1153058409308160169),(237,7084369478403971285044),(240,100617059328150),(243,8523364145387386757278),(244,819750800968704162),(245,1035923583082487970),(246,636368585740107231664436224150),(251,69955674187501789102604427595296415851),(252,89466598545432033873960998),(256,75264229494189942858244277),(257,8523364136590689722526),(258,1736797),(259,16644472884),(263,1049443179064270998),(265,5192893617573409778588411877654696),(267,1914087023015657508),(271,569490201172561443875008716841),(278,855784546662473897),(279,309519165923807309774325096473),(281,126035128862785860362739753),(283,16644751542),(285,11363757335096324431908),(286,11806407135271382786080),(287,1531292598621872196),(288,1121528812796551352),(289,34155881060794063376621613),(290,14227898461),(291,136905372639433),(293,6973698017312745242760),(294,64987179291726390381420702),(295,32154296164487064914343807086870064152117134802948),(297,77379997130867645116514480),(298,1080994767956271209),(301,107905816442159843716276265),(303,136905304703087),(308,77380144830941916154101935),(310,591804859909002772684238684311),(311,1121528813870030973),(312,594281343638898662748470952072),(314,11806208973588639588377),(317,96718677547956825762406441),(321,11215908654132681343016),(322,3984951633517111484457),(323,12986931216290182045721),(324,4612172442925231693850),(325,77380144655275690619691160),(326,1121528812662235329),(327,72846340749793457857699976),(328,309517956997884121699099852828),(330,5192893617573409665995122121490600),(331,8523364145386782736542),(332,4612172441275964235802),(336,569517102686984773717593866299),(340,136905372541081),(341,990910129817165977),(342,229256563884123),(344,871582331028404850141011050580),(345,14315123802947623362626),(363,8560329692228892418217),(371,2031740),(373,819754099503210553),(374,34155954847763760607993881),(377,37783101291044111387164719),(379,616563660731806546457364209847),(380,819754098429468729),(382,72846488539946319787458718),(383,8818584116956870533279),(384,113262651236535),(389,1121527164602605737),(395,195720318353413),(406,9187437920993250844808),(407,18270164417036605023823381180688305424170119143449),(408,127005874954349),(410,114857140427432995629015132),(414,12544200349672429297689),(417,11363460092572981370921),(418,11363460092572981239833),(427,4612167960768899620909),(429,1121528813870129336),(430,75264155626139508274430105),(431,12886450356),(432,72544109421002686637588616),(434,33615797800456506078112534585438493007266933948420),(439,136904701567177),(441,9187446923242824073249),(442,1121522765616816310),(443,193137991266166129909121024006),(444,1040453574143238327),(445,8560329700476840362137),(452,9445818455309170507958),(455,11806208975238779568157),(459,732891939054790170753278222374),(461,5213153742139295070122232398553224),(462,869294245764432020),(463,15532721522146049171497),(464,9187518997331550052505),(465,41376886855392946000521438505370574997),(466,75264118741675603815604374),(467,1121523864859771033),(471,14020088496006164389941),(475,136905372393641),(477,3187019),(483,4300366066397138537841834253049912),(484,4300316545168789663786949891522600),(486,12544348968460132917321),(490,4612140932021893898281),(491,11953940561512800755778),(492,1044962122109862046),(494,105559492321344),(495,112163609419970),(496,819754098428944425),(498,1153058408100200601),(499,12101532534548770398216),(500,117659018911784),(501,99139812883294132015538193),(502,12027664488512367419458),(503,692768060877979418307804776268518263257492889746746245124),(504,54503398696883225119286178855812407364),(515,1035941177416278210),(516,2398342472200383365140),(519,824254950418882710),(522,12214657114),(525,1121513418157105309),(526,1040449725718405294),(527,968391031027835033),(528,14832672924),(529,14362058838),(530,71939609662749816162336918),(533,75264155603631956639121576),(535,5030631862445380626379100524970136),(536,616563962963256941016599928984),(538,8523364137141049565337),(540,126458199982134),(541,8523395679932774727833),(543,860287595661549730),(546,170159961037239700674280823109346566127620),(548,15121510078609214046209153087049875460),(549,9187564034429348651177),(552,500914421643819637591693636143115571167238),(553,1585326998124339232),(554,1585318751787130949),(556,1040435979809628329),(558,8191322753160931885214),(559,55010294225056178566103094),(560,9187518997331482943641),(561,136353670168665),(562,227807566732740204126902845448),(564,12544686758223864856661),(566,1121523314298642585),(571,7822248249101296885912),(572,14020088508101866037307),(581,14020088505352482988091),(582,15436791990),(584,127558852665510),(585,117659824218164),(588,12214550615),(592,4103490942106170434016579903012271205191385092),(595,217903139096903148601212043272),(596,9445818460808339390639),(598,9187446939737377677448),(599,131955422773452),(603,1153058409308397769),(618,4612100382582213353508),(627,9445854494553160720537),(629,136353804386393),(631,3121433),(633,111225344855139287552237609),(635,117661972496473),(637,871574472272491419320879611990),(638,1121498020363165748),(641,111230030877639140317306904),(652,37782289463146641447387161),(654,1711436585461653596),(655,13826007231),(656,4612172458870365184074),(657,7139687982440575868690553035563033),(670,3948071661666334056525),(674,309519165960727844261137555504),(677,1810644),(678,193520221224977),(684,4638725161255366280888117174639737801149562884),(690,41376907100658000875077072128800809064),(694,3726625148993387438105),(702,34155881069794665024528409),(705,75264487572958892272885872),(707,7140002461224858981835270160842817),(711,279805582112948285294753685529),(714,75264155630643657657573528),(715,9150666055327289966782),(719,8781690621113876734121),(723,131948912304215),(726,5192774760820757434078369334673560),(729,4612181473217049231402),(731,69822882502625414641688712),(735,64684172933937504151322689),(737,11990861072357764194370),(738,15436054615),(740,15436791932),(752,1040442578087477443),(754,309519166034519324153791078441),(756,8781690628811464974505),(767,13134563722822712729677),(770,12544866943991743733845),(773,1121499673590669349),(778,1966317),(779,3121521),(780,1941661),(787,13355929156956256428111),(799,128452537784647753291800617),(800,1589839395522699356),(803,92366560895066),(804,64987621995568111633637529),(805,12214829159),(812,12885663808),(813,999917329072120009),(816,136904768495797),(817,9445818463006825767088),(819,9445818463007429746864),(821,15436529788),(822,42540184500305789576100482492153725096),(827,1085494518689046718),(828,1121499673590669460),(829,208921437929597),(830,16644882646),(834,4612172455021604470804),(840,106115154485414),(846,4868347815329110187191894901489700),(853,72543371461155098035355710),(856,1044962121036144806),(862,693273021504083733080027897864),(863,14351864145614343290884),(864,1531272257522278429),(865,963875334557728919),(866,1541621601013594069809542570573828),(867,14647012050793696116740),(868,1711436585059000405),(869,102766516987534227232432181),(870,14794631044877875544068),(871,2793753),(872,1067474072463122637),(873,106389641513634774116737049),(875,3547457),(876,3383611),(878,109959484973125),(879,96722551936235436464341094),(880,14315015698961427202052),(881,14499483139698522718212),(882,14610163604140780027908),(883,14794640053176776130566),(884,14942204997467551956996),(885,1909540537132810259),(886,14351918195407746891782),(887,32039412254162035220398108),(888,14610172612439680614406),(889,126940605530679197676290068),(890,1071984270166646959),(891,1896056129751384131),(892,3547417),(894,3252501),(896,3350805),(897,113262516953251),(899,3252503),(903,3449113),(904,13134644787616005333065),(906,1711436585461358645),(908,3383643),(910,3416411),(911,1966189),(912,37782658519626954576404521),(913,108864806084683),(914,193137990638882247014594314246),(916,3252517),(917,864783495015989297),(918,136903694753945),(919,3252519),(920,8781695141206379839646),(922,3449129),(923,1004422027338637506),(925,3547433),(926,106115154436265),(931,131955757547575),(933,3416373),(934,3449141),(937,3547445),(938,4056932568687735245241479412228150),(940,828761848044257431),(941,169336870731781),(942,762635143467024416331977392181),(943,113262516953262),(944,69521056948153921066827878),(945,131955758121072),(946,126457259556919),(950,869295345141883030),(952,126456722620471),(955,3252549),(957,3252551),(959,3449161),(960,3481929),(961,3514697),(963,57491281268285738268900803298793144324),(964,1121498019154804776),(966,250089580155203019694128889862),(968,1080990366620786742),(971,3449173),(973,1085498367583641769),(975,3383639),(977,3449175),(980,14362312807),(981,117659958829110),(982,37783101322573159686955081),(984,14967038126),(989,3514721),(990,1117015317564211320),(993,1585317102452645968),(994,1896123752266924133),(995,1044962120432017571),(998,3449191),(999,3383659),(1000,3416427),(1002,3481963),(1003,1715923141249425434),(1005,3023211),(1008,3023201),(1009,132506655056073),(1012,864790092891062333),(1014,72540161358351517690183740),(1015,968378385771700377),(1016,1603413417061580868),(1017,1085494516742807721),(1018,756688307866116120),(1019,1071983719337189542),(1020,569483248557709473859642834972),(1028,13134568226422339772457),(1030,8781690633209645703337),(1031,11806208974138462511129),(1032,563012082606973001),(1034,96718234826097957422948393),(1036,4169459615448020197449),(1038,208921437380716),(1040,1085494517279744158),(1044,75263491484806059574755481),(1046,18776927656597554358921924727409786884),(1048,126458199195703),(1050,15436791863),(1052,136904768495799),(1054,9445854489053589078169),(1055,563009333358190666),(1056,126458199965748),(1058,12986931214640713572381),(1060,1589821251902939156),(1062,1085498367583838409),(1064,136904701386921),(1066,1121523314298650777),(1067,58035154640960899204431925),(1068,1121523315104096440),(1071,828761848514101396),(1073,7932973754488771240105),(1077,8486258940773246214184),(1079,93091900251240875556249641),(1083,131405465313438),(1085,12544686740081654538260),(1089,136352864862297),(1091,14020606458894264008763),(1097,12986931216839870775321),(1101,972894631192199324),(1103,893018),(1105,30528771529015707428003865),(1109,208923316879485),(1111,132506654679206),(1113,10330559522983360274454),(1115,7121267470700773654676),(1117,3468402263756720480281),(1119,1080973868778971237),(1121,1040449725718405289),(1123,117660629598263),(1127,11806479192865622122521),(1146,136905304703000),(1254,136353804877913),(1255,136355549855849),(1256,1116998272918429749),(1257,9445854489604284489881),(1258,30528513220554930210021401),(1260,972895730301067417),(1261,7932973756138441334953),(1262,4612194982366664163396),(1263,14462598659850004201478),(1264,1582191371073917402547305542893572),(1267,14020088508101866037301),(1269,959367338091905177),(1270,846776247090618516),(1271,3481957),(1272,65289410719595254227607702),(1273,13356005719799457685578),(1274,1121523314097201315),(1275,13355951676603929239594),(1276,126458200064064),(1279,1121518367436087446),(1281,13134550210373489336356),(1282,11363757331797856657444),(1283,75264118597542821405933727),(1284,1121496924677259414),(1285,1040449725718405270),(1286,23892664325),(1288,74960042206989475637559316),(1290,1121528813937238197),(1294,169328549208069),(1295,1153058409375342775),(1296,208915598630972),(1297,2924853),(1298,14362034231),(1299,3416405),(1300,2793801),(1301,7268580177124371767388),(1303,14362787930),(1305,3514709),(1306,118209782268063),(1307,72542190567755819241635860),(1308,869299193969549462),(1309,1153058409375523017),(1310,1153058409375342773),(1311,1153058409375523029),(1312,1121517267924459716),(1313,117659958763574),(1315,1153058408234655928),(1316,1121523864994226360),(1317,229256563753020),(1318,3416445),(1319,549710667369892238125945831575),(1320,990909029500231833),(1321,1531292598688980997),(1322,1153058409375342761),(1323,1153058409308233897),(1324,1711436584052072507),(1325,1121500773102297238),(1327,13134644792563942072356),(1328,1121515067961417897),(1330,1121528812863496375),(1332,3514649),(1333,1531292598487392281),(1334,3416421),(1336,1153058408301600949),(1337,2629941),(1338,1153058408301519029),(1339,1153058409979633880),(1340,136903694753976),(1341,136903694753975),(1342,187475121897532),(1343,1153058408234557609),(1344,968380583385489559),(1345,1121528813870047413),(1346,1711436583984914485),(1347,1071984270166909129),(1348,106115154485398),(1349,1121523315238051993),(1350,71939609662749818377199799),(1352,3121493),(1353,3121461),(1354,195720049893381),(1355,7822284261949826383928),(1356,113812339941558),(1357,1121523865061089461),(1359,12581188415610241425433),(1360,72544035634024741122056244),(1361,11585118262331840045082),(1363,12987016785231851560985),(1364,6004187523420365618274496959791140),(1365,1153058408301502617),(1366,1121523864993988761),(1368,131407142961303),(1371,1085495069049020623),(1372,5679530305664064955387258519887880),(1374,58034047714705543401275480),(1375,4868194298673394116349382059630616),(1376,968391031161823382),(1377,126458200227924),(1378,963877533245440151),(1379,132506050896047),(1380,1035937876733141093),(1381,131954818482281),(1382,693273021061307823869334331412),(1384,918840439003709588),(1385,105563317682209),(1386,72846340961485183151268008),(1388,869299193969451174),(1389,70126220762173494508462216),(1390,6752323574330410852500),(1391,64685353255309256893841428),(1392,32644797613788317690273865),(1394,1711436584052072501),(1395,13134568225872584024105),(1396,8855301946574799503416),(1397,118761551659204),(1399,864791195288797241),(1400,1153058409308135593),(1401,34156139355743491956580377),(1402,1121523315305259177),(1404,14056927951404959334480),(1405,12544348970109601751060),(1406,126456052252696),(1407,127006546518185),(1408,64080448001994924782780472),(1409,1117009269243183173),(1410,871582330585647010857989406772),(1412,1071983718397690025),(1413,7527140877968797368468),(1415,1661879945720954960),(1416,37782289463144991978610713),(1417,121508921319589),(1418,28413151358216849179811865),(1420,8486331036854419472534),(1422,10921283231934937759761),(1424,12544240884268300673097),(1425,13577312604388730675248),(1426,96722920871109212194504764),(1427,126458200129608),(1428,111225344864161882050142249),(1429,12986931216839938154521),(1430,1711436584656273498),(1431,72543371497190494003462196),(1432,11363487116369768685587),(1433,594275299009791579100713549908),(1434,732894659248564768110910160904),(1436,1711436585059000380),(1437,1121499673590669476),(1439,12987016786332638437449),(1440,101167217803285),(1441,12987016786332638421065),(1443,13577312605488510992457),(1444,12986931216839736827929),(1445,1121523864994128056),(1446,968381133946601622),(1447,1153058408234393753),(1449,911184322289079305327239561257),(1450,874046120815676244920770429013),(1451,968391031162069145),(1452,1032507282617047744531914989604),(1453,824258248953856148),(1454,968391031027605652),(1455,616564567426117209834797605013),(1456,9187446923243293974664),(1458,4612109407375801679904),(1459,15435776087),(1461,9445854494547858104405),(1462,136903694753973),(1463,1711436584052023349),(1464,77380439803184168507408544),(1465,37783101241484724075405353),(1466,1603372184301797477),(1467,1080963974516547638),(1468,127558852468911),(1469,4612194985665601437738),(1470,972895730301165742),(1472,1711436585461702748),(1473,70124486750212318741995656),(1474,17780270328602092265278209970992627716),(1475,3481969),(1476,12214829143),(1477,14362787964),(1478,819754096348921913),(1479,1121502422705283220),(1481,562164749229097569010686127702842412154884),(1483,102762421323924269040869396),(1485,810740300225749029),(1486,1040453574143418569),(1487,1121528812863496373),(1488,1121528813870317761),(1489,3449189),(1490,14056927941508213694537),(1492,37783101322573159686963280),(1493,37783101313557163466743881),(1494,37783101309053563638030404),(1495,37783101282031965873807433),(1496,13134590746619634556996),(1497,111225344855152482161532969),(1498,1481734860846047300),(1499,2292167331389503088785119655829574),(1500,31435797966662797806305316),(1501,1441187619047669777),(1505,977398225181556808),(1506,16107151469),(1508,1116998272919437369),(1509,9445818464106203160752),(1510,1121517267924459668),(1511,126456052383784),(1512,15436529764),(1513,15435857975),(1514,257522056942901639629588832297),(1515,1153058409979502793),(1516,1531279404817883209),(1517,13355951676603929239626),(1518,126457260458056),(1519,126456052482100),(1520,1153058409979224233),(1522,62266801009150950936789145),(1523,1153058409375260841),(1524,1715922041402204228),(1525,13577366650333239763017),(1526,136905372795096),(1527,114855848632865400885354555),(1530,105563317829665),(1531,122608902586519),(1534,111225344864161881848815657),(1535,1040435979876753577),(1536,131957436235935),(1537,7822284278442500808763),(1538,37783101322573159686864956),(1539,37783101322573159686701104),(1540,9445854480807251943593),(1543,72544035634020342270066772),(1545,9445854480257496055977),(1546,117661972742228),(1547,208915598770267),(1548,1153058407294771353),(1550,1711436585461702747),(1551,136905372475561),(1552,117661971939383),(1553,14228103261),(1555,11363757330148387692569),(1556,126458064961591),(1557,508962289270562889),(1558,5050891983687605519822213774377112),(1559,8855247872040303894580),(1560,11806208975238779543577),(1561,58035154767052343392026660),(1562,136355549347945),(1564,1153058409979240617),(1565,6490940583621243767063377816780832),(1566,77380144857966264442167465),(1567,13134644789265474297924),(1568,13355951675504417628234),(1570,12986931216839401283609),(1571,911196412949619837479378837528),(1572,8560329704325131124887),(1574,792345705295389363894032695356),(1575,122606352302232),(1577,846777347407683748),(1578,9187455946384997007444),(1580,109416642148224890183532586),(1581,11806425149670294888473),(1582,13577312605486161862697),(1584,15435776055),(1585,762635143466794743196744638517),(1586,136347831435357),(1587,11363649248705535975465),(1588,117661972029524),(1589,117659824545844),(1590,12544240884268300673101),(1591,1153058409375260825),(1592,1153058408100274329),(1593,14362116191),(1595,12101964894408326971399),(1597,111225787599531549674766384),(1598,1153058408301519001),(1599,1153058408100192409),(1600,1040435979876753583),(1601,990910679572979865),(1604,96718234826099056934559785),(1605,9187451444438664585364),(1606,117661972889689),(1607,1121528813870031017),(1608,111230030742481670519996520),(1609,9150449850652828827709),(1610,11806425149670160670745),(1611,900825488791502881),(1612,968378385838825625),(1613,1711499812682047580),(1614,72544109439023682216837256),(1615,479136349876896128801687073510680728485892),(1616,127005942538415),(1617,999917878961954969),(1618,999917329071923353),(1619,927842140230459543),(1620,1121513418693992617),(1621,1121518367436087494),(1623,105565196886077),(1624,1711473423597674588),(1625,64684615385545758554488896),(1628,13134536690777708732457),(1631,1153058408234492057),(1632,107598382910851808959569961),(1633,13577312605488242532429),(1634,31435797966662248050491428),(1635,812120101089506725772176728089),(1636,8486367065097252626491),(1638,11363577187812761837597),(1639,37782916841619424484696132),(1640,126455112196136),(1642,1153058409308299417),(1643,1486237360290619461),(1644,1121502422502916120),(1645,1153058409308414153),(1646,881473758874343951555439009828),(1648,102766590558304204449554485),(1649,10920940896786378424337),(1650,31133566403660103327064105),(1652,1040449724912951449),(1653,1153058408234410137),(1654,562996687028002841),(1656,1085498367583903945),(1657,812120101569158107083049582600),(1658,15436529754),(1659,810731500172902433),(1660,11364230282884576247910),(1661,12544200349672429494291),(1662,12629004730224578821920678820347691012),(1664,4612172463818771439689),(1665,1121515618521759768),(1666,1121528812796453057),(1668,117659959459892),(1671,15436791898),(1672,69520614136210963471056981),(1673,96718677547956825963823129),(1674,855785096552505507),(1675,4612167960768899743804),(1676,10920940896787183771655),(1677,102766074175604466259763269),(1679,1558297154224087069),(1682,128106796474565),(1685,2892123),(1686,1121527164602867913),(1687,871567821704568370928651264073),(1688,279798931323641768027426439172),(1689,1715923141249400912),(1690,37782400265222568704172085),(1691,37782400260718969076801589),(1692,136903694680169),(1694,990910129817329860),(1697,93094372470791053024649240),(1698,37782400265222567294836768),(1699,11806208975237974138905),(1700,194072191795292),(1701,13134590746069744394313),(1704,1116998264529788969),(1707,15680241429891399876681),(1708,15436791908),(1709,13134590746069744132137),(1710,14362140762),(1711,111225787599531549473415248),(1712,1080967826297438376),(1714,12101964889459450740753),(1717,9187559530278556172400),(1718,1711436585461702741),(1719,15532721495754548740121),(1721,1121523315103834265),(1724,136903627645081),(1725,39881140219807437750224043920356843580),(1726,1121500773102297254),(1727,7822320306145646018684),(1728,96718677547953526690521113),(1729,3023205),(1731,15532644956004581548073),(1733,12544821897003038195797),(1734,1531273906789720089),(1735,959370087072440473),(1737,1121517267789979801),(1738,1711436583985127484),(1739,126457259679816),(1740,1121528811856863385),(1741,136904768495785),(1742,1121515067961442473),(1747,28413151353713249351016473),(1750,1153058408100077721),(1751,11363757335096391540756),(1753,14362312799),(1754,12214632535),(1755,13134644789265474297892),(1756,1121523315305283753),(1757,14362787940),(1758,12986922207441122992153),(1759,7822248249101095469207),(1760,8855247895682689663068),(1761,864791196094103609),(1762,12987016785233059700809),(1763,999917328266420377),(1764,106388940523849175076970527),(1765,309512516130751096919064748057),(1766,1445724206037213237),(1768,7140240110045216009737335701307424),(1770,176480005750844),(1771,37782916652445147639250992),(1772,13577312604388730855503),(1773,16644882614),(1775,1711436585125814331),(1776,1080969476504428716),(1779,1153054010657857726),(1783,810731503931039785),(1784,109411845445267746416468059),(1785,11585118262331840045098),(1787,37783101322572609931141193),(1788,136904768495800),(1789,88521156264087),(1790,106394327464068236750848092),(1791,8458381363849932271854512301842468),(1792,792332405635386331264662855733),(1793,107599010113662765448470569),(1794,126037305911864475790409829),(1796,864790095777169465),(1797,968380583385440407),(1798,77378373754329416634458265),(1799,8191322756459869184150),(1800,99140403674553777119756305),(1801,594271671789475745816107458616),(1802,113262651236476),(1804,8855301945472603103291),(1805,102766516906484831129141302),(1807,524924358946567978634891927572),(1809,13392845164751415476272),(1810,9150395774467387613225),(1811,4612194980714980483113),(1812,878301993499820183),(1813,55010736987426550482116649),(1815,7158165462447820128407),(1817,131949717495881),(1818,131955757547623),(1820,881482827404411051613337985077),(1821,1661887643107762212),(1822,1153058407294886041),(1823,11584848044704527540250),(1824,1044962120096473257),(1825,64684615709847264802226262),(1826,126457260343401),(1827,107599010113662215692558372),(1828,1121515067961319577),(1829,72543371407105303624974392),(1830,131956831862896),(1831,34156102462248746930839593),(1832,1153058409375260853),(1834,1153058409308037273),(1835,9445854489604351402137),(1836,37782326455726625052336153),(1837,1080990367829262441),(1838,117660629917760),(1839,8855337980866557812800),(1843,594281343638898667696273252488),(1844,1441187618913452049),(1845,1071984270166909123),(1846,1153058407294886057),(1847,1121523315305275561),(1848,77380144857964063674138800),(1849,11843318662557464010793),(1850,9445854494552153727129),(1852,14056842373115092148249),(1853,12214681687),(1854,1121528811856789657),(1855,136902687924377),(1857,111225344864161882050142255),(1859,31608596902251279906180149597785447089935535357956),(1860,4612100385330925314068),(1861,132506654679203),(1862,96718234826095758131191840),(1866,14056711751131027808281),(1867,136905372377257),(1868,633900564306638848497622196409),(1869,4612100382582213353492),(1870,103914654646424),(1871,633883637795502613714926026904),(1872,1121514518205505689),(1875,810740296265965623),(1876,594271672232269676022179078238),(1877,9445854480257496047785),(1878,1121515067961434281),(1880,7822284278447064383545),(1881,1121523864993964185),(1884,116561655562329),(1886,14020390255874372501568),(1887,1121528812796190873),(1889,1121514518205628585),(1893,30226023524740091458338844),(1894,105565330923584),(1895,126456723587136),(1896,105565330792512),(1897,117660630564928),(1898,111225344864161881983033385),(1900,1121523313560445097),(1901,1121523314298724505),(1902,72542928631195542101860405),(1903,127558852796623),(1904,1121528813937238199),(1905,127558852665539),(1906,792354168514104524436404863036),(1909,1121523314298626201),(1913,15348254055017856032793),(1914,1153058408100339881),(1915,1121513418693976233),(1916,9445854494553093619881),(1917,475406758186701406196835196969),(1918,117657945563160),(1919,4612194980716792545321),(1920,3894638629537421891186809117278261),(1921,4868352778877179779426981237825672),(1922,136905372786872),(1924,34156102462244348481675305),(1925,16644964464),(1926,16643981421),(1928,1630435014825853002),(1929,136355549610089),(1932,1080980472223924305),(1933,1121523313090666671),(1934,109963377303624),(1938,12618469214426132832278),(1939,32519805381012908415419984993208384177039665659910),(1940,309519165960660268824035516457),(1943,128456079582043298905727017),(1944,3969702805299427304236673657772283389913726982),(1945,33234107648955476337745723800357969979)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475951 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c063c327074d 0x25e04a88510276 0x4f635b8e991bf1 0x25e09d8029012e) (w 0x2d20afc315074d 0x16642cd83e30392 0x2ac0b340b58b8e 0x1eec0878cc7154e)) (q (w 0x13fc2528a690f06 0xbec01f85c70316 0xfc17d80b482cf 0x129404a813b0c36) (w 0x245205ac25f09fe 0x1ed45268909183a 0x241c48485530aee 0xa40c580b5121e))) (q (q (w 0x129430d80950616 0x159205ac4ff04be 0x188404a80c10e3e 0x24042e3896b0c3e) (w 0x1ee2060c25f012e 0x13a469785f70c7e 0x237447588ed11f2 0x129406080b511e6)) (q (w 0x57c185802904be 0x25c30d813b012a 0xd4c0b28b84816b 0x14ac2948d471b02) (w 0x293438e86d70d32 0x14dc2b987b50f7e 0xa0417d85530bee 0x260c31084ed0316)))) (q (q (q (w 0x239c4ba890312ee 0x257c43a882f116a 0x57c18580b512fa 0x25412f813b0c36) (w 0xaca05ac0970052 0x27c32186ed1e62 0x14ac3e188451b92 0x1e5c38c87bb096a)) (q (w 0x2014221843d1746 0x35b429088010ff6 0x187c5d685530bee 0x240c4bb89830c42) (w 0x21d445a897312ea 0x17dc2a240c192fa 0x14a42f384f282cb 0x1ed43dc871d170e))) (q (q (w 0x26844d68db31b8a 0x129414085c702ca 0x24545d28d6c82cb 0x59448289071212) (w 0x2ebc4d84165840a 0x3040b2898d138a 0x2cfa060c205191a 0x257c4b883dd0c82)) (q (w 0x814060896b12c6 0x25c05a830b04be 0x2d630d80950052 0x25d447586d312c5) (w 0x241c6b988ea8183 0x2e1c3dd84f3154e 0x17dc5c08803100a 0x26842118963094a))))) (q (q (q (q (w 0x1c520b2c99b12ea 0x242449184f30c2e 0x25dc2528d731052 0x34ba0bdc9a70bee) (w 0x20143dd849909d2 0x14dc5c08e7a82ff 0x25c05a8f1d02fe 0x2e2405a849904be)) (q (w 0x293475e417f816a 0x25c432c8dc50f6a 0x66e4b5896512be 0x8144c38baf1345) (w 0x2ddc60b417b82f6 0x37143da8673149a 0x5fc274817b0a6e 0x25404b80b50336))) (q (q (w 0x2e2405a8f1d04be 0x2ebc4cb40b5816a 0xe9c646817b930a 0x108c4d089750642) (w 0x15bc5d78c7282ff 0x5943dd8c8d130a 0x108c4d08715100a 0x5964ba84a512c6)) (q (w 0x1ed4526816d132d 0x24840bf88eb154e 0x2684211896302ca 0xa405a899512ea) (w 0x25c09d825f012a 0x25d40bd89a0812f 0x5966e28f1c816b 0x24540bdc2d708b1)))) (q (q (q (w 0x2ac33c8339192a 0x24bc3cb86d7096a 0x4446d387b70f7e 0x13b46d98993040a) (w 0x2088c46d11f2 0x245449789b71e12 0x44442c8ca90612 0x20e44b8846d17ea)) (q (w 0x97c09d8b89138a 0x5fe04b8029012a 0x1d3436b8c951a85 0x296c4558801100e) (w 0xfd40f280370682 0x166c37a87310002 0x5fc12f838b0b32 0x25c30d813b08da))) (q (q (w 0x3cbc24a4037812a 0x19ec1b086a91006 0x1c7c16388590d12 0x3c1fc86b104aa) (w 0x12401b8385070e 0x25409d861b08da 0x5fc12f838b012e 0x238473c8b80806f)) (q (w 0x19cc0cdc9411486 0x13b40cd41b789ee 0xa433988e10337 0x12620e2c25f02fe) (w 0xdc0bf81c50a6e 0x215433981d2838b 0x5fc12f8db50b76 0xdc0e28095012e)))))) (q (q (q (q (q (w 0x5b448540378e3e 0x62c2b987b5149a 0x23f423688dd09da 0x24242a985370ce6) (w 0x25c04a825f006e 0x4fc480403782fe 0x261c72c88ec827f 0x12dc66a89231846)) (q (w 0x259435b86610002 0x24dc72c8cd8838b 0x425b8689122e 0x19cc49986b70cc2) (w 0x25409d81c50a6e 0x74e0bf8037012e 0x9564f78803182d 0x259c48d8d5b038a))) (q (q (w 0xa8e42c830f0612 0x125c0818f250855 0xefc25a87c30ae6 0x32cc3cb87a30f76) (w 0x200440288e509ee 0x207423683dd12c2 0xa8c41c81c50cb2 0x71441c896a838b)) (q (w 0x5fc01b813f03a6 0x97c04a8029012e 0xde0bf8bc50276 0x6da09fc2d71db1) (w 0x2164611813f1cfe 0x4fc4288ed0836f 0x4ec04a8097006e 0x5fc014825f036e)))) (q (q (q (w 0x4ec04a8097006e 0x238429b819a836f 0xca433989331276 0x4ec428813f036e) (w 0x25c014809504be 0x201bc03702fe 0x24841a8813506d2 0xb940c589950a6e)) (q (w 0x190c2ab812a826b 0x15e427d89970c8a 0x2e8c3dd86d7016e 0x2004402880715be) (w 0x3bdc4c2881d09ee 0x23ac0c582e5026a 0x17dc43e8837117a 0x258c4ca85371336))) (q (q (w 0xdc12f80971cfe 0x3ca4000412b8052 0x17dc4b1812b120e 0x265429b825f1336) (w 0x23aa095c029006e 0x261476d82d91b96 0x12dc34480c91242 0x265435b86610002)) (q (w 0x19e419c8c94826b 0x2b7c40380ab0dae 0x2a6c42c84e1103a 0x16fc47589070612) (w 0x4ac49c846d027e 0x17dc29b813512c6 0x25c04a825f0276 0xdc01489951336))))) (q (q (q (q (w 0xde01480371342 0x25607080df13c1 0x32ac26d81770385 0x2e8403340978a0e) (w 0xbec08640678a0e 0x178c52440df8316 0xe5c130827a81c3 0x1c1438486e30dce)) (q (w 0x274072847f093e 0x58420b8cc70ae6 0x1ed435e80df021e 0x1c3439987670efa) (w 0xbec0c5803f09fe 0x39608983a4813b 0x292089c1670e71 0x554400412b88ee))) (q (q (w 0xc04616413582da 0x320465382d082ab 0x17c4310822a82cf 0x1d0436383b517b6) (w 0x37220bfc6e90dca 0xed41eb419b8aae 0x12742aa856e836f 0x7162e78c3c8387)) (q (w 0x23020e9c6071189 0x237212fca4d150a 0xa6c1f088fd05be 0x293400f807684c3) (w 0xa8e01e89aa84f7 0x2b1c359863317c9 0x2782159c30d06fe 0x2a2162c895109e)))) (q (q (q (w 0x33421042c781ee 0x33c6c78c830986 0x155c29640cd8652 0xeec37684470252) (w 0x8e425082830e86 0xb2e6e885728507 0x22e444e84ad1179 0xb5e27884ff09d2)) (q (w 0x231219bc03d11a9 0x352c462434d8b76 0x171c32a87df1746 0x22d445c88d1006e) (w 0xc8442a80cf1e0a 0x1ac377808f0122 0x1bc029806d009e 0xd8601e88d500a2))) (q (q (w 0x24432985f51189 0x2ce4765437d811e 0xb6415a833911b2 0x1f743878a4d021e) (w 0x1bbc045808d0fbe 0x14c036804f00d6 0x2274055805100de 0xdc1be42b586c2)) (q (w 0x13c03586ef0c7a 0x144037805300da 0x234413788d886fb 0xf446a82b506fa) (w 0xb0c1a681fe856b 0x2eec19c8b3b1152 0x22c417d81051cd2 0x1c3c047808b011a))))))) (q (q (q (q (q (q (w 0x1f9c36b87df0e6a 0x236413788d106fa 0xb5c2e888b48587 0x1384161831b0d1a) (w 0xd8444e8049056a 0xf446a81ef0156 0x9bc1be88d0856b 0x39a43b588d9170e)) (q (w 0xb6418d83391162 0x235415a82b90576 0x13c14842b5807a 0x1bc036806b00a6) (w 0xbbc6ea8e688587 0x97c45642d786a2 0x14fc6a4854c84bf 0x16445c434d89c6))) (q (q (w 0x227408b88bd069a 0x22c416e82f51152 0x356c462436185ae 0xdc32987df1746) (w 0x1eb4460437d91a2 0xe3646880370b8e 0x4342e082330e19 0x24c14680e3116a)) (q (w 0x3b2c377808b011a 0x1ac036806f009e 0x356a071c05100a6 0x234401b86531b06) (w 0x22742768ecb01c6 0xd840478091018e 0x22c445e834d1172 0x1ac37782c305ae)))) (q (q (q (w 0x1bc029806d009e 0x22d2063c8a500a2 0x31c2e585d1071a 0x13c03586ef0586) (w 0x144037805300da 0x23c048837c818f 0x1b4027806b0dde 0x38e028806f00a6)) (q (w 0x14fc08784ef0d25 0x227445c8eb90172 0x1aec4e98a3f19b6 0xd8406380e30b96) (w 0x23416182d71162 0x13c03586ef0116 0x144037805300da 0xcdc46c82b5114a))) (q (q (w 0x38e6db88d8818f 0xad63be823394da 0x229445481551161 0x227417a82e905f6) (w 0x106445a885910aa 0x167424883e3056a 0x1bbc0f7808b0122 0x13c76580c70352)) (q (w 0x14c035806d00de 0xb6434684e100a2 0x23c04581fb0392 0x23420aac0c70352) (w 0x5540fdc5bb1e0a 0x1b4037804f1d96 0xb64028805300d6 0x38c16c81fa82ab))))) (q (q (q (q (w 0x1bbc0aa873314da 0x13c76580c70352 0x14c035806d00de 0x38ec32840e380a2) (w 0x172c46880370bea 0x23c04880e30b46 0x1bbc76580c70352 0x14c036804f00d6)) (q (w 0x1cca071c05100de 0x1ac3778ce30466 0x1bc029806d009e 0xd3445c415580a2) (w 0x7ee5eb84b7117a 0x9bc45882d71149 0xa440fd88d90d76 0x170446888b511b2))) (q (q (w 0x1bbc07181550b76 0x13c76580c70352 0x14c035806d00de 0x2c72063c33700a2) (w 0x1da439a8ecb0b56 0xa6c17783511cd2 0x14c06387f903de 0x1b4028806f009e)) (q (w 0x13941f540e380d6 0x22d445c8155917a 0x227473e80cf028a 0xae406d80ab020a) (w 0x73c45483091412 0x338c0ff81a90392 0x1fe4047808b011a 0x1bc0278053018e)))) (q (q (q (w 0x2294035806d00a2 0x22e3bf87350e1e 0x1da404585ab1189 0x13c02980c70ff2) (w 0x1ac036805100de 0xd04456408b81c6 0x22e0458e6903f7 0xe441b387ef02a9)) (q (w 0x2004403877f0dae 0x22e446081fb1b2a 0x22d402685b5024a 0xb8c44e88a91cfa) (w 0x229404582d905f6 0x23c046838b01c6 0x14c06387f903de 0x1b4028806f009e))) (q (q (w 0x19bc45e408b80d6 0x1fbc02f812a81c7 0x7bc6be8a5b01c6 0x14c06387f90636) (w 0x1b4028806f009e 0x22c458837f00d6 0x55633888a8824b 0x14c06387f9024a)) (q (w 0x1b4028806f009e 0x29940aa412580d6 0x14c06387f909c2 0x1b4028806f009e) (w 0x3b8424641fb80d6 0x7fe06385d71a0a 0x494452825f0ef9 0x2b343678afa8467)))))) (q (q (q (q (q (w 0x227445c80b91182 0x38441df8cbf00ce 0x22d42da82331aca 0x49445281fb03fe) (w 0x14c06387f9011a 0x1b4028806f009e 0x22c45886bb00d6 0x2361a88e688117)) (q (w 0x1f74526816d1189 0x23c04881d30cae 0x31c3fc85b11182 0x144037804f00a6) (w 0x22c468806b00da 0x5cc0a8408b91b2 0x49628a8ca516c2 0x14c06386690ff1))) (q (q (w 0x1b4028806f009e 0x22e04588d500d6 0x2282063c1df115d 0xf446a808b10a2) (w 0x15342708db882a3 0x17dc32987e50f76 0x244028861b0dde 0x1b40358053009e)) (q (w 0x22c450808f00de 0x22a20b9c03d11aa 0x292445e86730616 0x235404588a10ba6) (w 0x204446241fb807a 0x23440b981fb1172 0xd320ffc8c10a6e 0x22d454388bd03a6)))) (q (q (q (w 0x5cc0fd88b903fe 0x14dc04588a10ba6 0x2344460803d11aa 0x22946e6808c82e7) (w 0x22c45082d9063e 0x5ca046c03d11aa 0x230429b808d1e0a 0x544458803d11aa)) (q (w 0x2ed46b2408d91b2 0x22e41e8853309e2 0x304c45a85a9148e 0xc9446086b71d96) (w 0xf446a808b1142 0x13c029808d0ff2 0x1ac036805100de 0x13c400d8bd882a3))) (q (q (w 0x16a404580910a66 0x13c029808d0ff2 0x1ac036805100de 0x3b0c450409187a2) (w 0x5ce01e88d50116 0x5cc45a80911189 0x54445888b91182 0x2c8c30b8c168123)) (q (w 0x3b2c46886071182 0x168c2ec88d9116a 0x1440488a491d86 0x1b40358053009e) (w 0x22c450808f00de 0x552047c03d11aa 0x22c450808f0626 0x2343fc803d11aa))))) (q (q (q (q (w 0x144037804f00a6 0x1fe4071806b00da 0x144037804f00a6 0x13e046806b00da) (w 0x10ea028c54718d9 0x1d5449e40538f62 0x121c332406b928e 0x984709406d9ce2)) (q (w 0x12a2037c9c91256 0xf444a408b8b9a 0x123c0f68406811b 0x1f340148590811f) (w 0x22442d2816d1002 0xcc35a88811132 0x2214337887d0062 0x24433488948123))) (q (q (w 0x38e2af8de68123 0x546186837f1931 0x2d3c1848a470239 0x21e42708cf282ab) (w 0xb40198a470d16 0x19bc43e808d0122 0x21e42998bb682e7 0x291c75c8875094a)) (q (w 0x30e41898eab1122 0x19c44348ceb0066 0x2204048866f10fa 0x28a40b941d3811a) (w 0x142c299887517b2 0x244523868b10f2 0x234440866f10fa 0x5ce0e988610b56)))) (q (q (q (w 0x5c3998dff10f1 0xc2443281b91a32 0x21842d5817305b2 0x2174440888503a6) (w 0x21f4338886919d6 0x5e04680910cde 0x2c8c30d8d2d10e9 0x305c4018b871652)) (q (w 0x5c44482811102 0x22142dd88990c0e 0x24435b88708123 0x16e401487ac8123) (w 0x226444286070c7a 0x2a04558818082e7 0xdec26d89f50026 0x22040b9887507f6))) (q (q (w 0x222404888610ba6 0x1ad44484013802e 0x33b443240138026 0x224435d826f10e2) (w 0x21e400b88891022 0x142c42e88751132 0x221400985070a1e 0x1d2c11d88988027)) (q (w 0x170468c81b90e66 0x336c43a888510c2 0x222408b886905b6 0x4c5a78865002e) (w 0x5ce2e98e568123 0x31c45368a0310f1 0x34640dc88710e66 0x218404882dd0b82)))))))) (q (q (q (q (q (q (q (w 0x2d3c434886502e6 0x21d444281170a1e 0x5c444801319b6 0x27545ac88788123) (w 0xbd468c87330372 0x22142e0809110ba 0x22240098cdb10ea 0x32e443c4173802e)) (q (w 0x5cc434830f148e 0xbd468c873314da 0x24442e8a7110ca 0x336c43a88850b82) (w 0x5ce00b88890026 0x29b44488d4b1119 0x21943be831b1e0a 0x21e41e8856d082e))) (q (q (w 0x17040b984e10a0e 0x2214016803310c2 0x22240098cdb10ea 0x295c048885d002e) (w 0x5ce00b88890026 0x13e41e880b9094d 0x219451f8dc310f2 0xbc57885d30326)) (q (w 0x336c43a8885005a 0x217400b88890026 0x2cd20c0c1730122 0x141c53b88910226) (w 0x22142e08031005a 0x22240098cdb10ea 0x60443082fb002e 0x5cc438809110ba)))) (q (q (q (w 0x1e1437c80de8063 0x21e427c83d1082e 0x60443085c10062 0x24442e817310e2) (w 0x22140098cdb10ea 0x2224016802f0066 0x1ed42b74013802e 0x246193835a8063)) (q (w 0x44e26685531101 0x226411f87930f3e 0x21f4272802f0066 0x21e444283d10026) (w 0x219413d886c82e7 0x4340c588710636 0x13343d087a70df2 0x139c16c855310ba))) (q (q (w 0x13a435a8f051102 0xbc01988911132 0x21f400b8889005a 0x2212086c1730026) (w 0x1e943c08c770b72 0x22042a984e9099a 0x4c43e802f0066 0x37a086c10d0816)) (q (w 0x57c430885d09da 0x21f4016802f1952 0x43443a85d10026 0x5ce38580171112) (w 0xbc459846d10b9 0x43443a80171112 0x6060b988790e16 0x217406f813f10c1))))) (q (q (q (q (w 0x138c0c088651dd6 0x4c43e802d005e 0x222408688750ba2 0x5cc43c870b002e) (w 0xb43398868805b 0x20f2016c01310fa 0x21e46c6885d064e 0x1adc4408865096e)) (q (w 0x43443a85d10cc2 0x21c43c980171112 0x57c434402d805a 0x1334276867310ba) (w 0xbc01988810aa6 0x21d42e8801310fa 0x1e7c00b8889021a 0x138c0894017805a))) (q (q (w 0xb43cf801710f2 0xbc019801310fa 0x14341bd4013811a 0x47a00bc5d507f6) (w 0x25aa016c19101de 0x25a44b389011c8e 0x1a2c28585e2805f 0x1c0c16740338d12)) (q (w 0x23f41428934811b 0x3f2086c93b127a 0x3f65048d7d070e 0x264c36e84f91771) (w 0x44e4db898311f2 0x47e16986c3059d 0x32444dc85af12f9 0x6061ee896282e7)))) (q (q (q (w 0x74e009804f0f0d 0x1b8a0f6c04f0dc1 0x13c37241fb809e 0x156027805483ff) (w 0x1ca119c04f0d99 0x1bb2039c013009e 0x1bc212fc04f0026 0x277a130c013009e)) (q (w 0x1afa148c013009e 0x4c36342b58026 0xe00980028587 0x1c9216bc0131a61) (w 0x4c02e430d8026 0x4c027802680bb 0x4c0278022804f 0x4c0278b928047))) (q (q (w 0x4c02780a2866f 0x13c00984448147 0x4c0278448869b 0x4c027845086c3) (w 0x13c009837686cf 0x13c009878c86ef 0x4c027882c86fb 0xe4602786c4871b)) (q (w 0x156205fc013017d 0x3cc21cbc04f0026 0x3c9a1e0c013009e 0xd921e9c04f0026) (w 0x33f21b2c013009e 0x327a1eec04f0026 0x13c09043e18026 0x4c5c241218026)))))) (q (q (q (q (q (w 0x13c74343eb809e 0x13c1f743f58026 0x13c009824e87df 0x13c009809c849f) (w 0x4c0278094813b 0x13c009817e812b 0xb1602782c482ff 0x4e009804f0505)) (q (w 0x13e0ff80ad0585 0x7b2141c25f03d9 0xd3c1c742c3856a 0xe3e70584d8869f) (w 0xbac4898e251289 0x267c2a989aa85d7 0x1ae41bf86b287f3 0x105e3128e82880b))) (q (q (w 0x103e078840f0f79 0x250220cc01f0d25 0xb864e1892905c2 0x1d7a210c1830719) (w 0x171c4b64433870a 0x16ac4dd443b92be 0x16ec43544459222 0x10ec4804445888a)) (q (w 0x12945878b468877 0x11462d3899c8893 0x2d6a22bc07b0981 0x39cc40a41c18382) (w 0x196a22dc97912ce 0x1294291447f8abe 0x6240c183ea8903 0x120e3f08b468307)))) (q (q (q (w 0x10cc35386a90929 0x2ac08483a4890b 0x25a084cbcd1482 0x2b12243c46b1a4a) (w 0xe92247c07b140e 0x108c0a043a38746 0x258c4d089071336 0x17dc22441419272)) (q (w 0x89c11283ea8923 0x37c09b810e892b 0x312209bc18b05f6 0x2e7450585cd0c5e) (w 0x34ac143449d99e2 0x1cbc0e842879a3e 0x2042b141d184c2 0x17dc5a34081810a))) (q (q (w 0x269c4d480370b8e 0x12860c58b64893f 0x129e4d1851d1351 0x129c60f8ae512c9) (w 0x2e425a87971002 0x268a254c4f5135a 0x3a5c4d444bd9856 0x136e2548923097a)) (q (w 0x142c4ca817b0931 0x136c4bb8a610bba 0x26545b384a91246 0x136c4bb8a610a16) (w 0x1262254c4a91246 0x12f44bb85171cde 0x25da25ec4a911da 0x12f44ca80171022))))) (q (q (q (q (w 0x26b425488ed1346 0x340473f8976897b 0x268c30384bd134a 0x12f64d684a911da) (w 0x12f426dc6b51351 0x1e5c4008b2c897b 0xf4427889ad0966 0x23b425e8c1912ee)) (q (w 0x343a254c9a30952 0x261c18f8a4703aa 0x293459644bd8952 0x16e441d818b072e) (w 0x35cc4768ef712ee 0x12a44c3866f134a 0xe5e4d489a30c0e 0xe5c271c6b712c9))) (q (q (w 0x1ad44ca89ad097a 0x181c6a44397897a 0x153c0ad82bc89cb 0x33c6c9821108d6) (w 0x2a9c476832d083e 0x26a435b896509ca 0xe5c2258a49135a 0xc7c77b8977097a)) (q (w 0x56e25489871346 0x19d44bb8bc31b39 0x26a45f589a68423 0x25dc6548414857b) (w 0x10c4018b87057a 0x12a44c386b712ca 0x268c303815b1246 0x11ec03940439352)))) (q (q (q (w 0x309c16b8741188a 0x233c1b881b30456 0x24ec6198b7b13e6 0x9fc65489a7006e) (w 0x30c41ca897704f2 0xd44178818b154e 0x268c303883b0716 0x1d346b988ed1352)) (q (w 0x1eec40187d51002 0x129c40386d7100a 0x56c4918043134a 0x26b427184a9130e) (w 0x1ce19483a68087 0x28ba021c6b50085 0x176461c822b947e 0x9e625489870086))) (q (q (w 0x1a244ca83130931 0x12a44c38043147e 0x424189848684ff 0x3bd42838a4701a6) (w 0x1c3c6ae85d31b5a 0xbc4553818b0f6e 0x9e44d4815b1246 0x13fc13f85d3134a)) (q (w 0x36b44768ef512ee 0x42625489870086 0xc940adca471ab9 0x261c021810912ca) (w 0x9fc2e989a50952 0x200438a89a88087 0x25946d7874d0d6a 0x4266dc82d9064a))))))) (q (q (q (q (q (q (w 0x1adc40189e712c9 0x268c3038bb113de 0x2ac08489a509b6 0x29045e689ad077e) (w 0x42602185310a0e 0x42451742799aba 0x42613c89a50326 0xc7c2e98a491449)) (q (w 0x9e649d81091246 0x9fe52083a31799 0x14c413c8499132a 0x248c77b81010086) (w 0x1e0c1f842798212 0x2ec403487c90f62 0xefc06884a50c0e 0x2f341d289ad1352))) (q (q (w 0x10c298844b1482 0x8444d285a91dee 0x26946ae89a3063e 0x13fc0808ef70096) (w 0x424491831f0422 0x99c781406984f2 0x174c22c839b15b6 0x12c13c8069191e)) (q (w 0x424491831f1dee 0x64c11540698202 0x33d4084c0690ba6 0x8ac189815a8457) (w 0x1a608489a500d2 0x23b403985d9006d 0x1f14520410980d2 0x19bc5a389950fbe)))) (q (q (q (w 0x14c44d686070212 0x168c19482110086 0x26a44d18d73134a 0x1a447680730bb2) (w 0x1a4102804280d3 0x181c1408dd68087 0x814451898680d3 0x23b478282d9048e)) (q (w 0x25dc2d589a50552 0x26a448489a30b82 0x248a084c0430c8e 0x26944d6810904de) (w 0x268c32385ab1352 0x26b2084c0431212 0x394420a415b84de 0x8460ad89a50d6a))) (q (q (w 0x2962115c15b18c1 0x8144ca83d117d2 0x1ad41968b4f130e 0x1344bb89ad1346) (w 0x402182110bae 0x293404e426792ca 0x261c10283d114b2 0x23b433789950a0e)) (q (w 0x8ac49d8a7504ce 0x8442eb89770002 0x10c484883b12ca 0x268c4d686b50212) (w 0x2e3a04ec15b134a 0x2e5c34d80ab0672 0x1f244f78a331006 0x81444f83d10afe))))) (q (q (q (q (w 0x26b4084805f130e 0x19842eb89771346 0x56c4d28d5d013a 0x23b45a78d5c813b) (w 0x1ad40ad89a5013a 0x4246628994813b 0x242404e89230372 0x261c1e882050086)) (q (w 0x268c6cc897700b2 0x288c701415b9af2 0x268c4a889a710de 0xbd44d681090423) (w 0x10c484815b11da 0x24220adc09d1246 0x26b408480430422 0x2594177809d1246))) (q (q (w 0x242404e892302b6 0x1dc4a8409d8086 0x24246ad89ef1006 0x26a44d186070086) (w 0x335a0adc09d134e 0x15fc1f385ed0776 0x2e8c3bf87d103da 0x1f741a583490a86)) (q (w 0x26546028ba90fbe 0x23b4252849f007e 0x20ec6388bc3148e 0x42402189090cea) (w 0x27401b89a90c0e 0xc6c35b89a3134e 0x56c491800116da 0x7cc0fa81608423)))) (q (q (q (w 0x145c6db8c7b11da 0x2e8c3878b870f76 0x2004401880512ee 0x81440e8819069a) (w 0x2db42708211130e 0x42402189091076 0x269c4d489a30c0e 0x56c491809d006e)) (q (w 0x2654055801882c3 0x2c4476893b0576 0x207419083090352 0x1c3c5268e051b6e) (w 0x1f7c3ee83391746 0x25941408b29180e 0xdc0ad892302c2 0x4240218909134e))) (q (q (w 0x2744d489a30c0e 0x10e74a86948033 0xd4c0fd826300b9 0x2d240218d811a8e) (w 0x644d6405d85f6 0x46a04ec2a30033 0x22e2e6862d0116 0x2c610c82490435)) (q (w 0x330c32783f502c5 0x42630e8c410bde 0x265208dc70704c1 0x26844cb899d02da) (w 0xc7406581cc82b7 0x2d1c48140cb808e 0xe0c706416196a6 0x173c0368598839b)))))) (q (q (q (q (q (w 0xe640c6406d8526 0x6ac410835b1dc6 0xe041c1800f0b96 0xb44600826c831b) (w 0x20e47368087059e 0x19da0f9ce3d061e 0x4ec2f2418d831a 0x17744cb89070c0e)) (q (w 0x122a0fdc0010b46 0x181c639421195f2 0x25d425280370422 0x154c2d1845103f6) (w 0x60400080190a6e 0x46e08d813683f7 0x13fc108c03f04ea 0x1b5c196867111d6))) (q (q (w 0x200440389850e1e 0x106408a82a11a02 0x25d4483804d132e 0x172c2eb85d91332) (w 0x155c2aa800103f6 0x60400c85530a6e 0x7ee2a98018822b 0x8662288607132e)) (q (w 0x290a10dc1fb1335 0x149c3f6422b8ce2 0x290c124c3410512 0x160c0fd8e4284cf) (w 0x92452181931ca2 0x4540c080190d12 0x86c01b80010432 0x9e60fd890684db)))) (q (q (q (w 0x31aa150c1fb1331 0x3ee0c08d6b01f6 0x45407d8e510455 0x3ee13682a10436) (w 0x410c82670301 0x2f9c10d8019006e 0x3ee08a80fb04f2 0x8660fd851911d5)) (q (w 0xda434482d90652 0x290c00c81150302 0x8ae00080fb1872 0x7ec6358ce11309) (w 0x32c4400879718de 0x45472880191846 0xdac01f811a84cf 0x155410c8d0312ea))) (q (q (w 0x144427081fb0aae 0x9e40c0827b0e1a 0x8ac63f8e09057e 0x400c82670d0e) (w 0x394463581151ca2 0x19c4150411b822a 0x99e521862d0433 0xcac1358cd50529)) (q (w 0x19c4150826f0b36 0xe2434482670d66 0x1544115811b1486 0xb5207dc0fb022a) (w 0x12c08c830b0d4e 0x77c737813f1e06 0x174c35a831316f2 0x1c7c1248000822b))))) (q (q (q (q (w 0x1ad401b80190302 0x3ec08a8a430436 0xd8a08dc2190233 0x67c62c42198462) (w 0x2d6c0ab8219037a 0x1ca408d8a431676 0x2e1c3ea841704c2 0x181c2d281351006)) (q (w 0x26742ab855502b6 0x6407d86b50302 0xa6c08c82a103de 0x46e08c82a10cde) (w 0x26720adc3410001 0x46c0d48553026a 0xa8400c80fb0d6a 0x16343d6411b8232))) (q (q (w 0x16420dec3b307da 0x19c415081d1006e 0x155c130877b037a 0x297c6ec81b30cde) (w 0x2e8c3e68b871762 0xd44400880305e6 0x31ac30385a513ce 0x1ad40c0811b1ad6)) (q (w 0xa840f7801901f6 0x1a4a08ccc730232 0x1f7452687d11be2 0x86c2fb8c7317fa) (w 0x9e400c8181006e 0x3ec35a84510232 0x24c0c688348233 0x46e08c85510d6e)))) (q (q (q (w 0xa842d1867106cd 0x149c4288a550532 0x356c3f6822704f2 0x46c228803713ee) (w 0x20044018ba30faa 0xe2c00f8c7300ee 0x1f741a380190436 0x46435b800104f6)) (q (w 0x1eb44ba411b98d6 0x6428885a30aa6 0x46c08c8b6d0cc2 0x86c22885f7006e) (w 0xa8433880928303 0x46c18d818106b6 0x2ac43d40938232 0x2e7c15c85d709c2))) (q (q (w 0x31ac0d4831b142a 0x2e8c3cb8e031c8e 0x31cc20c85ab1002 0x6341508c230032) (w 0x86c35d8c1f04f2 0x24c63481190aa2 0x1d6c66681ec8237 0x5ac1bb82c104be)) (q (w 0x31a41c58c6b1546 0x1fec36c88010e9a 0x17b4293843d0882 0x17bc11282270032) (w 0x308c5c088030faa 0x11442fb80370126 0x46408d80010436 0x6a42388b0a82d7))))))))) (q (q (q (q (q (q (q (q (w 0x16041df80ab092e 0x168c2598afb1752 0xc6c5388a3d09c2 0x1f542f6843702d6) (w 0x20044018ba30f2e 0x152c6348c731702 0x185435b80191846 0x17dc01b80930232)) (q (w 0x24e10d811b08a2 0x46613d87dd02c1 0x46447d85e51235 0x251c746825e8233) (w 0x11436b83130db6 0x155c232879d1d86 0x2e46c68db30aaa 0x8144c984f51176))) (q (q (w 0xbc40f7840b0032 0x27bc6a589c4808b 0x46e4db84690f32 0x264c27882051392) (w 0x393c4e2416b9306 0x1344db832d125e 0x260c0b58d73122a 0x192a0c0c9c90716)) (q (w 0x60a0c6c5151946 0x15443d8857504ae 0x8d45208531031a 0x27dc3f88581077e) (w 0x2e8c3e887bb1e22 0x19343ef87dd0fca 0x6442989b70e3e 0x38cc4e280371392)))) (q (q (q (w 0x26fc4c189c90b5e 0x6044df87a90302 0x2e1c62e801a8307 0x2b8412187990c12) (w 0x16bc4db84690dba 0x814719898309e2 0x260c4e481831326 0x93a00dc181137e)) (q (w 0x90c51386090f6a 0x6c4db846915c2 0x60c102899309e2 0x260c4298181137e) (w 0x13c408d401b9392 0x25c402c82051326 0x6e4e489830036 0x24ba08dcdb30a55))) (q (q (w 0x291c5b682d907de 0xd8408d84c90a0e 0x89421e84430882 0x1f4c4fb8bdb0452) (w 0x6442981f70002 0x245435b89b70b72 0x32aa08dc9bf10a2 0x18e451f87b10b26)) (q (w 0x60e6b083a88303 0x5f44a3830f16e2 0x36cc4d085710ce6 0x18dc31c8e150302) (w 0x37f435b88510236 0x38cc4e487af0f72 0x260c00d88f909fe 0x26fc01b89c502d6))))) (q (q (q (q (w 0x16e401b871f1aae 0x46e4e48983136e 0x5f62fa85b91aad 0x89c04a8b410dd5) (w 0xc6c52080011342 0xefc0d4819f0046 0x356c2bf8581125e 0x2dc204ac5f510a6)) (q (w 0x251c1bf830f1d3e 0xfac4d0815d0ce6 0x9cc13e82591482 0x1f746638651077e) (w 0x2543e48a6d0f06 0x214c22184410a4a 0x14c42dc88f909fe 0x1adc00c85350a72))) (q (q (w 0xa0a04ac17d0bea 0x9640aec15d07ce 0x194400789a104fa 0x1f7431b86390302) (w 0x1f4c3e8877f03ee 0x16e4429809517b6 0x1adc00c85350a72 0x23e44288915007e)) (q (w 0x57204ac9b70bea 0x3c4d0827d04ee 0x18dc31c81810ca2 0x1f443bf81f70fba) (w 0xdc04a89f70fa6 0x16e471988530bea 0x14d429c89c9136e 0x245401f86b70032)))) (q (q (q (w 0x2564e288f910a2 0x1f443dd848117b5 0x1c7c32687dd0fca 0x2544b889c5006e) (w 0x23e427f8e330032 0x260c00d89b70b72 0x46c4df816b1392 0x1eec2408f10812b)) (q (w 0x19343ee87e50fa2 0x38cc00c80370e3e 0x26dc2dc88f909fe 0x6c4b889c91306) (w 0x5763d480948237 0x291c51f83250bc5 0x814570899282d7 0x1adc0ae871f02d6))) (q (q (w 0x26dc04a85890236 0x260c00d88f909fe 0x6a40aa864a8037 0x162465f81131afe) (w 0x1ad460f89150b6a 0x25610289830036 0x29ec08dc48704fd 0x2542838a3f00ce)) (q (w 0x6c35a8cbf0b12 0x385426786b280cf 0x29dc55b81ab0c5a 0x1ad403389bf0b96) (w 0x133c0d540678036 0x1ad43168a770d66 0x39c41058294812b 0x3c1455b859b04d2)))))) (q (q (q (q (q (w 0x57635a85cb0c5a 0x38ba0b5c4330c95 0x26fa0bec0111c52 0x6c033815d02d6) (w 0x19c0ae866a82d7 0x345405241818036 0x33ac1848a5b148e 0x1d3c1df8216814b)) (q (w 0x2e6c6338a4705ee 0x33ac052892f1afe 0x1ec40c089b7122a 0x44b886b50d66) (w 0x17642d1806702ba 0xb244ff41818036 0x6a40aa418d948e 0x6341028d7f0226))) (q (q (w 0x1abc0b5838919d6 0x1ad42d185d90302 0x44e00d806702ba 0xfc23280b909f9) (w 0xedc32540b985b2 0x23e45fa80b9122a 0x8144c984e10a1e 0x2e651f86870d12)) (q (w 0x26fc35a89830226 0x44e00d806702ba 0x26fc35a80b91305 0x2e600d806702ba) (w 0x3e44ff8a5b1afd 0x2e42ec866b19d6 0x19c0ae86b50d5a 0x18d43d88633001e)))) (q (q (q (w 0x37a033c01b0226 0x172c2e440b9807e 0x6c1db8b8881bf 0x2e2a089c0671342) (w 0xffc336416b80ce 0x18b40d586f5052a 0x17140c0c8390d6a 0x19c4d0801b02d6)) (q (w 0x6c03380df0226 0x6c2e885c88037 0x37e01b807480cf 0x1774033850b14ea) (w 0x23e2033c01b0bae 0xae419c8c9516be 0x1b5c2c081a91676 0xd43ef87e71746))) (q (q (w 0x168c4e2871f01be 0x26dc4e485dd122a 0x175c4b885d1137e 0x19e03386810036) (w 0x1ea2089c1a303d5 0x6c2e889bf00ce 0xdfc35b81f280cf 0x38f401980c38186)) (q (w 0x177403386b7061e 0x192c00d85d10bae 0x19e00d85d1137e 0x25c20b5ccd50035) (w 0x39444978da71072 0x5ac47c8673128e 0x8144c98db31342 0x19c00d84b719b6))))) (q (q (q (q (w 0x251c09f80de82d7 0x1adc35a80670ce6 0x6364d0801b02d6 0x614352859f0091) (w 0xfec35a8cab083a 0x6140228178830b 0x272400d892f031a 0x2fd447c89710d6a)) (q (w 0x2e2a022c16b0d6e 0x2fd44b889c90222 0x11403889a10d6e 0x6c033816b0d6a) (w 0x144454d8b8a8223 0x6c02280710222 0x1160b586b500ce 0x1adc35a8e7f01bd))) (q (q (w 0x6c0228eeb02d6 0x1d454d864a808b 0x1adc5f68037137e 0x1d602280670d0e) (w 0x1a3403a83130c95 0x19e02289bf00ce 0x6c033850b0f51 0x367200dc045137e)) (q (w 0xe6c0e340458a22 0x38ba033c3250ba6 0x2bcc49b407582ea 0x245c49e88e1126a) (w 0x2a7c5ec40df9286 0x247448f89250a66 0x2088c92b11be 0x2b94499416b868e)))) (q (q (q (w 0x2f6449e4175922e 0x27c05e418d926a 0x12d42958b49108a 0x20143cb87190f76) (w 0x12ca0dec8010ff6 0x6d40d683cd0242 0x239c05987970e32 0x20043fd84d511ba)) (q (w 0xebc1a888bb1c3e 0x2d92090c53f0962 0x48629f812119ee 0x9467d86c107b9) (w 0x15541e1821111be 0x294c25983cd0336 0x1c3c3dd86d70242 0x200440288070f2e))) (q (q (w 0x2c04657853f1962 0x6b625883c9078e 0x10dc52d83e30909 0x7c44f9891b0b22) (w 0x25a4480896b15ce 0x5fa0dac6b5006e 0x14ac0e9812f0252 0x17bc1a6819f0aae)) (q (w 0x8e40da8b29121e 0x193c395858113ba 0x1c6424b84a3141a 0x2e8c3e68b870faa) (w 0x200440187fb1752 0x14fc01b8419003e 0x39fc35a85a30032 0x2ab4287872d01e2))))))) (q (q (q (q (q (q (w 0x33ac35a80e7062a 0x27640478ca28253 0x12c4675812901ae 0x143c39680f1062a) (w 0x1e5c400881c8253 0x4be29f84b10d96 0x101a0bfc58112f1 0x3e40f584df002a)) (q (w 0x56219800f0082 0x242a020ce090359 0x66c47789790422 0x1c3c36b802f0b02) (w 0x2d5440088071746 0xc240aa81a90832 0x11cc31984050082 0xafc00c853f002a))) (q (q (w 0x427081290992 0x142c1db8e45003e 0xe140528040802b 0xafc00c8015158e) (w 0x142c27081290992 0x10200ac3b70002 0x134435781a714b6 0xedc00a855f0ac2)) (q (w 0x4a426482bf0032 0x56000850b09c2 0x2e8c3d681a902fd 0x200401985a316b6) (w 0x10641848e510156 0x6fc5978605096a 0x138400c853f0962 0x7c00a812f006e)))) (q (q (q (w 0x2dc2019c1290a16 0x3e410681691d3a 0xdfc2f1820f15b2 0x4a400a80331072) (w 0x22fc66e40158a16 0x311c240897912f6 0x36fc0b981a90fda 0x2e8c5c387bb02b6)) (q (w 0x201472f8aa10c0a 0x4bc0df88011006 0xb4400f8419006e 0x4a400c853f0962) (w 0x1adc35a850b09c2 0x2a2019c0150d06 0x2c1405580a5814e 0x1eec5a686cb096a))) (q (q (w 0x200440282cd0f2e 0xe141c38c9b04e2 0x138429f84b10066 0x142c025867f1cce) (w 0x1a0c35a86b70252 0x1fa45924033802a 0x3b743ce86070dae 0x14fc25886cb025e)) (q (w 0x29c088891a814f 0x257a053c0190962 0x2a64b689671022 0x2a4097c15b0d39) (w 0x2b2c053811d0352 0x1ad435b86830066 0x14fc258850b002a 0x2a6c05340158252))))) (q (q (q (q (w 0x5453d81290bc6 0xe141fe8b7c8067 0x28246be80f70866 0x2ac5ad81c10412) (w 0x36544008797096a 0x1a3400c853f02b6 0x2a441d740a78626 0xcc05381110d96)) (q (w 0x14fc2588eb90152 0x5453d81290032 0x2b9461787e88067 0x193a053cc170d2e) (w 0x181c028857900ba 0x13d40c585b10502 0x237c47d881f124a 0xe7c46e405d8a7e))) (q (q (w 0x1741a88ced164a 0x1eec36b81971b16 0x20144038797170e 0x14fc05388011006) (w 0x6e409a405d8032 0x259c4b4891b1202 0x17600c805d12da 0x25b44b3813512d1)) (q (w 0x168c0d4812f014f 0x1741848a9b023a 0x14fc25880331d5a 0x5453d81290032) (w 0x29d402080008067 0x1ad45f685d716d6 0x5453d8033076e 0xafc00c84c90252)))) (q (q (q (w 0x13dc0908b00802b 0x2fb463e8e090bae 0x24c00c84b1076e 0x5435a8a75195e) (w 0x2d244b6403394ca 0x6a4053405d91ea 0xce400c815b1676 0x29ec0198caf0223)) (q (w 0x8fc5d88998823b 0xb6469c41218c0e 0x48401380250b02 0x2dd2012c53f0c0e) (w 0x210454d8b3b0b46 0x468f8133004a 0x14ac40087971746 0x17430387fb0e32))) (q (q (w 0x4746ca88050f76 0x24c0198a7b0032 0x3b52012c53f002a 0x26644b189070276) (w 0x2ac07686851d5a 0x168c2c081a90572 0x2e8c25883091536 0x181c4018b871002)) (q (w 0x20143dd805d1ab2 0x29ec00c811d1b2a 0x14fc00a80930066 0x9453d835e804f) (w 0x9601380151ab2 0xd1c5dc860b1081 0x39c1db80011592 0x138429f83d11022)))))) (q (q (q (q (q (w 0x145c19c80151ab2 0x5428b8b27004a 0x1d645444027804a 0x27e41bf86b70752) (w 0xce19c830902b6 0x9c019816b1081 0x39b40614027802a 0x3bf447840338d6e)) (q (w 0x27e45b2818b0187 0x14fc258851b0066 0x9427080150126 0x29f459040ed804e) (w 0x9c0768517164e 0x138400a853f1ab2 0x4fc2154015804a 0x1602012c3e30ba2))) (q (q (w 0x4fc3fa88dd0046 0x23bc47386070ba2 0x257c01284cc804f 0x1294013818b0206) (w 0x27c3d18ba3002a 0x12cc1da844d077e 0x1c6429581390a52 0x20043cb84b50ff6)) (q (w 0x15bc24b85730032 0x12c427b809309f6 0x9629f88050f76 0x2fb41db808b0a35) (w 0x9402e86b50b96 0x1eec2b78497002a 0x12c427b8093100a 0x17446fc40258a7e)))) (q (q (q (w 0x9e1878a7b0a36 0x962588015004a 0x9c01283351935 0x9600a853f0962) (w 0x10c2013ca8d0865 0x22e78d87b106f2 0x18e400782ff1469 0x3ae402040ed8c6e)) (q (w 0x6407680011a5a 0x22c0c984c9057e 0x1062588015004a 0x10401386b70d65) (w 0x5401281cb01da 0xefc1ff8722804b 0x1c6425980e90a52 0x1fec64681e50f2e))) (q (q (w 0x59c16882cf1002 0x1ad435b8c9b08da 0x6429f84b10d66 0x9408b8093062a) (w 0x7c0b04041802a 0x40e351804081d3 0x168c0738f330151 0x31bc7828037003e)) (q (w 0xdfc081883d0326 0xc5400a80010082 0x10cc0b34041804a 0xc5402086370207) (w 0x1fea020c015004a 0x20bc4be811d866e 0x7c07387ad103a 0x3c1401b80011596))))) (q (q (q (q (w 0x14fc258883d03aa 0x45c04983150032 0x10200ac015004a 0x2d200ac0150d42) (w 0x324012c06b0ce6 0x2a6410940419af2 0x24631685cb0122 0x1a1c28781650281)) (q (w 0x2d672a8cd50032 0x2d4064c5a301d1 0x2e1c3dd8e5519aa 0x14fc64d8803100a) (w 0x24407380370002 0x10400a8cd51caa 0x335472a809101ce 0x10600a853f0962))) (q (q (w 0xdc20c86170191 0x317448540918ba6 0x2d60b0860712f2 0x12c4646853f0049) (w 0x1063518040804b 0x39ac35081e3071d 0x24431c86870b36 0x18f42878d7900a6)) (q (w 0x5429f802500a7 0x3b7c0408294804b 0x25472a813d0d66 0x39c35a862d0b96) (w 0x9602084b1004a 0x23f44998bfd1279 0x10644018b870ce6 0x3bac29f801f1c86)))) (q (q (q (w 0x2fb40738015006e 0x39fc01285d10a2e 0x5e2020c0251db6 0x3bac76d8041002e) (w 0x1ad464e4025804a 0x174466d850b07f6 0x18145c381608083 0x2b2c20c81bf1006)) (q (w 0x6401b853f003e 0x94024804102ba 0x10ec6fb896a8103 0xb7c1e3409192be) (w 0x37c3d688e7123a 0x6401b806f1596 0x42588eb9002a 0x44212406f803e))) (q (q (w 0xe0435781ab052e 0x4631680950706 0x100439b851f0d65 0xe0c0be40958806) (w 0xc6c35b86b309be 0xe042d685a08193 0x25406487b10ac2 0x2db435b80490082)) (q (w 0x6841d640958636 0xe0c26f8dbf02de 0x18e42c987b1001e 0x28f418d80950c6e) (w 0x12402084b100de 0x9404080110d6e 0x1a944064041802a 0x336c28583fb09ae)))))))) (q (q (q (w 0x1042e9859880df 0x10434f8af08103 0x346c0a640958102 0x14fc0df80a90966) (w 0x366c054c4b11d72 0x94040862d012a 0x104037801f0ba6 0x2ac26980a48103)) (q (w 0x12d418f8af50296 0x21440ae81bf0152 0x3ae402580810802 0x1042e9801f00de) (w 0x10601284b10a7e 0x2d2446f837d0475 0x1eec25a84b31c36 0x200440287970e9a))) (q (q (w 0x2144769814d0832 0x13dc04980150a7e 0x20601284b10082 0x27dc15a82230465) (w 0x39ec6da86fb0dfe 0x11541da81bd013e 0x14ac27d884500ba 0x294c25a84b31da6)) (q (w 0x1e5c3ea87190f76 0x200440187fb100a 0x198401b8419107e 0x7c040829b191e) (w 0x24c00a80190a7e 0x94258804109ee 0x818ba6 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2039866),(1,1842008533760098308),(2,7969961830872748826777),(3,9187564033327756189750),(4,9445854494552153841833),(5,136903023509662),(6,136355548954729),(7,13825851550),(8,75264524642103918505410712),(9,1240299888508299801068660221155127919850216312826741173734306149081092),(10,136901479604309),(11,1040449724912836761),(12,2039898),(13,2039932),(15,1024109),(16,1603340847951945733),(17,30528181147628708391256082),(18,1121523311076941909),(19,8781690632659889807543),(20,136905305546863),(21,53175285961234361082316596293316878361),(22,65289927228437564365152404),(23,107602884312759398763593764),(24,1873549128207368272),(25,75264118737165406648590488),(26,111225344855154132972478505),(27,16712073327),(28,109958746972232),(29,12986922203042607013913),(30,121),(32,1121523315237691477),(33,37782916652444047322193945),(34,1121513418694000809),(36,11275534473),(37,13423018121),(38,13423149193),(39,1541626553982603198926382958813188),(40,12544348975607159889997),(41,616563962963202877476213497948),(42,1842014031989407748),(43,106392851688491550117806172),(44,136903493427353),(45,9187564043775398912153),(46,871585052144480632283108966485),(47,9187564034429348749493),(48,115154796513254352259309609),(49,596757225156414555084433989785),(50,13758890173),(51,636376444348221529362827329672),(52,309519165702284252952962465833),(53,60453006104531630346117174),(54,77380144857963513515614377),(55,1121523315238314153),(56,75264487748615771623170200),(57,1121523864859648153),(58,41376562260077937493347080601215369367),(59,1711436585125765173),(60,4612100385330992422948),(61,959373385405841557),(62,8744797139563191902377),(63,74961924211786391649190038),(64,1121523312150683733),(67,616566985941897773091602628760),(68,959366237774971033),(69,75264155635163200337911960),(70,927842690590359715),(71,42706114870985506964910145579471151254),(72,4868273538926753064380349964574784),(73,136903559979103),(75,616559127186155482906608713880),(76,855785096552456355),(77,13020446739),(78,90),(80,1252047979033092119),(81,71952436469305585431718447393812955140),(83,72544035543911510915416100),(88,8560118007651766681736),(90,7464421968194166878645598129291329),(92,84628054328779524788133910),(94,10182836931263069331474),(95,3434452248608184778661538516841414215388512260),(96,7139938079275577347052124557213782),(97,126458199736344),(98,959373384130699413),(99,132506654793897),(101,547234787217615575971481854105),(102,9187451443337005179033),(105,5050889509017264529007674656194712),(106,37782879930115227409481788),(107,616559127149243975961626869913),(108,4612172439626495467540),(112,616566683599766919587936272552),(113,1153054010188095678),(114,5050889508714959228579277362634901),(115,136905305038960),(117,4706088541220902511881684694409369),(118,131407143428279),(121,1044962119492493478),(122,9187564033325810032694),(123,968380584794800279),(125,9445854479707135778911),(126,75263528301732462566072472),(127,16107774064),(129,1040444775969775769),(132,1240306482227077372061270944603589167872729875556165714468223450365956),(134,7379517376982227263542),(136,616566683599663320302556782653),(137,1035923583082487973),(138,9482747977200404193449),(139,1121523315238166681),(140,33234594562975991582672273433946816571),(141,5050896940888740609940526229536920),(142,7727870438444874371400090723508228),(143,7896035226495579611288),(145,136353804779609),(146,75263565330334647261012104),(149,64079857656638374113640599),(154,4612194981816908341284),(155,46528618580245311933679693859293175816),(161,75264524561030878875525273),(162,968374537346662553),(164,7933005280785607237785),(167,9187514495932891865172),(168,118210453495961),(172,8154433775210545561748),(174,9187564043225576046784),(175,1121523864859762841),(176,911184322289327004956146630760),(177,1459212463790161989),(179,8523323608043005337753),(180,9445602263833748308137),(182,1711436585461653595),(184,75263565235754107149688968),(186,114855037232868172682199094),(189,8560329692228355530921),(192,616566985905080857683861889192),(193,5192891128091365998975965111582880),(194,77682671429238357549981848),(198,12544686790109702037558),(199,13758865588),(201,136904701305001),(202,88521290514584),(204,8892199938873548415128),(205,12986917703841831460895),(210,1085494518219350169),(219,11953940561513002106949),(222,7728281430306123333164945526759476),(225,12987016785233059709007),(226,77380144857966264375058601),(229,127008560046263),(230,9445602257235738878105),(232,23576045938032805247467550),(233,856686849419560108615469981700),(234,1153058409308160169),(237,7084369478403971285044),(240,100617059328150),(243,8523364145387386757278),(244,819750800968704162),(246,1747438439814627332),(252,89466598545432033873960998),(253,16710885463),(255,1783467236833591300),(256,75264229494189942858244277),(257,8523364136590689722526),(258,1736797),(259,16644472884),(263,1049443179064270998),(264,3568500362639103587725493971852160064572080153),(271,569490201172561443875008716841),(278,855784546662473897),(279,309519165923807309774325096473),(281,1805985234970443780),(283,16644751542),(286,11806407135271382786080),(288,1121528812796551352),(290,14227898461),(291,136905372639433),(293,6973698017312745242760),(294,64987179291726390381420702),(297,77379997130867645116514480),(298,196271215050843),(301,107905816442159843716276265),(303,213860246470686),(304,217708537167902),(311,1121528813870030973),(314,11806208973588639588377),(317,229256563482677),(319,616563660916283001540808458392),(322,3984951633517111484457),(323,3468397761805957701657),(324,4612172442925231693850),(325,77380144655275690619691160),(326,1121528812662235329),(327,72846340749793457857699976),(328,215509513912350),(331,8523364145386782736542),(332,4612172441275964235802),(336,1121522765414580319),(341,990910129817165977),(342,229256563884123),(344,871582331028404850141011050580),(345,9445818455308230910105),(346,1751936541212688388),(353,22972025741072761161400324),(354,614054530138126393590352691218),(355,7932973750639003910292),(357,871611341558240394439928905760),(363,34155142983842989261160452),(368,1116992775226474553),(371,2031740),(373,1116992775226982457),(374,34155954847763760607993881),(377,37783101291044111387164719),(379,616563660731806546457364209847),(380,819754098429468729),(382,72846488539946319787458718),(384,113262651236535),(390,23576414872910430543773720),(395,195720318353413),(406,9187437920993250844808),(407,18270164417036605023823381180688305424170119143449),(408,127005874954349),(411,8376907545761727824966402764660740),(414,12544200349672429297689),(417,11363460092572981370921),(418,11363460092572981239833),(422,2535581008154745409999502049525764),(423,11806208975238511108125),(427,4612167960768899620909),(429,1121528813870129336),(430,75264155626139508274430105),(432,225328059175747842285173432324),(434,500914421684391887159832337281681493032964),(439,136904701567177),(441,9187446923242824073249),(442,1121522765616816310),(443,2877980340513082294302),(445,8560329700476840362137),(446,3726625146794364149781),(454,279798025736176287515788148740),(456,188186230592479744849797677060),(462,869294245764432020),(463,15532721522146049171497),(464,9187518997331550052505),(466,75264118741675603815604374),(467,1121523864859771033),(475,136905372393641),(477,3187019),(480,59153181393436004284570718672458579986),(489,484582861975027746191918626326447489515538),(490,4612140932021893898281),(491,11953940561512800755778),(492,1044962122109862046),(495,112163609419970),(496,58488323959582046972862191590659268612),(498,1153058408100200601),(500,117659018911784),(501,264946674236686412472698241028),(508,136353804124255),(514,1085498366979743927),(516,2398342472200383365140),(519,74961629032338419833053304),(523,111225344855152483705036847),(524,25502392412),(525,1121513418157105309),(526,1040449725718405294),(527,968391031027835033),(528,279798025736176287515989475332),(529,14362058838),(535,5030631862445380626379100524970136),(537,13825990839),(538,8523364137141049565337),(540,126458199982134),(541,8855337980870450290752),(543,860287595661549730),(546,1080990365681262693),(548,279807698323500490395237417033),(549,9187564034429348651177),(553,1585326998124339232),(554,1585318751787130949),(555,8117540287062723698850),(557,4056957323861632809017453853466665),(558,8191322753160931885214),(559,55010294225056178566103094),(560,9187518997331482943641),(561,136353670168665),(566,1121523314298642585),(571,7822248249101296885912),(572,14020088508101866037307),(575,118211795869897),(577,13023910283277224443977),(581,14020088505352482988091),(582,15436791990),(583,338959457099096598894094861594618643013781),(584,2535581008154745409995654229065801),(585,117659824218164),(586,264946674236744958718098243588),(590,1085494518219448521),(592,37782400265222567697547289),(598,9187446939737377677448),(599,131955422773452),(603,1153058409308397769),(618,4612100382582213353508),(627,9445854494553160720537),(629,136353804386393),(633,111225344855139287552237609),(635,117661972496473),(637,871574472272491419320879611990),(641,111230030877639140317306904),(652,37782289463146641447387161),(670,3948071661666334056525),(702,34155881069794665024528409),(705,75264487572958892272885872),(707,7140002461224858981835270160842817),(711,279805582112948285294753685529),(714,75264155630643657657573528),(715,9150666055327289966782),(729,4612181473217049231402),(731,69822882502625414641688712),(735,64684172933937504151322689),(737,11990861072357764194370),(752,1040442578087477443),(754,309519166034519324153791078441),(756,8781690628811464974505),(767,13134563722822712729677),(778,1966317),(780,1941661),(787,13355929156956256428111),(804,64987621995568111633637529),(812,12885663808),(816,136904768495797),(817,9445818463006825767088),(819,9445818463007429746864),(827,1085494518689046718),(830,16644882646),(840,106115154485414),(853,72543371461155098035355710),(868,1711436585059000405),(869,102766516987534227232432181),(872,1067474072463122637),(875,3547457),(876,3383611),(879,96722551936235436464341094),(889,126940605530679197676290068),(891,1896056129751384131),(894,3252501),(896,3350805),(899,3252503),(903,3449113),(904,13134644787616005333065),(908,3383643),(910,3416411),(911,1966189),(912,37782658519626954576404521),(917,864783495015989297),(922,3449129),(925,3547433),(926,106115154436265),(931,131955757547575),(934,3449141),(937,3547445),(942,762635143467024416331977392181),(944,69521056948153921066827878),(945,131955758121072),(946,126457259556919),(950,869295345141883030),(952,126456722620471),(955,3252549),(964,1121498019154804776),(968,1080990366620786742),(971,3449173),(973,1085498367583641769),(981,117659958829110),(982,37783101322573159686955081),(984,14967038126),(989,3514721),(995,1044962120432017571),(998,3449191),(999,3383659),(1000,3416427),(1002,3481963),(1003,1715923141249425434),(1005,3023211),(1008,3023201),(1009,132506655056073),(1015,968378385771700377),(1017,1085494516742807721),(1019,1071983719337189542),(1020,569483248557709473859642834972),(1028,13134568226422339772457),(1031,11806208974138462511129),(1032,563012082606973001),(1034,96718234826097957422948393),(1038,208921437380716),(1044,75263491484806059574755481),(1048,126458199195703),(1050,15436791863),(1052,136904768495799),(1055,563009333358190666),(1056,126458199965748),(1058,12986931214640713572381),(1060,1589821251902939156),(1062,1085498367583838409),(1064,136904701386921),(1067,58035154640960899204431925),(1068,1121523315104096440),(1071,828761848514101396),(1073,7932973754488771240105),(1079,93091900251240875556249641),(1083,131405465313438),(1089,136352864862297),(1091,14020606458894264008763),(1097,12986931216839870775321),(1101,972894631192199324),(1115,7121267470700773654676),(1121,1040449725718405289),(1123,117660629598263),(1127,11806479192865622122521),(1146,136905304703000),(1254,136353804877913),(1255,136355549855849),(1256,1116998272918429749),(1258,30528513220554930210021401),(1260,972895730301067417),(1261,7932973756138441334953),(1262,4612194982366664163396),(1267,14020088508101866037301),(1269,959367338091905177),(1270,846776247090618516),(1271,3481957),(1272,65289410719595254227607702),(1273,13356005719799457685578),(1275,13355951676603929239594),(1276,126458200064064),(1279,1121518367436087446),(1282,11363757331797856657444),(1284,1121496924677259414),(1286,23892664325),(1288,74960042206989475637559316),(1290,1121528813937238197),(1294,169328549208069),(1295,1153058409375342775),(1296,208915598630972),(1301,7268580177124371767388),(1307,72542190567755819241635860),(1308,869299193969549462),(1309,1153058409375523017),(1311,1153058409375523029),(1312,1121517267924459716),(1313,117659958763574),(1315,1153058408234655928),(1316,1121523864994226360),(1317,229256563753020),(1318,3416445),(1319,549710667369892238125945831575),(1320,990909029500231833),(1321,1531292598688980997),(1323,1153058409308233897),(1324,1711436584052072507),(1327,13134644792563942072356),(1328,1121515067961417897),(1333,1531292598487392281),(1334,3416421),(1336,1153058408301600949),(1337,2629941),(1338,1153058408301519029),(1339,1153058409979633880),(1340,136903694753976),(1341,136903694753975),(1343,1153058408234557609),(1345,1121528813870047413),(1348,106115154485398),(1349,1121523315238051993),(1352,3121493),(1353,3121461),(1354,195720049893381),(1355,7822284261949826383928),(1357,1121523865061089461),(1361,11585118262331840045082),(1363,12987016785231851560985),(1364,6004187523420365618274496959791140),(1365,1153058408301502617),(1372,5679530305664064955387258519887880),(1374,58034047714705543401275480),(1375,4868194298673394116349382059630616),(1376,968391031161823382),(1377,126458200227924),(1378,963877533245440151),(1381,131954818482281),(1384,918840439003709588),(1385,105563317682209),(1386,72846340961485183151268008),(1390,6752323574330410852500),(1392,32644797613788317690273865),(1394,1711436584052072501),(1395,13134568225872584024105),(1396,8855301946574799503416),(1397,118761551659204),(1399,864791195288797241),(1400,1153058409308135593),(1405,12544348970109601751060),(1406,126456052252696),(1407,127006546518185),(1409,1117009269243183173),(1412,1071983718397690025),(1416,37782289463144991978610713),(1417,121508921319589),(1418,28413151358216849179811865),(1420,8486331036854419472534),(1425,13577312604388730675248),(1426,96722920871109212194504764),(1429,12986931216839938154521),(1432,11363487116369768685587),(1433,594275299009791579100713549908),(1437,1121499673590669476),(1441,12987016786332638421065),(1444,12986931216839736827929),(1445,1121523864994128056),(1447,1153058408234393753),(1451,968391031162069145),(1454,968391031027605652),(1458,4612109407375801679904),(1462,136903694753973),(1463,1711436584052023349),(1464,77380439803184168507408544),(1465,37783101241484724075405353),(1466,1603372184301797477),(1468,127558852468911),(1470,972895730301165742),(1473,70124486750212318741995656),(1475,3481969),(1478,819754096348921913),(1486,1040453574143418569),(1488,1121528813870317761),(1489,3449189),(1490,14056927941508213694537),(1492,37783101322573159686963280),(1493,37783101313557163466743881),(1496,13134590746619634556996),(1497,111225344855152482161532969),(1508,1116998272919437369),(1509,9445818464106203160752),(1511,126456052383784),(1512,15436529764),(1513,15435857975),(1514,257522056942901639629588832297),(1515,1153058409979502793),(1516,1531279404817883209),(1517,13355951676603929239626),(1518,126457260458056),(1519,126456052482100),(1520,1153058409979224233),(1525,13577366650333239763017),(1526,136905372795096),(1527,114855848632865400885354555),(1531,122608902586519),(1534,111225344864161881848815657),(1535,1040435979876753577),(1537,7822284278442500808763),(1539,37783101322573159686701104),(1540,9445854480807251943593),(1543,72544035634020342270066772),(1546,117661972742228),(1547,208915598770267),(1550,1711436585461702747),(1551,136905372475561),(1552,117661971939383),(1553,14228103261),(1555,11363757330148387692569),(1556,126458064961591),(1560,11806208975238779543577),(1562,136355549347945),(1564,1153058409979240617),(1565,6490940583621243767063377816780832),(1566,77380144857966264442167465),(1567,13134644789265474297924),(1574,792345705295389363894032695356),(1575,122606352302232),(1577,846777347407683748),(1578,9187455946384997007444),(1581,11806425149670294888473),(1585,762635143466794743196744638517),(1586,136347831435357),(1587,11363649248705535975465),(1592,1153058408100274329),(1599,1153058408100192409),(1601,990910679572979865),(1604,96718234826099056934559785),(1605,9187451444438664585364),(1606,117661972889689),(1607,1121528813870031017),(1608,111230030742481670519996520),(1609,9150449850652828827709),(1610,11806425149670160670745),(1611,900825488791502881),(1613,1711499812682047580),(1616,127005942538415),(1617,999917878961954969),(1618,999917329071923353),(1620,1121513418693992617),(1621,1121518367436087494),(1623,105565196886077),(1632,107598382910851808959569961),(1636,8486367065097252626491),(1639,37782916841619424484696132),(1640,126455112196136),(1650,31133566403660103327064105),(1652,1040449724912951449),(1654,562996687028002841),(1660,11364230282884576247910),(1664,4612172463818771439689),(1665,1121515618521759768),(1668,117659959459892),(1672,69520614136210963471056981),(1673,96718677547956825963823129),(1675,4612167960768899743804),(1679,1558297154224087069),(1685,2892123),(1689,1715923141249400912),(1690,37782400265222568704172085),(1691,37782400260718969076801589),(1694,990910129817329860),(1698,37782400265222567294836768),(1699,11806208975237974138905),(1701,13134590746069744394313),(1704,1116998264529788969),(1709,13134590746069744132137),(1711,111225787599531549473415248),(1717,9187559530278556172400),(1719,15532721495754548740121),(1721,1121523315103834265),(1724,136903627645081),(1725,39881140219807437750224043920356843580),(1731,15532644956004581548073),(1734,1531273906789720089),(1735,959370087072440473),(1739,126457259679816),(1750,1153058408100077721),(1754,12214632535),(1755,13134644789265474297892),(1757,14362787940),(1758,12986922207441122992153),(1760,8855247895682689663068),(1761,864791196094103609),(1762,12987016785233059700809),(1763,999917328266420377),(1765,309512516130751096919064748057),(1773,16644882614),(1775,1711436585125814331),(1776,1080969476504428716),(1783,810731503931039785),(1785,11585118262331840045098),(1787,37783101322572609931141193),(1788,136904768495800),(1789,88521156264087),(1792,792332405635386331264662855733),(1793,107599010113662765448470569),(1796,864790095777169465),(1797,968380583385440407),(1799,8191322756459869184150),(1804,8855301945472603103291),(1805,102766516906484831129141302),(1809,13392845164751415476272),(1811,4612194980714980483113),(1813,55010736987426550482116649),(1815,7158165462447820128407),(1818,131955757547623),(1820,881482827404411051613337985077),(1822,1153058407294886041),(1823,11584848044704527540250),(1824,1044962120096473257),(1826,126457260343401),(1827,107599010113662215692558372),(1828,1121515067961319577),(1829,72543371407105303624974392),(1830,131956831862896),(1837,1080990367829262441),(1838,117660629917760),(1845,1071984270166909123),(1850,9445854494552153727129),(1853,12214681687),(1854,1121528811856789657),(1855,136902687924377),(1860,4612100385330925314068),(1861,132506654679203),(1867,136905372377257),(1869,4612100382582213353492),(1872,1121514518205505689),(1875,810740296265965623),(1876,594271672232269676022179078238),(1878,1121515067961434281),(1880,7822284278447064383545),(1881,1121523864993964185),(1884,116561655562329),(1887,1121528812796190873),(1889,1121514518205628585),(1894,105565330923584),(1895,126456723587136),(1897,117660630564928),(1903,127558852796623),(1904,1121528813937238199),(1906,792354168514104524436404863036),(1909,1121523314298626201),(1913,15348254055017856032793),(1915,1121513418693976233),(1916,9445854494553093619881),(1917,475406758186701406196835196969),(1919,4612194980716792545321),(1920,3894638629537421891186809117278261),(1922,136905372786872),(1925,16644964464),(1926,16643981421),(1929,136355549610089),(1932,1080980472223924305),(1933,1121523313090666671),(1940,309519165960660268824035516457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475951 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39ec6da83d311b9 0x211402e809f08aa 0x3b4c29584fb1692 0x1c643dd84b50966) (w 0x1fec4028ba30f2e 0x6429f84191002 0x10427b8093002a 0x9bc04080250962)) (q (w 0x2db42e8851a80bb 0x94258805d0cc2 0x3634490405d8082 0x1e5c70d867311d6) (w 0x6429f881d1002 0x17401284b10082 0x1232012c015003e 0x2f7a020c025002a))) (q (q (w 0x1d8202ec025002a 0x63436586711d7e 0x1dc40ba40818962 0x2043cb880115ca) (w 0x17429f801517ae 0x20602086b5004a 0x7c68886710219 0x2f5c0408d79183e)) (q (w 0x10401280150d6a 0x6e453f88fc8103 0x250c4088135126a 0x5400c8671127a) (w 0x29fc2228e38812b 0x181c400897b1746 0x26bc4dd816d1022 0x1040128019012a)))) (q (q (q (w 0x23c204ac08100ba 0x33b44bd890d1d42 0x26ec4b488111c4e 0x392447e409f804a) (w 0x20442878e27126a 0x19c44a188571266 0x25435b8bd1013e 0x9400a805d0102)) (q (w 0x2c44480405d8082 0xa144bd408191ba 0x43433889af121a 0x9400a8019003e) (w 0x10204ac05d1d2e 0x25635a809517ae 0x27e3da8a4d1935 0x29604a853f1935))) (q (q (w 0x1884110860f0bdd 0xeec12f8055088e 0xed41eb87750ef2 0x6f40d880a680ab) (w 0xed452987010006 0x14a440087970966 0xe29f87fb0e32 0x1e2c22381d30b65)) (q (w 0xed452983490006 0x14a440087970966 0x1fec38c852b0266 0xcdc22340038a7e) (w 0x294c00181ed0776 0x1e5c25983b51a3e 0x1fec38c85291002 0x15430380290a7e))))) (q (q (q (q (w 0x14a42958d1f0262 0x1f5438c8a530966 0x200440187fb0f2e 0x15bc0e184a3014a) (w 0x6429f809f1686 0x25402e829b004a 0x1122001c0010082 0x168c2858bdd003e)) (q (w 0xc3308b6d006e 0x17401280150a7e 0x301a001c041012a 0xd242c082390052) (w 0x20045d18041012a 0xcda02ac4b1103a 0x27741da84470c42 0x1540f682d70776))) (q (q (w 0x347c4008ba30042 0x1fec38c852b0262 0x429f84b1103a 0x6441f84750946) (w 0x9400a8bd08043 0x11d423e8ba880ab 0x97437e8260813f 0x12e45d48657017a)) (q (w 0x14fc04f844d0946 0xe3412e830c814b 0x846af85750cae 0x283404f80a500aa) (w 0x17414d8eb30b46 0x20fc00184f50082 0x2e1c40087971746 0x347c40287bb1006)))) (q (q (q (w 0x1c6429581310266 0x14fc258881d0ff6 0x2372010c0190002 0x23844728a611e52) (w 0x14fc25880211d72 0x2db427a8001002a 0x8602e800309c2 0x1ddc05e81b70971)) (q (w 0x4cc11981ff0dfe 0x2834294852b1a3e 0x1fec5d187970e32 0x2bf47598c9b1002) (w 0x84303860f0c1a 0x138427884f516da 0x6429f80010006 0x17414d8025002a))) (q (q (w 0xe4a001c041012a 0x193c16c856b04c6 0xe3415b825f0cae 0x12d402880ab03da) (w 0x357a010c6070a7e 0xc5c01085670052 0x2e8c3cb8b870dae 0x11144008803100e)) (q (w 0xd4c02a816d0c0e 0x254012833906aa 0x298400c85570aaa 0x17400180410a16) (w 0x11145d98bce8043 0xb8c1ca40298c0e 0xa449e872b1216 0x200c5c385690ace)))))) (q (q (q (q (q (w 0x14fc34b88070dae 0x30ec3228d7a80ab 0x201c36b84b1072a 0x200c5c380290c0e) (w 0xae2052c53f0d2e 0x15ac05282d916ea 0x2e8c30384450052 0x1a5c4008803170e)) (q (w 0x7e415c40298a7e 0xc842d882e3039e 0x26bc49e872b1216 0x12d40558029164a) (w 0x254012801500aa 0x142c5b6800314c2 0x1b5c39a805d0082 0x1a5c4008797100e))) (q (q (w 0x2db4767853f0042 0x17401280150a16 0x20443b240038082 0x1aa010c979126a) (w 0x84278881117a6 0x9400a853f0006 0x5401280951c9a 0x23741cf88ee8007)) (q (w 0x389c4b1401591ea 0x864908997120e 0xf44012c5c10afd 0x1d0c01581ec8053) (w 0xf140dd81b3056a 0x16a42bf8d6f0e22 0x2e8c57388070dae 0x20043a68b3105e2)))) (q (q (q (w 0x141c72e402b86a2 0x3b32020c00312c2 0x188c00940559d5a 0xf3c1e28beb0c4a) (w 0x257c25287ad1646 0x24045c3871900aa 0x27740dc88030ff6 0x29c0b686070b4a)) (q (w 0x6432c804112ce 0x4e4b4882b12da 0x10600985d917d9 0xb640dc825b005d) (w 0x240435a868b12ce 0x27e2017c0130082 0xc4b0802f0a0e 0x24343908926805f))) (q (q (w 0xf946d680f50642 0x1064d780031316 0x1564c58003137d 0x181c499803717f9) (w 0x250c0b68803170e 0x24ec0018937048e 0x1ae313810880bb 0x245c0dd81b31282)) (q (w 0x2ec402e88fd1dee 0x24fc3c88417026a 0x181c20589331046 0x1f545c388011746) (w 0x5b43fd87191006 0xc49b82471286 0x24e202ec93b127a 0x12dc0c28a431126))))) (q (q (q (q (w 0x5b440287bb00ba 0x24dc49e82471286 0x62c49d85370006 0x1eb202ec93311c2) (w 0x181c31e8095806e 0x29649a80190b72 0x181c2dc80951275 0x2a62ec8072814f)) (q (w 0x14dc03c81b91279 0x24cc16c8321122e 0x145449d805b074e 0xc49b80a911fa) (w 0x38ac4a1405b928e 0x24cc190891700b6 0x251c19488fd064e 0x24dc001894680b7))) (q (q (w 0x24f41ea893a80f3 0x36b447e8c711266 0x1e428a8aab122e 0x16c34640a9928e) (w 0x250a02dc0790a2a 0x24f44a38e270d6a 0x251a05ec8fd0152 0x32649e8943014a)) (q (w 0x1e405e85d9008a 0x2f6054805b0d02 0x130c29883bf08bd 0x14542ec89431906) (w 0x24f4067805b0b46 0x6a409a40df80f2 0x175c4a182b9128e 0x37c1ae8829127e)))) (q (q (q (w 0x1e4067893b127a 0x16e054805b0d02 0x24ca054c437107d 0x16c48b80bd00b2) (w 0xc9453c405b80f2 0x17742ec80c8817b 0x3a602d805c81bf 0x2fb43dd8aa71285)) (q (w 0x23840ba80df100a 0x37e499894700b6 0x2f603c85070179 0x3a44a340f58872) (w 0x24f4052894281d3 0x3a44a380790896 0x24d406f80f50872 0x3d421c850701d2))) (q (q (w 0x3a413f40df80f2 0x37c298807900b6 0x2f43d540df891a 0x32205ec93f01be) (w 0x2f4037885102ba 0x114192805c8193 0x294001893700b6 0x62022c947127a)) (q (w 0xd440c58b650a6e 0x307c4a389171266 0x13b40228943191e 0x2f40648a431272) (w 0x24da00cc05b11c2 0x1164a38003000e 0x16c49e805d0149 0x16e02289471286))))))) (q (q (q (q (q (q (w 0x1144a180a71279 0x12da022c935128e 0x1e402d80450d6e 0x176001801a808b) (w 0x6e409a80071285 0x23f402d8b6d122e 0x24fc49e80790032 0xdd44a3893b008a)) (q (w 0x2512003c04500f2 0x1a5200cc007007a 0x2942022c581053a 0x377a02dc5130196) (w 0x188c3264079803e 0xa2c3d840a58936 0x2f622e8e0a814f 0x3a064c0cf13d9))) (q (q (w 0x157c70740cb87ee 0x37e3f7843301e2 0x2c62074ce0b1581 0xb0a07ac2d308ee) (w 0x256a084c443087a 0x163c474410d8002 0x2584482898f12e6 0x2e627f80b88243)) (q (w 0x246c47d88df123a 0x4be2838c8a8253 0x25e209cc46f0da1 0x1a09dc9971b8a) (w 0x14cc4b0413d8ce2 0x5063398006827f 0x325a0a5c1b30211 0x5362b78573094a)))) (q (q (q (w 0x130c1ef83b9012d 0x1eb204bc507025e 0x259c4af896d0b72 0x56e3da814c82ab) (w 0x25b447284ff0921 0x59621d895f12d6 0x81400181211315 0x2ea2090ceb90036)) (q (w 0x814001898f1e32 0x7c0aa416b8e3e 0x5d62fb815482e7 0x5ce01b81730139) (w 0x130452080e504fd 0x33943c440e58a0e 0x6c65780011a2e 0x2e44bc4179857e))) (q (q (w 0x25ea0bec90b11de 0x5e448688f10172 0xefc1d280db02fa 0xbc722831505ee) (w 0x400d827b0e1a 0x19c435a804082f3 0x1c19580e50a62 0x90400d802f02f2)) (q (w 0xe9406d81288083 0x200418a82f70e1e 0x1ad45108007148e 0x104493809d0ce2) (w 0x4f2020c01b195e 0x39612080410612 0x1ad45888a75000d 0x243447882fb134a))))) (q (q (q (q (w 0x10425680e512d2 0x6c02680010a0e 0x23a406d80b88083 0x1c0b8830901ea) (w 0x1d346338671123e 0x308c52c88010e1e 0x24144c589731312 0x134000804112c2)) (q (w 0x23c2020c01b0006 0x32246a389271d66 0x6a05cc2810002 0x2e43b38a4d08f2) (w 0x466485e3135e 0x1044dd890d12d2 0x13fc01f8ab88173 0x23c455482fb0316))) (q (q (w 0x10402681710612 0x2e44bd890d12d2 0x33e4072c7350e1e 0x23c207ac7690e9a) (w 0xbbc64a8c3b06e6 0x24344b480010676 0x26942aa87f88253 0x8f42298587028e)) (q (w 0x203c13a84f306da 0x316c0c584ff0076 0x23c43db87df05f6 0x4a4493817101ca) (w 0x129414080b901ea 0x25a448689bb12f6 0x2e6020804d0002 0xc2402080e10241)))) (q (q (q (w 0x2d2072c04d02e2 0x396c13d87dd006e 0x2d6000801b0082 0x35e02080d70241) (w 0x247446f853705d9 0x49400d80b511f6 0x27405c804d01ae 0x35e13d801a816b)) (q (w 0x351207ac4ed0941 0x1ad400d842301f6 0x16fc4ce40fb8002 0x23ac27f818b01f6) (w 0x3ee337892112ea 0x3512090c57d135d 0x13a40c5801b0a6e 0x26644bd892711e2))) (q (q (w 0x27400080fb0542 0xc4c08a81d481f7 0x282407e8074822b 0x217c2478b1880eb) (w 0x4a62e5818081fb 0x11820a3c26f0035 0xd0407a41798742 0x1c7c29b8155157e)) (q (w 0x40fd8acb0036 0xdc1848859022a 0x19cc00381791506 0x45460a40f5813a) (w 0x37144b98eeb1dca 0x201440387bb0dae 0x25844c7834114b2 0x6c102800304de)))))) (q (q (q (q (q (w 0x426480f5013a 0x456588809c81eb 0x216416c8309000e 0x44c2896311d6) (w 0x3bac00d800301ea 0x5540a3807082ab 0x300c54b40719dd6 0x55600d80030002)) (q (w 0x2ba4040806114b1 0x14dc57780070002 0xdc04840618036 0x6c04e806112da) (w 0x3acc040c14700e2 0xc24524808a8123 0x146404e417d9d66 0x25844748c031d62))) (q (q (w 0x5f4048831f1492 0x6c00180011d66 0x2442e980808123 0x26243038b328103) (w 0x14dc040832d01ce 0x51c00d8003013a 0x1c404885d3009a 0x135c35182008103)) (q (w 0x22c0e58507148e 0x134040830902e2 0x20603880910ba6 0x3043da8a4d17dd) (w 0x51c475899d09fe 0x26144b1809302f2 0xc038808112ea 0x1c607a80010036)))) (q (q (q (w 0x2062f784950bd9 0x195439585f51d51 0x2b2c0b08039094a 0xe43f0814c8073) (w 0x22e0c484208073 0x363c15c8b13098d 0xc841d3832d0852 0x23c2048c0cf0a2a)) (q (w 0x24344bd89bb0242 0x24c2b940c192d2 0x1eec474818b09ee 0x44b08a59100a) (w 0x175c77240f58006 0x1b5c07a8ec31696 0x25841a08a59100e 0x400d82050006))) (q (q (w 0x5540018eb08243 0x3bdc09041478036 0x55609e8309029b 0x2baa090c3090241) (w 0x6a41df8b3b00ca 0x1b5c59285810afe 0x1a6440088071746 0x6c38f85370222)) (q (w 0x144454d85a30bae 0x1c409e81550242 0x91c4dd4065813a 0xd04021898b0502) (w 0x243400d8003003e 0x53403889690002 0x1c403288f10612 0x6c58889a48087))))) (q (q (q (q (w 0x23c4021800705ca 0x1c4000806512d2 0x19627688e68087 0x25d448382ed11d5) (w 0x1c433780e513f2 0x39600d85370086 0x39433780e11339 0x396c607813d0612)) (q (w 0x27403880030086 0xa8406040e18036 0x10c03880e10172 0x14ac1da83608183) (w 0x2b4c68b844f0a52 0x42b98abd0ade 0xd8c118819d0126 0x292c3da82b901a2))) (q (q (w 0x2e8c18b87fb0e32 0x2cec19c869b1002 0xc2407e80750346 0x1ad453a84e101ea) (w 0x391404e85370082 0x30400f80710086 0x304020848d0036 0x25d203ac0710086)) (q (w 0x15cc27680c189fe 0x1ed43ee85030316 0x24c29b871f055a 0x27474b89f90036) (w 0x38603a804300e2 0xac2072ce9700e9 0x81400182ad0f6a 0x3ae404e801b0e3e)))) (q (q (q (w 0x2b8207ec04301ca 0x25ac4b3896d0bea 0x25a44af8961027e 0x17d42414111813a) (w 0x26244c7803b0b52 0x25cc78c898d11d2 0x44401b805d1316 0x1c402180e51d72)) (q (w 0xd943ed80808243 0x20cc4c785a90bea 0x14e44c58973131a 0x155c0908533048a) (w 0x3ae408880fd0aaa 0x1c401b80430002 0x164207ec0e5013a 0x3542ab840d03a2))) (q (q (w 0x13fc4dd89b30ae6 0x62c29b87ad0076 0x25e40358bb081ab 0x89c06a897b12fe) (w 0x233c22082250452 0x140c64885ed0bde 0x1c643dd86d7062e 0x2e8c3e68b870faa)) (q (w 0x200c3fd8805100e 0x14dc1a0848b1002 0x6c38f85a302e6 0x27407e84b11492) (w 0xc7c07080e5006e 0x4021807503de 0x334026404380e2 0x136021832d0a2a)))))))) (q (q (q (q (q (q (q (w 0x1c7c00187ad12e5 0x27403ac0370036 0x168c02180e7009a 0x35602e8ac2819b) (w 0x13402180cd1d66 0x39fc60740cd80e2 0x33428b868d0b46 0x17403880430642)) (q (w 0x24602180cd0122 0x19bc4c28ebf0081 0x6c02680031316 0x10c19080911cfa) (w 0x318c4c4404380e2 0x6c00180011cea 0x6c001814f0d6a 0x142c61c8040809b))) (q (q (w 0x13407a81470d6a 0x452c88010e9a 0x2584021891f040a 0x1d72038c01b0006) (w 0x23a417880710012 0x1d3435a804d028e 0x8144b08a591002 0xc0218001123e)) (q (w 0x31fc07d40098036 0x1234026c04313f2 0x91c5f685d90082 0x76a020c6b50012) (w 0x10c02680fb005e 0x10428385151df2 0x2400d82470d6a 0xbe1db81288013)))) (q (q (q (w 0xc5407a836f02b9 0x3c1400d809d0a6e 0x19cc62a40418012 0xc0208007028e) (w 0x242e58bed0036 0x23ac77989628083 0x1c684867304f6 0x139c00d80430002)) (q (w 0x172c35a8041147e 0x91c51f802f0012 0x242e586b50082 0x24c29b80388013) (w 0x274021801b1ad6 0x192017c009006e 0x5942df803989d2 0x24c29b8037005e))) (q (q (w 0x10c0af801b1ad6 0x462017c09d0012 0x10c00d8d6b0e3e 0x10600480370002) (w 0xe601c80c111d5 0xbe01785a30081 0x6ec276836b07c1 0x135400a8a1d1c02)) (q (w 0x1eec400874d1c12 0x201c36b8b25100a 0x32bc0048001110e 0x325446f40158086) (w 0x32bc00a804191f6 0x10c44388070dae 0x246a00ac0010012 0x347c59280151e02))))) (q (q (q (q (w 0x1fec40387190dae 0x24c29b88870042 0x382400d8d6b195e 0x404e802f08da) (w 0x265a00ac0090086 0x32543b4874d18ce 0x258c483899d0676 0x10c000892111d6)) (q (w 0x19bc67c402f8012 0x10c64a87690e9a 0x30c07f80010676 0x10c00a800901f6) (w 0xbc00a8cd1005e 0xbc00a8840805f 0xbe00a89f90086 0x24073866f0041))) (q (q (w 0x87a010c01b0086 0x84493890d05de 0xbc07389f90036 0x240218001002a) (w 0x27469b801a802b 0x129427480218002 0x35cc150899912f6 0x25ec2528020805f)) (q (w 0xbc01c81930542 0x26ec49380151952 0x540c980090086 0x14dc13d815a805f) (w 0x404e801b0126 0x13600a8ca90072 0xf3c252808b0ae9 0x27744ba8b23014a)))) (q (q (q (w 0x2e8c3378a950c0e 0x1ed43ee88010276 0x14dc009827b16de 0x404e801b0126) (w 0xbc0c98ca90012 0x5402680730b46 0x210401780091c6a 0x5602180150326)) (q (w 0x54021805d123d 0x1363a6875c805f 0x11b400a80f50035 0xba032c015040a) (w 0x2478c8c8d0042 0x1744c281fb00ca 0x5600a80d5002a 0xbbc0048e4b0035))) (q (q (w 0x10c48f8961120a 0x257c05a897e8043 0xbe00a80090086 0x57c092842716ad) (w 0x1ac4be4065802a 0x6cc0dd87d50e32 0x27743ee88030ff6 0x279c17981350c0e)) (q (w 0x168c4bc853704f6 0x20bc19d8a490036 0x24744b9895f12fe 0x10c00083131d86) (w 0x1ae04e80150012 0x130c05580d90081 0x169430389dd077e 0x288440386d7164a)))))) (q (q (q (q (q (w 0x10c0008caf0a6e 0x274032801b0012 0x82020c0150a16 0x4c00d402180d6) (w 0x19470480411236 0xbc07f80430042 0x4e004858900d6 0x2764651808f0d15)) (q (w 0x8618980f10a1e 0x2400d871f0129 0x4c2d7802f813a 0x26cc0158a208083) (w 0x3864425801b0e3e 0x1044b688f51256 0x10c0008013013a 0x160c65040138012))) (q (q (w 0x100c07c801b0016 0x240e58cab13fe 0x244dd898f002a 0x842f1400b8026) (w 0x54004815f00ca 0x30ec5398cf88043 0x25ec2d1802e8057 0xac1898ca91492)) (q (w 0x84478818b05e2 0x449389690676 0x2c00980150086 0x2343408b788043) (w 0x3e407b820303ce 0x9c35984030802 0x72c0768cab13fe 0x1da2010c0150042)))) (q (q (q (w 0x38246268027809a 0x262c19d81170326 0x2c010891f12c2 0x5402180010026) (w 0x19c436f400b80ba 0x1bc005800700e6 0x288440386d70bba 0x10c00d8caf013a)) (q (w 0x1bc00d80031852 0x2412009c00b000e 0x14dc4c7891f16e6 0xda400480430006) (w 0x6c00580070002 0x258200ac013013a 0x1a00ac01500ba 0x28aa010c00b0ee2))) (q (q (w 0x2ac48584c3088a 0x14dc74d80e716e6 0x6c0308bdf195e 0xda404e850b0012) (w 0xdbc0108ea70002 0x4c0058007002a 0x2c09e40138086 0x319c01b845a802b)) (q (w 0x2464487690e9a 0x419d83690026 0x1022010c00b000e 0x23d404b818b0156) (w 0x4010802b81ce 0x4c00580070012 0x2401580008043 0xae009800b000e))))) (q (q (q (q (w 0x4cc1d880bf135d 0x25c55183df1ae6 0x1d3436c812f0986 0x20043fd801d0156) (w 0x27429b8a211d12 0x9ec3b38d13069e 0x141c25880130036 0xb6c000833b06d2)) (q (w 0x6a00ec00b000e 0x4c260853100a6 0x17d40b0402f8a0e 0x1d3c5c38037121e) (w 0x25a020c0130012 0x10415280ab005e 0x7405c8acb1216 0xcec16d80210056))) (q (q (w 0x2c00380090002 0x32bc034401d8026 0x1c00083690086 0x8647d801b0016) (w 0x24ac00580071d4e 0xae02189250012 0x6c6e1811511bd 0x74493802b1516)) (q (w 0x2c00380430002 0x7600580070ce2 0x240416e8efb0035 0x246c00580070002) (w 0x74004896d0086 0xdc0ba80568057 0x9ec04e87b50cb2 0x25a40158a8b0036)))) (q (q (q (w 0x7448d896d002a 0x4c02180090002 0x2c5458146803b 0x27544b3402b803a) (w 0x25844af88e51202 0x76c00e8013000e 0xbe021802b0016 0xda435580271c01)) (q (w 0x1c0048001005e 0x2c0ed8e09003a 0x1d2013c0430056 0x27400e80130012) (w 0xac00980091596 0x154004802701ce 0x1d9a009c015003a 0x76000801581ae))) (q (q (w 0xcec00e881507d1 0x40058763000e 0x249200ec0090026 0x1c753801d0042) (w 0x10c009800b0ec6 0x2c00388c70012 0x4c24940098026 0x7600580070086)) (q (w 0x30c2010c00b0281 0x1c1b488eb002a 0x4005801d0676 0x20c200ac0210026) (w 0x6c00189851ae6 0x2c0038021002a 0x4c46380090026 0x5b2004c00b000e))))))) (q (q (q (q (q (q (w 0x25e44be8331023a 0x404e8537006e 0xd6c4bf882f03f6 0x6c6cb8009061e) (w 0x144453d400b8282 0x2e00481410016 0x400d822f12f1 0x239c5b6897f123a)) (q (w 0xc94481897d00b2 0x2c4ba850714f2 0x29dc3b240138012 0x29ec35b80070026) (w 0x2c00489750a0e 0x10f4114804e8017 0xd0c15383450886 0x1f3c3a98bdb13ee))) (q (q (w 0x6e46ad87c10f96 0x23c4493890d1372 0x442189bb135e 0x4e16c8671006e) (w 0x1adc60484b714f2 0xa3404e805916da 0x14440048a7b000e 0x37ec5b8400b8016)) (q (w 0x56004830f05a2 0x7600d80031841 0x72010c0031c95 0x7600486b71476) (w 0x272010c0210035 0x142c53885dd0026 0x175c00485d10d6e 0x142c53c800b003a)))) (q (q (q (w 0x4e0048d790012 0x4c00e85d11069 0x142c01940138016 0xc3c6fc8a7b0ba2) (w 0x4c0038e3d0012 0x25ca009c0090d6e 0x2e005801300ba 0x29ec51f811b01a5)) (q (w 0x102c00486b700b2 0x3712009c5070016 0x26644dd827b0f6a 0x14dc0058001124e) (w 0x34d4490401d813a 0xae009848c804f 0x2441c83b7010d 0x12943378026805f))) (q (q (w 0xac017801d1c6a 0x2402c80390002 0x4c049800b0816 0x4e04e801b0a6e) (w 0x2e8c5738c1f1209 0x2fac34d898f1002 0xd1c3ee898d003e 0x262400d820504f6)) (q (w 0x262c00580090002 0x4e02e8013123e 0x2ac00587ad146d 0x7c01b8acb05b2) (w 0x214453d8a79012e 0x141c5d0809d00b2 0x2c20580090026 0x34cc443401d8036))))) (q (q (q (q (w 0x27402c85370072 0x24000801b0126 0x9e00e800b0816 0x9a015c1830759) (w 0x3702013c00b094a 0x274073801b0a6e 0x6e41f44027804e 0x20043a68a051b76)) (q (w 0xb6400e800100ee 0x3b8400f800706b6 0x6c00980090b96 0x3b840038493004e) (w 0x4c01380090b96 0x4c0048851003a 0xc9c008851a8003 0x241ad8ba11dc2))) (q (q (w 0x172c000800b0816 0x102c0b540118026 0x6c00880010016 0x4450f85a3006e) (w 0x8200ec0090d6e 0xc48f890505ba 0x214400e80070036 0x4400080130012)) (q (w 0x26346fb801a8003 0x27433085a3006e 0x40058009131e 0x2a2409586908023) (w 0x435d8be10636 0x3c144c5813d0012 0x24000831b0022 0x35e4004401180ba)))) (q (q (q (w 0x8145d540138022 0x181c0098985013a 0x2c00d80031312 0x2b0a009c01101ce) (w 0x3c1400d8b4f0006 0xc6c00880130d76 0x1232001c0090002 0x2f8450a805f010e)) (q (w 0x2c20581430d76 0x418d8f050006 0x106c00a40118012 0x241c348837f041a) (w 0x19843388a47000e 0xc18d866f0d6e 0x4e08080090002 0xc5b6866f1a05))) (q (q (w 0x4e00980090002 0x178c00486610001 0x102c2c4801303de 0x6a009c0110016) (w 0xc6c35b8a470126 0x5600480010006 0x42838b6d0011 0x2e940b6401d8006)) (q (w 0x444dd800b0a6e 0x4c4d7801d1332 0xaa009c09d0036 0xdfc78d8ac502de) (w 0x22dc03d86b71512 0x44004831b0b2a 0xc0098179003a 0x19c52b40218002)))))) (q (q (q (q (q (w 0x22010c5950042 0x11243a340278d6e 0x2b2c00d871f0a6e 0x4401b809d002a) (w 0x74005840b0072 0x4001801302f2 0x40138af1000e 0x7400480210026)) (q (w 0xc00981790096 0x6005840b0002 0xe0648b130111 0x270c099812d0211) (w 0x1e000884f12b6 0xb9a004c635001d 0x3194294400b8002 0x404e83f91396))) (q (q (w 0x460008dda801f 0x272c4ad851911ed 0x56422b40138002 0x6e000867c802b) (w 0x273a00ac07b0029 0x44da401d8002 0x9e00085de8043 0x23da015c0011379)) (q (w 0x4496402f8002 0xde00089908067 0x267a01cc0011399 0x44c040418002) (w 0x13600089ca8087 0x2512027c001138d 0x44e140538002 0x15e000896e80ab)))) (q (q (q (w 0x244a02cc001109d 0x4275405d8002 0x186000888280bf 0x81a032c0011aa1) (w 0x42cb40678002 0x1ae000812280d3 0x2742037c001046d 0x464940718002)) (q (w 0x1d60008f0c80e7 0x10ba043c0011e15 0x458140898002 0x2360008a108117) (w 0x3c4a047c00108c5 0x400640918002 0x24e00082c4801b 0x103a03fc00100fd))) (q (q (w 0x41fc40958002 0x2960008c34812f 0x2f2205ac00105d5 0x417040b98002) (w 0x2c46f08bfe8003 0x11c2ea81df0b6e 0x30601e805c8163 0x162061cb8d0041)) (q (w 0xc4421a40c9807a 0x34e2998bd8819b 0xaca06ac62f1099 0x175472040d78d72) (w 0x3862ea817a81b3 0x333a031c5d500c5 0x142400240e58bfa 0x39e1728b10800b))))) (q (q (q (q (w 0x2f52076c5bb0781 0x171c19740f58b82 0x18746fb809c81f7 0x13fc07d40fd8b5e) (w 0x51413587ee81f7 0x4060f280f281ff 0x293a079c5cd01e5 0xcca088c7b101f2)) (q (w 0x13a08ac36d0262 0x2a08bc0550bee 0x1ae4053401f803e 0x29e0a884050606) (w 0x1c4032879b00b9 0x150419e41198066 0x47617a802e8237 0x48629988491691))) (q (q (w 0x328c26c8dc70179 0x95c09883ea817b 0x1ec429585291a3e 0x48e04e85330aa2) (w 0x4962948d2b0ae5 0x78431d843300d1 0x143407880bd1c1e 0x2f65a4805680d3)) (q (w 0xba04ac0951949 0x10041de412985be 0x119c24484ae8257 0xfec5ce8049085a) (w 0x1262828d3d083e 0x21425582fd01d5 0x22042c5db0526 0x1ae41498c3d0cce)))) (q (q (q (w 0x3bc28689f08013 0x29b4526804481d7 0x14dc1568030808b 0x13c04b806b094a) (w 0xca018c04d0086 0x1ae00c82f90252 0x872077c1391135 0x11c2ed8b8304a2)) (q (w 0x1bc28480ee808f 0x11c04583bf0c32 0x1ac30a80b90526 0x12ea077c2d9016a) (w 0x2e8c3cb8585053e 0x4a629f86c91002 0x4a401b850900dd 0x13401980c30be6))) (q (q (w 0x427080ef00d6 0xa5c062802c825f 0xdec0ec81dd0802 0x16a40d4802b042a) (w 0xb62bf85850b46 0x30c2f984f10251 0xa4c02380430066 0x2d402680ef05b2)) (q (w 0x1ac30a80010172 0x20045d1802c818b 0x31401b8c1700de 0x134077812f013a) (w 0x11c06185f30086 0x1ac30a82d90526 0xb601e80b9016a 0x18e03180830109))))))))) (q (q (q (q (q (q (q (q (w 0xf141b082c10531 0x15fc1ab87110366 0x16400c80011b6e 0x2e8c02185b9013a) (w 0x13c30380771002 0xf4019810d009a 0x1ba000c03d0042 0x2d40008019802e)) (q (w 0x3aa000c01100d6 0x173c00840778322 0x1ac35c81cd0012 0x2e40008293005a) (w 0x155c1484001816a 0xb60f2811e8013 0x9e02580270439 0x1ae2ab85550421))) (q (q (w 0x20e05280e10039 0x15fa042c3110161 0x36f2058c4130822 0x4c471f40b58a72) (w 0xbc04a801a8173 0x152061c2f100ba 0x21402e40c5807a 0xbc40388065005e)) (q (w 0x1804404407180ae 0x1f1c09382c681d7 0x4ac2e683fb0a56 0xefc04584370e3a) (w 0x2c5409280ab0f6a 0x15c0c58121017a 0x2205ec0370a66 0xe3471140098aaa)))) (q (q (q (w 0x1e5c37940ef8102 0x14cc096811b016e 0x66c0e180ee816f 0x155c04040ef8a66) (w 0x1ed43d987d1066e 0x1a2077c53301de 0x2dc01780ff0f62 0x14f40778189067e)) (q (w 0x15c02c80550c3a 0xac5708043009e 0x292034c09d0a66 0x69400840b78032) (w 0x47e28689d881df 0x47c03b876d0195 0x44c0a2407781e2 0x8e41c840cb81fe))) (q (q (w 0xac24e804281e3 0x3a6a07fc5ab0b82 0x2ee1ac85490176 0x11e1498323008d) (w 0x27429d807515c1 0x2a4c34d4113809a 0x1ae4036411f854a 0x11c031406d8c5a)) (q (w 0x21bc02e404781b2 0xbc40080470e9a 0x4341a38dcb0d36 0xcc010809d00ea) (w 0x6a023c04d0a7e 0x4346e5802f02a2 0x11c008809d009a 0x54407740478066))))) (q (q (q (q (w 0xdc023808f0072 0x1b402e4047807a 0x44c01580f500c7 0x84023804309e2) (w 0x13401b853f0066 0x162c0154047807a 0x42401c89f3034a 0x6cc0dd80e50966)) (q (w 0x135402180b306fa 0x27406980bb1d36 0x1e5c3ea8ced005e 0x2b9402a88011006) (w 0x164023805700e6 0xdc29f80330042 0xdda01cc03d009a 0x11f46f9813104c6))) (q (q (w 0x3c0e983370a56 0x29ac0178151012e 0x1fec3cb86d90e32 0x4341a3869b1002) (w 0xe2c04e807500aa 0xdc29f803300b2 0x415f803d009a 0x18b408c40478072)) (q (w 0x10c0a4801b00db 0xbc400879701a6 0xbc4572805d013a 0x4023805700ca) (w 0xcc01b853f0072 0xe601e804d0042 0x62023c37d0119 0x2946c34085810a)))) (q (q (q (w 0x20040198aff00ba 0x13c303853f0d26 0xdc010804d0072 0x6402e40b3807a) (w 0x200440880431b0e 0xbc303853f0d26 0x10c05980b7009a 0x2746c6802f1022)) (q (w 0x1a4c40087970066 0xe402786070a7e 0xf401b8021009a 0x389c042805c8033) (w 0x3634017801900ae 0x20440218033013a 0x14fc34988010f2e 0xe40278607006e))) (q (q (w 0x6601e8021009a 0x20045d1804714bd 0x181c01989dd0d26 0xdc04e853b0056) (w 0x23a023c04f009a 0x524017407780ee 0x2bec03b805705e2 0x2b9c14f805d0036)) (q (w 0x20045d1879714be 0x181c4ee86930116 0x27429d80210056 0x11c000804d006e) (w 0xcc0278019003a 0x6601c803d0042 0xe631686b90389 0x130c29880ab023d)))))) (q (q (q (q (q (w 0x3fc0314047897e 0x170c0b14063893a 0xb0a03bc44d076a 0x309c0568711078a) (w 0x2d74282802f0086 0x2341a380ab008e 0xefc0268059021a 0xcc2c081b30afe)) (q (w 0x1d4026805506ae 0x1c29540478066 0x6cc0238097001e 0x2e8c3a687190b02) (w 0x10641ab88010ff6 0x8400c807500aa 0x13404e85370066 0xfcc5be4047807a))) (q (q (w 0x10c39e89db0a0a 0x2b9c2d4837f00ba 0x1d4010802b0022 0x2944618090810b) (w 0x216010808500c6 0x4b409981bb0295 0x3c295810d140a 0x27429b8059012e)) (q (w 0x24a045c055009a 0x89c22180b91662 0x17bc4f9810d005e 0x44313858b012a) (w 0x1d404e804d0056 0xf8c37b408d80aa 0x4c00380bf01d2 0xda44678289069e)))) (q (q (q (w 0x13402c84b1021a 0x14c04d874d00ea 0x18b47458e6b018e 0x15ec04688c30122) (w 0x135402e81bb0366 0x21402b807307aa 0x1b6438c86d70116 0x201c5d1874d0faa)) (q (w 0x106440088030ff6 0x8400c80470b46 0x13404e85370066 0xc044ed4007807a) (w 0x158a009c3f307ee 0x54406b81cd0cc6 0xb42023c2930d72 0x94c023819502de))) (q (q (w 0x5a41d6818f02a6 0x2e8c573805d0526 0x14dc1a3869b1002 0xac03a810d0042) (w 0x1ae41bf803d009a 0x4033809d05b2 0x30c02b4047800e 0x64023803d00ca)) (q (w 0x11e03380070002 0x2e8c2d18e030041 0x1a6c0b388011dbe 0x15403a810d068e) (w 0x2741bf80d70a6e 0x13401982f5005e 0xb643f980c1007a 0x1660038001008e))))) (q (q (q (q (w 0x1c02c803d00d9 0x4740194047808e 0x192400c40599bde 0x1a4a036c37f13b6) (w 0x2df2039c53b0fae 0x9cc59140858e7a 0x141400980848117 0x41bf82d910c6)) (q (w 0x22c0134013800e 0xb6403680130086 0x7400c80070002 0x6e402e81a90c0e) (w 0x274026802b026a 0xcc0108047009e 0x1143ee801b007a 0xcc010801d0c0e))) (q (q (w 0x1340238007009e 0x2bfc02e4013807a 0x401e815100b2 0x27c03b4027800e) (w 0x1740528d5b1982 0x181c00c84b10066 0x134023804f0042 0x1040078dc515fe)) (q (w 0x2e8c38c87bb004e 0x5b440087fb100a 0x134010809d0a6e 0x11c0038001009e) (w 0xba007c013007a 0x194178805d012a 0xf402b8067000e 0x4400d8019001e)))) (q (q (q (w 0x8430380308027 0x1c4027804d013a 0xbc401780cd008e 0x174000801300ae) (w 0x3c019800700ca 0x32c4f54001807a 0x38c43b40078002 0x1a4454480a701f2)) (q (w 0x3e00086b906fe 0x22da009c0df0001 0x2a2400080cf15ba 0x2fdc1ec40198d22) (w 0x2a242028ca102ee 0x9e000862d0606 0x40ef830501e5 0x403e80388067))) (q (q (w 0x1600280008073 0x40a00cc0190001 0x444168404581aa 0x11fc2198099045a) (w 0xc6400040478002 0x13e1838000809b 0x202cc3050001 0xaec00040658572)) (q (w 0x1b6157800080cf 0x2038c0cf0001 0xc0c000407781a2 0x21651c800080fb) (w 0x2045ca890001 0x107c000408d90be 0x25656880008127 0x204ccc530001))))))) (q (q (q (q (q (q (w 0x934000409b873a 0x2b67178000813f 0x2059c28f0001 0x27ac00040b78332) (w 0x1ee03d80008173 0x205dc6910001 0x384000405b80b6 0xe0018000817f)) (q (w 0x200ac0150001 0xaac00040a7814e 0x12602480008183 0x2041c0830001) (w 0x1c008400180d2 0xe00180c0800f 0x42033c33900cd 0x11a007c01b001e))) (q (q (w 0x10ca023c0590a0a 0x83c26f807b07fa 0x2cc12580db03ae 0x55c0558363020e) (w 0x15440d4809900ca 0xec5b28db70162 0x10c02580610b52 0x164017818b008e)) (q (w 0x8402a802b0006 0x1eec400870f1746 0x27429b8693100a 0x15c086834100ea) (w 0xe01e800b001e 0x2ac29780a10209 0x138427f84c302c6 0x7d43838777026e)))) (q (q (q (w 0x203c1df811504c2 0x30fc17d818b04ea 0x1c2d58e47005e 0x84264800300ba) (w 0x1b64400870f1746 0x201c36b87fb0e32 0x1a4c40187d50c4e 0x27401580550a6e)) (q (w 0xd0415f84b100ea 0x2c0078057021a 0xe008801b007a 0x2043c7862904bd) (w 0x46c028819b0596 0x18f4017808f0316 0x1eec400879700ae 0x200c3ea8627100a))) (q (q (w 0x27402a85370d26 0x3c00180371a02 0x32403a802b0042 0x6a003c03d0016) (w 0x10c08680070026 0x8400180371a02 0xf400580750056 0x17c59540038022)) (q (w 0x1e01e8097005e 0x3e00187f30031 0x134007800500dd 0x14247358014800b) (w 0x31c745805b00de 0x14001862d0b9e 0x4042d18db6800b 0x2e4027808d0352))))) (q (q (q (q (w 0xf400580710042 0x10c1df8024801f 0x3c03781a50126 0x20045d1800500ba) (w 0x2740108003182e 0x2c01e807500aa 0x79456280ac800b 0x22c05d807d02ee)) (q (w 0x18b405b8405014e 0x1b5c03540158006 0x20044038b650e1e 0x10c03085370316) (w 0x31c24e8c1700ba 0x27401780030992 0x15c1a082bf00ea 0x2c0868005002a))) (q (q (w 0x14dc0034025807a 0x1e440287bb0016 0x1400a8057021a 0xf4005809d004a) (w 0x26c5e584c4802b 0x15fc0d483bf012a 0x1ae403a862d0b02 0xc037802100c6)) (q (w 0x954012c03d002a 0xf404e807500f6 0x1b41d5403b8016 0x12e03b8c4f075a) (w 0x7f434d81a900cd 0x1f2c4f7873b1006 0x99433b804b004a 0x1fdc0e4843f03d2)))) (q (q (q (w 0x18c021803f0076 0x8429b806f0fc6 0x1ae403a862d013a 0xc01c805d05d2) (w 0x14017801500a6 0x43201cc03d0016 0x274017803b81ce 0x1401c805700a6)) (q (w 0xe6005803d002a 0x43c06e81870045 0x1c4405583c50216 0x1c3c01285810afe) (w 0x14c17480751746 0xfc030802100c6 0x5403787e30086 0x3a2c02e8005005e))) (q (q (w 0xf400580030072 0x8c4008c168047 0x2c01e8075013a 0x15c01d809c8047) (w 0x14c011800b007a 0xf4002802f002a 0xa43f9805c800b 0x8400280370006)) (q (w 0x5601e8ba3003e 0x5402185cd004d 0x14ec00186931002 0x7c0028037013a) (w 0x3da00ac00b007a 0x2f42a8807f15aa 0xfec017808f0f8e 0x173404e800519d2)))))) (q (q (q (q (q (w 0xf400a80030066 0x1c02780448047 0x1a4c40287bb0006 0x15c00280370a76) (w 0x274011800b007a 0x34a003c01f002a 0xdc00acc171522 0x1c021803d0016)) (q (w 0x14010809d003e 0x1f8c0014007807a 0xc00a80428007 0x2740108005006e) (w 0x1bc005803d003e 0x160438003800e 0xd343fd8557066d 0x43401b853b182e))) (q (q (w 0x45c04e8047000f 0x2c00280c900aa 0x1874008803d0006 0x74010802b00aa) (w 0x560028003007a 0x54011c7ad0085 0x15430e8117013a 0xf4001801d0056)) (q (w 0x22200ac00b000a 0x2ea477f8497077e 0x187408b809d0a6e 0x74010802b00aa) (w 0x14005800300ba 0x4c07c809f007a 0x8c00880150116 0x15430e8117013a)))) (q (q (q (w 0xc01e801d0056 0x5600d800b000a 0xdc04780010219 0x181c00e8013008e) (w 0xc01e80150042 0x600d800b000a 0x200c5c3803500a9 0xac010860702da)) (q (w 0x2c00a8057013a 0x402e8005007a 0x3f402a4001807a 0xf400080430056) (w 0x6008800b000a 0x5b401040118b12 0xf4002800b013a 0xc2f480488027))) (q (q (w 0x2d407840158002 0x18425280fb1646 0x5401780430e22 0x17a4037401b8126) (w 0x760528091017e 0xf82011c0030002 0xbc14380eb0a6e 0x43402e809700be)) (q (w 0x6a40378aff0172 0x1406480211b6e 0xf4062800b013a 0x15fc1df801b0002) (w 0x2e1c3dd80231b6e 0x200440188051746 0x186c010838b0026 0x27406486210c3e))))) (q (q (q (q (w 0x440058005003e 0x2772008c03d018a 0x8400a83bf0a6e 0xf4002800b013a) (w 0x2a9c049802e8027 0x20144ee87bb077e 0xf40108c1d0a6e 0x31404e800b000a)) (q (w 0xba00ac03d0086 0x2e8c36b800f192a 0x11e41a08801100e 0x1bc05f810d00ba) (w 0x15c30d80210026 0xf4002800b0022 0xc2007c001018a 0x4402b800f002a))) (q (q (w 0xc00f809d007a 0xc000861b003a 0x2406d80a2801f 0xd84091807309ba) (w 0x143402e80eb035e 0x1c644038621002e 0xf2c6db85ff0ff6 0x352c02183fb13ba)) (q (w 0x14ec20c88011746 0x32400780370042 0x31400f800b013a 0x260028001007a) (w 0x2bc0768b0900b9 0xbc0478afb0236 0xfec3cb861b0012 0x20045d18d4b0086)))) (q (q (q (w 0xdc010853b0832 0x31401e8001001e 0x43404e800b000a 0x28c1484009807a) (w 0xd8403984cb0aba 0x43402e80eb035e 0x24020806f017e 0x17fc4ee8db70796)) (q (w 0x10c40386210c3e 0x10644008ba31a96 0x3c01b80210a76 0x7c005809d0192) (w 0x14000803d018a 0x26001803d001a 0x420e86390025 0x2742ab834c801f))) (q (q (w 0x31400580c9000a 0x243fd810d066e 0x3c01b853b0832 0x314064803d0042) (w 0x34005809d003e 0x1eb2006c003007a 0x2400680430122 0x1401e809d0006)) (q (w 0x1782006c01f0016 0x2b404b83db0152 0x21403e8019005a 0x27400680bf06fe) (w 0xf4000801f0016 0x1ba007c00d00de 0x15c2f2805d017e 0x34004810d001e)))))))) (q (q (w 0x14005803d0002 0x240108007003e 0x7c005809d0192 0x6002803d018a) (w 0x34000808300dd 0x3401840018006 0x7c01e809d0002 0x6)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u112 := (R u48 Z2435 48)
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
  have good : Claims4 f s2475951 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R u1 Z16 1),(R u1 Z16 1)⟩,Z977,Z1786,Z2760⟩,⟨⟨(R u71 Z311 71),(R Z3961 u109 109),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1181,(R u7 Z1977 7),Z3096⟩,⟨⟨Z527,Z4035,Z527,Z527⟩,Z1395,(R u48 Z2242 48),Z3420⟩,⟨⟨(R u48 Z746 48),Z4110,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u127 Z1569 127),(R (R Z2563 u49 49) u58 58),Z3656⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3908,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1008,Z1830,Z2810⟩,⟨⟨(R u1 Z379 1),Z3981,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1286,Z2023,(R u127 (R u125 Z3240 125) 127)⟩,⟨⟨Z577,Z4053,Z577,Z577⟩,Z1417,(R Z2275 u112 112),Z3469⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4130 u126 126),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1629,(R (R Z2646 u113 113) u123 123),Z3718⟩⟩,⟨⟨⟨Z162,(R Z3926 u114 114),Z162,Z162⟩,(R u6 Z1076 6),Z1866,Z2863⟩,⟨⟨Z446,(R Z3997 u109 109),Z446,Z446⟩,(R u59 Z1329 59),(R (R Z2166 u105 105) u122 122),Z3318⟩,⟨⟨(R u6 Z648 6),(R Z4072 u117 117),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1485,(R u48 Z2342 48),Z3524⟩,⟨⟨Z873,(R Z4158 u117 117),Z873,Z873⟩,Z1694,Z2663,Z3775⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3945,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1127 7),(R u70 Z1940 70),Z2908⟩,⟨⟨Z481,Z4017,Z481,Z481⟩,Z1379,Z2223,Z3372⟩,⟨⟨(R u7 Z695 7),Z4091,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1530 u93 93) u126 126),(R u127 Z2427 127),Z3609⟩,⟨Z935,(R Z1744 u114 114),(R Z2695 u114 114),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,Z981,Z1798,Z2765⟩,⟨⟨Z315,Z3967,Z315,Z315⟩,Z1196,(R u71 Z1993 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z550,(R Z4039 u109 109),Z550,Z550⟩,Z1405,Z2253,Z3427⟩,⟨⟨(R u48 Z755 48),(R Z4116 u114 114),(R u48 Z755 48),(R u48 Z755 48)⟩,(R Z1581 u93 93),Z2594,Z3663⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3912 u93 93),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1022,Z1841,Z2819⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3985,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1294 u25 25) u58 58),Z2038,(R u127 Z3247 127)⟩,⟨⟨Z584,(R Z4058 u117 117),Z584,Z584⟩,Z1421,(R (R Z2297 u41 41) u61 61),Z3491⟩,⟨⟨Z845,(R Z4136 u109 109),Z845,Z845⟩,Z1636,Z2650,Z3733⟩⟩,⟨⟨⟨Z188,(R Z3930 u117 117),Z188,Z188⟩,(R u70 Z1095 70),Z1879,Z2875⟩,⟨⟨Z457,Z4003,Z457,Z457⟩,Z1354,Z2170,Z3322⟩,⟨⟨Z656,(R Z4077 u93 93),Z656,Z656⟩,Z1490,Z2348,Z3563⟩,⟨⟨Z898,(R Z4163 u126 126),Z898,Z898⟩,Z1699,Z2667,Z3782⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3949,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1146 71),(R u70 Z1947 70),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z503,Z4021,Z503,Z503⟩,Z1383,(R u48 Z2228 48),Z3378⟩,⟨⟨(R u7 Z704 7),Z4096,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1535,(R u48 Z2442 48),Z3616⟩,⟨Z945,Z1752,Z2704,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3900,(R u65 Z31 65),(R u65 Z31 65)⟩,Z993,Z1812,Z2770⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3971,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1204,(R u71 Z2003 71),(R Z3104 u122 122)⟩,⟨⟨Z554,Z4044,Z554,Z554⟩,Z1409,Z2263,Z3437⟩,⟨⟨Z771,Z4120,Z771,Z771⟩,(R Z1611 u64 64),(R Z2617 u49 49),Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3916,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1057,Z1849,Z2839⟩,⟨⟨Z428,Z3989,Z428,Z428⟩,Z1312,Z2117,(R u127 Z3257 127)⟩,⟨⟨Z596,(R Z4063 u93 93),Z596,Z596⟩,(R (R Z1450 u25 25) u61 61),Z2329,Z3505⟩,⟨⟨Z852,(R (R Z4148 u114 114) u117 117),Z852,Z852⟩,Z1640,Z2654,Z3756⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3934,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1102 70),(R u6 Z1920 6),Z2882⟩,⟨⟨Z466,Z4007,Z466,Z466⟩,(R (R Z1371 u89 89) u123 123),Z2203,Z3333⟩,⟨⟨(R u70 Z670 70),(R (R Z4081 u93 93) u109 109),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1494,Z2382,Z3569⟩,⟨Z919,Z1707,Z2681,Z3803⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3953,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1158,Z1952,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z510,Z4026,Z510,Z510⟩,Z1387,(R u48 Z2234 48),Z3385⟩,⟨⟨(R u71 Z720 71),(R Z4100 u126 126),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1540,(R u48 Z2457 48),Z3625⟩,⟨Z952,Z1773,(R (R Z2725 u49 49) u61 61),Z3862⟩⟩⟩,⟨⟨⟨⟨Z35,Z3904,Z35,Z35⟩,Z1001,Z1824,(R (R (R Z2804 u114 114) u117 117) u126 126)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3975 u126 126),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1213,(R u48 Z2016 48),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z562,(R Z4049 u93 93),Z562,Z562⟩,Z1413,(R Z2270 u112 112),Z3454⟩,⟨⟨(R Z790 u112 112),Z4126,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1618,(R (R Z2641 u113 113) u123 123),Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3920,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1069 6),Z1854,(R u127 Z2850 127)⟩,⟨⟨Z437,Z3993,Z437,Z437⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2142 u41 41) u58 58),(R u127 Z3299 127)⟩,⟨⟨(R u6 Z638 6),Z4067,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1481,(R u48 Z2333 48),Z3514⟩,⟨⟨Z860,(R Z4153 u117 117),Z860,Z860⟩,(R u65 Z1670 65),Z2659,Z3761⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3941,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1113 7),(R u6 Z1925 6),Z2892⟩,⟨⟨Z473,(R Z4011 u126 126),Z473,Z473⟩,Z1375,(R (R Z2219 u105 105) u123 123),Z3341⟩,⟨⟨(R u70 Z677 70),(R Z4086 u93 93),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1500,(R u48 Z2387 48),Z3577⟩,⟨Z928,Z1720,Z2691,Z3824⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3957,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1172,(R u7 Z1968 7),(R u59 Z3061 59)⟩,⟨⟨Z519,(R Z4030 u126 126),Z519,Z519⟩,Z1391,Z2238,Z3410⟩,⟨⟨(R u71 Z732 71),(R Z4106 u114 114),(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1560 u63 63),(R (R u48 Z2461 48) u64 64),Z3641⟩,⟨Z973,Z1778,Z2756,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3877,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z978,Z1789,Z2761⟩,⟨⟨(R u71 Z312 71),(R Z3962 u109 109),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1184,(R u7 Z1978 7),Z3097⟩,⟨⟨Z528,Z4036,Z528,Z528⟩,Z1402,Z2243,Z3422⟩,⟨⟨(R u48 Z749 48),(R Z4111 u126 126),(R u48 Z749 48),(R u48 Z749 48)⟩,(R u127 Z1570 127),(R (R Z2565 u49 49) u58 58),Z3658⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3909,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1011,Z1831,Z2812⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3982,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1291 u25 25) u58 58),(R u48 Z2025 48),(R u127 (R u125 Z3241 125) 127)⟩,⟨⟨Z578,(R Z4054 u109 109),Z578,Z578⟩,Z1418,Z2278,Z3470⟩,⟨⟨(R u65 Z821 65),(R (R Z4133 u109 109) u114 114),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1633,Z2647,Z3719⟩⟩,⟨⟨⟨Z163,Z3927,Z163,Z163⟩,(R u6 Z1077 6),Z1869,Z2865⟩,⟨⟨Z450,(R Z3998 u109 109),Z450,Z450⟩,Z1339,(R (R Z2167 u105 105) u122 122),Z3319⟩,⟨⟨(R u6 Z650 6),Z4073,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1486,(R u48 Z2343 48),Z3545⟩,⟨⟨Z882,(R Z4159 u117 117),Z882,Z882⟩,Z1695,Z2664,Z3776⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3946,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1130 7),(R u70 Z1941 70),Z2909⟩,⟨⟨Z484,(R Z4018 u93 93),Z484,Z484⟩,Z1380,(R u48 Z2224 48),Z3373⟩,⟨⟨(R u7 Z697 7),Z4092,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1531 u93 93) u126 126),(R (R Z2430 u109 109) u112 112),Z3611⟩,⟨Z937,Z1746,(R Z2696 u114 114),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3896,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,Z1799,Z2766⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3968,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1198,(R u71 Z1994 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z551,(R Z4041 u114 114),Z551,Z551⟩,Z1406,Z2257,Z3432⟩,⟨⟨(R u48 Z758 48),Z4117,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1587,(R u59 Z2599 59),Z3670⟩⟩,⟨⟨⟨Z88,Z3913,Z88,Z88⟩,(R Z1025 u5 5),Z1846,(R Z2831 u63 63)⟩,⟨⟨Z421,Z3986,Z421,Z421⟩,(R Z1295 u58 58),Z2043,(R u127 (R u125 Z3251 125) 127)⟩,⟨⟨Z586,Z4059,Z586,Z586⟩,Z1422,(R (R Z2299 u41 41) u61 61),Z3498⟩,⟨⟨Z846,(R Z4137 u109 109),Z846,Z846⟩,Z1637,Z2651,Z3735⟩⟩,⟨⟨⟨Z189,Z3931,Z189,Z189⟩,(R u70 Z1097 70),(R u6 Z1909 6),Z2878⟩,⟨⟨Z459,Z4004,Z459,Z459⟩,Z1356,(R u59 Z2189 59),Z3323⟩,⟨⟨(R u70 Z661 70),(R Z4078 u93 93),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1491,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3564⟩,⟨⟨Z902,(R Z4165 u126 126),Z902,Z902⟩,Z1701,Z2678,Z3783⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3950,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1153 71),(R u70 Z1949 70),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z504,Z4022,Z504,Z504⟩,Z1384,(R u48 Z2229 48),Z3380⟩,⟨⟨(R u7 Z706 7),(R Z4097 u117 117),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1536,(R u48 Z2444 48),Z3617⟩,⟨Z947,Z1754,Z2716,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3901,(R u65 Z32 65),(R u65 Z32 65)⟩,Z998,Z1818,Z2771⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3972,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1207,(R u71 Z2004 71),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z556,Z4045,Z556,Z556⟩,Z1410,Z2264,Z3439⟩,⟨⟨Z777,(R Z4121 u126 126),Z777,Z777⟩,(R Z1612 u64 64),Z2626,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3917,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1060 6),Z1850,(R u127 Z2840 127)⟩,⟨⟨Z431,Z3990,Z431,Z431⟩,(R Z1316 u89 89),(R (R Z2138 u41 41) u58 58),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z599,Z4064,Z599,Z599⟩,(R (R Z1451 u25 25) u61 61),(R u48 Z2330 48),Z3509⟩,⟨⟨Z854,(R Z4149 u114 114),Z854,Z854⟩,(R u1 Z1644 1),Z2656,Z3758⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3935 u126 126),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1103 70),(R u6 Z1921 6),(R Z2883 u64 64)⟩,⟨⟨Z468,Z4008,Z468,Z468⟩,(R (R Z1372 u89 89) u123 123),Z2205,Z3335⟩,⟨⟨(R u70 Z673 70),(R (R Z4083 u93 93) u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1496,(R u48 Z2383 48),Z3570⟩,⟨Z923,Z1710,Z2682,Z3805⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3954,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1163,Z1958,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z512,(R Z4027 u117 117),Z512,Z512⟩,Z1388,(R u48 Z2235 48),Z3386⟩,⟨⟨(R u71 Z721 71),Z4102,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1545,(R (R u48 Z2458 48) u64 64),Z3627⟩,⟨Z962,Z1774,Z2753,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3905,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1002,Z1825,Z2806⟩,⟨⟨Z368,(R Z3976 u126 126),Z368,Z368⟩,Z1269,Z2017,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z574,Z4050,Z574,Z574⟩,Z1414,(R Z2271 u112 112),Z3456⟩,⟨⟨(R Z791 u112 112),(R Z4127 u117 117),(R Z791 u112 112),(R Z791 u112 112)⟩,Z1622,(R (R Z2642 u113 113) u123 123),Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3921 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1071 6),Z1857,(R Z2855 u117 117)⟩,⟨⟨Z440,Z3994,Z440,Z440⟩,(R (R Z1320 u89 89) u122 122),(R Z2143 u58 58),Z3308⟩,⟨⟨(R u6 Z641 6),(R Z4068 u109 109),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1482,Z2335,Z3515⟩,⟨⟨Z863,Z4154,Z863,Z863⟩,(R u65 Z1673 65),Z2660,Z3762⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3942,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1118 7),Z1926,Z2903⟩,⟨⟨Z474,(R Z4012 u126 126),Z474,Z474⟩,Z1376,(R (R Z2220 u105 105) u123 123),Z3351⟩,⟨⟨(R u70 Z679 70),(R Z4087 u93 93),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1518,(R u48 Z2389 48),Z3589⟩,⟨Z929,Z1721,Z2692,Z3826⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3958,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1174,(R u7 Z1973 7),(R u59 Z3062 59)⟩,⟨⟨Z521,Z4032,Z521,Z521⟩,Z1392,Z2239,Z3412⟩,⟨⟨Z735,Z4107,Z735,Z735⟩,Z1565,Z2557,Z3645⟩,⟨Z974,Z1780,Z2757,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,Z979,Z1794,Z2762⟩,⟨⟨(R u71 Z313 71),(R Z3965 u114 114),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1186,(R u71 Z1988 71),Z3098⟩,⟨⟨Z548,Z4037,Z548,Z548⟩,Z1403,Z2251,Z3424⟩,⟨⟨Z751,Z4113,Z751,Z751⟩,(R u127 Z1578 127),(R (R Z2566 u49 49) u58 58),Z3660⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3910,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1013,Z1833,Z2813⟩,⟨⟨(R u65 Z396 65),Z3983,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1292 u25 25) u58 58),(R u48 Z2028 48),(R u127 Z3245 127)⟩,⟨⟨Z579,(R Z4056 u114 114),Z579,Z579⟩,Z1419,Z2285,Z3472⟩,⟨⟨(R u65 Z824 65),(R Z4134 u109 109),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1634,Z2648,Z3721⟩⟩,⟨⟨⟨Z164,Z3928,Z164,Z164⟩,(R u70 Z1089 70),(R Z1874 u5 5),Z2869⟩,⟨⟨Z451,(R Z4001 u114 114),Z451,Z451⟩,(R Z1343 u25 25),(R (R Z2168 u105 105) u122 122),Z3320⟩,⟨⟨(R u6 Z651 6),Z4074,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1487,(R u48 Z2345 48),Z3546⟩,⟨⟨(R Z894 u114 114),(R (R Z4160 u117 117) u126 126),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1696,Z2665,Z3778⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3947,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1142 71),(R u70 Z1944 70),Z2910⟩,⟨⟨Z500,Z4019,Z500,Z500⟩,Z1381,Z2225,Z3375⟩,⟨⟨(R u7 Z700 7),(R Z4093 u109 109),(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1532 u93 93) u126 126),(R u48 Z2436 48),Z3613⟩,⟨Z939,Z1749,(R Z2699 u114 114),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3897,(R u65 Z26 65),(R u65 Z26 65)⟩,Z984,Z1800,Z2767⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3969 u117 117),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1200,(R u71 Z1997 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z552,Z4042,Z552,Z552⟩,Z1407,Z2258,Z3433⟩,⟨⟨Z760,(R Z4118 u117 117),Z760,Z760⟩,(R Z1609 u64 64),(R u59 Z2611 59),Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3914,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1031,Z1847,(R u127 Z2837 127)⟩,⟨⟨Z424,(R Z3987 u93 93),Z424,Z424⟩,Z1306,(R Z2059 u112 112),(R u127 (R u125 Z3252 125) 127)⟩,⟨⟨Z590,Z4060,Z590,Z590⟩,Z1427,(R Z2300 u61 61),Z3500⟩,⟨⟨Z847,(R (R Z4138 u109 109) u126 126),Z847,Z847⟩,Z1638,Z2652,Z3737⟩⟩,⟨⟨⟨Z190,Z3932,Z190,Z190⟩,(R u70 Z1099 70),(R u6 Z1912 6),(R Z2880 u64 64)⟩,⟨⟨Z460,(R Z4005 u117 117),Z460,Z460⟩,Z1365,(R Z2192 u41 41),Z3327⟩,⟨⟨(R u70 Z664 70),(R Z4079 u93 93),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1492,(R (R (R Z2378 u109 109) u112 112) u126 126),Z3566⟩,⟨Z905,Z1704,Z2679,Z3787⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3951 u93 93),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1155 71),(R u70 Z1950 70),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z506,(R Z4023 u109 109),Z506,Z506⟩,Z1385,(R u48 Z2230 48),Z3382⟩,⟨⟨Z709,Z4098,Z709,Z709⟩,Z1537,(R u48 Z2450 48),Z3619⟩,⟨Z950,Z1768,(R (R Z2721 u49 49) u61 61),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3902,(R u65 Z33 65),(R u65 Z33 65)⟩,Z999,Z1820,(R (R (R Z2800 u114 114) u117 117) u126 126)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3973,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1210,Z2005,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z557,(R Z4046 u126 126),Z557,Z557⟩,Z1411,Z2265,Z3441⟩,⟨⟨(R Z787 u112 112),(R Z4123 u109 109),(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1613 u64 64),Z2630,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3918,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1063 6),Z1851,(R u127 Z2841 127)⟩,⟨⟨Z433,Z3991,Z433,Z433⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2140 u41 41) u58 58),(R u127 Z3295 127)⟩,⟨⟨(R Z601 u5 5),Z4065,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1453 u25 25) u61 61),(R u48 Z2331 48),Z3510⟩,⟨⟨Z856,(R Z4150 u114 114),Z856,Z856⟩,(R u1 Z1647 1),Z2657,Z3759⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3936 u126 126),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1105,(R u6 Z1923 6),(R Z2884 u64 64)⟩,⟨⟨Z469,Z4009,Z469,Z469⟩,(R Z1373 u123 123),Z2214,Z3337⟩,⟨⟨(R u70 Z674 70),(R Z4084 u93 93),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1497,(R u48 Z2384 48),Z3572⟩,⟨Z925,Z1715,Z2683,Z3806⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3955,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1168,(R u7 Z1962 7),Z3052⟩,⟨⟨Z513,Z4028,Z513,Z513⟩,Z1389,(R u48 Z2236 48),Z3388⟩,⟨⟨(R u71 Z729 71),Z4103,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1546,(R (R u48 Z2459 48) u64 64),Z3632⟩,⟨Z963,Z1775,Z2754,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3906,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1003,Z1828,Z2807⟩,⟨⟨(R u1 Z370 1),Z3979,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1280,(R u48 Z2019 48),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z575,Z4051,Z575,Z575⟩,Z1415,(R Z2272 u112 112),Z3458⟩,⟨⟨Z792,Z4128,Z792,Z792⟩,Z1624,(R (R Z2644 u113 113) u123 123),Z3715⟩⟩,⟨⟨⟨Z141,(R Z3922 u109 109),Z141,Z141⟩,(R u6 Z1073 6),Z1860,Z2859⟩,⟨⟨Z442,Z3995,Z442,Z442⟩,(R Z1321 u122 122),Z2158,(R (R Z3316 u112 112) u126 126)⟩,⟨⟨(R u6 Z644 6),(R Z4070 u114 114),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1483,(R u48 Z2340 48),Z3517⟩,⟨⟨Z866,Z4155,Z866,Z866⟩,(R (R Z1687 u105 105) u113 113),Z2661,Z3763⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3943,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1120 7),(R u70 Z1935 70),Z2906⟩,⟨⟨Z477,Z4015,Z477,Z477⟩,Z1377,(R Z2221 u123 123),Z3352⟩,⟨⟨Z686,(R (R Z4088 u93 93) u126 126),Z686,Z686⟩,Z1519,Z2395,Z3591⟩,⟨Z931,Z1724,Z2693,Z3827⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3959,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1176,(R u7 Z1974 7),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z522,Z4033,Z522,Z522⟩,Z1393,(R u48 Z2240 48),Z3415⟩,⟨⟨Z739,(R Z4108 u117 117),Z739,Z739⟩,Z1566,Z2560,Z3653⟩,⟨Z975,Z1783,Z2758,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,Z1795,Z2764⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3966 u114 114),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1194,(R u71 Z1991 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z549,Z4038,Z549,Z549⟩,Z1404,Z2252,Z3425⟩,⟨⟨(R u48 Z752 48),(R Z4114 u109 109),(R u48 Z752 48),(R u48 Z752 48)⟩,(R u127 Z1579 127),(R Z2567 u58 58),Z3661⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3911 u93 93),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1019,Z1835,Z2818⟩,⟨⟨(R u65 Z399 65),Z3984,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1293 u25 25) u58 58),Z2034,(R u127 Z3246 127)⟩,⟨⟨Z580,Z4057,Z580,Z580⟩,Z1420,Z2291,Z3485⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R (R Z4135 u109 109) u117 117),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1635,Z2649,Z3724⟩⟩,⟨⟨⟨Z187,(R Z3929 u117 117),Z187,Z187⟩,(R u70 Z1091 70),(R Z1875 u5 5),Z2871⟩,⟨⟨Z453,(R Z4002 u114 114),Z453,Z453⟩,Z1353,(R Z2169 u122 122),Z3321⟩,⟨⟨(R u6 Z653 6),(R Z4075 u126 126),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1488,Z2346,Z3550⟩,⟨⟨(R Z896 u114 114),Z4162,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1698,Z2666,Z3780⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3948,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1144 71),(R u70 Z1946 70),Z2911⟩,⟨⟨Z501,Z4020,Z501,Z501⟩,Z1382,Z2227,Z3376⟩,⟨⟨(R u7 Z703 7),(R Z4095 u114 114),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1534,(R u48 Z2440 48),Z3615⟩,⟨Z942,Z1751,Z2703,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3898,(R u65 Z27 65),(R u65 Z27 65)⟩,Z986,Z1810,Z2768⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3970 u117 117),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1202,(R u71 Z2002 71),(R Z3103 u123 123)⟩,⟨⟨Z553,(R Z4043 u117 117),Z553,Z553⟩,Z1408,Z2259,Z3434⟩,⟨⟨Z768,Z4119,Z768,Z768⟩,(R Z1610 u64 64),Z2613,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3915,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1054 u69 69) u93 93) u117 117),Z1848,Z2838⟩,⟨⟨Z425,(R Z3988 u93 93),Z425,Z425⟩,Z1307,(R Z2061 u112 112),(R u127 (R u125 Z3253 125) 127)⟩,⟨⟨Z593,(R Z4061 u126 126),Z593,Z593⟩,Z1436,(R (R Z2301 u41 41) u61 61),Z3501⟩,⟨⟨Z849,(R Z4147 u114 114),Z849,Z849⟩,Z1639,Z2653,Z3738⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3933,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1100 70),(R u6 Z1918 6),(R Z2881 u64 64)⟩,⟨⟨Z463,(R Z4006 u117 117),Z463,Z463⟩,(R (R Z1370 u89 89) u123 123),Z2201,Z3331⟩,⟨⟨(R u70 Z667 70),(R Z4080 u93 93),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1493,(R (R (R Z2379 u109 109) u112 112) u126 126),Z3568⟩,⟨Z907,Z1705,Z2680,Z3801⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3952 u93 93),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1156 71),(R u70 Z1951 70),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z507,(R Z4025 u114 114),Z507,Z507⟩,Z1386,Z2232,Z3384⟩,⟨⟨(R u71 Z717 71),Z4099,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1539,(R (R u48 Z2456 48) u64 64),Z3620⟩,⟨Z951,Z1772,(R (R Z2722 u49 49) u61 61),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3903,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1000,Z1823,(R (R (R Z2801 u114 114) u117 117) u126 126)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3974,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1212,Z2011,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z561,Z4048,Z561,Z561⟩,Z1412,Z2269,Z3446⟩,⟨⟨(R Z789 u112 112),(R Z4125 u114 114),(R Z789 u112 112),(R Z789 u112 112)⟩,Z1614,Z2639,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3919,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1067 6),Z1852,(R u127 Z2849 127)⟩,⟨⟨Z434,Z3992,Z434,Z434⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2141 u41 41) u58 58),(R u127 Z3297 127)⟩,⟨⟨(R (R (R Z630 u69 69) u93 93) u109 109),Z4066,(R (R (R Z630 u69 69) u93 93) u109 109),(R (R (R Z630 u69 69) u93 93) u109 109)⟩,(R (R Z1454 u25 25) u61 61),(R u48 Z2332 48),Z3512⟩,⟨⟨Z858,(R (R Z4151 u114 114) u126 126),Z858,Z858⟩,(R (R Z1661 u41 41) u49 49),Z2658,Z3760⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3940,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1110,(R u6 Z1924 6),(R Z2885 u64 64)⟩,⟨⟨Z472,Z4010,Z472,Z472⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2217 u105 105) u123 123),Z3339⟩,⟨⟨(R u70 Z676 70),(R (R Z4085 u93 93) u117 117),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,(R u48 Z2386 48),Z3575⟩,⟨Z926,Z1716,Z2690,Z3823⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3956,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1170,(R u7 Z1967 7),(R u59 Z3060 59)⟩,⟨⟨Z516,Z4029,Z516,Z516⟩,Z1390,Z2237,Z3407⟩,⟨⟨(R u71 Z730 71),(R Z4104 u109 109),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1559 u63 63),(R (R u48 Z2460 48) u64 64),Z3635⟩,⟨Z970,Z1777,Z2755,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3907,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1004,Z1829,Z2809⟩,⟨⟨(R u1 Z373 1),Z3980,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1283,(R u48 Z2022 48),(R u127 (R u125 Z3239 125) 127)⟩,⟨⟨Z576,Z4052,Z576,Z576⟩,Z1416,(R Z2274 u112 112),Z3462⟩,⟨⟨(R u1 Z798 1),Z4129,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1626,(R Z2645 u123 123),Z3716⟩⟩,⟨⟨⟨Z161,(R Z3925 u114 114),Z161,Z161⟩,(R u6 Z1074 6),Z1863,Z2862⟩,⟨⟨Z443,Z3996,Z443,Z443⟩,Z1322,(R (R Z2164 u105 105) u122 122),Z3317⟩,⟨⟨(R u6 Z647 6),Z4071,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1484,(R u48 Z2341 48),Z3519⟩,⟨⟨Z868,(R Z4156 u126 126),Z868,Z868⟩,Z1693,Z2662,Z3764⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3944,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1126 7),(R u70 Z1938 70),Z2907⟩,⟨⟨Z478,Z4016,Z478,Z478⟩,Z1378,(R (R Z2222 u105 105) u123 123),Z3353⟩,⟨⟨(R u7 Z688 7),Z4090,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1529 u93 93) u126 126),(R u127 Z2425 127),Z3596⟩,⟨Z933,(R Z1742 u114 114),(R Z2694 u114 114),Z3828⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3960,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1178,(R u7 Z1976 7),Z3095⟩,⟨⟨Z526,(R Z4034 u93 93),Z526,Z526⟩,Z1394,(R u48 Z2241 48),Z3417⟩,⟨⟨Z745,Z4109,Z745,Z745⟩,(R u127 Z1567 127),(R (R Z2562 u49 49) u58 58),Z3654⟩,⟨Z976,Z1784,Z2759,Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
