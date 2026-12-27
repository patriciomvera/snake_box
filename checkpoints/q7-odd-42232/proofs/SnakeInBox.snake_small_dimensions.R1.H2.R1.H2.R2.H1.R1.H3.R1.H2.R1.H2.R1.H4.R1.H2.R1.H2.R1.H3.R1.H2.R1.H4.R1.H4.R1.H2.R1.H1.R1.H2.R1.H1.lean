import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s1849376 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 101717107974313) (lf 130857454854310) (lf 92369177608216)) (node (lf 100615985488019) (lf 106115691389105) (lf 8855513644349823500462) (lf 12483264570)) (node (lf 1351717) (lf 7315529805) (lf 3187075) (lf 136355548954736)) (node (lf 3288719399) (lf 999920078253801626) (lf 3408225) (lf 3288719399))) (node (node (lf 1237127) (lf 7084382990303170461848) (lf 132506789404873) (lf 100066832859176)) (node (lf 101715631349909) (lf 13624729795) (lf 9445818464107209818288) (lf 13422592072)) (node (lf 127004935774371) (lf 14027448523) (lf 3375385) (lf 127004935774371)) (node (lf 62125695672361) (lf 69825498701903) (lf 3391851) (lf 62125695672361))) (node (node (lf 385041) (lf 864795044787683500) (lf 62129722712165) (lf 109963242962996)) (node (lf 12684861595) (lf 127007083520195) (lf 16712007864) (lf 126458199326806)) (node (lf 89464347826477860678565896) (lf 8855446076609772716176) (lf 3473719) (lf 89464347826477860678565896)) (node (lf 103366442524820) (lf 9371954918371161194702) (lf 3441021) (lf 103366442524820))) (node (node (lf 1712273) (lf 140200686117047) (lf 69826572574799) (lf 123157516910646)) (node (lf 12819095703) (lf 128107132035269) (lf 1720444884026638398) (lf 15033401440)) (node (lf 1053937981860438178) (lf 14430027926) (lf 3424585) (lf 1053937981860438178)) (node (lf 104465954168982) (lf 1013431976714698912) (lf 16644087928) (lf 104465954168982)))) (node (node (node (lf 1335443) (lf 136902151184567) (lf 1908841) (lf 109961363914776)) (node (lf 7895918115861830975622) (lf 141300197744801) (lf 13577312605488510992464) (lf 117660629778496)) (node (lf 99517413499043) (lf 14832771277) (lf 3350935) (lf 139654620758136)) (node (lf 11879702695) (lf 53332555816989) (lf 3514795) (lf 11879702695))) (node (node (lf 6198790635083801870468) (lf 855787295844155546) (lf 136905372803273) (lf 116559507521576)) (node (lf 828750302635262088) (lf 117111747289283) (lf 991285) (lf 136352864600136)) (node (lf 127005338427555) (lf 14966972619) (lf 3522841) (lf 127005338427555)) (node (lf 91882494649641645491191824) (lf 69825364451359) (lf 3441009) (lf 91882494649641645491191824))) (node (node (lf 1433735) (lf 35738356244535) (lf 68727060930661) (lf 12080414772)) (node (lf 12684861589) (lf 118211393151171) (lf 2089147) (lf 139652339056726)) (node (lf 128104447385737) (lf 14295793812) (lf 3391803) (lf 128104447385737)) (node (lf 1499191) (lf 9371954918370892693662) (lf 3383707) (lf 1499191))) (node (node (lf 1220629) (lf 7084410014100092207262) (lf 69826438291503) (lf 131953610063926)) (node (lf 35736342749209) (lf 1044949476249747592) (lf 1153061708313116862) (lf 16107044964)) (node (lf 7315267629) (lf 66526963769417) (lf 3195211) (lf 7315267629)) (node (lf 31339772813337) (lf 7315693605) (lf 13422362631) (lf 31339772813337)))) (node (node (node (lf 303109) (lf 106115288703129) (lf 62129454243913) (lf 10201366552)) (node (lf 84628054252200188107210772) (lf 9445602264933595545776) (lf 141303419363561) (lf 126456722931776)) (node (lf 810742502000967812) (lf 15906611405) (lf 3547567) (lf 810742502000967812)) (node (lf 12819226795) (lf 123709890928845) (lf 3424613) (lf 12819226795))) (node (node (lf 368657) (lf 68723839311931) (lf 1080992019110232232) (lf 11275108392)) (node (lf 50031738707987) (lf 954875284611965060) (lf 827477) (lf 14227898452)) (node (lf 8486285992611741450374) (lf 8781650092566125297862) (lf 3457321) (lf 8486285992611741450374)) (node (lf 8855234388183685070992) (lf 123710025195727) (lf 3539313) (lf 8855234388183685070992))) (node (node (lf 1695919) (lf 69823350956079) (lf 131957302051020) (lf 12080611380)) (node (lf 6375858207) (lf 8486430125394151096454) (lf 139653681987770) (lf 128657491050586)) (node (lf 1400875) (lf 1540282755513507910) (lf 3408193) (lf 1400875)) (node (lf 1396146674501730326) (lf 12986944728738600517664) (lf 3506559) (lf 1396146674501730326))) (node (node (lf 117110136348821) (lf 9371806279240076607646) (lf 140203907735759) (lf 109963645616186)) (node (lf 53330676293657) (lf 58829979639883) (lf 141304358904033) (lf 128658296356966)) (node (lf 12684992683) (lf 1794139) (lf 3408215) (lf 12684992683)) (node (lf 66524279136297) (lf 1612349146718330950) (lf 1015815) (lf 66524279136297)))) (node (node (node (lf 1351813) (lf 136901614280857) (lf 62129454227497) (lf 136349643374616)) (node (lf 88520954929301) (lf 1597507) (lf 141303419314353) (lf 139650862661696)) (node (lf 56627600613411) (lf 7449747535) (lf 3326221) (lf 56627600613411)) (node (lf 16040583343) (lf 53332690034775) (lf 3424615) (lf 16040583343))) (node (node (lf 1679517) (lf 103916399665325) (lf 1630363545496281162) (lf 11275305000)) (node (lf 4093911069) (lf 56630687883331) (lf 141303956185273) (lf 139652204838996)) (node (lf 26940786663433) (lf 101553310987325458780586000) (lf 3211569) (lf 26940786663433)) (node (lf 1482805) (lf 123710025162911) (lf 3219847) (lf 1482805))) (node (node (lf 663569) (lf 69823216705567) (lf 69826572574827) (lf 109963377180726)) (node (lf 12819112095) (lf 99135754527527676485877768) (lf 210015244632158) (lf 126458870415456)) (node (lf 102815948431523) (lf 1540282755446259734) (lf 3522881) (lf 102815948431523)) (node (lf 105015777091735) (lf 141302345490653) (lf 14228168788) (lf 105015777091735))) (node (node (lf 47830433718291) (lf 11806208975238511067168) (lf 140203773452495) (lf 12483067962)) (node (lf 11208532131) (lf 129206509461699) (lf 141303419248833) (lf 131957099724906)) (node (lf 12684992677) (lf 122610379350219) (lf 3539287) (lf 12684992677)) (node (lf 35737953443865) (lf 1612349146650951718) (lf 819217) (lf 35737953443865))))) (node (node (node (node (lf 1204359) (lf 101717107974297) (lf 127558852591782) (lf 98966247473176)) (node (lf 118209782145171) (lf 106115691389089) (lf 9372026984762365821102) (lf 139650460008506)) (node (lf 55528357437477) (lf 13758980293) (lf 3195139) (lf 16107143280)) (node (lf 7449485359) (lf 1810525) (lf 3440993) (lf 7449485359))) (node (node (lf 1368199) (lf 1531963) (lf 132506789404841) (lf 102265856147496)) (node (lf 720660063086346376) (lf 111063963566275) (lf 9445818464106941382832) (lf 126457259802696)) (node (lf 100617059377319) (lf 14027448519) (lf 3424537) (lf 100617059377319)) (node (lf 62126769446957) (lf 69825498701855) (lf 3457387) (lf 62126769446957))) (node (node (lf 647185) (lf 864795044787683484) (lf 68727060930667) (lf 117659824472116)) (node (lf 10805813397) (lf 118211393167559) (lf 140754200363192) (lf 128657222615126)) (node (lf 128104447402149) (lf 121510330671253) (lf 3506487) (lf 128104447402149)) (node (lf 101167217803412) (lf 8265145767599913156766) (lf 3473789) (lf 101167217803412))) (node (node (lf 10134659219) (lf 105015911309487) (lf 69826572574767) (lf 12214632502)) (node (lf 14966579351) (lf 128106595131529) (lf 17249067247) (lf 139653010145376)) (node (lf 1053944579064430763) (lf 53332287348809) (lf 3457353) (lf 1053944579064430763)) (node (lf 101167352037526) (lf 1153045214564941984) (lf 1015813) (lf 101167352037526)))) (node (node (node (lf 1597587) (lf 136901614297257) (lf 62129454243941) (lf 117657945423896)) (node (lf 7896026205551422750854) (lf 141300197728441) (lf 13577312605488510992432) (lf 119859653066816)) (node (lf 99517413531813) (lf 15906513101) (lf 3449251) (lf 17046683772)) (node (lf 12819243183) (lf 123709890978005) (lf 3539297) (lf 12819243183))) (node (node (lf 7379382255801213173892) (lf 1548349) (lf 136905372803241) (lf 117659019165736)) (node (lf 50031738724379) (lf 117111747322053) (lf 1024101) (lf 13422788680)) (node (lf 127005875298467) (lf 14966972615) (lf 3522847) (lf 127005875298467)) (node (lf 106114751783081) (lf 69825364418639) (lf 3457393) (lf 106114751783081))) (node (node (lf 1695879) (lf 69823350956091) (lf 62129722662989) (lf 126455917625396)) (node (lf 14832345237) (lf 127008023044291) (lf 1925339) (lf 123159932829786)) (node (lf 6789194545579406164104) (lf 120960574849172) (lf 3440955) (lf 6789194545579406164104)) (node (lf 11437260579666835849238) (lf 1843297) (lf 3408255) (lf 11437260579666835849238))) (node (node (lf 117110136283283) (lf 9371810785588751548590) (lf 140203907735783) (lf 12214829110)) (node (lf 53328528793625) (lf 1044949476249731208) (lf 141304358969585) (lf 16643981412)) (node (lf 4094009381) (lf 53332287234073) (lf 3178833) (lf 4094009381)) (node (lf 35737953558569) (lf 59930162274341) (lf 819207) (lf 35737953558569)))) (node (node (node (lf 565253) (lf 136902151184565) (lf 62129454243881) (lf 126454038577176)) (node (lf 84628054252196339615170568) (lf 9445602264933595545760) (lf 132507192074449) (lf 128655746220096)) (node (lf 810742502202318980) (lf 5436465227) (lf 3383707) (lf 810742502202318980)) (node (lf 16040452267) (lf 123709890928797) (lf 3539301) (lf 16040452267))) (node (node (lf 630801) (lf 68723839311917) (lf 1117020816129196200) (lf 126455112319016)) (node (lf 120407194837147) (lf 1630279) (lf 827445) (lf 128657088397396)) (node (lf 8486322024707295297670) (lf 1712209) (lf 3506473) (lf 8486322024707295297670)) (node (lf 8855301943827497320592) (lf 123710025195679) (lf 3375481) (lf 8855301943827497320592))) (node (node (lf 927837191354318982) (lf 69823350956063) (lf 131957302050988) (lf 139650057355316)) (node (lf 86441664369572614550798358) (lf 1646665) (lf 8389500989) (lf 14630748250)) (node (lf 58827831877675) (lf 1540282755513507862) (lf 3440961) (lf 58827831877675)) (node (lf 11437260579666835849238) (lf 12986944728738600452128) (lf 3539327) (lf 11437260579666835849238))) (node (node (lf 6641530511650192507012) (lf 1581121) (lf 140203907735727) (lf 116560715481146)) (node (lf 7084274890716363292816) (lf 58829979607107) (lf 141303956250849) (lf 131956831289446)) (node (lf 11879686309) (lf 52233044189259) (lf 3424599) (lf 11879686309)) (node (lf 66524279136281) (lf 1612349146718330918) (lf 1106044) (lf 66524279136281)))) (node (node (node (lf 1613957) (lf 136902151184553) (lf 57731139051561) (lf 10201563160)) (node (lf 84122774184073) (lf 4765294659) (lf 132506789224625) (lf 117661166649416)) (node (lf 56628003282983) (lf 5302214727) (lf 3162383) (lf 56628003282983)) (node (lf 8781505959783715651750) (lf 69825498701915) (lf 3457383) (lf 8781505959783715651750))) (node (node (lf 1679533) (lf 103916399665309) (lf 1630363545496281130) (lf 139649252048936)) (node (lf 6241394717) (lf 56630687948871) (lf 17181909224) (lf 119861129461846)) (node (lf 89464347826477860678582308) (lf 8265082710607389065360) (lf 3359031) (lf 89464347826477860678582308)) (node (lf 103916265447573) (lf 122610245099727) (lf 3375485) (lf 103916265447573))) (node (node (lf 1187977) (lf 106115691405495) (lf 62129856929871) (lf 116560447045686)) (node (lf 14966595743) (lf 99135754527527676485861384) (lf 210015244632126) (lf 128657893703776)) (node (lf 129204227498147) (lf 122609976533143) (lf 3547567) (lf 129204227498147)) (node (lf 101717107859607) (lf 141302345490641) (lf 819205) (lf 101717107859607))) (node (node (lf 47830836387863) (lf 11806208974138999439392) (lf 140203773452463) (lf 126456320278586)) (node (lf 11476967587) (lf 981897982156300482) (lf 1157564758855778496) (lf 136355146301546)) (node (lf 15906218149) (lf 14967087323) (lf 3391835) (lf 15906218149)) (node (lf 66524816023593) (lf 131407277777095) (lf 1187940) (lf 66524816023593))))) (node (node (node (node (lf 1335431) (lf 136901614297269) (lf 1071984270166769830) (lf 100065759117336)) (node (lf 118209782210711) (lf 141300197744825) (lf 9372026984762097385646) (lf 109964048269376)) (node (lf 55528894308389) (lf 14832738507) (lf 3219847) (lf 139654083887216)) (node (lf 4228243495) (lf 53332555817037) (lf 3473761) (lf 4228243495))) (node (node (lf 1630343) (lf 1414164371881812010) (lf 136904835915977) (lf 105564391079976)) (node (lf 828746454143238280) (lf 1613893) (lf 1024121) (lf 128656283091016)) (node (lf 127005875314855) (lf 14966989007) (lf 3473689) (lf 127005875314855)) (node (lf 62126769446953) (lf 69825364451415) (lf 3375473) (lf 62126769446953))) (node (node (lf 9961593105864873607174) (lf 864795044787617948) (lf 62129722712141) (lf 119858847760436)) (node (lf 12684894365) (lf 127007486189767) (lf 2089195) (lf 131955757547606)) (node (lf 101716705222823) (lf 14765695172) (lf 3522871) (lf 101716705222823)) (node (lf 103366241058964) (lf 9371954918371161194654) (lf 3539325) (lf 103366241058964))) (node (node (lf 10403094675) (lf 140200551833775) (lf 69826438324327) (lf 126456051843126)) (node (lf 14966841503) (lf 936859236700815496) (lf 17249067231) (lf 15435874404)) (node (lf 1053944579064422562) (lf 53332287348761) (lf 3490121) (lf 1053944579064422562)) (node (lf 104465886920854) (lf 1153045214564843680) (lf 1089660) (lf 104465886920854)))) (node (node (node (lf 1597603) (lf 136901614297241) (lf 57731273498697) (lf 119856968712216)) (node (lf 1253401) (lf 141300197728417) (lf 13577312605488242360368) (lf 123158187999296)) (node (lf 774711505958748292) (lf 14832738501) (lf 3482023) (lf 774711505958748292)) (node (lf 16040468655) (lf 121510733455565) (lf 3375461) (lf 16040468655))) (node (node (lf 7379454313395251101828) (lf 35738222026797) (lf 136904835670185) (lf 119858042454056)) (node (lf 50029859659795) (lf 918844288368394372) (lf 1024085) (lf 139651399532616)) (node (lf 127005875364007) (lf 16040714439) (lf 3375401) (lf 127005875364007)) (node (lf 132504104607917) (lf 69825364418591) (lf 3482023) (lf 132504104607917))) (node (node (lf 1433759) (lf 35738356211743) (lf 62129722662957) (lf 128654940913716)) (node (lf 14832607389) (lf 127008023109831) (lf 1925307) (lf 14630551642)) (node (lf 8560118005452542083208) (lf 120960574849172) (lf 3350935) (lf 8560118005452542083208)) (node (lf 1396149973103861798) (lf 53332690051161) (lf 3441023) (lf 1396149973103861798))) (node (node (lf 117108525703317) (lf 9371810785588751548574) (lf 132507192058063) (lf 139650191573046)) (node (lf 53330676293663) (lf 1663051) (lf 141304358969569) (lf 1015908)) (node (lf 11879686315) (lf 66526963769369) (lf 3342673) (lf 11879686315)) (node (lf 35737953558553) (lf 13134568226422339960868) (lf 1106020) (lf 35737953558553)))) (node (node (node (lf 1122437) (lf 101716973658265) (lf 57731273269289) (lf 128653061865496)) (node (lf 84628054252200188107210760) (lf 9445602264933595480224) (lf 132507057856721) (lf 131954281152576)) (node (lf 1368103) (lf 5436465223) (lf 3178765) (lf 1368103)) (node (lf 12819226791) (lf 1008927827197264028) (lf 3359079) (lf 12819226791))) (node (node (lf 9887797121271134814212) (lf 68723839311901) (lf 1117024664621220008) (lf 128654135607336)) (node (lf 837756402579759250) (lf 47834058006599) (lf 2039929) (lf 131955623329876)) (node (lf 1384489) (lf 53331750395977) (lf 3522857) (lf 1384489)) (node (lf 8855301943827497287824) (lf 123710025162959) (lf 3449251) (lf 8855301943827497287824))) (node (node (lf 270353) (lf 69823216705591) (lf 1957999) (lf 102266795671606)) (node (lf 10805829787) (lf 99135754491495030974873608) (lf 1711436585126035516) (lf 139652607492186)) (node (lf 58827831894059) (lf 1540279456911376406) (lf 3473729) (lf 58827831894059)) (node (lf 1396149973036613654) (lf 12986944728738332016672) (lf 10200743941) (lf 1396149973036613654))) (node (node (lf 1237015) (lf 11806208975238779568176) (lf 131407411994831) (lf 117660227125306)) (node (lf 8264866511433774596240) (lf 12175328513094859710530) (lf 141303956250817) (lf 15436054630)) (node (lf 12685025453) (lf 1558297154291458122) (lf 3473751) (lf 12685025453)) (node (lf 35737953542185) (lf 1612345848116068390) (lf 10200743953) (lf 35737953542185)))) (node (node (node (lf 581639) (lf 136902151184537) (lf 62129453998121) (lf 139648178307096)) (node (lf 101715094462613) (lf 13356277955) (lf 9445818464107210014928) (lf 119860189937736)) (node (lf 56628540153895) (lf 7449731147) (lf 3211535) (lf 56628540153895)) (node (lf 62125695688745) (lf 53332690001999) (lf 3506535) (lf 62125695688745))) (node (node (lf 918828892453732484) (lf 106115557138605) (lf 1071986469458493610) (lf 100067638165556)) (node (lf 10805813403) (lf 98531217821735768159698950) (lf 140754200363192) (lf 123159664394326)) (node (lf 89464347826474012186542088) (lf 8855378520966094717072) (lf 3408183) (lf 89464347826474012186542088)) (node (lf 101716973625493) (lf 122610245099679) (lf 3391869) (lf 101716973625493))) (node (node (lf 1319057) (lf 106115691372719) (lf 62129856929839) (lf 117659958689846)) (node (lf 10671579287) (lf 128106595147973) (lf 210015244501054) (lf 131956428636256)) (node (lf 102816082649251) (lf 14899929286) (lf 3342663) (lf 102816082649251)) (node (lf 105015642742935) (lf 141302345474209) (lf 1089636) (lf 105015642742935))) (node (node (lf 47832447000599) (lf 106115691421881) (lf 9372026984762366017742) (lf 128655343566906)) (node (lf 11476983971) (lf 1053955576194228418) (lf 1157564758318907584) (lf 15704490090)) (node (lf 15906349229) (lf 14832853195) (lf 3440987) (lf 15906349229)) (node (lf 66524279021593) (lf 128108608413863) (lf 1015825) (lf 66524279021593))))) (node (node (node (node (lf 1597575) (lf 106115288719529) (lf 130857387475110) (lf 105563317338136)) (node (lf 6715326495144419672198) (lf 141300197744817) (lf 1974385) (lf 116561118134336)) (node (lf 99517145063587) (lf 14027432133) (lf 3326211) (lf 16644014200)) (node (lf 11879702699) (lf 68725987057755) (lf 3490145) (lf 11879702699))) (node (node (lf 40134926082057) (lf 1414164371881811994) (lf 136904835915945) (lf 109962437656616)) (node (lf 828750302635278472) (lf 117111478853827) (lf 991333) (lf 131954818023496)) (node (lf 100617059360931) (lf 13893198023) (lf 3490073) (lf 100617059360931)) (node (lf 91880723694654925561987088) (lf 69825364451407) (lf 3408241) (lf 91880723694654925561987088))) (node (node (lf 1302663) (lf 1564735) (lf 68726792478821) (lf 123157382692916)) (node (lf 14832378013) (lf 127008023060679) (lf 2089179) (lf 14362312790)) (node (lf 128105521160359) (lf 14765695124) (lf 3359035) (lf 128105521160359)) (node (lf 846777897163456660) (lf 9371954918371161129118) (lf 3359103) (lf 846777897163456660))) (node (node (lf 10403111059) (lf 140200551833759) (lf 69826438291535) (lf 128655075131446)) (node (lf 1318945) (lf 1044945627757707400) (lf 17249067199) (lf 15704342628)) (node (lf 3288703013) (lf 48934106505241) (lf 3539273) (lf 3288703013)) (node (lf 1515577) (lf 1153045214430625952) (lf 10200743943) (lf 1515577)))) (node (node (node (lf 873787397950718084) (lf 106115288703145) (lf 57731273498665) (lf 123155503644696)) (node (lf 31338296188951) (lf 7121298999747529801888) (lf 13577312604388730732592) (lf 12885721152)) (node (lf 810740302977712260) (lf 15906480325) (lf 3514795) (lf 810740302977712260)) (node (lf 11745452199) (lf 121510733455517) (lf 3391845) (lf 11745452199))) (node (node (lf 237585) (lf 35738222026781) (lf 1117024664621465800) (lf 123156577386536)) (node (lf 50031738740763) (lf 954875284410613892) (lf 1024053) (lf 119860995244116)) (node (lf 6715398561535624495238) (lf 16040845519) (lf 3424553) (lf 6715398561535624495238)) (node (lf 7084346957107568115856) (lf 123710025195735) (lf 3506545) (lf 7084346957107568115856))) (node (node (lf 1695903) (lf 69823350956087) (lf 68727060930605) (lf 131953475846196)) (node (lf 4228112411) (lf 7896134315035445444742) (lf 1794235) (lf 126458467762266)) (node (lf 8560118009301034123400) (lf 1761367) (lf 3375425) (lf 8560118009301034123400)) (node (lf 1396149973103861782) (lf 12986944728738600517712) (lf 3473791) (lf 1396149973103861782))) (node (node (lf 117110136316053) (lf 9371810785588751483038) (lf 132507192058031) (lf 105565599039546)) (node (lf 35736342732825) (lf 58829979623499) (lf 141304358969537) (lf 17046683748)) (node (lf 11611234469) (lf 66526426767385) (lf 3359063) (lf 11611234469)) (node (lf 31339772715033) (lf 1892455) (lf 16644104312) (lf 31339772715033)))) (node (node (node (lf 1220741) (lf 136901614280873) (lf 62129454227529) (lf 131951596797976)) (node (lf 84628054252200188107194376) (lf 9445602264933327044768) (lf 141303419314385) (lf 12885917760)) (node (lf 30239321546787) (lf 6376005711) (lf 3195149) (lf 30239321546787)) (node (lf 16040452263) (lf 1826911) (lf 3408231) (lf 16040452263))) (node (node (lf 1417373) (lf 106115557187765) (lf 1925227) (lf 131952670539816)) (node (lf 981871590655615122) (lf 56630687899719) (lf 1693419987324829752) (lf 14228095060)) (node (lf 22542605918217) (lf 62128917192777) (lf 3178801) (lf 22542605918217)) (node (lf 8855301943827363070096) (lf 140202833862871) (lf 3187075) (lf 8855301943827363070096))) (node (node (lf 401425) (lf 69823216705583) (lf 62129856929895) (lf 105565330604086)) (node (lf 10805829783) (lf 99135754527523827993837576) (lf 2089087) (lf 15033204832)) (node (lf 58827831861283) (lf 12617996333166656798742) (lf 3506497) (lf 58827831861283)) (node (lf 105015777091751) (lf 12986944727638820388896) (lf 13422362629) (lf 105015777091751))) (node (node (lf 30238247673875) (lf 11806208975238779568160) (lf 131407411994799) (lf 123157785346106)) (node (lf 8265006124671624773776) (lf 113813212455107) (lf 141303956119745) (lf 139653412798566)) (node (lf 15906250925) (lf 1558297154291458074) (lf 3490135) (lf 15906250925)) (node (lf 31339638497305) (lf 13208364209916567142438) (lf 13422362641) (lf 31339638497305)))) (node (node (node (lf 1122439) (lf 136901614182553) (lf 136905372803303) (lf 98967321215016)) (node (lf 101715631349911) (lf 13624713411) (lf 9445818464107210014896) (lf 123158724870216)) (node (lf 100616656707747) (lf 6375989319) (lf 3326223) (lf 100616656707747)) (node (lf 62126769446959) (lf 69825498701911) (lf 3539303) (lf 62126769446959))) (node (node (lf 253969) (lf 106115557138589) (lf 1941613) (lf 105565196386356)) (node (lf 10537361557) (lf 118210990497987) (lf 17181909176) (lf 14362116182)) (node (lf 89464347826477860678582280) (lf 8855446076609906966672) (lf 3424567) (lf 89464347826477860678582280)) (node (lf 103366442524836) (lf 140202699579599) (lf 3416479) (lf 103366442524836))) (node (node (lf 1450129) (lf 106115691372703) (lf 69826572574823) (lf 119858981978166)) (node (lf 12819095707) (lf 128107132035271) (lf 1720444884026638398) (lf 136354475212896)) (node (lf 129204361715875) (lf 14899929238) (lf 3375433) (lf 129204361715875)) (node (lf 104465954168998) (lf 1153045214564942032) (lf 15704342533) (lf 104465954168998))) (node (node (lf 118209782161559) (lf 141300197744829) (lf 9372026984762366017710) (lf 131953878499386)) (node (lf 93469629776035) (lf 5167996997) (lf 3162371) (lf 139653681234026)) (node (lf 8707709976289488486564) (lf 14967070923) (lf 3375457) (lf 8707709976289488486564)) (node (lf 106115288719541) (lf 130857454854342) (lf 1187964) (lf 106115288719541))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x112386c06f0691 0x16e428e470f8a3a 0x140e00080450a06 0x136a388c2c706b9) (w 0x16541f8471384aa 0x1c5e2e4853a8e2b 0xd427f85b70a29 0x13fc00047198002)) (q (w 0x1c6e22b83f289ff 0xd4282c5050a2d 0x73228ec51d0a2f 0x1f40e7471d823a) (w 0x1c862d6859a8e3f 0x66402947238a82 0x1c9e220843a8e4b 0xf2392c32d0e49))) (q (q (w 0x1ac1a34729847a 0x1cb627684be8e57 0x107c397c4f30975 0x1cce10281e28e63) (w 0x1cd610984f50979 0x15cc39bc5b50b99 0x159628785648e73 0xb1c1b0473b8a66)) (q (w 0x1cfe10484be8e7b 0x171a2a3c5130a8d 0x16ce2d987418b92 0xd823a1c2170981) (w 0x115420047458566 0x1d261db835e8e8f 0x13723a5c1ff03c1 0x13dc25d474d8736)))) (q (q (q (w 0x16f62df85bc8e9f 0x12f23a8c0fb02c1 0x1d5621387538436 0x782286c50d0a61) (w 0x171c26e4531840a 0x16cc26e47578a26 0x1d6617b82a28b67 0x7323adc73b05b5)) (q (w 0x10b43a1475d849e 0x14ec2e4854e8ebf 0x142c29f81cc8ec3 0x11941fc47638b9a) (w 0x1d9621484ba87f3 0x149a39bc73709b5 0x16fc2c745278b12 0x1d9e1d7835e8b1f))) (q (q (w 0x13623b4c213097d 0x81425f43198632 0x1db620f84ba8ed7 0x15fa3b7c19500a5) (w 0x1dce26c87718e82 0x13723bac2c707fd 0x4942004777873e 0x1dee12d81e08ef3)) (q (w 0xfca3bec2b706a1 0x1d2a3bfc45f0816 0x1d042c6478184c2 0x16d4297478389ba) (w 0x1e1623384d88a5f 0x130229ac5110a69 0xa741684787840a 0x1e2e0f384be8f13))))) (q (q (q (q (w 0x1e362ca85c90abd 0x142602285090a3d 0xc6228fc237037d 0xadc1f84317862e) (w 0x1e3e0d281408633 0x15ba3c8c1790385 0x86425f47938b92 0x1e5e2da85728f2b)) (q (w 0x13723ccc73906a1 0x1e761cf879b849e 0x1e7e289856f06a1 0x176a3d0c11503c5) (w 0x1dda2efc5df088e 0x11b41ff47a384aa 0x158e2d6856288db 0xffa3d2c24904ed))) (q (q (w 0x103c31347a7858a 0x106c31947a9881a 0x18da3d4c7a90d46 0x25a3d5c6a70836) (w 0x1eac37447ad804e 0x1ebe23784a28f57 0x1ec620e84170c61 0x1ec431384190d41)) (q (w 0xc3415747ab8f56 0x100c237812e855f 0x1ec600682cb07fe 0x77a236c2cd08d9) (w 0x4a420047b3840e 0x4940a747b588de 0x3e40ed81c2829f 0x90c01b82408f6f)))) (q (q (q (w 0xbcc17787188483 0xddc1ba80ab0162 0x13fa058c15302ae 0x145401a42438a02) (w 0x3b4126827885e7 0x16942e4871481db 0x13fe15b83370912 0x14fa280c51d0089)) (q (w 0x93c28ac1cd0e6e 0x14ec2e485208a3b 0xd2e152834a8a77 0x9240e747158706) (w 0xfca3dcc07d0e33 0xcdc24747bb88ca 0x1efe19b84888f7b 0x17fa3e0c205037d))) (q (q (w 0xe7c26c45ff8956 0x1f1623283f08f87 0x14442ac47c7856e 0x15662e982770a23) (w 0x100a3a6c24b0e99 0x4ac20347c98256 0x1f3610b84bc8f97 0x13623e7c24709b9)) (q (w 0x69424547d188b2 0x1f5603e83528fa7 0x15bc289857f07a1 0x1f407883530a27) (w 0x1f5e0d2813e8adf 0x1f662bb85890a85 0x143e3de850f0b5d 0x17343edc5b50b31)))))) (q (q (q (q (q (w 0x14fe2da853e8fbb 0xcdc1e747df8b9a 0x1f8e08e83f28fc3 0x1f96163842505d1) (w 0x166428585cd09b1 0x143e28785868a17 0xfc23a2c0750e89 0x83405347e788ae)) (q (w 0x82427e47e980fe 0x2a23f5c4bb0982 0x17242d247ed80de 0x12242e3c5c70b93) (w 0x1fc63c9857e8fdf 0xf422c3c5890b0d 0x166c1f847f38ee2 0xd442ba859b8b5a))) (q (q (w 0x13623fbc2b70feb 0x117c15b87998f32 0x1fee12584da8ff3 0x1f823fec5ad0b55) (w 0x1ff42aa47e186c6 0x1ffe39085748aab 0x15822a2c55b0a89 0x13d43b445618b6a)) (q (w 0x200e27a876c9003 0x173a402c4ef097d 0x16d4291459b8b36 0x1362403c5cd0a47) (w 0x20262bb85890ba2 0x123a2c8c5b50b21 0xa7c17e480b834a 0x146e2db851a85fb)))) (q (q (q (w 0x16de00b801b0691 0x1f323b7c0230edd 0x9240e6480d8856 0xc2c19d480f83d6) (w 0x104422184888617 0x12ea408c33708ae 0x394137481389d6 0xa2c13f81de902b)) (q (w 0xf5418a83508517 0x9c34f439d873a 0x24c04880f10c5e 0x1cde39b8598902f) (w 0xd522cdc59b09b5 0x1c4a1aac07d06ce 0xeb426e48198fde 0x9b4026826a875b))) (q (q (w 0x384072835e84d7 0x206e125865684db 0x1f4a40ec71309b6 0x16641f9481f8832) (w 0x4940ef45998b6a 0x114401d84529043 0x114e21684c088a3 0x173422f840b0b31)) (q (w 0x16562e485948b33 0x15cc1a945c98912 0x10ac25e45738b6a 0xacc19982e48b6b) (w 0x209615f835c9047 0xf42413c46509b1 0xacc1ff48298706 0xd428285389057))))) (q (q (q (q (w 0x16b42c241a7834e 0x1fbc3e145058b56 0xe941a84539866e 0x1fbe1d184dc8b57) (w 0x1682022c51b0089 0x16b42d1451b8b7e 0x7a60f4871e8b43 0x6ca2d1c5c709b5)) (q (w 0xc0c17e416d82da 0x43e00c810e85fb 0x442086c0190219 0x6c15841118032) (w 0xab600d82ac8563 0x4ca098c0230261 0x17407b41338046 0x6600c811281ef))) (q (q (w 0x22a089c05f0365 0x8c097408b8042 0x2260108088825f 0x1c92043c021010d) (w 0x17407a41b3804a 0xae00f802a81eb 0x3ca014c01f0051 0x17c0db405d80ba)) (q (w 0x6d602f81b481e7 0x6c20d7c05f035d 0x5c03941b180be 0x1ce030833c802f) (w 0xcea0dbc061067d 0x1841a0433b80c2 0x7e00f802c867b 0xb3a016c02505a1)))) (q (q (q (w 0x6c15742cf804a 0xabe01287888037 0x5b2030c0610615 0x16419c405f80be) (w 0x5b600e82bc80b3 0x1ec20d4c0570351 0x141c00042bd800e 0xd628c80348003)) (q (w 0x15da069c52b01a5 0x156c29442d18b12 0x34e2ad80d28617 0x15ea19cc5bf0a91) (w 0x16e42b4433f8b7e 0x62a680008683 0x3a01ac54d0069 0x12c00740218042))) (q (q (w 0x8e011800e8097 0x3a012c025001d 0x1240074047808e 0x141e2f6800e8093) (w 0x3a28cc5ef001d 0xc029400f8be6 0x1600280528007 0xaa003c00700a5)) (q (w 0x54014402b802a 0x5600a801e8053 0x141a00fc18700bd 0x178428c40538bba) (w 0x3e2f2800e80bf 0x4740e6876104e9 0x9ea283c24903d6 0x9d228cc0f103f2))))))) (q (q (q (q (q (q (w 0x1302294c24903d6 0x5e4086452b884a 0x1ac2a4c1c30382 0x156e20586328a9b) (w 0x185c33480f10f49 0x15a60f38219040a 0x15de0128023080d 0x7822a6c0090a99)) (q (w 0x32c1a2457b8106 0xe1c36640cb8692 0x112437345898dae 0x7ac30245ad8886) (w 0x7b430045b983f2 0x522dcc5b90c42 0xa9c172401580b6 0xb9615582e480b7))) (q (q (w 0x1b7c30c836b0d51 0x1a7c1b686088b7f 0xda41b7860e86db 0x2221b4c5bf06da) (w 0x11c1e4436d81c6 0x13c1e0436f8096 0x1341e443c1878a 0xcdc01382d8878b)) (q (w 0x178612a84dc8b7f 0x16b437c84470dd1 0x19bc3cd86548b5b 0x17b622b84388bcb) (w 0x178433487d10ccd 0x1bfc22386ee8bdf 0x13742f0881a8be7 0x92c12a86568c33)))) (q (q (q (w 0x179630c85e48d53 0x1f521e9c0f107a5 0x841b046df86ce 0xca41514725804a) (w 0x4a420343298656 0x64c0cb80fe8f13 0x199c22386628327 0x7cc0f886008f4b)) (q (w 0x18840fe860483e7 0x1f41ab41f383e6 0x1c411f81c08f63 0x92411882749037) (w 0xc9419582e8905b 0x1b241cc86d4905f 0xe7c35d48318dc6 0xe9435e48338736))) (q (q (w 0x1b2e41888330d96 0x12fa000c0010ab9 0x6942834831843a 0x1afc1cc86cc8a0f) (w 0x109425d48338dae 0x20de10684be906b 0x123241cc41f0979 0xcb4167483b833a)) (q (w 0x20fe2e584d8907b 0x174a420c255039d 0x1fc43f048438a22 0x15f40588224908b) (w 0xcdc35240b18a96 0x4743dd454b8df2 0x212603f81e0908f 0x212e1c28335079d))))) (q (q (q (q (w 0x252426c07f06bd 0x1222427c02701e2 0x5b2428c33708b2 0x1d41af416d8536) (w 0xdac1e74853872e 0x9c16d4855866e 0x1c001802290af 0x216e03e860090b3)) (q (w 0x1b9a42ec24b0d1d 0x1a4242fc6e908b2 0xc5c1e7486188be 0x4ac1668858862f) (w 0x1a64124866c90c7 0x73c42984dc90cb 0x1b6a433c53d0b96 0x193a434c6dd08b2))) (q (q (w 0xc5a435c64d08b2 0x1402f43178742 0x21b6078827680bf 0x21c6125886f8462) (w 0xfda41dc4631075 0x5b416d48738e42 0x5a0b6c02705b2 0x77a16dc0bf00ca)) (q (w 0x9c16b4875824e 0x21de055837685af 0xcdc3f080bb07a9 0xe2443b40bb86c6) (w 0xa7416e82ac90ef 0x212c075850090f3 0x92c26e487b87aa 0x21fe212877490fb)))) (q (q (q (w 0x162a440c4090981 0x92c43648838a22 0xa7c18182ac90db 0xfca443c345110b) (w 0x3c413c48898232 0x684247488b83f2 0x5b61b5816c891f 0x1302446c1f910e1)) (q (w 0x1c44344488f883e 0x118c26d48918d22 0x15ac02c425784ae 0x1f4422f86f09127) (w 0xe2c1a3489589b2 0x6c60ba81b0912f 0x15e244cc4f70e7d 0x20c244dc0950616))) (q (q (w 0xad43cc489d89ee 0x6b4250479988c2 0x22861d286be913f 0x228e1b0832b055d) (w 0x821d3c3a70f09 0x1ca23c2c005000e 0x82c0a647299036 0x6140e8414d824a)) (q (w 0x3443874185839e 0x7600e8517063e 0x172068c20503bd 0x934022431f81b6) (w 0x9ea0c2c1cf030a 0x141a11ac23501de 0x1e3416c424d8462 0x229e3ff83f4914b)))))) (q (q (q (q (q (w 0x864454c06f0381 0x176425885dc9157 0x177644182768bb3 0x2a405280d701ed) (w 0x1f9e15b87e69107 0x4ea294c1a50a51 0x87c25f413b834a 0x22be27b8768915b)) (q (w 0x1e62458c3990fc1 0x2e413a47998756 0x9643f740b984f2 0x1fbe255800e84b3) (w 0x712459c54503a1 0x101a45ac1c304fa 0x10a4261412f825e 0x109c26048b789ea))) (q (q (w 0x22ee06b808a9173 0xad61d582b506a1 0x6941d5c3370919 0x16de2db85d8917b) (w 0x4c22ecc5bd0aa1 0x109c0a648bf832a 0x23061cc8352829b 0xd4a461c3a509b9)) (q (w 0x1d43d048c5874a 0x231e1cc83508f43 0x14a464c07d0121 0xcdc40c48cb894e) (w 0x71410b810c9033 0x4340df41c58382 0x233e0618294919b 0x1362060c0c10169)))) (q (q (q (w 0x16dc01e48d1874a 0x15de2db8576807b 0x1c92012c5b70049 0x16dc01147258b6e) (w 0x12e2db804a8047 0x11a010c5b70041 0x16dc1b740478b6e 0x1262db804886df)) (q (w 0x218a42cc5b710b1 0x16dc3c248638b6e 0x16de2db87288f0b 0x1b020d1c1a30a01) (w 0x1f430947298e3a 0x1ca40e681cf023a 0x4c00883ec91a7 0x1cf407180868023))) (q (q (w 0x6b414840138e22 0x2f405a429189ea 0x2f61c084cf01aa 0x120a3fbc3670fed) (w 0x23560cc8271009e 0x235e10b82190051 0xf246cc4270e85 0x8ec01e48db82fa)) (q (w 0x237e0df88dd8472 0x70c0df80c911b5 0x78c45f81e091b7 0x1a0c423867c91c3) (w 0x110421c48e38caa 0x239e10584bc91cb 0x7fc0e048e98856 0x61c3a881be91d7))))) (q (q (q (q (w 0x30c114828f099a 0x7fc01b88eb017e 0x1bc1a3418784b6 0x29c031808a8ea3) (w 0x454201408b8152 0xad63c982b491d7 0x51e0f2814703c1 0x1c7a075c0eb07a1)) (q (w 0x7e43c748ed849e 0x34a3c7c41d004e 0x67c0d140d384a6 0x68e01387d6833f) (w 0x207a477c39b0f35 0x1732478c4590b46 0x15143ae45738ae6 0x103c08e83f30b3e))) (q (q (w 0x113417948f383d6 0x23de07c810c91eb 0x238247cc4090f0d 0xfac3de48fb8112) (w 0x15843fe814110ae 0xf542c185850a5e 0x7e407881a5066e 0xd2a1f5c41b004e)) (q (w 0x1f7426f434b80d2 0x20c43b480168837 0x23fe08f81de91fb 0x20c207dc0fb0219) (w 0x13bc25d410d89de 0x22ce459859e9203 0x70a3a3c1150e8d 0x14a210ac06f042a)))) (q (q (q (w 0x107442849038462 0x1fc10181e290a3 0xd5c39c8776920b 0x9c0fc81408e73) (w 0xe6c1c383ce8283 0x2543d0813c920f 0x17ea484c5230a5e 0x1442c45fb8bfe)) (q (w 0x1dbe2fd876e8bff 0xc00380050aed 0x1e9e3d388598bf6 0x1f9a485c46509b5) (w 0x14423f47e78822 0x7b4476447d88fa 0x17fe2fd85fe88ff 0x17fa476c08506bd))) (q (q (w 0x3840d94197832e 0x1c001800e8367 0x77a007c5fb000a 0x102c31b45ff8246) (w 0x1e12486c3f1081e 0x21ba3c2c5fb0006 0x2d2437c1ed0492 0xcac3b7490f80ce)) (q (w 0x244e09684009223 0xf7a3d9c1230f65 0x9540ea491580e6 0x245e253864883ab) (w 0x246632484ab0ca1 0x17248dc2c306b9 0x374487491d8186 0x247e0058088921f)))))))) (q (q (q (q (q (q (q (w 0xa8619382a105f5 0x1f9c17dc7ff06ad 0x16d2193c2b706ce 0xfd22dac21b09ea) (w 0x1df23ffc11d082a 0x16741688363073e 0x24863ee83f285a3 0xd8c3be44df89be)) (q (w 0x249625886b69247 0x17ec1c883930079 0x24a60318086924f 0x6cc200492b86be) (w 0x6ce2fd81e30806 0x5f60be817b038d 0x5e4496c0cd0489 0x22a40e185b7125f))) (q (q (w 0x17ec46e49318bf6 0x24ce279876491bb 0xf8c1f2830900e5 0x117c208859a926b) (w 0x1c1412786948b37 0xcac19787ca926f 0x17ec003805e9273 0x24c6037893080bf)) (q (w 0x1df249dc0c51151 0xe3401e493d8732 0x1c2a49fc5fb071e 0x10124a0c6d31186) (w 0x17ec01e42c5858a 0xae2fd802a807b 0x1a014c5fb0051 0x17ec00140078bf6)))) (q (q (q (w 0x162fd80048007 0x16da202c5fb10c5 0x17ec46f45b78bf6 0x236e2fd88da90c7) (w 0x19222fdc5fb11ad 0x237e25588d7895e 0x45e0f581170eb9 0x14024a1c25b03bd)) (q (w 0x125c1f142ef85de 0x57e0af800487c7 0x100a24bc4ab0d7d 0x1b1a41ec401107a) (w 0x41c0df4945892e 0x25260d2888a928f 0x1eee232850b0f75 0x204a490c92109b1))) (q (q (w 0xc7c1ef494b8852 0x82c260431f87ce 0x8f401e494d885a 0x9940ef423d847e) (w 0x249c1a3423f825a 0x17fe10085fe929f 0x20c09388250041 0xc1c15148258f0a)) (q (w 0x9217bc2f70662 0x254616582cd0006 0x6ba4a9c2011041 0x1276251849d02ee) (w 0x255623b84750f09 0x2542073c0e70129 0x1e140f14951800a 0x97c3b781ff04ba))))) (q (q (q (q (w 0x1ae625886b892af 0x25424acc4a70ddd 0x2546166825f04ba 0xb124adc2cb0049) (w 0xf641a242c588f2 0xd24065801692bb 0x32e25586e4802f 0x186c38185bf0dc1)) (q (w 0x8f24afc6390b7f 0x129c3764961861a 0x2596255805292c7 0x1c1a4b3c91d07c1) (w 0x245a4b4c6eb0956 0x1c1a254c9690952 0x12b4358491792c6 0x1bb24b6c4ab12d7))) (q (q (w 0x25b64b6896f924a 0x14e24b8c39f0dad 0x41c254497388b2 0x1bcc15b86a692eb) (w 0x1bcc3dd86f892ef 0xb443f349798e0a 0x1b1c37e86e10dea 0xe7c36e497b8e16)) (q (w 0x1b024bec7050d8a 0x1afa4bfc6d9073e 0x2606255897192e2 0x1c2c363839f0dc1) (w 0x261625986509307 0x12ac37449878dda 0x262e25586ee9313 0x25ee355897b0e05)))) (q (q (q (w 0x1c224a3c217128d 0x1194372470992b2 0x237c4c349598dce 0x7cc2d984b6931b) (w 0x12de10888a883e7 0x12820f9c1f312d1 0x258a140c2850502 0x258e4b485b3894a)) (q (w 0x1afc37287c70d41 0x1f1c37a498f8dce 0x1f1e35586c70dfa 0x263a4c8c98b0e15) (w 0xd724c9c7db0956 0x7fc0df499585ba 0x263a4ccc23d132f 0x25a42e687db094e))) (q (q (w 0x129e204870909ba 0x1c2c37e87bb0de9 0xa0427a84be8f77 0x47c08380fe8503) (w 0xa044bd843111be 0xcbc49c8163094e 0x132c1cb83bb0762 0xc0c18380b50702)) (q (w 0x91c15680390076 0x9c4137800d0012 0x13c2678051098e 0x2fe05f80b482c7) (w 0x266403881090079 0xc0e1a3898d0503 0x9ba253c0bf068d 0x13c02882710606)))))) (q (q (q (q (q (w 0x25b426381630556 0x64407f4163899e 0xe02181c0050ede 0xc0e18180e501be) (w 0x136c4be845f12fd 0x1f74423493989ba 0x1b9437386631216 0x110438149698c62)) (q (w 0x57407f499b8dfa 0xda40f98708933b 0x13ec13f84b704ba 0x102421184a10032) (w 0x7ce0c58199048e 0x7ce0f989750869 0x20621b4c4ab0e15 0x1b5c350842388b2))) (q (q (w 0x19e437486630dce 0x1bb2384c78307da 0x1c243c1c5ad1336 0x109c00c87331322) (w 0xebc1ad81f3083e 0xe041cb8789059e 0xc1c18180b50202 0x102415680390076)) (q (w 0x340048247054a 0x6540cc804d12da 0x7ce0b182fd098e 0x6640f982dd0f11) (w 0x10ce4ba843283e7 0x3c401389090b99 0x186c485836b03f2 0x1bd431c86970dc2)))) (q (q (q (w 0x2232384c6ab0dfa 0x25d648588199086 0x1b9c36b86310c22 0x12ac33c86e50d1e) (w 0x6f427a80870e12 0x10c400c84a100de 0x1bb200cc1010812 0x41c4c64709895e)) (q (w 0xebc1a383610032 0x264c3e340198012 0x6426e85cd0fb6 0x13412384091322) (w 0x10cc1cb818b0332 0xc1c05a83810606 0xab401680390076 0x1344b6800d0012))) (q (q (w 0x7cc0b182fd098e 0xc0e25383808033 0x266a219c4fd097d 0x1a3a253c3ed0956) (w 0x122c12e87c7834a 0x1ba431889690b5a 0x1ff425386ed12b2 0x13742e685cf0b22)) (q (w 0x10a44c88397048e 0x3fc0808963085a 0xbf40f980190606 0x58c00482a50812) (w 0x6440ca804d12da 0xbf200cc4cb098e 0x39406f83810996 0x7ce03e832681bf))))) (q (q (q (q (w 0x58c06f80190009 0x58e084817e8033 0x91200cc4cf0031 0xf82122c0390076) (w 0xa0c1f34303817a 0x19603280be8507 0x152205fc2850505 0x47438d428383fe)) (q (w 0xc465805e864f 0x109c097405f800e 0x43e087817e825f 0xcea02fc3b100bd) (w 0x1842465c2e1060e 0x1b9c37286bf03e6 0x7ce25586a10cc6 0x119437a499b9312))) (q (q (w 0xa74167499f8dfa 0x264e4c985cc859f 0x26864bd898b1272 0xd1a4d1c2cf080d) (w 0xbf44d2c38100ca 0x269e4b68051009a 0x21f206fc04f01bd 0x1b5c30888199032)) (q (w 0x19e434786ef0c62 0x205a4d5c4ab1353 0x242c0fc836b100e 0x18e4370861b0d56) (w 0x1bf434b870b0dea 0xd8403a807f1356 0x10ac20f8069055e 0x128427d83470852)))) (q (q (q (w 0x13ee1cb88cb0792 0x2632210c4211345 0x205e27988078ed6 0x9ac12384fb12c6) (w 0x269c0c5819900a2 0x25b406f84c704de 0x9403584a89347 0x201c2038347053a)) (q (w 0x20c02444a989fa 0x26b616e82a706c2 0x10c44d7c20b097d 0xf2425489ad085e) (w 0xb3a254c05109fa 0x1ac02442cf85ba 0x10bc46f82a7068e 0x1441678917080e))) (q (q (w 0x1d440358088885f 0x263448bc3470e66 0x268c25483af085e 0x9ac0cc8195134e) (w 0x25b406f801904de 0xb24012442f898e 0xd7c1ae87850106 0x12a627a873e804b)) (q (w 0xc39249a392c6 0x10ba4d6c3bb000e 0x18c02449a39346 0x26c616e82a706c2) (w 0x232c25084f512c5 0x9c402881990316 0x10bc26380df1346 0x7a43ef84e09367))))))) (q (q (q (q (q (q (w 0x1b1c37a861b08ca 0x7a637e866b0ca2 0x20c4457899111be 0xe5c1d7842112c6) (w 0x1440cc8195134e 0x26cc27c89a304e2 0x10bc26380df048e 0x109444289a48843)) (q (w 0x2382270c0df12c6 0x12c21684f980c6 0xd1c17e829f110a 0x13844b18209134a) (w 0x9744d6404b81be 0x1b5c42886e889c3 0x268e35086e70c62 0x6fc4c649ad87da))) (q (q (w 0x16443fe89ad0202 0x264426e85cd0b9e 0x91c2048425084e 0x50c0df49ad8f06) (w 0x10c44bd88df122e 0x10b427c836e9367 0x9fc4d689b3054e 0x258c10483470e7e)) (q (w 0x37c2708397054a 0x226402f436f8096 0x37c12e804b06de 0x1ac4ad83608097) (w 0x26343a883471252 0x16441f6870880bf 0x4044c884dd0b9a 0x9fc455814b1232)))) (q (q (q (w 0xd8425f89290136 0x17c21882af0436 0x1e0c12382a50812 0xd1c1cb818b032a) (w 0x26c413880510792 0x1441e48963068e 0x26e06f804b04e2 0x86c05f82e10861)) (q (w 0x258c27b8407097e 0x269c04d83af059e 0x9c446a8051032a 0x131c21784210096) (w 0x133c4b680df0032 0x12e02882688033 0x26e05181d90151 0x1a1434887e70d29))) (q (q (w 0x110c38240a38d12 0x257c35540bf8dfe 0x7663ee87c481bf 0x1b6c33083270c5d) (w 0x18aa138c6dd0db2 0xe021b7c65d0e52 0x117c33f4421921e 0x21ac329442f8cf6)) (q (w 0x13e6241885889c3 0x188a19ec33d0661 0x18e2311c67b11c6 0x1bf433586f5108e) (w 0x7fc2db81be8e13 0x6626580188e53 0x18c2029c7ef00a5 0x198c34786e91206))))) (q (q (q (q (w 0x144b247e78cf2 0x1c001c003001e 0x164408084a68fdf 0x237c2e6817f0dda) (w 0x26443b589390482 0x644123825d09fa 0xe7c0f442418316 0x237c37086c70e16)) (q (w 0x4242a6804883d3 0xa140bf808b03d2 0x134123827f0512 0x22e135818b0322) (w 0x22c418876903d1 0x10b4212824104d6 0xab417189630852 0x24fc12382a50812))) (q (q (w 0xc3443c84c706ba 0x22e00c896d0716 0x5425c809b11f5 0x26ba04dc42b0942) (w 0x3dc04d843109fa 0x13d444f409b84d6 0x237c08588b483d3 0x26c0f4843112f6)) (q (w 0x34153840712c6 0x62c465808b0016 0x1440268199032a 0xd7449f83430716) (w 0x21e44b6838f098e 0x2632045c019061a 0x9bc13580e10e66 0x1da413e810e8137)))) (q (q (q (w 0x26c0d684f5097e 0x594215841f117e 0x82c20384308137 0x13c25f848303ae) (w 0x656137826b09fa 0xa0c143827f021d 0x2354097410f8e7e 0x26840b28427021e)) (q (w 0xab4006809b032a 0xd0c1c582470812 0x25b4263835d127e 0x22c00c830d10f2) (w 0x13f43b5408b92c6 0x702087c26b0137 0x26340878213047a 0xc344b1808b0852))) (q (q (w 0x644b683430716 0x237c4bd408b898e 0x641bd808a821f 0x80c0e140198996) (w 0x59610081c28117 0x19a20cac7c30ce9 0x1e120d6c6670886 0xeec3c241e981c2)) (q (w 0x9f621482ac8483 0x9061ae824106c1 0x702142c3b10661 0x133c00c42898426) (w 0x1bcc23286f88033 0x117c22c86f08663 0x92434743318662 0x6e1c5801a871f)))))) (q (q (q (q (q (w 0x1a4a082c1050ca1 0x1a5a250c67d0496 0x19e2253c6810496 0x3544d2484790ba) (w 0x1c4a06ac38107c2 0x1bd437e866b08ca 0x22ec05248598d02 0x19aa052c0a90a9a)) (q (w 0x1c9242ec68104aa 0xd842bd878510ea 0xc62435c3bb077a 0x49c3c2441b8836) (w 0x49e0f081df0042 0x1b0c36d84a10eed 0x1a243e1868c8f0b 0x58c02348758d32))) (q (q (w 0x1c4035823d007a 0x19bc1278654808f 0xecc1d8800482c7 0xc0e2bb87890606) (w 0x47c011806302c9 0x51c10081df0286 0x51e25586628047 0x19920b2c10b037d)) (q (w 0x19fa2bbc67b0bc2 0x15dc22f86690bc2 0x19e438986628aef 0x1e2603180208cab) (w 0x122c3e3c7c70c61 0x324467489f87da 0x1a24124836e8193 0x12221b7c6750cba)))) (q (q (q (w 0x18520b4c48d02d2 0x1a5245ac6c30faa 0x1b41a3486190c2 0x1fec0ca86769177) (w 0x1f4433f419590ea 0x15de2bb84d890eb 0x19ba45fc0dd0701 0x38c45f466f849e)) (q (w 0x19ec1258690917f 0x219643286829197 0x19f2033c0670041 0x6fa2f7c5ef10ea) (w 0x122a43ac23d041e 0xcac01648cf8886 0x128423288ca91ab 0x223430a44a189ba))) (q (q (w 0x1bf436d86930c6a 0x1f7442c467d8cfa 0x218426c47098e12 0x210c3fd485990fa) (w 0x203e08e880e90c3 0x19e2465c45f0ff5 0x93433148e38956 0x262425586310d1e)) (q (w 0x243e109898c91f7 0x10841af4939900a 0x12e4106831e8843 0x1a64126866c92b7) (w 0x1a0c37b87050c76 0x13c19289a48d07 0xb41b046f780e6 0x10841de83bb1252))))) (q (q (q (q (w 0x13c190896692bf 0x1c2a17ec2fd06fe 0xebc06a43218e12 0x9543b1871286ff) (w 0x18f408e845f03de 0x193c325861f0c06 0x9140df463d895e 0x81406888af11ee)) (q (w 0x9544b4464f8076 0x188c25587638cc6 0x188e2e687090fb6 0xe5c1d984d9024e) (w 0xcc417e828501aa 0x12e44c884cb08fa 0x131c00c8409063e 0x1d4421682e105ba))) (q (q (w 0x225c03580710036 0x258c457896312da 0x9144a34285931a 0x263403588af0092) (w 0x3541d883b30006 0x22141568431060e 0x25b444b801b050a 0x243c18f400392c6)) (q (w 0xc1c1f384bf0142 0xc13e84f30072 0x258c4b688970036 0xfb444f86e88007) (w 0x17342e785910ffa 0x64c08089910bca 0x22bc181804908aa 0xe5c3c1864f00d6)))) (q (q (q (w 0x3541d883b309f2 0x77a024c8970996 0xb764ad8285825a 0xec416780491319) (w 0xab418380d506fe 0x109420f8427110a 0xa94204801b0006 0x258c4b684c70032)) (q (w 0x6e341870a8007 0x238a024c3971329 0x26aa06ac97f11f6 0x354167c4fd0f2a) (w 0x117c47940d58036 0x1c0c31c86970cd6 0x352170c6f50dda 0x6c17082cf0092))) (q (q (w 0x258c21684fd0ed6 0x1264c684c70006 0x5cc147804701e9 0x1c401e81bf02de) (w 0xc00c83470ea2 0xaac11e89630426 0x14a023c04912da 0xd0c49f81c70212)) (q (w 0x84c11e854d008e 0x25b41558963085a 0x1b5a023c98d0092 0x7cc1cf80498956) (w 0x26444bd8989128a 0x1d44265802312be 0xe41868431068e 0xa3a011c885055a))))))))) (q (q (q (q (q (q (q (q (w 0x8c4c640998132 0x25b42638019008e 0x11944bf40238006 0x188c0ca87850bca) (w 0x6fc47b80d1008f 0x132c20484b91322 0x1dac023899081ab 0x356265840901aa)) (q (w 0xd84043820510d5 0x10841de83bb005a 0x22ac1a3806b01aa 0xec01c8885048a) (w 0x9f42158801061a 0x1441e240d58852 0x8c06a898c83e7 0x258c4b684c70032))) (q (q (w 0xe7c4d440238006 0x35625586d70d7e 0x1a5c42e88f10df9 0x35437687030c72) (w 0x3563c184fd0ed6 0x1b9a167c8bf0111 0x1ba435086bf12e6 0x1b8217ec4ab0dae)) (q (w 0x1c0c33586fd0846 0x14c417e86810d56 0x1ac3a88991059e 0xbf61a384cb0f06) (w 0x268a181c8510dcd 0xdfe2e787fd0956 0x1b8419b802705a9 0x1aac38186390c36)))) (q (q (q (w 0x17bc2e6837f0ac2 0x21c1b082b31322 0xe5c27c812901a2 0x10841de83bb0e4a) (w 0x1ac265878305fa 0xa9420483470ea2 0xe4186841f084e 0x26342128885055a)) (q (w 0x644b680030046 0x1bba001c4c712c6 0x211c4b440238d72 0xbf64ce800485ab) (w 0xdfe34784470d25 0x25a21e2c237096d 0x108e331868f049e 0x19a223ec4cf0005))) (q (q (w 0x116438544f9926e 0x41431c45ef8e06 0x193e0ac80fe820b 0xcae195832f080d) (w 0x1a0e333824f0d25 0xc6235cc33109b1 0xb4436b478585a2 0x1afc35086ef131e)) (q (w 0x1a4c3cd866685a3 0x1a3c3cd866290a3 0x21443e884f890d7 0x128426c44f989ba) (w 0xe3e1c786788943 0x7021f1c3e307c1 0x32447e42018402 0x26343b587088193))))) (q (q (q (q (w 0x17343ed898f0956 0x10ac21484090942 0x126c0648991083e 0x131c279834707ce) (w 0x3261d7839712da 0x30c47e80a100b9 0x2860058347097e 0xecc00580c912da)) (q (w 0x119420d40c989e6 0x1aac37a86c7094e 0x133c064441b8dfa 0x11f4265801912c6) (w 0x13d448784be8193 0x264431185e48937 0x211c25584a68943 0x4c445f805109f6))) (q (q (w 0x34429884910932 0x2644250898d0ed6 0x10ac1cb8409098e 0x324267849b083e) (w 0x11f4006829f0996 0x3264b689630032 0x8f410982911199 0x1ae416e84f88523)) (q (w 0x126625586a08923 0x1a051c0a30d25 0xb3a003c3b10766 0xec610481e11176) (w 0x206a1d9c32f0905 0x4bc0878431041e 0x9021d8c3b30762 0x1d444c64241877a)))) (q (q (q (w 0x4bc10481e1059e 0xb3e12083b30862 0x109c087810b10e9 0x9041d8803d059e) (w 0xec6298898c859f 0x10c4097883706da 0x1ae2250c4fd0766 0x1284213897b1326)) (q (w 0xaa412082cf1322 0x340058409054e 0x1c1cb829d053e 0x2841f3400792da) (w 0x90625587e68143 0x1a5c37688f10e05 0x90437e8639094e 0x124416e85d30a22))) (q (q (w 0xe5c218898d00e2 0x266a120c9910f06 0x106c4c687510bfe 0x13dc4c88241084e) (w 0x10241d783470142 0xaa4039804d072e 0x2860038051054e 0x17c09680d11319)) (q (w 0x21a02fc04d0862 0x86c3d981ab0132 0x82c0434099809a 0x26320d5c4bf115a) (w 0x6ac27e8099047a 0xf241a3836100be 0x2c15382a90142 0x134028829d001a)))))) (q (q (q (q (q (w 0x258c00c896d000e 0x133c064847d0996 0xb6c1a34007898e 0x10ac27a88310522) (w 0xdc0e2898c80bf 0xe0405a80650182 0x4c40f280468133 0x264404c804d117e)) (q (w 0xd7415483e300be 0x2c05e829d0812 0x131c00684cf0702 0x25b420f842b053e) (w 0x26637b83e080bf 0x22fc24183b1025d 0x10c44d2804f009a 0x30401b81c48143))) (q (q (w 0x10ca032c0b500ca 0x2cc01e810b10ea 0x109c087821700ca 0xd7415480990142) (w 0x2c05e829d054e 0x131c00684cf0702 0x1c4b6805f053e 0x6423e89630996)) (q (w 0x19644078684800f 0x6633886270d46 0x1b9202fc0490dc1 0xa3a032c4ab05a2) (w 0xbea04cc2950972 0x2632050c319056e 0xc0c36b40b38432 0x1c0a05ac6310d42)))) (q (q (q (w 0x4744bc40bd9312 0x30631b86f30cd2 0xac2064c37b000d 0x111c347412f884a) (w 0x152410280468357 0x133c24d8991131a 0x21e4006835d0996 0xc34204842b04fa)) (q (w 0x1c1c583430192 0x42c0e1404792c6 0xa9c218810f042e 0xd7426584cf0006) (w 0x324186804710f2 0x1c1c5893f0686 0x1972001c4c712c6 0x11e31586c10fc6))) (q (q (w 0x24d2087c6a910c9 0xc4b641c581ae 0x79616a86ee8007 0x263427e879501a9) (w 0x131c26784cb1322 0x2634109854881ab 0xe2c1ae800d01aa 0x4bc43c82ad0686)) (q (w 0x258c212841f084e 0x1c18680c90006 0x11429b81a88007 0x1aac15b86c6800f) (w 0x356390871a8193 0x1222097c5a10b9d 0x6a637c86db0a96 0x3ea120c95703c1))))) (q (q (q (q (w 0x11a41f940fb82de 0x15ec093427d8236 0x7fc16182bf12ae 0x24603a8090824f) (w 0x15602a805704f1 0xfc2147c84310f9 0x592148c4670576 0xacc1fa42398472)) (q (w 0x30c06281c0852b 0x1a5c4658680818b 0x258425b429f8e06 0x24fa158c70d0ea2) (w 0x5f449f42bb8472 0xeec1de876e82fb 0xb3e42689051092 0x2392168c2a507d9))) (q (q (w 0x5d40a542d58a36 0x1564485417582f2 0x173429f847e85b7 0x1a3c407866285bb) (w 0x9a427442fb8c62 0x9a6027805108e2 0xc0e40787230ffd 0x3840534381856e)) (q (w 0x13424040a781b2 0x115c47243b1809e 0x12e027804a8777 0x1a4c333880f0c69) (w 0x203c31b43e38de2 0x1bcc1f3c6950cd2 0x11f62db81648837 0x18e434b83810cd5)))) (q (q (q (w 0x1bd21c0c6810d56 0x120e37284818956 0x21a248c9590ddd 0xb407084a18016) (w 0xd1424a800289f7 0x12564b6838b07be 0x14de37388471215 0x1bbc33c88070ec5)) (q (w 0x258c21584c70956 0x201c335454b8812 0x1f142cf85451082 0x12fc03a82b303ce) (w 0x1566385835f06ba 0x1b1c15b83630fe9 0x1b844cf85591306 0x1a0438586fd0d56))) (q (q (w 0x258c21484090a96 0x12562418495098e 0x76637381d90a6d 0x14de1ae82b30956) (w 0x1a840ec82b70d7d 0x10244c585370956 0x258c27a84c70852 0xd7436341d9892a)) (q (w 0x1f6c3e283190566 0x267c34b87fb0b9a 0x1a0438586fd0d56 0x131c214840903b2) (w 0x120c4b1849509ea 0x1bc10c80a483b3 0x12563b0880e814b 0x70a0ecc4cb03b1))))))) (q (q (q (q (q (q (w 0x152229bc10100d2 0x22941f8454b8f12 0x13f408587288ab3 0xd143b5838d127e) (w 0x16de1c583448af7 0xc2db857b0861 0x3422bdc4cb08a2 0x13412f86238262)) (q (w 0x224093835c8ccf 0x13f414088e10cce 0xd243b5854d071a 0x15ec4a6870d068a) (w 0x132c22880030b6e 0x25b40ec84c7040a 0x25f4060454d92c6 0xcc422b86fe8af7))) (q (q (w 0x79425582e08ccf 0x195437741e59322 0xfc439085cf0956 0xacc15f857b0cce) (w 0x6fc08480530546 0x79411e893f06fa 0x7941098321071a 0x16dc1a2834900d6)) (q (w 0x102426584510006 0x258c0ec84310a9a 0x84c40241e592da 0x79626381e4857f) (w 0xe3449f847d09f9 0xc2db8345097e 0x25b40ec84cb08a2 0x131c4b181e5042e)))) (q (q (q (w 0x1ba422f86ee83b3 0x1c0c22f870a83cb 0x7660ec898c8643 0x120a1bec0030689) (w 0x110447841d983b2 0x153620a863088fb 0x8bc0c183350a01 0xf5c12c881d045a)) (q (w 0x17344368279062e 0x3c435485530b06 0x8be10f84c08307 0x1ee218bc0d700b9) (w 0x81425e433583da 0x19563b083348af7 0x199e30382490c09 0x189a261c21f0985))) (q (q (w 0x18da338c6a70826 0x19c633884150822 0x1eca354c39f104d 0x88c08746f784ba) (w 0x88e0968404821f 0xb3a202c3631279 0x103c13e42cf8406 0x1e02b800684fb)) (q (w 0x13e202bc4d70329 0x8ec0c3419589ae 0x8ee2098326830f 0xfaa193c40d0631) (w 0x21441243eb86d6 0x60e1398182881b 0x1a0227cc21d116d 0x18424f46ff91c6))))) (q (q (q (q (w 0x130a24fc4a300c3 0x16543f144a38856 0x1b1a261c40b103e 0x1f6419a43818702) (w 0x1844331871b8faa 0xcd429d88c88e53 0x19aa29dc0f103da 0x12ac3474147828e)) (q (w 0x1d8e21484c08ec3 0xfc23d9c42d045d 0x10441d542b98572 0x16562ca87d28757) (w 0x1c2c31c88f30cd5 0x1ee637a86970dda 0x1bbc31884130845 0x130a3f3c6e50dd2))) (q (q (w 0x1bf4335863908ae 0x13ac40644c38d2e 0x1c2c4cf87b88feb 0x18541f586348f73) (w 0x203636d86f90d4a 0x1bcc319841d0d45 0x1dbc29846718ce2 0x210433746a38e66)) (q (w 0x86426041cf839e 0x106e20d867e8cdf 0xba41738307036d 0xb9e2558610836f) (w 0x19323b7c4ab0c91 0x1d8434b464d888e 0x2146215822e904b 0x1a5c31c880f0cd5)))) (q (q (q (w 0x203c317486d8d02 0x19de33b868d0cc2 0x21b443ac7df0bc9 0x17e4280487d8e16) (w 0x1eea280c5db0bd6 0x1bd431c866b023a 0x22b421884ba8bb7 0x227e28d8570912f)) (q (w 0x1e94341824f0355 0x1a842a686e48357 0x11f437e454d8f52 0x1bb438186970c72) (w 0x104c3e946838e16 0x2296173861a8f53 0x1cb2251c4f30945 0x65c1ff472d8432))) (q (q (w 0x12cc36b41978806 0x21a437144038c8e 0x10e409784da8dc7 0x21a610e852a825f) (w 0x22de34b824f0d05 0x19aa45dc85f0ddd 0x12ea45bc70b116e 0x62420048c987b6)) (q (w 0x93c335418d831a 0x1ed400248cb8d2e 0x233606280f6800b 0x186a471c2190a55) (w 0x18e435586e107d6 0x6cc41043eb8d2e 0x1ffa092c1250416 0x4740f7807d1166)))))) (q (q (q (q (q (w 0x114400141b3856e 0x23c621684ba9043 0x1afa1c0c3810de9 0x184433186790a76) (w 0x130c376453b8dae 0x85c11c48f38e06 0x1e0c47986f48473 0x23ee32a886e91e7)) (q (w 0x19a436e86c50cfe 0xc260467f8c2e 0x8640be82190e1a 0x13fa0bec75100de) (w 0x1d7c4c644ff8822 0x30c063834691fb 0xfac37640c381ee 0x1c0c33f869481ef))) (q (q (w 0x242e27588388cff 0x186c12486551291 0x19ac36386390d02 0x85c4c646558dc2) (w 0x24f63c3898c926f 0x1bec37584470e0d 0x1bf447286ec8dd7 0x1f4c34b49598e06)) (q (w 0x71a4adc7030c72 0x14ec34741c780de 0x257e1f886f48a77 0x18c43e385190d1d) (w 0x146637486d70c22 0x9d211fc205047d 0x1540cf8517045a 0x67e078860880ab)))) (q (q (q (w 0x152116c38f0cc5 0x5bc0b040558172 0x5be33b86d882c3 0x77a02ac0550e1d) (w 0xe3e09587c90972 0x135228bc4270f99 0x18a411889030bb2 0x1adc339865b0d6a)) (q (w 0x86449d80a88bb3 0x84c40d462980e2 0xf0c26383c88cb7 0xf2625586cc8787) (w 0x492053c0a71199 0x29c0544125884e 0x50c0a481df0516 0x20dc03782150982))) (q (q (w 0x1d92053c20d1156 0x112c47a40a989ea 0x1f41b288c08287 0xd7c46a83608ce7) (w 0xd2400b80630016 0x18e451835e802f 0xd1233bc1650079 0x58c26d46b58706)) (q (w 0x38c49447c9903a 0x179442981ce8f9b 0x153c3a085530a7e 0x2374155870c839f) (w 0x1c2c19084d88bcb 0xabc0278928903b 0x10ac3a142af80c6 0x12ec279805e9147))))) (q (q (q (q (w 0x23d611884d491ab 0x1a2a3d7c18d0f5d 0x1b4249dc65f049e 0x1b4636686d3088e) (w 0x19aa2f9c5f30e15 0x17343e447a58f4a 0x43c0b149618a7e 0x1fcc477410f90ca)) (q (w 0x1fce2b0885682c7 0x241ec00d1079 0x215c0b680770536 0x158404a811705b2) (w 0x9c07885230a7e 0x1de20f88d48003 0x45e26783bd0841 0x221423680050792))) (q (q (w 0x1ac03887250026 0x107c15e8347068a 0x1dc1c3888f0432 0x14ea002c38312da) (w 0x12ac30886bf06ca 0x1cc41a38069099e 0x223c10c841f0e6a 0xe0c4b68077000a)) (q (w 0x24ec16e84dc8537 0x197c35d860d0d16 0x1414d86cb0daa 0x107c39a8731070e) (w 0x1603b888f0432 0x25429f813903a5 0x153c29085cd04f2 0x1d5c1b2807d0eee)))) (q (q (q (w 0x3c412789830d8e 0x1d0447741398e16 0x45c04b86d30a42 0x11b4007836b004e) (w 0x4c3da86ab110a 0x1a403580710e4a 0x4e415e8347068a 0x1a5c335870b01e2)) (q (w 0x1dc002861b0c72 0x1cd444781e70432 0xe0c4b68731083e 0x9c03e889a800b) (w 0x1aac36380f10ce6 0x1b8434b866b0da6 0xbca007c61b0c72 0xe1c1e44077830a))) (q (q (w 0x107c4098004822f 0x4e616e879a800b 0x4e213cc2dd0f39 0x19aa14dc70b1306) (w 0x1d0c00242dd8956 0x223433c4005883e 0x107c3c3800485e7 0x1a5c14d866a877b)) (q (w 0x242429b80968537 0x9c1e885830a46 0x14de3b8879a8843 0xd4c308807d0cc5) (w 0x153e3cb853b8956 0x1b4a14dc29b0c35 0xe5235dc70b0736 0x131c3684037806e)))))))) (q (q (q (q (q (q (q (w 0xec0d746d58be6 0xc341ca41af8676 0x5f438687510677 0xe943fc47258c52) (w 0x1dc620887848eaf 0xf7c1f280c700b9 0x1e1625586d287bf 0x1fa442480d91199)) (q (w 0x38c0cb47b58432 0x11bc030419786b6 0x1272030c7af031a 0x2220c6c49f035e) (w 0x1b1a0d7c0e30e56 0x11be1e5829b8536 0x127611084f50975 0x23bc34084cf0da5))) (q (q (w 0x148429187410306 0x1aac1b58027012e 0x1a5c23780f10026 0x1439887350dc2) (w 0x17f42f885e3093a 0x18e40f3861b00d2 0x16409866b0e16 0x16002806b1319)) (q (w 0xf4a009c41f126e 0x1f941cb83330a6e 0xd2418682ad0e22 0x24dc0098029057a) (w 0xe0c38586970cd6 0x1b8423784c10c36 0xd7439082948027 0x21f443683970a82)))) (q (q (q (w 0x18e4207866b023a 0xd2418683468307 0x1ee42668182852b 0x1b8423786f50dda) (w 0x130421584fc8307 0x85c4518432857b 0x224ec98d07a7 0x3dc1b583370742)) (q (w 0x20d42a984090d56 0x1c0c27e89490976 0x93c37085f10bc6 0x1a5c30d81ed0e16) (w 0x61f78639069e 0x223c0098005068d 0x12740c18001083e 0x25b4370846f0cd6))) (q (q (w 0x1610b888e8003 0x12fa009c2b30ffd 0xde415140f7857a 0xe642b74183868a) (w 0x23141d28808857b 0x149c073893486f3 0xcd438d8543072e 0x5dc08940e780fa)) (q (w 0x5de22b87a88227 0xe86078836b07ad 0x1c440dbc82f036d 0x7021ebc2c7084a) (w 0x1ca433c41c1840a 0x1fba237c6bf0d1e 0xc34498449d84ce 0x13a229bc7510e1a))))) (q (q (q (q (w 0xf2278c4f1076e 0xd141a382ab00e2 0x1bb420c86388adf 0x199419a86128e53) (w 0x1b4a395c67b0d22 0x8f433b47a9874a 0xd12107c20f1036 0x1c0233bc30f0622)) (q (w 0xe6c366470188b2 0xd1a3d7c6ef0dae 0xf821c9c0710726 0x1fbc1dc835f01ae) (w 0xd840cb835c8f73 0x56446e8228832f 0xed40cb41598076 0x10023fcc2cb06ba))) (q (q (w 0x66a0c9c1290326 0x1fbc094815f08ee 0x31606280f48253 0x238402680e10c45) (w 0x207437a40f5840a 0xe8619b83a082bf 0x234223bc505079d 0x1264355462388be)) (q (w 0x207642284049013 0x2116027805104dd 0x1b603680cd068d 0x13f2066c7230fc5) (w 0x212626084bf0852 0x13dc382878f0d31 0x1f74468470589e6 0x17741d048658632)))) (q (q (q (w 0x21f6213822e8bbb 0x1f42442c4ed0975 0xdcc1ea488d8b8e 0x22f21b9c3a101e2) (w 0xacc181489b883a 0x67e0cf8684917b 0x1f8a0dbc1b706b9 0x1f6442047dd8fba)) (q (w 0x1f6603e81ef0faa 0x152419c83308dd 0x154c3de80ed088a 0x9242a0853f0ffa) (w 0x22c4282889a80ab 0x3c40f685dc81db 0x141628783a0888b 0x92c3a688431115))) (q (q (w 0xf8402780728a1f 0x9be40a826f0bbb 0x18c2421c4ab0c61 0x2452466c635088e) (w 0xe649a8039018e 0x1ccc1af839710d5 0x14bc3a0813f022a 0x12bc2d485a50c92)) (q (w 0x69437388bb119e 0x31e377868f0dd2 0x211c118828f04e9 0xd7c1cb84cd0cf2) (w 0x31c34781f9034a 0x7e401386e90dde 0x1d2437686110d1e 0x31e21a87ab0d42)))))) (q (q (q (q (q (w 0xb1c388832f032d 0x22843664197884a 0x860408020851f 0x4c2040c2550e3d) (w 0x7840ef836d0012 0xadc453877c865f 0xbbe17882ee86db 0x186c37083a10d55)) (q (w 0x172178c7030d2e 0x24d221ac9350072 0x1bd221ac43501b2 0x13cc218429f853e) (w 0x147622f851c8e3f 0x14723bec4f700bd 0x1fc43ea451d823a 0xb2c1ff47f187aa))) (q (q (w 0x53c0b981109143 0x65c3ba4111829a 0x65e46c898c829b 0x446213820b0221) (w 0x53e0a7828712a5 0xa1e1cb82b306b9 0x1dd6260821b09f9 0x1d0c4c648a78976)) (q (w 0x209c14387c4919f 0xd1415d81d891ab 0x16943a08895072e 0x264419888090f7e) (w 0x17c05e898d042e 0x102421680030b6e 0x131c3c18451119e 0x124215dc19712da)))) (q (q (q (w 0x233e4cf88958956 0x237642888a3002d 0x24262638197119d 0xaec48ac42b0e5d) (w 0x124448483689263 0x220a484c3ef098e 0x24c438f495380de 0x259615d84308e3f)) (q (w 0x1c941eec3dd0fd9 0x5324b3c2190ea2 0x1794454414d884a 0x25a603f80628bcb) (w 0x1e52045c06f0115 0xf24b3c01512ce 0xaa415149738c52 0x1b1c3b886aa92f7))) (q (q (w 0xa7a3b8c45f0dc2 0xa7e37a886d0fbe 0x1b1c31c87d90c35 0x1a0638586810cd6) (w 0x1c6a382c7050c39 0x93c344497f86ce 0x1a224c7c3a50cba 0x1b0433a862b049a)) (q (w 0x195a126c65d0d8e 0x16e4303862503de 0x17662ec86868b73 0xe1c15ec3650579) (w 0x182432c86850cbb 0x1a1233ac69f0d3a 0x1cfa343c7bf0fa6 0x3c430d499389de))))) (q (q (q (q (w 0x19ea4cac6e10d2e 0x199431986910a52 0x19ee465870a8a53 0x10be26c8859085d) (w 0x1b1c3abc3670ead 0x1bd436986ab0c36 0x265242cc7030e16 0xcdc45883d5070e)) (q (w 0x1aec0af48cb8732 0x1b841cc86c682bf 0x7e409d499b8da6 0x22600480888277) (w 0x2da043c009010d 0x2c05b40098012 0x20e04180528017 0x258a029c06b00a5))) (q (q (w 0xe7c39c406b92ca 0x1ce61b287f0816f 0x3a3b8c7710e15 0x7240e7400f8b72) (w 0x1b8419b8702839f 0xc8c1da835c8fe3 0x22343df407380e6 0xc8e22184590736)) (q (w 0x752446c0e312a9 0x14fc3a087130e8e 0x26922e0c5c10b76 0x1d9c1d7838b117e) (w 0x3ae1d180ea875f 0xe8e231825109b5 0xd721d6c2530759 0x109416381b707b6)))) (q (q (q (w 0xa41edc8350fca 0x82c07b47478ebe 0x7cc40a832e8417 0xe64289840483e7) (w 0x1a403183488a27 0x1d9e04a809700ea 0x144a3f2c4eb11d1 0x1e841fc4513870e)) (q (w 0x17343cb87db06ae 0x6240da4357904e 0x5fe0ad817f01fe 0x12ea0c4c82b06a1) (w 0xd4621281b589fa 0x202a1fcc90f0a55 0xc1c03947a1883a 0x22bc1a28393063e))) (q (q (w 0xc7e398874680e7 0x1ccc40ac0e10111 0x56c07f482b83be 0x16dc49384d10212) (w 0x814095882a82b7 0x1ccc070891e9057 0x91245fc20503be 0x18a43f6803d051a)) (q (w 0x22c455801502f2 0x814295887d106e 0x23a64718966848b 0x86c45c490f90fa) (w 0xb1c27b81b70052 0x94c26e41b7906a 0xc3415642538752 0xea6166835c858f))))))) (q (q (q (q (q (q (w 0x2e03380dd0015 0x2600580dd0011 0x63c07e81610a3d 0x1dec0ef80090452) (w 0x8dc0c381ff04b6 0x185422386108017 0x37646681ef00cf 0x37431c81ef0c35)) (q (w 0x1bac27a876a81bb 0x7e40fe86510d2e 0x1e0c31c861b03ee 0x192207ec0dd0f4a) (w 0x12a43c141618c9a 0x19c46681fd0dd6 0xdfc06e87a501fa 0x3f4466806703f2))) (q (q (w 0x18a4279888281bb 0x25ac07ec06f106e 0x1e940b08763002a 0x7ec0f581f50dd6) (w 0x1e0c46684ab0d1e 0x24920c3c0dd03ce 0x19443b1801501fa 0x7ac0fa86eb0f4a)) (q (w 0x1bb431c869703f6 0x3740f38783030e 0x63e27a8836830f 0x7d612e825f0fdd) (w 0x3740c3818f12c5 0x259c4b6418f8f06 0x1bac0fec4f903f7 0x1e0c0c787a503e2)))) (q (q (q (w 0x263431c818701ba 0x1a9422386a0831f 0x1acc22386b083e3 0x63e46f818e83ff) (w 0x61c06e81fd0f05 0x111c35f40dd831e 0x111c36d41878d86 0x37606e8962831f)) (q (w 0xd3c1cf818f12e1 0x63e0c786d683fb 0x108c00a80fd1319 0x13d4204842b0be6) (w 0x12fc260876309d6 0x1bac4b685ad111e 0x8a410c88de8453 0x1e8a114c4b50dd6))) (q (q (w 0x81444742378fbe 0x1b9422386f084b7 0xb24154875884bf 0x23fc04280830fde) (w 0x83c37b82070e96 0xb262578160840f 0x16b425286eb04b6 0x1fc427806689f3)) (q (w 0x774203451f80ea 0x12943b686ea83bb 0x1bac275864d8b5a 0xb22359c5ad094a) (w 0x16b420f84c10432 0x73a378c4a50dd6 0x6ac2698277099e 0x9e40c381ed01e2))))) (q (q (q (q (w 0x13e43d286f100ce 0x13d41bf86b30be6 0x1bac32684f3031e 0x9da37bc5ad094a) (w 0x23bc2e9851109a6 0x3c40f686f70da2 0x6ac0c786f100ce 0x193427a84f306fe)) (q (w 0x1e942d686b30be6 0x9de25286eb09f2 0x200400b425f84be 0x129440086ea89f3) (w 0x20da326c8df0b5a 0xd9c0c7806709e6 0x17ca359c5ad06c6 0x16b427584f303fa))) (q (q (w 0x1bc6279876a83fb 0x1bde25781610b5a 0x1b561cf83990da9 0xd5c3a5c4ab0dcd) (w 0x97c15b84c70be6 0x12bc0b082050d66 0xd5e37b818f0daa 0x7fc07e80a70029)) (q (w 0x144c07884ad00ce 0x1bdc0c783570da2 0x1acc2578161040a 0xb4c326837f0b5a) (w 0x1fd42f940fd84be 0x17343ff879b119a 0x15d43cb81610e42 0xd8c36a88c7095e)))) (q (q (q (w 0xadc326837f0b5a 0x7fe07e87a504be 0xd5e32681ab1185 0xd5c2f987f511bd) (w 0x19c1aa87970b9a 0x97c15b85ad0946 0x7fc0c780fd0f4a 0xd56255822883ff)) (q (w 0x23340d9835780ce 0x3f43d2825f03fe 0x16dc00184ba83ff 0x1e7426e818f03fa) (w 0x131c2f9896d087e 0x8a20fec64d06fe 0x9e44848067064e 0x1ffc4668931031e))) (q (q (w 0x6ac0fe85cd0fb6 0x7fc36884c70be6 0x97c15b80fd0f4a 0x263207ec64d06fe) (w 0x1d140e941fd9146 0x233406e811d0ffe 0x14fc12f80fd030e 0x17cc0d587a50fb6)) (q (w 0x16b40fe864d098e 0x3c41b587ac83ff 0x12bc0b082cf00ce 0x148c1bf834900d2) (w 0x82c06e88cd031e 0x131c4b685cd03fe 0x58632680fd030e 0x18c033836b0a3d)))))) (q (q (q (q (q (w 0x233406e816112d2 0x19341bf818f0416 0x61c13b84c705a6 0x17340ff852301fa) (w 0x7fe00185b682c3 0xc49e42298e5e 0x233c26d42b7887e 0x19340b082b70356)) (q (w 0x25b411484c70be6 0x58621f85ad04ee 0x17cc15bc4ab0845 0x23742a6864d098e) (w 0x61c0b082d30b5a 0xc9e13b896d01fa 0x21c4251c4cf0dfd 0x9c04b85230aa6))) (q (q (w 0xb3c03380f106d6 0x374034832711be 0x58446e8349119a 0x25b42f98229031e) (w 0x9dc2d6843f098e 0x61c169864d06fe 0xdac210416181fa 0xe6c1c3806701e2)) (q (w 0x15342f9818f0f6a 0x13cc46680dd002a 0x8143b588a309d6 0x19341bf82770b5a) (w 0x1b4407e818705a6 0x2c2033c2c902c2 0x8c4181853f050e 0x132437f822d101e)))) (q (q (q (w 0x17ac2fc84230be6 0xdfc12f85df088e 0x1b4407e81870c9a 0x233403387a502c2) (w 0x1d2c13b82d30a9a 0x18c3e6835c8163 0x3761a38345055e 0x25b405882770706)) (q (w 0x3f40c3806706aa 0x237c2d688a305a6 0x2c610188a880cf 0x23b2033c06712c5) (w 0xed448d40fd8772 0x19c3b281f0830f 0x80e25286eb0b5a 0x1bac114c4291279))) (q (q (w 0x19c0f885ad094a 0x97c16d874a8593 0x3c4269864d06fe 0x7b410184f3031e) (w 0x16b416487a50356 0x1294375864d06fe 0x63c4a585f2831f 0x7c42d684a50dd6)) (q (w 0x1294375835700ce 0x63e257864080cf 0xf920d5c2a50d69 0x9b406b84f10926) (w 0x9a41ae802d0942 0x13cc2648749076e 0x7c6409894b0e62 0x1cbc3a187870fcd))))) (q (q (q (q (w 0x171c46842038c92 0x1de2164c7d304bf 0x86c02e42cf884e 0x10c444b8039126a) (w 0xe627684bf110a 0x1ba202ec44302ed 0x1a842a984291206 0x11bc19a83670a7e)) (q (w 0xedc35f84c90dfe 0x22bc3478885072e 0x1dac331872d0c22 0x13b425f82170c62) (w 0x155424542db8dda 0x18c434787c71206 0x1b9406682fa864f 0x1bfc19386e90e62))) (q (q (w 0xb6c27484c908aa 0x198c45784c500ce 0x18c444284090ed6 0x1bb427684bf042e) (w 0x6cc0f886be819b 0x1cc43b286e50d42 0x198c3968611115e 0x12fc10b86310ed6)) (q (w 0xedc35f41f189da 0x14fc41a8335086a 0x240c28385530dca 0x184437f804b0462) (w 0x18c43b586630e5a 0x33427684bf042e 0x22bc34781f10dd2 0x1bb446f84c90dda)))) (q (q (q (w 0x3342598918819b 0xb6e25586fc83e3 0x12e274804b0869 0xd7c16f80e107bd) (w 0x13b41db84e906ba 0x1bf406a854086ab 0x19ac262886d023a 0x35637a86390e06)) (q (w 0x1504390823b0df9 0x12ac06a435791a6 0x12fc10b8765084a 0x22bc3b588850812) (w 0x7c406684ed0992 0x19ac124835681ab 0x1a5c37a86390e06 0x10941aa84ab098a))) (q (q (w 0x132437f80cd0eca 0x22143b5872d115e 0x13b425f821703ce 0x12ac1c0435583e2) (w 0x3321bfc3ef06af 0x25fc30d43818956 0x12c1cb84218d56 0x85c1bf84810e62)) (q (w 0xd5445780cd097e 0x13b426486ff0ed6 0x1b1c0f8872d0702 0x12ac34b437f8702) (w 0x7c445780cd06fe 0x7c43b582dc86ff 0xb76066837f09da 0x9a41af873109f5)))))))))) (q (q (q (q (w 0xedc274835d0096 0x1cb43b5835505ba 0x13b426481f1115e 0xf9406b835e8097) (w 0x11cc23884930fde 0x13141d84269876e 0xd74196803905bb 0x12c4428269076e)) (q (w 0x7143f7403989da 0xe423d84790e92 0x12c4428269076e 0x22bc4c6403989da) (w 0xf9404f83df038b 0xedc16e835d05be 0x13b40258269097e 0xd7c01c8885084a))) (q (q (w 0x6640f44039876e 0x3342648356813f 0x1dac45780d50072 0x7c427684bf042e) (w 0x9c1b380e68333 0x1a5c363866b0c36 0x1dac01c86ab0c72 0x1bfc25f821703ce)) (q (w 0x22bc23c87310992 0x6640f8872d01aa 0x33425584ed0096 0xe4443c835c8073) (w 0x25b43a8870d07b2 0x12e4c687950cde 0x22bc1af831707c1 0x4a426840cd8726)))) (q (q (w 0x31c31840d584d6 0x1ab4382863a818f 0x1d0429a84dd0072 0x31c1f6858d0b26) (w 0x1e0c0cd8101048e 0x354266815d05fa 0x109c1fd83fd01e6 0xd6c01687ef0d46)) (q (w 0x3341cb83b50772 0xc3c1a381ff00a6 0xa7401d8391060e 0x12c01c82a510f2) (w 0x63c409115e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,76775977032989541812863100),(1,129758010237125),(2,1121528813870031017),(3,277322145214811609954594832390),(4,119857237680279),(5,8634058117330259861685),(7,37222805977170030694951979110018023512),(8,1603340847951945733),(9,13208765029731633913897),(10,13423149193),(11,69521167687169557600305304),(12,767592344971126034494074978376),(13,628946083992517124700882927742),(14,1927017100693637863179502787624964),(15,131954281685163),(16,873798943896756375),(17,17047388286),(18,8191322743263917785246),(20,11275534473),(21,13423018121),(22,1035941177416278210),(26,15089778950057228369924),(27,1008927827197264045),(28,17114800353),(30,13691617436),(34,14351918195407746891782),(35,886434589258986329051547631702),(36,15033409632),(37,136904298913945),(41,959373385405841557),(42,15618121885702939664058580755374459230484395237651784514191364),(43,115460680878417993920405614),(44,12396644407632502292552),(45,7859249834636969795720),(46,111225787599529900138569769),(47,1835104),(48,633898146455076187030410559663),(49,1035946125218586774),(50,628944270603931833339567120488),(51,15704498285),(53,8855491125801930940616),(54,117110673219737),(57,42540346779387846250729027100697075864),(59,3456721686499710374985483809723621700668538884),(64,93696436884974090198638617),(65,968380584794800279),(67,819744752983539863),(68,963859941059395735),(69,959367338091905177),(72,84630378686081858195890196),(76,75264229323048209081565344),(77,76775977105064728708178101),(79,131405465510039),(80,272378244514546306769840840726),(81,886437612311621326649788203072),(82,616558824954601489610138919048),(83,75263897371723026096529561),(84,136905372541121),(88,959370087005331609),(89,16711622809),(90,7464506157789425626704522838376548),(91,38386973837479376612474902),(92,11806208975238511067165),(93,106389641527148872473321501),(94,1966192),(95,9372026982006338330733),(96,5152326321277028039691765195538526),(97,1008923427405570206),(98,8264970106869923430552),(99,349851650284448798891611529041323581022389),(100,963880279742406727),(101,15436062822),(104,1121500773102297254),(105,1072094460884192719966379917334),(110,69521352163624641044594840),(111,54503216160144017279579555511816355910),(117,106390158035981836895903769),(118,2292184661341127278006236992774185),(122,75264118597542821405933727),(123,9372067508909856194729),(125,11476992165),(126,123709488029855),(130,810740300225749029),(134,140204444229785),(135,1144019870952112191),(136,75264155491030419136331912),(137,1080994215583162542),(139,119855156830301),(146,136904701305001),(147,64987179291726390381420702),(151,4685968450062046019646),(152,1035923583082487970),(153,1035927981531652258),(156,4685896380920317272089),(157,732894659248564759864371609625),(160,732891938021772498227228344345),(161,117269973957727574904930308),(163,1490998),(166,136904701567177),(167,5213153742139295070122232398553224),(172,7010605020657361379482),(173,5152289179146213438297762298118307),(175,115461787800176899673522273),(176,9187532511425074143305),(177,2576106208444534879343928471380000),(178,846777897163530409),(180,13577312605488242360365),(182,446504633550722667253180582721071444467737),(183,767592345856569750032133455968),(186,6973698017312745242760),(187,111225344855154132972478505),(190,1121516718034165913),(191,4868362683606419900092710154174627),(193,8228234262304131678403),(194,7890624882221308542132586534797318),(195,123709488226505),(196,103371939272191993635864663),(198,42540184515161372647941853069813596328),(199,109963243397192),(201,1044962118888358051),(202,115461271264300344905031774),(203,16711999657),(207,7379562404181669642273),(209,6003873048564537768810398576066585),(211,1541621601013594069809542570573828),(212,7464521016093097188125774514569320),(213,14294949957),(214,8855491097757337100342),(215,67405731974795439086174359),(216,1080967826297438376),(217,3800421132487614603289),(218,9372067517708633899200),(219,616566683673625954576391217304),(224,1121499673590669460),(226,16711950529),(227,7859159753297432445081),(231,97024229988819077937168439),(234,11437553315291882373142),(236,1049465171914481850),(238,8781690619464139595927),(242,1144046254197366884),(249,345765104640364232370245777048112217784472),(250,113262651236535),(253,1121506270526111897),(254,16712081577),(255,1062977620265361621),(256,846777347407683732),(257,5152348604197809179717131781832756),(259,64987621986560912378994857),(261,9372067508909856186537),(263,959378883769442473),(266,959366237774971033),(273,8523364145387386757278),(276,136905372541111),(278,864793395251150911),(279,136904768299161),(282,96718677547953526690521113),(283,11474446824332170059831),(284,1121499123700572329),(285,13208377722364716572713),(286,112163139592373),(287,9408961000904961990831),(288,7600927854263769931926),(289,14351864145614343290884),(290,75264155626141707432009881),(294,569517102687011803016435998806),(297,1720444882751332383),(299,1720444884227678255),(300,1720444883153936415),(301,1121528813870047413),(303,1661898088870797399),(310,14429970591),(311,345766766195633942456483490843288097112224),(312,7261696920056801952941164018335840),(315,128658363621485),(316,4685909891719199383577),(318,13208440770560342220841),(320,64382827035356422594650261),(321,7121267470700773654676),(322,1040435979876753583),(323,14429184071),(324,1121502422705283220),(325,1157531219791372454),(327,981902375034585183),(328,13208440771110232580175),(330,14295867540),(333,76775054650749860061577340),(335,594280739175997867031117422716),(336,119860459299015),(342,112163609419970),(343,569517405213673166895515369621),(344,117110941851801),(346,15237582610421116428361),(347,579425458704555281634485575784),(348,13208364209916567281731),(349,1121528264315855017),(350,29319845736439719253172249),(351,140204444229813),(354,9408884439712907468966),(355,121509458256066),(356,2576145827362085644330046547566633),(359,1121527164602605737),(360,13134969048988400787492),(362,15385093524711979917386),(363,812120101089475198925517692953),(365,15704342629),(368,72544035543942852164706428),(370,7859249836836194402440),(371,10201571352),(375,17780270328602092265278209970992627716),(376,871582331471126761790136877148),(377,6490831625251155606321579983970329),(379,8781650092016235233475),(381,93698835389605563578744891),(385,31132533394999174846930985),(389,3547417),(396,13208364209916567281737),(399,75264155680200847087018136),(400,1144046255069847655),(401,314474553079795649985689378889),(403,31904879653170560464841916741084209207),(404,122609439637699),(405,127008559980710),(407,4665506394781947418004091710013592),(408,1080992568865448047),(410,11437373174605591011353),(412,3416379),(413,1008927827197206684),(414,4868367632043137927903439725592774),(415,3416411),(416,3219787),(421,120960573808661),(424,76775977105068579146506432),(436,17046683749),(438,31435871762646292033511462),(439,6288116494234704843226664334442552),(441,58488323967009384977272709015541391385),(444,4685968440714922221590),(446,1062977619929817301),(455,77682671429229010157494435),(457,123709353795741),(462,106398090135931332913127456),(464,106389641527147772022104089),(465,1720444884227727407),(467,1720444883556851791),(468,127008492937423),(469,111225344864159132801376304),(470,1720444882482896927),(471,8302021239699488194746),(473,9372026984762365960366),(477,13355951674954393362506),(478,1121528813870030941),(480,1144037465621479638),(481,1008928926440472734),(482,959372836052836505),(484,14630756442),(489,9372067508909856170153),(491,75264487748620720365183112),(493,9187559539625948684424),(494,636369190424459032656696516744),(497,767593555003750291345859493947),(499,767595366990482119991082410043),(501,4543754985268326459200431398363230),(508,136904701452481),(513,15033860192),(514,12618036870511374032969),(518,67103316016415650742591639),(525,767595368392479715489584840816),(528,495221959470513382346348519479),(529,579425458704555281634485403748),(535,115461271246285946663985246),(537,9372067517708096766136),(546,2292152473388247490218667104722969),(552,16108069098),(553,136902688047273),(566,1085495069049020623),(567,529896372116492793978941063256),(571,13614134027244725272656),(574,38387564218865824484016169),(575,11437553330685716389913),(577,1884262),(583,111225344855152482161369129),(584,1144042963648503908),(586,11843273601821239074857),(587,14362320982),(588,13422796872),(589,16712081601),(590,1148531167496429742),(591,633898146676441619514552549552),(592,878301993499820183),(593,1794106),(595,864793391560359999),(596,136905372475575),(603,959372836119945369),(609,4746559271241899922212095372615781),(623,38387453524891684802379814),(624,9372026982009962094644),(636,5050916747929369176024924548505752),(639,34156213174254881401921609),(640,30226023524740091458338844),(641,1582191371073917402547305542893572),(642,2292179711696774792747378056495129),(644,15089787958356128956422),(645,197370860912734),(646,3481897),(647,314466089787212432411596234777),(648,3547457),(650,4685968424769855873062),(651,1153058409308135593),(652,792354168956826382205434232892),(653,3416427),(654,38387564200831634161197097),(657,3449113),(659,3514649),(660,6490940583621908160634693090066492),(661,136904701452472),(663,3449129),(664,1121500773102297238),(666,3547433),(667,959368987560812697),(668,314470926191660845255535288393),(669,103369872876509493860171863),(671,3449143),(674,3547447),(675,3383611),(676,828761848514101396),(677,7158165462447820128407),(678,126457260343401),(679,127246157813898420060618839),(684,272378244514519280773090557960),(685,8486258940773246214184),(688,3449161),(689,3481929),(690,3514697),(692,53174170745655082536453364999493484603),(695,990909029500231852),(697,1724930340235698198),(699,115461271246282647860666462),(701,1153058409375260853),(707,3514721),(708,1008926171687845981),(711,3416421),(712,3449189),(714,108505261770028966407053353),(716,14130777979743512600614),(717,4685981958109867327550),(720,3481963),(721,202868419051582),(725,12618144953603694714950),(729,121),(730,136905372475561),(731,123709756711108),(732,864791195288797241),(734,3416445),(735,54503216160129508546214508899875733545),(736,115158744647944966993534998),(740,13245271212161739063376),(748,4868303249488360253029016283086932),(749,628944270603742656861349675102),(750,594279229125681127651328393375),(752,1720444882952609847),(754,7859218301742057169049),(758,13355951675504417628234),(759,1144046255069847659),(765,136901614280841),(767,855784546662473897),(780,14094177263506634293307),(785,14093884491596093415511),(788,9187437914944326279304),(798,4868347812307238553694265599303739),(806,128655813484653),(807,842268249215500451),(810,4543789645776554301333236618240065),(813,1121513418157105309),(814,37782510941182860571631641),(819,7084369463003761303576),(823,136904768397465),(824,1080990367829262441),(825,12618009845614806229017),(826,4543799553528477950958506963820616),(827,15906545869),(829,1144019870683201599),(830,6490950496813850379537211322261610),(831,594278926598952208128302841968),(832,5152261933886104414051654156664920),(833,76775645036632210374885438),(835,7464421968192137669240746486276137),(852,14093884488297558581335),(860,14094393464882962882654),(861,1144034160441827423),(869,1144037465285902431),(879,12617996332615961337881),(881,9372026982012914884704),(888,1121528813467394229),(895,1523770),(896,9150665994297548857451),(900,579425458483194352749970948200),(903,14462598659850004201478),(904,127008492937417),(905,1720444884026351671),(906,117107921231941),(907,3383607),(908,11437274092115052650518),(909,28413003779749664155688985),(910,11437445230550160171049),(911,636376444459082163632461275336),(912,3481959),(913,2941239),(914,9187487472134024011912),(915,13355951676603929239594),(916,92367299158121),(917,767592344675951105515920867415),(920,136905372786913),(921,1121496924677259414),(922,1121528813937238197),(923,197370860912702),(924,29319919505397766619922457),(925,2695465),(926,127008023060630),(927,140754200043703),(928,3383679),(929,136904768397481),(931,75264487748615771623170200),(933,15704498282),(934,14093884482799194873915),(935,136904768757953),(936,120960574726297),(937,1153058409375342761),(938,1153058409308233897),(939,38387564200845929892880409),(941,89766579425514300381888520),(942,11437553318590484504614),(943,136902688022697),(944,12885925952),(945,136905372541112),(946,140754200436937),(947,46527645339059495007532729227286880264),(948,140754200043701),(949,140754199961781),(950,140754200436967),(951,12080619572),(952,76775054650754254215454823),(953,194072326029406),(954,77682855977757633108770985),(955,1720444883154165822),(958,141303955857504),(959,13208440776058035019814),(960,1148524020133961878),(961,16108044397),(962,14630559834),(963,136904768413877),(964,106663500767381),(965,17181909049),(966,2941257),(967,89464679944441726964629529),(968,851281496790900884),(969,3383639),(970,140754199945369),(971,3449175),(972,4685981949864469717065),(975,1860038329056813126),(976,111225344855139287552237609),(977,14093884482798926389303),(979,8781695141206379839646),(980,981854546077409367),(981,131954818482281),(983,1144037465284968543),(984,103366625961301252495564825),(985,136902687924377),(986,616561847342982539574571638920),(987,6752323574330410852500),(988,8302025743298780053678),(989,76775423657651539660226598),(990,111225344855152483302449200),(991,111225344864161882050404425),(992,1121499673590669476),(993,1720444884026662999),(994,13208440772759567261766),(996,14094177265709348806766),(997,1071983718196240547),(999,210019539738718),(1000,1720444884228071518),(1001,111225344864161882050142249),(1002,12617996333166656675865),(1003,732894659248564768110910160904),(1004,314465182982266336189729808409),(1005,3449191),(1006,14130701413602044600361),(1008,106389641527148872808980553),(1009,13208364209916567019561),(1010,1148554810351870121),(1012,9187446923243293974664),(1013,9372067517708633899191),(1014,7859141737248246145160),(1015,13825851550),(1016,1080987064193392713),(1017,1042376948396587456903413833753),(1019,33249297426092078395891737),(1020,1044962122244219075),(1021,1720444884026400827),(1022,3481969),(1024,136905372475573),(1025,136905372786881),(1026,140204444229816),(1027,17181909175),(1028,1638472),(1029,111225344855152482161532969),(1030,39881586512052320767615124269418922049),(1031,11437445232199628939305),(1032,111225787599529900138831945),(1033,140204444623080),(1034,963875334557728919),(1035,136905372737719),(1036,314474552489441271388800622617),(1037,959372835851509917),(1038,279805582297442758076719095881),(1039,111225344864161881848815657),(1040,1080992569067528389),(1041,905331286368460871),(1042,1572928),(1043,1720444883825385566),(1044,12987503176741796118560),(1045,75264155630643657657573528),(1046,96718677547955176495046704),(1047,1044957722989633672),(1048,140754200043673),(1049,4543799557759718337640602071236696),(1050,140754200355017),(1051,140754199961753),(1052,1153058409979633848),(1053,111225861386504544165683241),(1054,8560329699376321839267),(1055,228706942304350),(1056,11437553315291949621270),(1057,11275313192),(1058,1144028117692047546),(1059,864793391560163391),(1060,9372067508910460240056),(1061,106389051217826065685258313),(1062,122060220588185),(1064,136905372278937),(1065,14429184023),(1066,106389641527148872808865817),(1067,812120101089506725772176728089),(1068,628946083992634233685565177980),(1069,6198790603742216781847),(1070,837769594772881471),(1071,1080992561953103972),(1072,1445725306756800571),(1073,918837140670292132),(1074,38387453524891684601258057),(1075,15348659413069381173303),(1076,1121523314298724505),(1077,14094177263506634342494),(1078,93698835407627663031894119),(1079,96718677692073663307112473),(1080,792320013149539043741067051033),(1081,15680227915793647058982),(1082,11474739607242592477278),(1083,12765583799854018551837),(1084,128106796474565),(1085,2157826314143824837549357088167646152077864753058023522308),(1086,136904701190297),(1087,1121527164602867913),(1088,16711614569),(1091,120960574906568),(1092,13208364209916566904867),(1093,96717644530288697490612249),(1094,1076489519061786775),(1095,136905372786872),(1096,8191259697812104462400),(1097,14315105791298295660616),(1098,1144042963648618607),(1100,136904298733751),(1101,111225344864155832655814697),(1102,136904298733721),(1103,2974039),(1104,1071984270166909123),(1105,136905372377257),(1106,1245208),(1107,9372067517708633899177),(1108,959370087072440473),(1109,1121513417821560985),(1110,140754199847065),(1111,136904298733749),(1112,106389641527147773230243913),(1113,1616823056242884630),(1114,846821716927538632809194913847),(1115,76775645036632211314770044),(1117,1144046262451822692),(1118,60147859883905496495087657),(1119,75263528355776758612803736),(1120,12618009845614873600022),(1121,1720444882751512638),(1122,12618144953603694714902),(1124,1121523865665396945),(1125,58490575549702434818074916162424725577),(1127,1144042963648634991),(1128,1720444884026613847),(1129,767592345487454656394670039081),(1130,115465624610297608277917799),(1131,12080619620),(1132,136904701288617),(1133,1067465274222354596),(1135,1474685),(1136,8486331036854419472534),(1137,1121523314298626201),(1138,13355951676603929239626),(1139,1153058409375260841),(1140,9187518997331415728281),(1141,127558852591655),(1144,140754200109225),(1145,72544183289037726179197052),(1146,14020088505352482988091),(1147,94569275646117),(1148,136901480063081),(1149,37782510923156367031590937),(1150,16711753897),(1151,855785096552456355),(1152,140204444549313),(1153,96718677764131257345040425),(1154,968374537346662553),(1155,106390158162085375443140688),(1157,1148554810352263352),(1158,108207716049329909171789894),(1159,1121523315103932569),(1160,1004412131129745566),(1161,1071984270166646959),(1162,136905372737705),(1163,616560638380364012390152716446),(1164,1474612),(1165,122060220784841),(1166,864779649745617045),(1167,963877533245440151),(1168,4685968447862754492454),(1169,12618036870511575359561),(1171,123709890928812),(1172,819742003801809045),(1173,8191322742713088147605),(1174,995401083450245292),(1175,995401083450245285),(1176,1121524965176991913),(1177,136905372737737),(1179,16711622825),(1180,17114800321),(1181,8043645207329901330495),(1182,16712007863),(1183,121510733455532),(1184,14094456506474539180094),(1185,869297544769233062),(1186,1753174),(1187,1121499673456353443),(1188,96718234970215894479085593),(1189,140204444623049),(1190,136902688039081),(1191,123709353722004),(1192,8523364145388058042551),(1193,554661519984123328310537298056),(1195,927847638929694901),(1196,13356523701927467139146),(1197,911196411547523157295207645288),(1198,1157548814259364036),(1199,13208904652867437920326),(1200,11474739607242592477294),(1201,248),(1203,9187437925391297478809),(1206,212),(1207,1736828),(1208,1008923972798808159),(1209,75263491502819907724320904),(1210,21104029999236297767038504382274805785),(1211,8855473093253559672903),(1212,628946084140262173389234094118),(1213,959379434129375427),(1214,9372026976514685665375),(1216,1008923972799012959),(1217,1144037465016729695),(1218,12080611429),(1219,1474684),(1220,16107151472),(1221,17046683773),(1222,180),(1223,64684615718831922860482623),(1224,2080894),(1225,140204444229815),(1226,1008911879848820769),(1227,869298094457921700),(1228,918840439138066596),(1229,1008926177660731487),(1231,1053968765165731951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1849376,get4 s1849376 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1849376 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff4029815902b5 0x33649380390596 0x20940f689611081 0x3560a389910662) (w 0x1214089801f0879 0x1bfc099814b01aa 0xb411c810b001a 0x9b40668431114a)) (q (w 0xac495804f009a 0x249c01c84b9115e 0xe4c1af800900ea 0x362db83910542) (w 0x5d4091811f0049 0x98c0ad401f82ca 0xff43f780cd00a6 0x7c21883a90596))) (q (q (w 0x249c004800d01fa 0xd242db834506be 0xe425c80c712ba 0x361c9804b0056) (w 0x143435581a30c71 0x74c2e0854111ea 0x209405e88a5028e 0x4540bf843f1322)) (q (w 0x1bfc087815b09a2 0x14c495826d02b2 0x241a481bb037a 0x249c1af82ad00ea) (w 0xe0c1c583d90722 0xe4c457804b0072 0x1eac26081e70f0e 0x1ee2004c7f90e86)))) (q (q (q (w 0x6f402983070326 0x241a28347055a 0x3426087f9059a 0x73c2cd85288013) (w 0x209440480bd0462 0x1bfc087801b053e 0x12ac45b401b828e 0x1d0c45781b90406)) (q (w 0x6c26680390f0e 0x13043a181e70012 0xe4159800d0f0e 0xaa40414009915e) (w 0x52c0858107007a 0x3609185ff0316 0x4b4142809f080d 0x8143c3800d0862))) (q (q (w 0x25743f783471252 0xd841da83b907b2 0x12c015800906ba 0xab41a440098726) (w 0xee4006c9290942 0x56a00dc35d06c2 0xd2402981bd0c9e 0x6c43c82cb07fa)) (q (w 0x85c1c889270862 0x12ec25f80730ed6 0x2602580390012 0x1c8c38e401f931a) (w 0x13e19b8738805b 0x241a039c5990c45 0xc8437a40c7866e 0x3560ff84c0819b))))) (q (q (q (q (w 0x1bf2073c3691175 0x3ce37a870308ae 0x109407984570195 0x2f421280f30e96) (w 0x41e22b874a81fb 0x3cc08380cb01e5 0x18a44a940f3817a 0x544b681078432)) (q (w 0xb9c28284988227 0x45c3b081a50226 0xe1400e80de8227 0x25241e681030712) (w 0xfac30d878f05e2 0x14bc2b085870a22 0x16a42d785b1020e 0x12c419b87a10d6e))) (q (q (w 0x1b4c37686ab0d2e 0x5408985e30bfa 0x210c31c401d8f06 0x17c00ec01d01bf) (w 0x3f4213840908ba 0x3f605e898d01e6 0x3f4081c74b0df9 0x47e16d88ba81fb)) (q (w 0x12ac45d41238072 0x17bc07e80390253 0x3f607e80390246 0x3f409482bf11bd) (w 0x12cc15f86508247 0x2ec43d41298dda 0x17ba05dc36b0732 0x3f607e81231272)))) (q (q (q (w 0x40a091c3671189 0x131c08f40fd81fa 0x12ac2f7411f81fa 0x3f426388bb023e) (w 0x47e3fe87a081fb 0x22ea099c3670fb1 0x566270814b8966 0x116437e84ab10bd)) (q (w 0x68422787bc82b7 0x56c05e415d883a 0xb6439d87d682b7 0x52e0a5865282cb) (w 0xd22073c15b01cd 0x228443f8347058e 0x5d607980fd08aa 0x69420e80550395))) (q (q (w 0x182430286010cce 0x17d430385d50bce 0x252437040558c1e 0x72c29f8553105a) (w 0x14120bfc1a50492 0x198432c8387083a 0x5fc335865f035a 0x924222417f834a)) (q (w 0x18bc3108231070e 0x5fc31c862d0c4e 0x110c20e811282ff 0x1a5c34686850c4a) (w 0x484110805502fe 0x1d40ed81750f12 0x40c22d845d03ce 0xe426380b3017a)))))) (q (q (q (q (q (w 0x1bfc200811510fe 0x3f422a88a10992 0xd7a02ac0e701e6 0x12ec073805509ca) (w 0x3f4260896d01fa 0x1b6c1d0861480ab 0x2642059c6930d4a 0x154081c4bb09de)) (q (w 0x40a02ac15b01fa 0x1302081c15b01fa 0x56c0114113843a 0x1b2436587388047) (w 0x3c4167866d0576 0x3cc22a887d0c3a 0x2f419b81030d32 0x56c35686e300aa))) (q (q (w 0x1ff405f87bc82eb 0x1f404a85250e16 0x1b241b180f1004e 0x694371805502b6) (w 0x2fe0f580bd083a 0x2fc30e81070295 0x8c08186990cda 0x1ab40ba863b002a)) (q (w 0x834260402382b6 0xacc08a8164817f 0x56427e857a8297 0x8e08180fd0046) (w 0x10741ff814b0801 0xe8403487148297 0x15942c3809710ae 0x3c41b583370a4e)))) (q (q (q (w 0x5660fc8027083a 0x115401381f90295 0xdac19b80f301fa 0xe640c4414b817a) (w 0x160c3cb84c70c5a 0x18ac316839907aa 0x131c02a80f10296 0x115407e80f3059e)) (q (w 0x52e1b580bd066e 0x8c263801d1319 0x189420e869308ba 0x161200ec0bd0206) (w 0xd8c4658443023e 0x1804305860d0c36 0xcdc00e814b0c2a 0xb3c2638055017a))) (q (q (w 0x3f40798023017e 0x7602f810308aa 0x8d411980cf05dd 0x13541bb83751116) (w 0x162c2de833f0a22 0x110c1c383d10b02 0x3c40d281f90732 0x1a74355845d06ca)) (q (w 0x17dc304869b0c4e 0x1a9434285e90bae 0x2fc167801d0d3e 0x3cc05e80fd08aa) (w 0x8c263810300aa 0x259c2578644803b 0xd8c46540cf90fa 0x1f40f68076823f))))) (q (q (q (q (w 0x47c2a7858280ef 0x19d402483630732 0x40c011801d098e 0x8c26383c9017a) (w 0x186c4ca804e823f 0x1b84355866b1336 0x131c00e8055023e 0x7605e81030046)) (q (w 0x22c42c187970311 0x13e1b18399070e 0x13c06784ad0d5d 0x8c26380fd003a) (w 0x8e22a80bd01e6 0x12bc43e89670c81 0x74079802312da 0x12bc33786468047))) (q (q (w 0x8e07e801d0046 0x8c027c66f130d 0x1544a280fd003a 0x9ec0b582d0803b) (w 0x1514288807705d6 0xe241c283330b1e 0x1ce40d285710af2 0x18e43948673057a)) (q (w 0x1d7c2fd861b132a 0x178c370865111c6 0x79c37685fd0be2 0x19ac25986970a56) (w 0x1e0c41a84ef0dda 0x1c2c07e80f3003a 0x1544cd86d302b6 0x8e05e86fd08b6)))) (q (q (q (w 0x261a03bc4c70e15 0x8c29580cf840a 0x74079815b00ee 0x8429888de8047) (w 0x244c3d382c10256 0x3f401183ff0802 0x86079801d08aa 0x1fbc16281d70a55)) (q (w 0x3f4010826504ce 0x3cc1a8801d01e6 0x3ca010c273003a 0x1de139801d06a2) (w 0x198a08fc0490045 0x12ac3668611057a 0x131c011811f022e 0x237a010c02100ee))) (q (q (w 0x8c00e80f311c6 0x13bc3b040218042 0x3cc0ad88351316 0x760118021003a) (w 0x743638055092e 0xe4073401d80aa 0x5642d7401d803a 0x1ec03c85028043)) (q (w 0x15612f848c8047 0x3203bc10901fd 0x361ae836101c6 0xa5203cc80309f1) (w 0x25203dc0e31252 0x130204ac0f103f2 0x27403140e78862 0x3ce0ac8532813b))))))) (q (q (q (q (q (q (w 0xb9208bc0890a95 0x263c49d411f8612 0x19a419a86c48297 0x20d20adc6170d2a) (w 0x12ac35d416589ee 0x1e120b5c05f0f5e 0x5d64a2828f074a 0x9f423482510e6d)) (q (w 0x13640a584da82ff 0x62e15380828313 0x5f41a4806d0675 0x87c03788a90ea2) (w 0x64e265893080db 0x666385899f12bd 0x66e36985ab0d8d 0x101c1ae888d06c1))) (q (q (w 0x12ac2fe41ad8596 0x104021802f0a02 0xbe0188033007e 0x30a018c4f51071) (w 0xce42687e901b6 0x1bc10a810b129d 0x24643af8808807f 0x186c15e86c68083)) (q (w 0x1b8436986970cd6 0x30e3d486c68087 0x36e2f884ab0bd5 0x6da085c8b307e9) (w 0x15ba0dbc42510d2 0x20540ef41bb924e 0x105418c41bd83c6 0x74e0f788428397)))) (q (q (q (w 0x267c30d807d0141 0x28637a86c70d56 0xd20bdc17b11b5 0xbc2844035805e) (w 0x36c02241d781b6 0xbc3874045805e 0x36c12141db81b6 0xbc06d818483d3)) (q (w 0x1e06d8006830b 0x50a0d3c02f034d 0x36c1774143805e 0xbc05d41ed805e) (w 0xbc01140bb81b6 0x142c4af402381b6 0x1bd406180cd0192 0x18043ab8626805f))) (q (q (w 0x18ac31686330c6e 0x1e0b3800681b7 0x190c32081b30c05 0x7c612384de82cf) (w 0x2152101c72b0d81 0x1b5a10ac45f0ee6 0x7c2110c68f04f2 0x78e0f181e1022a)) (q (w 0x7c600e87010df5 0x55e0aa81570045 0x3240e5878d05ad 0x12720e5c6ab0d8e) (w 0xc4c16c423384ca 0x48441e42358636 0x8e640980008243 0x86410980bd0e62))))) (q (q (q (q (w 0x23643c384c10e52 0x16cc383898d0812 0x2f445186388487 0x2634376840b081e) (w 0x12ec279823884a3 0x90c12886f48473 0x1b72121c5b30e0e 0x94634f862f083a)) (q (w 0x97e342841d0d29 0x184c367865d0cc9 0x1a6c20e86c484cb 0x258c47c898c84cf) (w 0x264426386cc84d3 0x1b5c3478221057a 0x133c47a867884d7 0xef434784cb02c2))) (q (q (w 0x1b343d7816282c3 0x3c4350836b02c2 0x79c12788670b7a 0x1afc25d84eb0dde) (w 0x1cc434786d704d6 0x84c10c8611077a 0x128c1e341618956 0xe5c071882f1032)) (q (w 0x1bbc0b087110e7a 0x9ac35f84bb09d6 0x198c1de87310dae 0x84c34785fb0c62) (w 0x58625582190c22 0x233c2a984cd05e5 0x93c3ae85150a7e 0x24cc4a586d70dde)))) (q (q (q (w 0x584372854d023a 0x18c413486630812 0x1844109868f03ce 0x26344b188810432) (w 0x133c14741638956 0x1734481886b0dfe 0x1bbc23f853f0aa6 0x12ac374868f0cc6)) (q (w 0x1624135426d928a 0x251413684c70072 0x1eac20986e50e8e 0x86430881630dd2) (w 0x263431888810426 0x12ac134866312c6 0x13f4263858882c7 0x1d0c0b1426984d6))) (q (q (w 0x10241218963131a 0x18dc20786f28487 0x9e420c855a84f3 0x97e12f862484f3) (w 0x9ee19b84770f7d 0x20ca13ec4d91321 0x9b4318429f8956 0x8e2136c4ab0c22)) (q (w 0x84c46c878702c2 0x50c1f642a18432 0x7440c282a5026e 0xc2c2a282eb012a) (w 0x15e419983130b1e 0x19cc1c487390ae2 0x10c4cd899506ca 0x1b4c2f182430dc2)))))) (q (q (q (q (q (w 0x186c335807d0d2e 0x264406181388087 0x1a5c31c80430072 0x2514376861b0cd6) (w 0x9b401c82688087 0x12ac3318611128a 0x202c2698518826f 0x56419b85af0aae)) (q (w 0x7c35081398dae 0x18c434781370e8e 0x2f44b684ab0c22 0x202c1f4878e830b) (w 0x1fc40ac85af0a66 0x4e20acc96d0dc2 0x18c4308896d003e 0x4e625586a10d1e))) (q (q (w 0x198c35089710265 0x1a02099c6110c62 0x186c355898306ce 0x251437f81330956) (w 0xec01b41339322 0x9a61df891a806f 0xdca15ec45f0591 0x6040d342c1866e)) (q (w 0x22fc07081168303 0xb411d411781a2 0x45e08b8732805b 0x69e1cb835d12f9) (w 0x130415582e312e5 0x16543f142ab8432 0xb1605e84830f06 0x1b9c03583230d99)))) (q (q (q (w 0x162410a406b8d42 0xb1e25586d70f5e 0xd14034809100c5 0x21e40064091868e) (w 0x3d448f42cd861a 0x17241f940f580a6 0x266c3fb40fd81fa 0x186c37a86ab0d8e)) (q (w 0x1f6c3a088d485a3 0xeaa16dc5a90b4a 0x1ff43bf81690302 0x1d3436941698fb6) (w 0x1bf426684cb0dfe 0x1484390874111aa 0x7e43b382430a4a 0x1a5c4ca802706d6))) (q (q (w 0x25b430d86ab0dc2 0xd8407289108303 0x3961af87330a62 0x21c437384cd0dfd) (w 0x1c843a0855311aa 0x25429285210a46 0x1a3c013836b03f2 0x12ac30886a10dae)) (q (w 0x544c880330302 0x228c275848301be 0x90c20f86f11002 0x39403a876b0f0e) (w 0x1aa019c96d131a 0x90c4c882c70996 0x1ae25586d70d42 0x1e0c068811501f9))))) (q (q (q (q (w 0x120c03584c509ce 0x1b5c19b898d0486 0x3f625586a1017a 0xb640c0c2870fa1) (w 0x16a42d285610e82 0x9dc373801d0f7e 0xbfc2804287866e 0x21dc41d815d04b2)) (q (w 0x1ff43a0823510ae 0x16142bf8561067e 0x1ebc48385830b02 0x133426586ff0d9a) (w 0x9c4c98991050e 0x3f409280df0272 0x1a8436b836b066e 0x1e1c12184ab0c22))) (q (q (w 0x2f4072807f0ed6 0x26344b680330012 0xa6442582f482bb 0x4ac2b1854b0b0a) (w 0xd042ae80d102da 0xc740ed81d7048e 0x9f412b825909ba 0x2f44c682050486)) (q (w 0x264406f83ef06d6 0x215c0d5885482db 0x17342e885610b0e 0x1bfc36986bb02da) (w 0xd3c21b84cd0996 0x264c370836b0fe2 0x49406f81590d2e 0x1fc30d86ed017a)))) (q (q (q (w 0x25b4121898d01ca 0x1d040c085be82db 0x1efc2d485a50ac2 0x5b43c1801d0dfa) (w 0x56434b89931322 0x2f4121812501be 0x186c370836b0dda 0x1fe4c680e500fe)) (q (w 0x251c159897b00a5 0x91c13f859b0402 0x264427e820f040e 0x5b64b6876b05da) (w 0x139c47f85ff0049 0x120c218816d09ca 0x240ae86ab00fe 0x3940428033017a))) (q (q (w 0x263410287870ed6 0x241c0af400992da 0x157c2b187410b0a 0xd72012c36b10ae) (w 0x25b41b0800d00f6 0x21b4255822c8067 0x264415b867a80f7 0x73403d84c9099a)) (q (w 0x4741fa859f0a8a 0x37c0a382430906 0x1fe20f82a080f7 0xacc03d815d911e) (w 0x242dc898d0066 0x26320b6c1fd0936 0x5b4428818192ce 0x6044b6416d92da)))))))) (q (q (q (q (q (q (q (w 0x75e036898c839b 0x25b402581cd839a 0xd1c166834883b7 0xe3435d420192da) (w 0x17c035820f042a 0x264402080f7114a 0x5b400f80bd0372 0xd141c182170906)) (q (w 0xcc3a18201055e 0x76c004898d11b2 0x23d4347406b92da 0x16f42c382f10956) (w 0x1bfc1f885970b3a 0x132415f8783003a 0xd141c1806b098a 0x120c1598201055e))) (q (q (w 0x23643a18033003e 0x244b68243131a 0x1ea035c1db02da 0x10c426081e70426) (w 0xcc159816d00d6 0x1a5a0dcc00903b6 0x1aac376861b02b2 0x37c05e813902b3)) (q (w 0x1ac0ed82430426 0x8064b6816d003e 0x37c05e818502b1 0x76c0048243057e) (w 0x6e40b6801f00d6 0x5664b68201097e 0x2f43f883370091 0x178442988408373)))) (q (q (q (w 0x1e0c00e84888403 0x16a410086ff099a 0x157c2b087410e2e 0x7bc013836b05b2) (w 0x2f412181b90403 0x51c452880900be 0xacc0ac899101be 0x244b68033003e)) (q (w 0x263403581db02da 0x1b3426581028013 0x160c2e689070f86 0xcdc1b3853b0f2e) (w 0x251402f89710d42 0x126c25580bd114a 0x884452406b8012 0x1ae03584ab0207))) (q (q (w 0x243638009092d 0x284447801c82b3 0x1e8c26c86ff099a 0x1f5410987970b9a) (w 0x2634035861b0536 0x135c004824306c6 0x2860ac839f0796 0x5641e5806b0d55)) (q (w 0x233a050c1470142 0x56626b801d0e62 0x14fc04089310b71 0x22bc0ac87c90b9a) (w 0x1ac370416d8dfe 0x133c4c6816d00d7 0x22940a380a10996 0x51c050806a82db))))) (q (q (q (q (w 0x11bc1b386a080d7 0x1a2a050c8af051e 0x1e5c23f86850246 0x2502091c07d0a7e) (w 0x133408780a10956 0x48c2e6818902b2 0x244c6806b115e 0x5b4452814709ae)) (q (w 0x20629f808080d7 0x1ae004806b1289 0x25b44c6803f12cd 0x1b44b340a180d6) (w 0x1ac0e6896c82b3 0x132c38f406b8142 0xfc3fb82e68143 0x120c404802f02ea))) (q (q (w 0x90c4b689450862 0x2f4241845f09ae 0x2437884bf0142 0x5b6035898d040a) (w 0x173408a87cf01a1 0x248c1b1879706da 0x17c241839f1012 0x24121816d128a)) (q (w 0x26343c3806b131a 0x24f4035416d80d6 0x404047813c839b 0x16144cc835307aa) (w 0x158c27e87930a6a 0x215c25f855f0ace 0xff415182a50552 0x9c02988bf022a)))) (q (q (q (w 0x25b441588a50a92 0x37c102824305da 0xd8c12d81b9024a 0x1fb2047c94500be) (w 0x20dc0588107051a 0x25b402f839f011e 0x23e4a2820509ae 0x7820dcc3dd0ea1)) (q (w 0x36648e80d901ae 0x12ac36682c90d1d 0x133400e86830f06 0x90c123826f099e) (w 0x37c05e894509ae 0xaa41a1812d04b6 0xbb445f83fd0546 0x20ac2a480d900a6))) (q (q (w 0x23c44c84bf0372 0x49400a81cd1012 0x8144b6800902da 0x17720edc06b131a) (w 0x76c0f0891f035e 0xa8c1a182a901b2 0x152402988bf07fa 0x226425f81b91056)) (q (w 0xbb44b68809011e 0x263412d82050012 0x7340358125002a 0xa943f9406b82da) (w 0x1a1c2a582a30b52 0x4ac1fe833706c6 0x202406f8783114a 0x10c402f8945017a)))))) (q (q (q (q (q (w 0x54083824305da 0xafc01c800912da 0x1314275801d0f0e 0x1dac27381e101a2) (w 0x23e102806b1322 0x29c16880fd1149 0x138c00e808f059e 0x25b43c3876b09d6)) (q (w 0xe426380090486 0x23e0358991098a 0x2514404878309fd 0x7433f848300be) (w 0x25b40ac88a311b2 0xd8c14f800e814f 0x29c02f89451012 0x25b415f808f02b2))) (q (q (w 0x131401c84c70012 0x2603589910992 0x1a6c34f88fb0d09 0x2632007c6590c12) (w 0x40c4c840098012 0x12ac09b89331296 0x22da035c945028e 0x2f402184c70996)) (q (w 0x1e1c3af806b0472 0x17ec10c81e70976 0x244c684c10426 0x24a41bd83468087) (w 0x139407188c9078e 0xd841ae82e9105e 0x10c0a6807b0566 0x79c10c85fb0426)))) (q (q (q (w 0x1d7c25d87870982 0x10e004896d131a 0x1fec08088630dfd 0x1c8429a85cf0276) (w 0x1ee22f83f30b3e 0xebc268817b0879 0x34404f82630322 0x1fbc01d807b022a)) (q (w 0x212404281bb030e 0x14740a3820501ca 0xbb44c8882503f2 0x26343af80df0486) (w 0x25b405e84250906 0x23e00480430852 0x8cc272840d01a1 0xc9a04fc76b01ca))) (q (q (w 0x29e0a388f30956 0x743c186ff013e 0x90c26284c904d2 0x2f4212898d0ebe) (w 0x27e00480430852 0x229410c85e50a6d 0x244c6809f011e 0x1e444a7408f92da)) (q (w 0x1e54037821909fa 0x45a04fc96d1156 0x6ec01d807b022a 0x14740a382051092) (w 0x209404f88a503f2 0x1d7c06f82431322 0x2f42128483131a 0x24021842912da))))) (q (q (q (q (w 0x12ac4ad403b811e 0x1f6c28885a90a32 0x3fc08a83f30b3e 0x4240df822b02e2) (w 0xd141a382a700a6 0x26343af8243006e 0xe426384250906 0xec2628783003a)) (q (w 0x25b400480430852 0x34403588f280f7 0x15bc49681bf11ee 0x1d7c25f84e700f6) (w 0x10a4212896d131a 0x131404780090086 0x2f2035c03b0992 0x24b203dc783014e))) (q (q (w 0x1ac3a888ab006e 0x7437f807b040a 0x131c01c84c50992 0x26343af82430076) (w 0x10c214842512da 0xdec1be40378012 0x25b4268845103b2 0x245c084818a8077)) (q (w 0x3844b6856f068a 0xe52035c73301a2 0x265c014806b023e 0x454159828b096e) (w 0x17343ed83f307e2 0x1d7c121816b04fa 0x84c40d88af0ed2 0xdc15f899108be)))) (q (q (q (w 0x2f42128483131a 0x25b400480430852 0x132c267803a80d7 0x9f43ee81468077) (w 0x117c01d816b00d6 0xdc15f88af1322 0x10942148483017a 0x26343af80df0086)) (q (w 0x264b180090486 0x2bc0aa815303d9 0x7bc38e40378156 0x117c20888648077) (w 0x14402683c28087 0x6940798140809b 0x23e3c286cc80d7 0x29e08a82091285))) (q (q (w 0x71a055c49510dd 0x1efc31340af8422 0xe6424b40d98d0e 0x3ce02484c7011e) (w 0x3ce07989811321 0xe644c884c7011d 0x2409740fd873e 0x140b0888e8203)) (q (w 0x132437f4005883e 0x41c4c641038462 0x9cc4b7887d002a 0x244ac41178072) (w 0x1e0c24485a70a36 0xe43f8801d0e06 0x131435587030822 0x1a5a08bc1170dea))))))) (q (q (q (q (q (q (w 0x4f2086c117021a 0x18e4328810503ee 0x47e0d88292822f 0x146c2c382c111c9) (w 0x1e0c24485a70b5e 0x1a5c26286fd003a 0x1fc4263808f0252 0xe4370861b06d6)) (q (w 0x1aac08686ed082e 0x13143c1410d8e06 0x12ec10d84308253 0xb3406e412b897e) (w 0x25bc25d80791326 0x434275883107de 0x4bc3b686f4825f 0x632097c10d09d6))) (q (q (w 0x1004030849f028a 0x107c235890b08da 0x152a030c4eb0072 0xca043c0870942) (w 0x13ac25986510f2a 0x19ac45e810d0dda 0x1a5c27586ab100e 0x18437a84c90dfe)) (q (w 0x4342158639025e 0xce08684eb0976 0x252030c8130219 0x87c210412f804e) (w 0x1f9425e86970cd6 0x434275842b0ea6 0xcc36380391336 0x4ee26486ff098e)))) (q (q (q (w 0x12cc335876b0ca1 0x1bb437a836d023a 0x18e40308409083e 0x266c36383630276) (w 0x1aac08684eb0066 0xce01c86e1098e 0x18628d80090bd9 0x1bf43c181770b4e)) (q (w 0x1bd4381842d0c72 0xcc2148697084a 0x3e4098410d898a 0x4364c9810c8263) (w 0x1bf411d80610b2d 0x18e4381810d0cd6 0x1e0c21286f5085a 0x1860198429098a))) (q (q (w 0x1952086c8350065 0x1d1c3af87870992 0x1840198039130e 0x13bc34b84eb0e06) (w 0x238c4c3410d821a 0x130a019c033021a 0x1bb437a89870f0e 0x13bc40987830e06)) (q (w 0x24dc01980610976 0xce26280610982 0x1aec2ed80a70f75 0x18601984cd099e) (w 0x107401281ab0429 0x1dc43814025811e 0x436474898c814f 0x261c4b3842905c1))))) (q (q (q (q (w 0x43402780330e16 0x57c0be8984809f 0x1c0c3bf87210b9e 0x227441886e109ea) (w 0x43437a811d009e 0x1bb4019870b0cd6 0x1edc0f1404f8c72 0x22a435d85490516)) (q (w 0x3344c6817d00de 0x834019870b0dea 0x12a405f8409106e 0x43602788990dc2) (w 0x2fc08684250301 0x6e44c6410d809e 0x109420f801509fa 0x20dc10680bf0066))) (q (q (w 0xd3205fc10d009e 0x32442482ab124e 0x25042e6879706b2 0x1b1c0618075048e) (w 0x3e4482873301a2 0x1bc04585490212 0x13c106870b02fa 0x2fc37a8033021a)) (q (w 0x284017404f930e 0x10243d9870b0096 0x21f4456822f0856 0x13c0eb8033009e) (w 0x12e26582ba805f 0x1564013804f8c72 0x3741c6800d0566 0xcdc376840b019a)))) (q (q (q (w 0xbc30d836b0e06 0xb4c37a83cb014e 0x10c43f540a18066 0xcc1e580a10096) (w 0x72c02740a185a6 0x16dc36382a506ce 0xb4c050805f003e 0xcc066802f0c36)) (q (w 0x1bb438186f50816 0x1d3c06782e0809f 0x132c228800301aa 0xcc38585b70096) (w 0xd141bd81d88143 0x11443c38003099e 0x40308708814f 0x1bd4205802f014e))) (q (q (w 0xcc38586ed0e06 0x263426580a10dc2 0x23c4216877480c3 0x13c40480a100c2) (w 0xe140b4404f8066 0x8542e685cf0712 0x1b843f8816b02be 0x114c3558859003e)) (q (w 0x1c2c2f182730436 0x102c066802f0c36 0x23c37687030dea 0x18609a8033009e) (w 0x216400f820b0001 0x184027802f0066 0xd42b6406191fa 0x129c28780b900b2)))))) (q (q (q (q (q (w 0x112c18a84cd0dfe 0x207c246844d0f06 0x173c2e987fd0a22 0xacc1ae839709b2) (w 0x1bd420580cd0bc6 0x694027808f0dda 0x18e434b81f90e06 0x1c2c017861b00c2)) (q (w 0x112c44940358066 0x94c40f848d008a 0x173c2d4815f074e 0x102c06687210fb6) (w 0x1bd40bf8703034a 0x3a406940a18e16 0x15ac02281e9015a 0x8c1bc836500b2))) (q (q (w 0xa4415c85d30602 0x5d43118055057a 0x243444480350d8e 0xbc30d85e30142) (w 0x694047840b019a 0x13c34b817f0e06 0xcc376870b0dea 0x6d201ac0610c72)) (q (w 0xb4c42c8431003e 0x13c0178033006a 0x5ac012403580c2 0x216400f86e10fe2) (w 0xbc30d870b05a6 0xcc02786f50e06 0x20a012c0610c72 0x16c17281c10502)))) (q (q (q (w 0x26341e383250516 0xd841ae873f010a 0x1dfc159866b022a 0x17343ed890d0fc6) (w 0x102c06686e102be 0x13c37687030dea 0xbc03080290c72 0x1c2c0128809006a)) (q (w 0x22bc4c240258066 0x9601a86ed004a 0x8c370836506f1 0x19ac14882b91132) (w 0x46c08e81190fb6 0x1b1c31180730b9a 0x18431c8035004a 0x334205804f011e))) (q (q (w 0xcc38585e30dea 0x1c0c017861b0dda 0x6742c380ba8047 0x1543cc85d10342) (w 0x961b2808f11a2 0x1ff43df84cb0f05 0x1bb420c86e10b9e 0x1fc401284d90e06)) (q (w 0x178c104852b0d56 0x1b84019870b0046 0x1bb420c802f0c36 0x136438540258e06) (w 0x1b841b285730066 0x186c012866b00fa 0xde40474025805e 0x7242668680806b))))) (q (q (q (q (w 0x186c37083651306 0x1b1c0198135005e 0x2ec226848e809f 0x15d43cb87fd0b06) (w 0xbdc19e40558832 0x904029805985f2 0x1d43e5898d0506 0x1540cd88c10566)) (q (w 0x82429586ab0fe2 0x23c1e0804f0cd6 0x1b841b286ed0bc6 0x115409a802f0c36) (w 0x7c4381846108c6 0x1c2c3638983004a 0x13e01184b50066 0x13a02ac2371081))) (q (q (w 0x12d401281f10996 0xcc4c186c70e16 0x13f441a83ea804b 0xbc3768135004a) (w 0xcc4c180230e06 0x13f4473829a804b 0x442027c02f0066 0x18610d8427029e)) (q (w 0xacc29f88eb03a9 0x21743d180b70b9a 0x109c019870b0dfe 0x7401a40738cd6) (w 0x1f403984cd099e 0xac09080610cd6 0x13c3aa821b08a6 0xd940128639084e)))) (q (q (q (w 0x8c017861b0dc2 0x96019870b0d8e 0x250201ac1970045 0x14fc2e6804f8996) (w 0xbc30d86ff066a 0xcc33d866b0d2e 0xcc45b86c7099a 0x13c0f84073806a)) (q (w 0x50c0f0895b048e 0x25c022807501de 0x16a41d683a30126 0x14bc3a082b50a4e) (w 0x4543eb852d0a66 0x1aac45f802706ce 0x1524295806900a6 0x1cc4c6882b040a))) (q (q (w 0x178c25a869703f2 0x8c017861b0dda 0x18e4019870b0d8e 0x71438180350e52) (w 0x5941eb4025804a 0xd840718086806b 0xacc100404586ba 0x19ac4c68213008a)) (q (w 0x18e430d80330e16 0x1aac3f887030e52 0xa401a801f0dc2 0x13e0128023005e) (w 0x1a64a8822301a1 0x8f401e81730131 0x20c19482a91332 0x1cfc142838f0fde))))))))) (q (q (q (q (q (q (q (q (w 0xd7432d82090982 0xeca039c08500d2 0x7744ab808788ea 0x1a41ae807304ba) (w 0x7c0728085018a 0x1a61048029006a 0x9740ee808703e9 0xa943ad811680e7)) (q (w 0x9c1958329022a 0x6b441040878c72 0x1fbc1e3812d0306 0x1cc1c78083010e) (w 0x1bb41ae836101c6 0xdac3f887030e52 0xd4355801f0dc2 0x130439f861b0052))) (q (q (w 0x9402780690412 0xd6019802f0046 0xd44a883fd03bd 0x8c02782090982) (w 0x1dac0824035804a 0x7c37084fd00d6 0x186c37680330d56 0x1c0c3948639005e)) (q (w 0xf6c00f80010d2e 0xbc0198029006a 0x7a01ac0250046 0xd421388a7029a) (w 0x8e0198023004a 0x8c20f802f0471 0x9439a8986804b 0x96011841f0392)))) (q (q (q (w 0x94335825b1319 0x8a401140258046 0x25c1a582d6806b 0x9c3cf85210abe) (w 0xe0c01a86ab0192 0x1c2c1cf834f07a2 0x1bd4376840f132a 0x82c31c81f9004a)) (q (w 0x12a434b83cb0066 0x13e017861b0046 0x1bf4035c4cd094d 0x15fc3a086a90eee) (w 0x1bd401184a9009e 0x13e019870b004a 0x12a4019806b0e15 0x20a4048406b8046))) (q (q (w 0x17342e885230b0e 0x137403586fc80e7 0x1bd43858073104e 0x18e40fc8995004a) (w 0x1a5c1e580330416 0x8c02786c70952 0x662035c02f0c36 0x18e420780330996)) (q (w 0xacc01286f50dda 0x1d404a85250e42 0xe5c35d835d06be 0x186c355802700d6) (w 0x82c31c8697005e 0xf2c01980230952 0xd601a804f0d8e 0xd41b582290d55))))) (q (q (q (q (w 0xd6011802f0c36 0x8c01a88170dc1 0x16d42158238806b 0x13e01a8023005e) (w 0x1b1c02781b30c71 0x9437a802f0c36 0x4a027c0350cd6 0xe442a0801b0e42)) (q (w 0x1c2c34b80010eba 0x1aac02780dd0066 0x474017861b03de 0xd433580250dea) (w 0x1e416684ba8003 0x431c401389ea 0x8c01280dd0026 0x1aac027802f006a))) (q (q (w 0x37400982390856 0x8c01786ab009e 0x8e2000c035004a 0x8c01780a90852) (w 0x64b68001006a 0x1892011c1b706a1 0x1a5432b8691005a 0x8c2bb40258d26)) (q (w 0x40c3b0402d9322 0xce0048438805f 0xdd201ac4af0001 0x4c06e404f8012) (w 0x2e266800a80d7 0xacc4bb835d0d89 0x1e6266806680e7 0x7c30887571289)))) (q (q (q (w 0x26444a68041007e 0x192437886e90dca 0xb6c26686e6807f 0x1e415e87d3128a) (w 0x1ba4204803f0c62 0x1b94378878703ca 0x264404786490d1e 0x25b444c84af0956)) (q (w 0xb2426681f0807f 0x14ac440801f0d7e 0x18c437488d7040a 0x494398868f00f2) (w 0x12d444c84ab007e 0xfe4c8808f12da 0x81412d800b0865 0x4ba005c8df007e))) (q (q (w 0x187c301864106d6 0x173429184af0c7e 0xaf416d86bc8107 0x1b64317844300ba) (w 0x21e36e868d0db6 0xf04051805d00e5 0x1f142e787fd01b6 0xe6c35c85cd0fb6)) (q (w 0x26440478671010e 0xd8403a808280bb 0x1f14159805d0136 0x17343ed84fd106e) (w 0x19c4043839b0d72 0x1be202ec991011e 0x17442c3805d0166 0xe1c27e88370d72)))))) (q (q (q (q (q (w 0x23c33880870736 0xe1c027405d9322 0x225426c4073867e 0x23c4c880730b96) (w 0x23c26680490736 0x401f89910016 0x237c000400b8992 0x2e267800a807f)) (q (w 0x20e18883050879 0xf3c1e88337033d 0xab414e800c810f 0x7a006c2950692) (w 0x1b7c35e40918e62 0x19cc315409381e6 0x1cc2e540958c02 0x2644266839b032a))) (q (q (w 0x1324000800b000a 0x93c2d187d2812f 0x1a3431782510886 0x23a04cc6db0dba) (w 0x26404b809b899e 0x1400e84fd106a 0x13340a384c91322 0x16000800b032e)) (q (w 0x25e1cd8073107d 0x23c04b80490001 0x2644018801d099e 0x133400284c90426) (w 0xf6c00f40058002 0x65c47480290312 0x22bc39884cd003a 0x1401c899112da)))) (q (q (q (w 0x24400240318016 0x99c3e9409192da 0x244344862b0d8a 0x1cc4266801d032e) (w 0x1b12048c005115e 0x52c361862b08fa 0x24418f8891051e 0xe9401885cf0ffa)) (q (w 0x23a41f784cd072e 0x22bc398800b032e 0x1401c899112da 0x4dc41a403186e2) (w 0x65c4748001063e 0x1445787310016 0x40431a409192da 0x93c04887ab0fa6))) (q (q (w 0x6542e787fd0ec2 0x1cc4457801d0062 0x264426681970002 0x2c0a380050072) (w 0x26c0028731017a 0x2634266800100ce 0xc619f804e800b 0x7c16984af0081)) (q (w 0x17a020c001122a 0x740008991012e 0x23c2648091899a 0x1040fe84cd0576) (w 0x24404d404192da 0xb1204cc1c50992 0x1ba431886e50826 0x2c0a384ab0d1e))))) (q (q (q (q (w 0x133400e8041000a 0x1aa04cc0010132 0x14005806b9062 0x26427a80990eca) (w 0x12ac000409992da 0x26c0b184228137 0x132400089910132 0x14266800b0082)) (q (w 0x1b9c24881008083 0x93c26b8005099a 0x1b0204cc00b028e 0x1e404c40a184ca) (w 0x1ecc31840798002 0x165c35086110476 0x1ba403984ff04d6 0x1afc03386d70b12))) (q (q (w 0x7400581470dce 0x402080f3099a 0xe4263808f04e6 0x101204cc0791322) (w 0x1b5c35080730ae2 0x252c00080f30d7e 0x131c04780410132 0x1b9403c89910072)) (q (w 0x10c203cc09b000a 0x208c3d84099800a 0x1224047800306ca 0x19c0488451114a) (w 0x51c1e280290132 0x9c42e787fd0f2e 0x1ae42e687db008e 0x1024060801d1322)))) (q (q (q (w 0x407984cd0992 0x130400580050082 0x23a023c96d0426 0x246402380910576) (w 0x1e441284c9099a 0x24603c8824808f 0x1cd4204842900c9 0x10400284cd0992)) (q (w 0x20c40b340998002 0x264325861f0152 0x51c04885b509ea 0x11c002800b0082) (w 0x144578918800b 0xd400080790ec2 0x5c15f8760800b 0x15140e8807500c6))) (q (q (w 0x2e08e83f30b3e 0x2c00e80130ec1 0x63a005c1c901ba 0x2a009c685057e) (w 0x1bfc04681ef0156 0x1cc29e400b800a 0x1bfc263808f101e 0x24043b04035800a)) (q (w 0x259c31f40418862 0x13ac03584af0c0e 0x4d40e480350082 0x2c20a8012806b) (w 0x1bfc24b80350156 0xe4024400b800a 0x2e26280010016 0x42a009c0f30001))))))) (q (q (q (q (q (q (w 0x4d4275878b0a9a 0x20441f14035823a 0x16a41f3816f0032 0xfdc2cf87db0a8a) (w 0xacc01a801d0ce2 0xd7c1ae800100ea 0x72400286ff0026 0xe5c08e81350072)) (q (w 0x21ca00cc4c50016 0x74401a8541003a 0x1e2c03a82b30812 0x4741af835d0976) (w 0x131400c84ef0026 0x2e01c800b072e 0x66409842b01bd 0x170c3fe87bf0179))) (q (q (w 0xd600286ff11ea 0x1e0c01a84110179 0x41c38001003a 0x23c00087610092) (w 0xd600c8039098e 0xd1c1a2809d01b9 0xd4277812a8083 0xb3400b40358032)) (q (w 0x12ec45682170082 0xdc1134017897e 0x16842a385ed0876 0x8c447a85c30b76) (w 0x5c27786850492 0x1a9c00083870886 0x189c35285d70d3e 0x251400c801d006a)))) (q (q (q (w 0x131c04780390392 0x131400580050dfe 0x1bfc437805e8017 0x1a00bc001000a) (w 0x161c09e813f01d6 0x150c23484670a1a 0xec01385150a82 0x18941b58415023a)) (q (w 0x95400b868d0d0a 0x229424380050dfe 0x73c0e480dd0706 0x1e4c88181000a) (w 0x72400381810b71 0x2024181868e800f 0x1437f84ab01be 0x259c00d82b30906))) (q (q (w 0x724020839111be 0x245449987310002 0x154a00bc4f3097e 0x12ac48186110102) (w 0x209448188428033 0x401c8991039e 0x1bfc01f8205028e 0x64347401b800a)) (q (w 0x6c24b84ab01be 0x86437f80011322 0x1401f8205028e 0x262400040198072) (w 0x218200cc0190037 0x694372827503ca 0x8c412588430956 0x1437f80bd004f))))) (q (q (q (q (w 0x264400c852b104a 0xd3200cc0010072 0x1bc49781790556 0x51c452808b0162) (w 0x209442181eb03f2 0x4002803f0032 0x263412288a48033 0x10c40f581f9028e)) (q (w 0x37c00281e70982 0xd600087610032 0x1dbc3c3821904d9 0x114425781ff01aa) (w 0x400c801f0996 0x48c45240378072 0x230c3b785cd12ce 0x7c0a38497095e))) (q (q (w 0x44c8824b0032 0x23c00286ff0072 0x14bc0d14041806e 0x173406f8809114a) (w 0x22fc08a84971186 0x914415854900a6 0x23c020898d040a 0x26441258027006e)) (q (w 0x1437f80010072 0xd400c87ab003e 0x6600087610036 0x2f425580430dc9) (w 0x23643af8809011e 0xe44c88019007e 0x6e00c81930002 0xfc3af801f1289)))) (q (q (q (w 0xdba00cc0190036 0x51c469884110b6 0xa3a00dc0050dfe 0x18641cb81d90956) (w 0x5c00d853f0b9a 0x1bc410c8147021e 0x12ec25f81e7007e 0x6439884f3122a)) (q (w 0x1bfc00080391322 0x1a00bc96d000a 0x5c10281470016 0x1b9a003c98d069e) (w 0x1a3c318861112ea 0x1bfc00b80490956 0x1ebc40c4019800a 0x1a3c36b86310c22))) (q (q (w 0x64265801f8956 0x1c9400286ff0002 0x664c88015002e 0x400c84ab108d) (w 0x12fc2758991000a 0x25b4241898d000e 0x6604d86e4800f 0x9e00080170091)) (q (w 0xb5201ac01701ed 0x3d447040378012 0x2447240418a92 0x207c01b85a68087) (w 0x11e2438441003a 0xe1c04340498c02 0x15142c1815b0002 0x1437f85790f2e)))))) (q (q (q (q (q (w 0x23c01380fd069e 0x181c02380bc80c7 0x18c3ea88b5012a 0x23c01380fd069e) (w 0xd3c237815d028e 0x18e002802701fa 0x15c434980370d29 0x2f201bc6730e36)) (q (w 0xdc30386150092 0x18c295807f003a 0x11bc0a3808f0dfe 0x1401380fd069e) (w 0x1d84000403791b2 0xe740ab87268093 0x146c2c380111182 0x169c2d785910f2e))) (q (q (w 0x3c422080d90b52 0x1bfc024880d017a 0x9c07e8017000a 0x226a008c7ab003a) (w 0x18c437486a10042 0x7401380110d1e 0x3b41c380008023 0x181c05e86010c12)) (q (w 0x7402982990022 0x96c415852b0a92 0x9c01b8125040a 0x1842008c08f069e) (w 0x18040ae80bd008e 0xd9446c86070c2a 0x4648780270022 0x13144c8801f0001)))) (q (q (q (w 0x243c00b86ff024a 0x4ca010c011000a 0x131427e8517106a 0x14487834f002e) (w 0x460ae80210022 0x1eac3fe80d90179 0x13f402b88350b9e 0x1415d8783003a)) (q (w 0x5c2638991004e 0x574008834f0996 0x81409b401192da 0x1d7c295883502ba) (w 0x1302010c8e30002 0x1094010874700fe 0x5c0da402191c6 0x1c644298374806f))) (q (q (w 0x154c2a8853f067e 0x15a2023c0050dfe 0x11c43786011206 0x1437f82310012) (w 0x40138387028e 0x61400040478b72 0x11c010815d04be 0x131c04784bb0982)) (q (w 0x1d0c337815d006e 0x61425f40378f0e 0x109c204815d0002 0x4e434a4049806e) (w 0x5740108049008e 0x23c01b84270812 0x1762023c001098e 0x41c05e86b10892))))) (q (q (q (q (w 0x131c0478387008e 0x12b40138017000a 0x109c00a815d0002 0x7a023c021006e) (w 0x264400286ff002e 0x409c80bc803f 0x11c27e87950093 0x10240ae8021002e)) (q (w 0x122023c037084e 0x5400b80470f6a 0x57401b8409084e 0x4400084970042) (w 0x89411581be8023 0x1437f815101f6 0x27c3b181fa8043 0x86401a40378432))) (q (q (w 0x24bc1a64037806e 0x1417188a90386 0x8642608017020e 0x131401b404780de) (w 0x16e443a801a806f 0x6e4c88005021e 0x132c00fc01f0001 0x131400b83d3006e)) (q (w 0x5c079801a806f 0x19cc40786068037 0x14fc3cb8203012a 0x51c01380050dfe) (w 0x1242be804e8093 0xe1c33f824d0093 0x6c263808f1296 0x5c002800101e6)))) (q (q (q (w 0xeec17d404f804e 0x146c2a283e30836 0x1437f85970b3e 0x2f202bc0370022) (w 0x7402b87e30826 0x260048147006e 0x2400fc94b003d 0x1ec37f400986e2)) (q (w 0xdc00e8011000a 0x24318801f04f2 0x263af83710022 0xf1c1ae80890081) (w 0x1ccc068884501c2 0xfcc1f881150566 0xe6c21785cd0fb6 0x9c00b80051322))) (q (q (w 0x7410283710022 0x12ac28c401f806e 0xbc26a85c50a22 0x7c0008783070e) (w 0x25b43c384090852 0x9c00b80090ebe 0x11940804009806e 0x43c02781cf0cfa)) (q (w 0x19c0f38205028e 0x26443af80011092 0x4400b8005098e 0x24047401f806e) (w 0x442414009803e 0x19fa004c009003f 0xd3c07e800f103a 0x1437f81470016)))))))) (q (q (q (q (w 0x131c0478387002e 0x1822007c001004e 0x814073402f86ca 0x44004896d001e) (w 0x762007c0110032 0x81402e857b03e6 0x401b80090036 0x3c27e8011000a)) (q (w 0x180200cc01f002e 0x940e7811d10de 0x79c0a3810f0a2a 0x7c00c84bf0ed6) (w 0x74007899109fa 0x9c00b80050dfe 0x3e00080370022 0x3c003801700c9))) (q (q (w 0x4401b80090002 0x6600880090a9a 0x3c00c84eb0ed5 0x3cc024800a8037) (w 0x131c047838712da 0x1c00d81470032 0x440048001001e 0x1a42005c017004e)) (q (w 0x131c00d800b0142 0x400780070032 0x1e0048011004e 0x1a005c36b0d35) (w 0xcc0d4400f9146 0x23d42e187fd0b42 0x4a42048761070e 0x23c01a84c10002)))) (q (q (w 0x85c007801d0576 0x1437f8009000e 0x1e01b8027002e 0x5c083806d0029) (w 0x25b2004c96d000e 0x237c0038009008e 0xd8c01740078002 0x24005860a8013)) (q (w 0x114c04d86a08013 0x152005c0070436 0x2644452807d03a6 0x24e400080050dfe) (w 0x2e0058007028e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2039932),(1,129758010237125),(2,2039995),(3,2040000),(4,963880281621405785),(5,9187298287408932118600),(6,7933059328379114946708),(9,136904231796831),(10,13423149193),(14,136905305702511),(16,94909864147058946286616638),(17,76775977105068579146621129),(20,11275534473),(21,13423018121),(22,63475789147335743833850453835625447518),(24,229254483378267),(28,17114800353),(29,11437445230550092947481),(30,13691617436),(31,2039988),(32,41376886852917065331591816653401505944),(33,1630365194897940581),(34,64987068543701906265276568),(37,136905305579689),(38,123160269340847),(41,959373385405841557),(44,4868367635367757786375608338006211),(45,7859249834636969795720),(47,1835104),(48,636376444348221529362827329672),(52,345768261881392582547505466136835386572952),(59,815246651719729315),(65,1071985918763180202),(71,1785946),(73,846818694612867993547351449625),(75,572025879535558747),(77,2039909),(82,616558824954601489610138919048),(84,136905372541121),(87,7859182273494592553113),(90,7464506157789425626704522838376548),(94,1966192),(99,871548175663875456522982719561),(101,15436062822),(104,1121500773102297254),(137,136904768495769),(143,5192891128091365998975965111582880),(146,136904701305001),(147,64987179291726390381420702),(152,1035923583082487973),(163,1490998),(178,1121523315909402817),(181,139653010899039),(190,1121516718034165913),(199,109963243397192),(211,9372026976513611923551),(222,7896035226495579611288),(236,1049465171914481850),(250,113262651236535),(266,314470925933356883129806692377),(286,112163139592373),(287,9408961000904961990831),(288,7600927854263769931926),(315,128658363621485),(317,2292184664666116030829683582632009),(320,64382827035356422594650261),(321,7121267470700773654676),(324,1121502422705283220),(330,14295867540),(344,117110941851801),(349,1121528264315855017),(351,140204444229813),(370,7859249836836194402440),(407,4665506394781947418004091710013592),(412,3416379),(446,1062977619929817301),(480,1144037465621479638),(508,136904701452481),(513,15033860192),(552,16108069098),(553,136902688047273),(577,1884262),(589,16712081601),(650,4685968424769855873062),(651,1153058409308135593),(661,136904701452472),(664,1121500773102297238),(668,314470926191660845255535288393),(671,3449143),(676,828761848514101396),(677,7158165462447820128407),(707,3514721),(725,12618144953603694714950),(752,1720444882952609847),(798,4868347812307238553694265599303739),(806,128655813484653),(827,15906545869),(895,1523770),(905,1720444884026351671),(912,3481959),(914,9187487472134024011912),(927,140754200043703),(938,1153058409308233897),(948,140754200043701),(958,141303955857504),(960,1148524020133961878),(961,16108044397),(964,106663500767381),(971,3449175),(981,131954818482281),(992,1121499673590669476),(1002,12617996333166656675865),(1008,106389641527148872808980553),(1022,3481969),(1026,140204444229816),(1028,1638472),(1045,75264155630643657657573528),(1057,11275313192),(1091,120960574906568),(1103,2974039),(1106,1245208),(1111,136904298733749),(1122,12618144953603694714902),(1132,136904701288617),(1135,1474685),(1150,16711753897),(1159,1121523315103932569),(1165,122060220784841),(1167,963877533245440151),(1168,4685968447862754492454),(1180,17114800321),(1183,121510733455532),(1186,1753174),(1201,248),(1206,212),(1212,628946084140262173389234094118),(1222,180),(1224,2080894),(1225,140204444229815),(1228,918840439138066596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1849376 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x29403782e30691 0x44c000842d11be 0xd3c0058809000e 0x25c22f84828017) (w 0x9fc3e0400f8002 0x13419781bd01f2 0x13040be81d90082 0x114c295873f131a)) (q (w 0x460038209000a 0x44047800f0179 0x2a429589931322 0xf2c00582091012) (w 0x12fa005c34f000e 0x2007c0070efa 0x86c37f89910c7a 0x8240028213043a))) (q (q (w 0x4600380a9001e 0x84c00880390805 0x1c1fc8007001e 0x4457818e801f) (w 0x1c005800f0d3e 0x3e49c80068017 0x4600381650045 0xfd401682b3034d)) (q (w 0x150429f87210b9a 0x23f431b811d0076 0x102445782b1114a 0x2a44c682130982) (w 0x1bfc0a38255000e 0x145200bc991000a 0x210c22f811d03de 0x229400088fd002e)))) (q (q (q (w 0x954003898d0562 0x264400286ff028e 0x2a400880010196 0xb944cc4017800e) (w 0xf1c02883250262 0x2a400884828033 0xe5c490401b800e 0x454042812706ba)) (q (w 0x130420480d10a62 0x7e003845f0426 0xb9402d82810f11 0xb0c192828906c2) (w 0x1da40fa827f1236 0x23f400382b10052 0x25e426580188047 0x214093835d034e))) (q (q (w 0x344298801f022a 0x102400b801b0046 0x84c15884c10052 0x4447e898d115e) (w 0x2a40078991128a 0x25b4003800b1012 0x3e08f82968017 0x1a008c0930c1d)) (q (w 0x7640b540178936 0x22bc10980050982 0x661cb8007007e 0x23c1c382150179) (w 0x64005805f0096 0x264400b88af0002 0x10c4003803f07de 0x84c00582d30982))))) (q (q (q (q (w 0xfbc00b8007007e 0x1c01f8213100a 0x52411e80ae8033 0x1bc3928295002a) (w 0xb4c00c84c1114a 0x25b445782130016 0x4a00ac007007e 0x4e003803f115e)) (q (w 0xfc00388af00bd 0x24fc01080768033 0xc2e583450672 0x7422882550e26) (w 0x1a4265854b028e 0x76446c82cb07fa 0x26441cd808f02fa 0x13041ae835f057e))) (q (q (w 0x1bfc1cb80190026 0x1c01f8213000a 0xdf2001c01712da 0x42401e8677127e) (w 0x172c19c802101fe 0x51c12a80030bc2 0x13041fe89910dfe 0x1c402282cb00a6)) (q (w 0x5c46c8069001a 0x84c002890f057e 0xfc00582d3000e 0x221c21e401392da) (w 0x19dc00984d10106 0x8407f8109007a 0xff42e580530672 0x178403883fb0596)))) (q (q (q (w 0x51c006804504aa 0x1bfc48788d900d2 0x5c00582d3000a 0x264410984c10006) (w 0x1c01f896d057e 0x3600080150196 0x4e00080150195 0x4c15d82770169)) (q (w 0x131c00582d31322 0x400b803f115e 0x1ff42658015800e 0x1bfc0a385e10b9e) (w 0x1426389910006 0x1eac29c401b8136 0x7432681250d7e 0x5c04d801b0996))) (q (q (w 0xb4c4c88013001a 0x1c00084c70016 0x6c00b80bc8037 0x1ff425580148037) (w 0x132c00e84d90b9e 0x2644000801b0dba 0x5c00388af098e 0x3a00ac03f0006)) (q (w 0x98411f891f01ae 0x134402984ef0f02 0x1c109882b0506 0x4c487800d002e) (w 0x5401f896d000a 0x10c44f87d4801f 0x6e00583670006 0x20ac00780610ea9)))))) (q (q (q (q (w 0xac36b801b028e 0x1b7400e800b05a6 0x4c487860f002e 0x22bc36d800d0d7a) (w 0x3e003803f12da 0x400dc0971321 0x54047800709de 0x7e0078017003a)) (q (w 0x1e0c1c3827b0179 0x23c00187ab0002 0x2400b801d002a 0x3400582d3001e) (w 0xfc4b68013121e 0x4c01f801f0a2e 0x4262801a801f 0x17c00a808f001e))) (q (q (w 0x6e01f8007115e 0xacc03a80590481 0x23c00b85ab118a 0x5426283c11322) (w 0x494457854900a6 0x20ac0038213001e 0x64004801b08aa 0x243c006800b05a6)) (q (w 0x6e01f896d0026 0xc00d80310ae1 0x23c0008019070e 0x660068945002a) (w 0x1af43628009018d 0x243c006800b05a6 0x400a808f0026 0x95426e85d10b0e)))) (q (q (w 0x22bc00180050dfe 0x5c003896d007e 0x2f2004c019028e 0x23c00583870fc2) (w 0x17442c38001002a 0x1437f825509ba 0x640a380170006 0x17343cb80110012)) (q (w 0x2c37f825509ba 0x243c0068003115e 0x401f80050026 0x640a3800712da) (w 0x426289908003 0x963001e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h58 h64 h108 h114 h123 h125 h126
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1849376 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1403,(R (R Z2642 u113 113) u123 123),Z4015⟩,⟨Z512,Z1618,Z2855,(R Z4088 u126 126)⟩,⟨Z845,(R u6 Z1921 6),Z3318,Z4162⟩,⟨(R u7 Z1116 7),(R Z2324 u105 105),Z3759,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1422,Z2679,Z4033⟩,⟨Z565,(R u65 Z1679 65),Z2909,(R Z4106 u114 114)⟩,⟨Z928,(R u71 Z1988 71),Z3432,Z928⟩,⟨Z1176,Z2390,Z3803,Z1176⟩⟩,⟨⟨(R u7 Z286 7),(R Z1529 u126 126),Z2754,Z4051⟩,⟨(R u70 Z667 70),Z1775,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4126⟩,⟨Z977,Z2063,Z3577,Z977⟩,⟨(R (R Z1318 u89 89) u122 122),Z2429,Z3876,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1567,Z2814,Z4069⟩,⟨(R u71 Z729 71),Z1837,(R (R Z3237 u59 59) u61 61),(R Z4145 u126 126)⟩,⟨(R Z1053 u69 69),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3654,(R Z1053 u69 69)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z2483 u108 108),Z3934,(R (R Z1371 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1408,Z2647,Z4020⟩,⟨Z522,Z1623,(R Z2880 u64 64),Z4092⟩,⟨Z876,(R u70 Z1946 70),Z3328,Z4166⟩,⟨(R u71 Z1142 71),Z2333,Z3763,(R u71 Z1142 71)⟩⟩,⟨⟨Z188,(R Z1475 u89 89),Z2690,Z4037⟩,⟨(R Z579 u108 108),Z1724,(R u58 (R u57 Z2950 57) 58),Z4110⟩,⟨Z937,(R u71 Z1999 71),Z3439,Z937⟩,⟨Z1187,Z2398,Z3828,Z1187⟩⟩,⟨⟨(R u71 Z309 71),Z1535,Z2764,(R Z4056 u114 114)⟩,⟨(R u70 Z676 70),Z1783,(R u125 (R u121 Z3144 121) 125),Z4131⟩,⟨Z993,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3591,Z993⟩,⟨Z1322,Z2433,Z3881,Z1322⟩⟩,⟨⟨Z421,Z1581,Z2824,Z4073⟩,⟨Z745,(R Z1850 u108 108),(R Z3262 u123 123),(R Z4149 u114 114)⟩,⟨(R u6 Z1073 6),Z2240,Z3663,(R u6 Z1073 6)⟩,⟨Z1378,(R u58 Z2559 58),Z3955,Z1378⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1413,Z2653,(R Z4025 u114 114)⟩,⟨Z550,Z1635,Z2890,Z4096⟩,⟨(R Z896 u114 114),(R u70 Z1951 70),Z3339,(R Z896 u114 114)⟩,⟨(R u71 Z1150 71),Z2366,Z3778,(R u71 Z1150 71)⟩⟩,⟨⟨(R u6 Z256 6),Z1485,(R Z2696 u114 114),(R Z4041 u114 114)⟩,⟨Z599,(R Z1745 u114 114),(R u58 (R u57 Z2954 57) 58),(R Z4116 u114 114)⟩,⟨Z947,Z2005,Z3512,Z947⟩,⟨Z1212,Z2410,Z3832,Z1212⟩⟩,⟨⟨(R u71 Z313 71),Z1543,(R (R Z2800 u114 114) u126 126),(R Z4061 u126 126)⟩,⟨(R u7 Z706 7),Z1795,(R (R u125 Z3155 125) u126 126),Z4135⟩,⟨Z1004,(R (R Z2191 u41 41) u59 59),Z3615,Z1004⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z2458 u64 64),Z3885,(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨Z466,Z1586,Z2840,Z4078⟩,⟨Z758,Z1866,Z3298,Z4153⟩,⟨(R u70 Z1091 70),Z2276,Z3718,(R u70 Z1091 70)⟩,⟨Z1384,(R (R Z2615 u49 49) u59 59),(R Z3975 u126 126),Z1384⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1417,Z2660,Z4029⟩,⟨Z554,Z1640,Z2903,Z4101⟩,⟨Z902,(R u7 Z1968 7),Z3380,Z902⟩,⟨(R u71 Z1156 71),Z2383,Z3787,(R u71 Z1156 71)⟩⟩,⟨⟨(R u70 Z278 70),Z1512,(R (R Z2721 u49 49) u61 61),(R Z4046 u126 126)⟩,⟨(R u6 Z647 6),Z1760,Z3096,Z4122⟩,⟨Z957,Z2033,Z3546,Z957⟩,⟨Z1269,Z2415,Z3868,Z1269⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1550,Z2808,Z4065⟩,⟨(R u71 Z720 71),Z1824,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4141⟩,⟨Z1035,(R (R Z2196 u41 41) u59 59),Z3619,Z1035⟩,⟨Z1354,Z2464,Z3918,Z1354⟩⟩,⟨⟨Z478,(R Z1612 u64 64),Z2849,(R Z4083 u114 114)⟩,⟨(R u65 Z821 65),Z1890,Z3310,Z4158⟩,⟨(R u70 Z1100 70),Z2304,Z3724,(R u70 Z1100 70)⟩,⟨Z1392,(R (R Z2620 u49 49) u59 59),(R Z4001 u114 114),Z1392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1404,(R (R Z2644 u113 113) u123 123),Z4016⟩,⟨Z516,Z1619,Z2856,Z4089⟩,⟨Z858,(R u70 Z1938 70),Z3319,(R Z4163 u126 126)⟩,⟨(R u7 Z1120 7),Z2329,Z3760,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1428,Z2680,Z4034⟩,⟨(R Z575 u108 108),(R (R Z1687 u105 105) u113 113),Z2910,Z4107⟩,⟨Z929,(R u71 Z1991 71),Z3434,Z929⟩,⟨Z1178,Z2392,Z3806,Z1178⟩⟩,⟨⟨(R u7 Z287 7),(R Z1530 u126 126),Z2755,Z4053⟩,⟨(R u70 Z670 70),Z1777,(R (R Z3104 u108 108) u122 122),Z4127⟩,⟨Z981,Z2161,Z3578,Z981⟩,⟨(R (R Z1319 u89 89) u122 122),Z2430,Z3877,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z396 65),Z1571,Z2815,(R Z4070 u114 114)⟩,⟨(R u71 Z730 71),Z1841,(R u125 Z3239 125),Z4146⟩,⟨(R Z1054 u69 69),Z2228,Z3656,(R Z1054 u69 69)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z2484 u108 108),(R Z3935 u126 126),(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1410,Z2648,Z4022⟩,⟨Z526,Z1626,(R Z2881 u64 64),Z4093⟩,⟨Z882,(R u70 Z1947 70),Z3333,(R Z4167 u126 126)⟩,⟨(R u71 Z1144 71),Z2356,Z3764,(R u71 Z1144 71)⟩⟩,⟨⟨Z189,Z1481,Z2691,Z4038⟩,⟨Z590,Z1730,(R u58 (R u57 Z2951 57) 58),(R Z4111 u126 126)⟩,⟨Z939,(R u71 Z2002 71),Z3467,Z939⟩,⟨Z1194,Z2399,Z3829,Z1194⟩⟩,⟨⟨(R u71 Z310 71),Z1538,Z2765,Z4057⟩,⟨(R u70 Z677 70),Z1786,(R u125 (R u121 Z3148 121) 125),Z4132⟩,⟨Z998,(R (R Z2168 u105 105) u122 122),Z3593,Z998⟩,⟨(R Z1343 u25 25),Z2435,Z3882,(R Z1343 u25 25)⟩⟩,⟨⟨Z457,Z1582,Z2837,(R Z4075 u126 126)⟩,⟨Z746,(R Z1851 u108 108),Z3295,(R Z4150 u114 114)⟩,⟨(R u6 Z1074 6),Z2241,Z3689,(R u6 Z1074 6)⟩,⟨Z1380,Z2560,(R Z3965 u114 114),Z1380⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1414,Z2654,Z4026⟩,⟨Z551,Z1636,Z2891,Z4097⟩,⟨(R Z897 u114 114),(R u7 Z1962 7),Z3341,(R Z897 u114 114)⟩,⟨(R u71 Z1152 71),Z2368,Z3783,(R u71 Z1152 71)⟩⟩,⟨⟨(R u6 Z257 6),Z1496,(R Z2697 u114 114),Z4042⟩,⟨Z610,Z1746,(R u58 (R u57 Z2955 57) 58),Z4118⟩,⟨Z950,Z2011,Z3514,Z950⟩,⟨Z1213,Z2412,Z3858,Z1213⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1544,(R (R Z2801 u114 114) u126 126),Z4062⟩,⟨Z709,Z1799,(R u58 Z3176 58),(R Z4138 u126 126)⟩,⟨Z1013,(R (R Z2193 u41 41) u59 59),Z3616,Z1013⟩,⟨(R Z1347 u59 59),(R Z2459 u64 64),Z3886,(R Z1347 u59 59)⟩⟩,⟨⟨Z468,Z1587,Z2841,Z4079⟩,⟨Z786,Z1869,Z3307,Z4154⟩,⟨(R u70 Z1095 70),Z2278,Z3719,(R u70 Z1095 70)⟩,⟨Z1385,(R (R Z2616 u49 49) u59 59),(R Z3976 u126 126),Z1385⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1419,Z2663,(R Z4030 u126 126)⟩,⟨Z555,(R u1 Z1644 1),Z2904,Z4103⟩,⟨Z905,(R u7 Z1971 7),Z3382,Z905⟩,⟨Z1158,Z2385,Z3789,Z1158⟩⟩,⟨⟨(R u70 Z279 70),Z1513,(R (R Z2722 u49 49) u61 61),Z4047⟩,⟨(R u6 Z648 6),Z1763,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4123⟩,⟨Z973,Z2059,Z3572,Z973⟩,⟨Z1307,Z2419,Z3873,Z1307⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1561,Z2809,Z4066⟩,⟨(R u71 Z721 71),Z1825,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4142⟩,⟨Z1037,Z2214,Z3620,Z1037⟩,⟨Z1356,Z2469,(R Z3925 u114 114),Z1356⟩⟩,⟨⟨Z481,(R Z1613 u64 64),Z2850,Z4084⟩,⟨(R u65 Z824 65),(R Z1900 u69 69),(R Z3313 u126 126),Z4159⟩,⟨(R u70 Z1102 70),(R u125 Z2305 125),Z3735,(R u70 Z1102 70)⟩,⟨Z1393,Z2626,(R Z4002 u114 114),Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1405,(R Z2645 u123 123),Z4017⟩,⟨Z519,Z1620,Z2857,Z4090⟩,⟨Z860,(R u70 Z1940 70),Z3320,Z4164⟩,⟨(R u7 Z1127 7),Z2331,Z3761,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1450 u25 25) u61 61),Z2681,Z4035⟩,⟨(R Z577 u108 108),Z1693,(R u58 (R u57 Z2947 57) 58),Z4108⟩,⟨Z933,(R u71 Z1993 71),Z3436,Z933⟩,⟨Z1181,Z2394,Z3826,Z1181⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1531 u126 126),Z2756,Z4054⟩,⟨(R u70 Z673 70),Z1778,(R u125 (R u121 Z3142 121) 125),Z4128⟩,⟨Z982,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3579,Z982⟩,⟨(R (R Z1320 u89 89) u122 122),Z2431,Z3879,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z399 65),Z1578,Z2817,Z4071⟩,⟨(R u71 Z732 71),(R Z1847 u108 108),(R u125 Z3240 125),(R Z4147 u114 114)⟩,⟨(R Z1056 u69 69),Z2230,Z3658,(R Z1056 u69 69)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z2486 u108 108),(R Z3936 u126 126),(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1411,Z2650,Z4023⟩,⟨Z527,Z1629,(R Z2884 u64 64),Z4094⟩,⟨(R Z894 u114 114),(R u70 Z1949 70),Z3335,(R Z894 u114 114)⟩,⟨(R u71 Z1146 71),Z2360,Z3775,(R u71 Z1146 71)⟩⟩,⟨⟨Z190,Z1483,Z2693,Z4039⟩,⟨Z593,(R Z1742 u114 114),(R u58 (R u57 Z2952 57) 58),Z4112⟩,⟨Z942,(R u71 Z2003 71),Z3508,Z942⟩,⟨Z1204,Z2401,Z3830,Z1204⟩⟩,⟨⟨(R u71 Z311 71),Z1540,Z2766,Z4058⟩,⟨(R u70 Z679 70),Z1789,(R u125 (R u121 Z3149 121) 125),(R Z4133 u114 114)⟩,⟨Z1001,(R (R Z2169 u108 108) u122 122),Z3613,Z1001⟩,⟨(R (R Z1344 u25 25) u59 59),Z2436,Z3883,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨Z460,Z1583,Z2838,Z4076⟩,⟨Z749,Z1852,Z3296,(R (R Z4151 u114 114) u126 126)⟩,⟨(R u70 Z1086 70),Z2242,Z3696,(R u70 Z1086 70)⟩,⟨Z1381,(R Z2564 u49 49),(R Z3966 u114 114),Z1381⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1415,Z2657,Z4027⟩,⟨Z552,Z1637,Z2897,Z4098⟩,⟨Z898,(R u7 Z1965 7),Z3372,Z898⟩,⟨(R u71 Z1153 71),(R Z2379 u126 126),Z3784,(R u71 Z1153 71)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1497,(R Z2699 u114 114),Z4043⟩,⟨(R Z627 u69 69),Z1751,Z3052,Z4119⟩,⟨Z951,Z2022,Z3515,Z951⟩,⟨Z1214,Z2413,Z3861,Z1214⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1547,Z2806,Z4063⟩,⟨(R u71 Z714 71),Z1822,(R (R Z3182 u61 61) u64 64),Z4139⟩,⟨Z1019,(R (R Z2194 u41 41) u59 59),Z3617,Z1019⟩,⟨(R (R Z1348 u25 25) u59 59),(R Z2460 u64 64),Z3903,(R (R Z1348 u25 25) u59 59)⟩⟩,⟨⟨Z474,(R Z1609 u64 64),Z2844,Z4080⟩,⟨Z787,(R Z1875 u5 5),Z3308,(R Z4156 u126 126)⟩,⟨(R u70 Z1097 70),(R (R Z2297 u41 41) u61 61),Z3721,(R u70 Z1097 70)⟩,⟨Z1386,(R (R Z2618 u49 49) u59 59),Z3979,Z1386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1420,Z2666,Z4031⟩,⟨Z556,(R u65 Z1670 65),Z2906,Z4104⟩,⟨Z907,(R u7 Z1974 7),Z3384,Z907⟩,⟨Z1170,Z2387,Z3791,Z1170⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1518,(R Z2749 u113 113),Z4048⟩,⟨(R u70 Z661 70),Z1772,(R (R Z3100 u122 122) u123 123),Z4124⟩,⟨Z975,Z2060,Z3574,Z975⟩,⟨Z1309,Z2421,Z3874,Z1309⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1565,Z2810,Z4067⟩,⟨(R u71 Z723 71),Z1828,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4143⟩,⟨Z1041,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3651,Z1041⟩,⟨Z1365,Z2477,(R Z3926 u114 114),Z1365⟩⟩,⟨⟨Z484,Z1614,Z2853,Z4085⟩,⟨(R u65 Z830 65),(R Z1901 u69 69),(R Z3314 u126 126),(R Z4160 u126 126)⟩,⟨(R u70 Z1103 70),(R u125 Z2310 125),Z3737,(R u70 Z1103 70)⟩,⟨Z1395,Z2630,(R Z4011 u126 126),Z1395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1406,(R (R Z2646 u113 113) u123 123),Z4019⟩,⟨Z521,Z1622,Z2859,Z4091⟩,⟨Z873,(R u70 Z1944 70),Z3327,(R Z4165 u126 126)⟩,⟨(R u71 Z1139 71),Z2332,Z3762,(R u71 Z1139 71)⟩⟩,⟨⟨Z161,(R (R Z1451 u25 25) u61 61),Z2682,Z4036⟩,⟨(R Z578 u108 108),Z1721,(R u58 (R u57 Z2948 57) 58),Z4109⟩,⟨Z935,(R u71 Z1997 71),Z3437,Z935⟩,⟨Z1184,Z2396,Z3827,Z1184⟩⟩,⟨⟨(R u71 Z308 71),Z1534,Z2758,Z4055⟩,⟨(R u70 Z674 70),Z1780,(R u125 (R u121 Z3143 121) 125),(R Z4130 u126 126)⟩,⟨Z986,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3589,Z986⟩,⟨(R Z1321 u122 122),Z2432,Z3880,(R Z1321 u122 122)⟩⟩,⟨⟨(R u65 Z405 65),Z1579,Z2823,Z4072⟩,⟨Z739,(R Z1849 u108 108),(R u125 Z3241 125),(R Z4148 u114 114)⟩,⟨(R u6 Z1069 6),Z2232,Z3660,(R u6 Z1069 6)⟩,⟨Z1375,(R Z2487 u108 108),Z3943,Z1375⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1412,Z2651,Z4024⟩,⟨Z533,Z1634,(R Z2885 u64 64),(R Z4095 u114 114)⟩,⟨(R Z895 u114 114),(R u70 Z1950 70),Z3337,(R Z895 u114 114)⟩,⟨(R u71 Z1148 71),Z2362,Z3776,(R u71 Z1148 71)⟩⟩,⟨⟨(R u6 Z255 6),Z1484,(R Z2694 u114 114),Z4040⟩,⟨Z596,(R Z1744 u114 114),(R u58 (R u57 Z2953 57) 58),Z4114⟩,⟨Z945,(R u71 Z2004 71),Z3510,Z945⟩,⟨Z1210,Z2409,Z3831,Z1210⟩⟩,⟨⟨(R u71 Z312 71),Z1541,Z2768,Z4059⟩,⟨(R u7 Z700 7),Z1794,(R u125 (R u121 Z3150 121) 125),Z4134⟩,⟨Z1002,Z2170,Z3614,Z1002⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z2456 u64 64),Z3884,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨Z463,Z1584,Z2839,Z4077⟩,⟨Z751,Z1860,Z3297,(R Z4152 u114 114)⟩,⟨(R u70 Z1089 70),Z2243,Z3716,(R u70 Z1089 70)⟩,⟨Z1383,Z2594,Z3974,Z1383⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1416,Z2659,Z4028⟩,⟨Z553,Z1638,Z2902,(R Z4100 u126 126)⟩,⟨Z900,(R u7 Z1967 7),Z3373,Z900⟩,⟨(R u71 Z1155 71),Z2382,Z3786,(R u71 Z1155 71)⟩⟩,⟨⟨(R u70 Z277 70),Z1508,Z2700,Z4044⟩,⟨(R Z628 u69 69),Z1754,(R (R Z3077 u59 59) u64 64),(R Z4121 u126 126)⟩,⟨Z954,Z2028,Z3545,Z954⟩,⟨Z1215,Z2414,Z3866,Z1215⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1549,Z2807,Z4064⟩,⟨(R u71 Z717 71),Z1823,Z3211,(R Z4140 u114 114)⟩,⟨Z1022,(R Z2195 u59 59),Z3618,Z1022⟩,⟨Z1353,(R Z2461 u64 64),Z3915,Z1353⟩⟩,⟨⟨Z477,(R Z1610 u64 64),Z2845,Z4082⟩,⟨Z789,Z1879,Z3309,Z4157⟩,⟨(R u70 Z1099 70),(R (R Z2299 u41 41) u61 61),Z3722,(R u70 Z1099 70)⟩,⟨Z1389,(R Z2619 u59 59),Z3991,Z1389⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1421,Z2678,Z4032⟩,⟨Z559,(R u65 Z1673 65),Z2907,Z4105⟩,⟨Z926,(R u7 Z1976 7),Z3390,Z926⟩,⟨Z1172,Z2388,Z3792,Z1172⟩⟩,⟨⟨(R u7 Z285 7),Z1519,Z2753,Z4050⟩,⟨(R u70 Z664 70),Z1774,(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z4125 u114 114)⟩,⟨Z976,Z2061,Z3575,Z976⟩,⟨(R (R Z1317 u89 89) u122 122),Z2425,Z3875,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1566,Z2811,Z4068⟩,⟨(R u71 Z726 71),Z1831,(R (R Z3236 u59 59) u64 64),Z4144⟩,⟨Z1043,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3652,Z1043⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z2482 u108 108),Z3929,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z510,Z1617,Z2854,Z4086⟩,⟨(R (R Z840 u89 89) u113 113),(R u6 Z1912 6),Z3317,Z4161⟩,⟨Z1105,(R u125 Z2316 125),Z3758,Z1105⟩,⟨Z1402,(R (R Z2641 u113 113) u123 123),(R Z4012 u126 126),Z1402⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
