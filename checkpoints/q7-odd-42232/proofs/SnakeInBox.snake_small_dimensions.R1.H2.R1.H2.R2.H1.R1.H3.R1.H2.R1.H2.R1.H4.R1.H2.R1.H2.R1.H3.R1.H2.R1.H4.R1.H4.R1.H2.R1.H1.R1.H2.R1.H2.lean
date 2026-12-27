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
private def s2174531 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12214255633) (lf 286725) (lf 286725)) (lf 12684992677) (lf 8781650092566125297862) (lf 1720444884026638398)) (node (node (lf 1450129) (lf 12080332852) (lf 1450129) (lf 1450129)) (lf 66524816023607) (lf 53332555817045) (lf 3457325)) (node (node (lf 50031738707987) (lf 123159664394326) (lf 50031738707987) (lf 50031738707987)) (lf 69823350956079) (lf 130857454854342) (lf 3424613)) (node (lf 1368103) (lf 56630687883331) (lf 62129856897103) (lf 13422862408))) (node (node (node (lf 1351813) (lf 1187940) (lf 1351813) (lf 1351813)) (lf 16040452263) (lf 8265082710607389065360) (lf 3227907)) (node (node (lf 117110136348821) (lf 126456051843126) (lf 117110136348821) (lf 117110136348821)) (lf 106115288719529) (lf 69825498701915) (lf 3309885)) (node (node (lf 1302559) (lf 15033253984) (lf 1302559) (lf 1302559)) (lf 11806208975238779568176) (lf 66528037642341) (lf 3408241)) (node (lf 100617059377319) (lf 8486430125394151096454) (lf 131407076245678) (lf 16107217008))) (node (node (node (lf 237585) (lf 109961363914776) (lf 237585) (lf 237585)) (lf 7084346957107568115856) (lf 1540282755446259734) (lf 3211535)) (node (node (lf 100615582834835) (lf 1032250) (lf 100615582834835) (lf 100615582834835)) (lf 7084382990303170461848) (lf 123160269340830) (lf 3342663)) (node (node (lf 53328528777241) (lf 136355548954736) (lf 53328528777241) (lf 53328528777241)) (lf 9445602264933327044768) (lf 136905372803273) (lf 3506553)) (node (lf 128104447402149) (lf 1044949476249731208) (lf 9445818463007429755056) (lf 475143))) (node (node (node (lf 1433745) (lf 116559507521576) (lf 1433745) (lf 1433745)) (lf 1396149973103861798) (lf 53332287332425) (lf 3277083)) (node (node (lf 84628054252200188107210772) (lf 13422592072) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11658630518499183001628) (lf 1013431976714698912) (lf 3539287)) (node (lf 11208532131) (lf 97926681115943859833552900) (lf 62129722712141) (lf 1187845)) (node (lf 11678351531) (lf 14832738501) (lf 140754200363192) (lf 15435874311)))) (node (node (node (node (lf 1597575) (lf 12885426193) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 53331750395977) (lf 17248952545)) (node (node (lf 1812127763) (lf 12080463924) (lf 1812127763) (lf 1812127763)) (lf 35737953542185) (lf 12839366271999003951132) (lf 3391797)) (node (node (lf 10470252690) (lf 131955757547606) (lf 10470252690) (lf 10470252690)) (lf 69823216705567) (lf 130857387475110) (lf 3457383)) (node (lf 30239724216359) (lf 98531217821735768159698950) (lf 69826438324327) (lf 14362386518))) (node (node (node (lf 188423) (lf 1187946) (lf 188423) (lf 188423)) (lf 62125695688745) (lf 1744981) (lf 3449251)) (node (node (lf 17044108140563) (lf 12214845494) (lf 17044108140563) (lf 17044108140563)) (lf 136901614297257) (lf 53332690001951) (lf 3440961)) (node (node (lf 10805829783) (lf 15435874404) (lf 10805829783) (lf 10805829783)) (lf 11806208974138999439392) (lf 66527500738601) (lf 3506545)) (node (lf 127005875298467) (lf 99135164195684672269221896) (lf 62129454063665) (lf 1089662))) (node (node (node (lf 1286289) (lf 123155503644696) (lf 1286289) (lf 1286289)) (lf 33538661720085) (lf 14430027926) (lf 3424531)) (node (node (lf 118209782161559) (lf 12885639232) (lf 118209782161559) (lf 118209782161559)) (lf 33539064422427) (lf 53332690051161) (lf 3490121)) (node (lf 106113677910169) (lf 5033730115) (lf 1117024664621465768) (lf 3416479)) (node (lf 128104447385737) (lf 58829979607107) (lf 827477) (lf 13422362631))) (node (node (node (lf 1695879) (lf 11275108392) (lf 1695879) (lf 1695879)) (lf 105015642742935) (lf 66526963769417) (lf 3522851)) (node (node (lf 88520954929301) (lf 136352864600136) (lf 88520954929301) (lf 88520954929301)) (lf 12953559213) (lf 1153045214430625952) (lf 3178845)) (node (lf 55528088969251) (lf 117111747322053) (lf 62129722662989) (lf 10201636888)) (node (lf 3288703013) (lf 5436465227) (lf 1941725) (lf 16107044871)))) (node (node (node (node (lf 873787397950718084) (lf 14228267092) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 101553310987325458780586000) (lf 141303956250817)) (node (node (lf 1220629) (lf 12214288438) (lf 1220629) (lf 1220629)) (lf 66524816023593) (lf 15101305037) (lf 3424567)) (node (node (lf 6241394717) (lf 819290) (lf 6241394717) (lf 6241394717)) (lf 105565935550638) (lf 57731273498697) (lf 3391851)) (node (lf 56628003266595) (lf 118211393167559) (lf 69826438291535) (lf 15033475168))) (node (node (node (lf 1237127) (lf 16644186232) (lf 1237127) (lf 1237127)) (lf 62126769446957) (lf 14295793812) (lf 3383707)) (node (node (lf 47830836387863) (lf 14362001466) (lf 47830836387863) (lf 47830836387863)) (lf 136902151184565) (lf 52232909938719) (lf 3547567)) (node (node (lf 12819095703) (lf 1032292) (lf 12819095703) (lf 12819095703)) (lf 141300197744817) (lf 62129453998121) (lf 3309941)) (node (lf 1384489) (lf 114912455614661) (lf 13577312605488510795824) (lf 10200743943))) (node (node (node (lf 1679517) (lf 131951596797976) (lf 1679517) (lf 1679517)) (lf 103915996881045) (lf 48934106603593) (lf 3375385)) (node (node (lf 6715326495144419672198) (lf 12885770304) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1414164371814563866) (lf 12986944728738600517712) (lf 3178833)) (node (lf 123708011454617) (lf 111063963566275) (lf 61030211084331) (lf 3441023)) (node (lf 8560118009301034123400) (lf 5436448843) (lf 2039929) (lf 14362001415))) (node (node (node (lf 927837191354318982) (lf 136350717116456) (lf 927837191354318982) (lf 927837191354318982)) (lf 855785096552431766) (lf 52233044189259) (lf 3211559)) (node (node (lf 828746454143238280) (lf 123159530176596) (lf 828746454143238280) (lf 828746454143238280)) (lf 864795044384964764) (lf 13134568226422339960868) (lf 3408225)) (node (lf 88255274414894044026257412) (lf 954875284410613892) (lf 16175177901) (lf 12080685108)) (node (lf 7315365933) (lf 14027448523) (lf 17248788669) (lf 1032199)))) (node (node (node (node (lf 303109) (lf 1187930) (lf 303109) (lf 303109)) (lf 12819243183) (lf 123709085556937) (lf 3162371)) (node (node (lf 117110136283283) (lf 117659958689846) (lf 117110136283283) (lf 117110136283283)) (lf 106115288719541) (lf 1008927826794610844) (lf 3178809)) (node (node (lf 14832378013) (lf 16643981402) (lf 14832378013) (lf 14832378013)) (lf 1581121) (lf 62129454243881) (lf 3539307)) (node (lf 88859811120685952352403462) (lf 127007486173379) (lf 131957436235982) (lf 15436128358))) (node (node (node (lf 110512261243017) (lf 98966247473176) (lf 110512261243017) (lf 110512261243017)) (lf 106114751766697) (lf 1540282755513507910) (lf 3260685)) (node (node (lf 47832447049751) (lf 15435874362) (lf 47832447049751) (lf 47832447049751)) (lf 106115288604825) (lf 69825364418591) (lf 3342661)) (node (node (lf 1318945) (lf 15436071014) (lf 1318945) (lf 1318945)) (lf 7121298999747529801888) (lf 132506789404841) (lf 3408249)) (node (lf 89464347826477860678582280) (lf 114912455598217) (lf 9445818464107210014896) (lf 12080021511))) (node (node (node (lf 385041) (lf 100066832859176) (lf 385041) (lf 385041)) (lf 103366241058964) (lf 53332287348761) (lf 3490073)) (node (node (lf 1253401) (lf 116561655005256) (lf 1253401) (lf 1253401)) (lf 35738222026781) (lf 12986944727638820388896) (lf 3408215)) (node (lf 8265006124671490523280) (lf 46734412161093) (lf 1630362445917274154) (lf 57349)) (node (lf 58827831877675) (lf 6241787981) (lf 17181909224) (lf 15033171975))) (node (node (node (lf 401425) (lf 105565196386356) (lf 401425) (lf 401425)) (lf 31339772813353) (lf 12765570287955624935450) (lf 3424553)) (node (node (lf 50029859676187) (lf 131955623329876) (lf 50029859676187) (lf 50029859676187)) (lf 35738356244511) (lf 1612345848116068390) (lf 3514795)) (node (lf 99517413531813) (lf 47834058006599) (lf 69826572574827) (lf 1089594)) (node (lf 15906218155) (lf 14966972619) (lf 210015244632126) (lf 11274616849))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12215001142) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 1712209) (lf 17249018097)) (node (node (lf 1712273) (lf 123157382692916) (lf 1712273) (lf 1712273)) (lf 31339772715033) (lf 53332555817037) (lf 3522863)) (node (node (lf 10404224882845128286226) (lf 14362116182) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823350956063) (lf 130857454854310) (lf 3359079)) (node (lf 25841275035683) (lf 56630687948871) (lf 62129856897071) (lf 14227767301))) (node (node (node (lf 1613957) (lf 15435874321) (lf 1613957) (lf 1613957)) (lf 16040583343) (lf 8855378520966094717072) (lf 3260675)) (node (node (lf 6641530511650192507012) (lf 12214681654) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115288719513) (lf 53332690034719) (lf 3350935)) (node (node (lf 4228128799) (lf 131956428636256) (lf 4228128799) (lf 4228128799)) (lf 11806208975238779568160) (lf 62129454227529) (lf 3441009)) (node (lf 127005338443943) (lf 8486466157489704943750) (lf 1974385) (lf 16643981317))) (node (node (node (lf 368657) (lf 116558433779736) (lf 368657) (lf 368657)) (lf 8855234388183685070992) (lf 122609976533143) (lf 3244303)) (node (node (lf 118207768879251) (lf 109964048269376) (lf 118207768879251) (lf 118207768879251)) (lf 9150449853405433594024) (lf 123160269275294) (lf 3375433)) (node (node (lf 53330676293661) (lf 16107159664) (lf 53330676293661) (lf 53330676293661)) (lf 9445602263833815416992) (lf 136905372803241) (lf 3539321)) (node (lf 101716168335497) (lf 1663051) (lf 991333) (lf 1105978))) (node (node (node (lf 1695889) (lf 117659019165736) (lf 1695889) (lf 1695889)) (lf 1396149973103861782) (lf 66526963769429) (lf 3490079)) (node (node (lf 84628054252196339615170568) (lf 126457259802696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115557138605) (lf 1153045214564941984) (lf 3359067)) (node (lf 11476983971) (lf 112713432342723) (lf 62129722712109) (lf 1089553)) (node (lf 11678343330) (lf 15906480325) (lf 2105581) (lf 15436144742)))) (node (node (node (node (lf 1335443) (lf 12886089792) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 62127843418185) (lf 17248952513)) (node (node (lf 1234000593027235859) (lf 131953475846196) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 35737953542169) (lf 123709890928845) (lf 3473717)) (node (node (lf 4093878299) (lf 136353804124246) (lf 4093878299) (lf 4093878299)) (lf 69823216672799) (lf 1908841) (lf 3506535)) (node (lf 56628003282983) (lf 113812943986883) (lf 61030076833839) (lf 737285))) (node (node (node (lf 319495) (lf 16107044881) (lf 319495) (lf 319495)) (lf 62126769446959) (lf 121510330671253) (lf 3482023)) (node (node (lf 30238247673875) (lf 12885426234) (lf 30238247673875) (lf 30238247673875)) (lf 136901614297241) (lf 69825498701903) (lf 3473729)) (node (node (lf 12819112095) (lf 868452) (lf 12819112095) (lf 12819112095)) (lf 106115691421857) (lf 57731139051561) (lf 3539313)) (node (lf 6715398561535624495238) (lf 99135754527523827993837576) (lf 13577312605488510992464) (lf 1187847))) (node (node (node (lf 1417361) (lf 10201366552) (lf 1417361) (lf 1417361)) (lf 11363464596172608667668) (lf 122060220711062) (lf 3490067)) (node (node (lf 118208171532435) (lf 123158187999296) (lf 118208171532435) (lf 118208171532435)) (lf 1414164371881812010) (lf 53332690051105) (lf 3539273)) (node (lf 123708011454623) (lf 5033746499) (lf 1080992019110232232) (lf 3359103)) (node (lf 6789194545579406164104) (lf 12175328513094859710530) (lf 827445) (lf 13422878792))) (node (node (node (lf 1433759) (lf 126455112319016) (lf 1433759) (lf 1433759)) (lf 104465954168998) (lf 53332287234073) (lf 3178789)) (node (node (lf 101715094462613) (lf 13422805064) (lf 101715094462613) (lf 101715094462613)) (lf 12953559197) (lf 7315726437) (lf 3342685)) (node (lf 55528357437477) (lf 7822338331541218279556) (lf 62129722662957) (lf 11274616837)) (node (lf 4094042157) (lf 5436465223) (lf 1941693) (lf 16107233392)))) (node (node (node (node (lf 1089541) (lf 14362001425) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 101553901283135817486237712) (lf 141303956119745)) (node (node (lf 46732801155093) (lf 105565330604086) (lf 46732801155093) (lf 46732801155093)) (lf 66524816023577) (lf 15101304989) (lf 3473719)) (node (node (lf 6241624093) (lf 15435874394) (lf 6241624093) (lf 6241624093)) (lf 105565935550622) (lf 57731273498665) (lf 3441003)) (node (lf 56628540137507) (lf 127007486189767) (lf 69826438291503) (lf 819205))) (node (node (node (lf 1368199) (lf 1032209) (lf 1368199) (lf 1368199)) (lf 62126769446953) (lf 120960574849172) (lf 3178765)) (node (node (lf 47832447000599) (lf 737338) (lf 47832447000599) (lf 47832447000599)) (lf 101716973658265) (lf 69825364451407) (lf 3391811)) (node (node (lf 14966579351) (lf 15435907174) (lf 14966579351) (lf 14966579351)) (lf 106115557171361) (lf 66527500509225) (lf 3342709)) (node (lf 89462576903014139050622984) (lf 128106595147973) (lf 13577312605488242360368) (lf 10201653272))) (node (node (node (lf 1679533) (lf 136349643374616) (lf 1679533) (lf 1679533)) (lf 103366442524836) (lf 66526426882133) (lf 3408153)) (node (node (lf 7895918115861830975622) (lf 131954281152576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548349) (lf 12986944728738600517664) (lf 3211601)) (node (lf 7084274890716363292816) (lf 1613893) (lf 59930564976683) (lf 3473791)) (node (lf 8560118009301034107016) (lf 5167996997) (lf 8121032793) (lf 14362402902))) (node (node (node (lf 1187857) (lf 11275321384) (lf 1187857) (lf 1187857)) (lf 104465886920854) (lf 51133398212635) (lf 3227943)) (node (node (lf 828750302635278472) (lf 14227898452) (lf 828750302635278472) (lf 828750302635278472)) (lf 1564735) (lf 1892455) (lf 3440993)) (node (lf 95119098552483) (lf 1630279) (lf 131957301805228) (lf 12214255621)) (node (lf 90673421238059478307651620) (lf 14027448519) (lf 140753327849660) (lf 1106046)))) (node (node (node (node (lf 565253) (lf 15033171985) (lf 565253) (lf 565253)) (lf 16040468655) (lf 132505178579145) (lf 3187075)) (node (node (lf 99516339658901) (lf 12214550582) (lf 99516339658901) (lf 99516339658901)) (lf 101717107974313) (lf 1826911) (lf 3391803)) (node (node (lf 12684861589) (lf 1032282) (lf 12684861589) (lf 12684861589)) (lf 35738356260913) (lf 66527500755017) (lf 3342701)) (node (lf 96218610196643) (lf 127008023044291) (lf 131957436235950) (lf 868357))) (node (node (node (lf 6198790635083801870468) (lf 100065759117336) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132503030833321) (lf 1540282755513507862) (lf 3293453)) (node (node (lf 84022336846697872777953286) (lf 868410) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136902151184553) (lf 123710025162959) (lf 3162439)) (node (node (lf 35736342749209) (lf 16107044970) (lf 35736342749209) (lf 35736342749209)) (lf 9445602264933595545776) (lf 136904835915977) (lf 3424633)) (node (lf 89464347826477860678565896) (lf 936859236700815496) (lf 8892402629997261095088) (lf 12080701492))) (node (node (node (lf 647185) (lf 11274764328) (lf 647185) (lf 647185)) (lf 846777897163456660) (lf 66526426882121) (lf 3522841)) (node (node (lf 31338296188951) (lf 117661166649416) (lf 31338296188951) (lf 31338296188951)) (lf 35738221977645) (lf 141302345490641) (lf 3424599)) (node (lf 1335331) (lf 55530505183301) (lf 1630363545428901930) (lf 1105925)) (node (lf 58827831894059) (lf 14027432139) (lf 140754200363192) (lf 15033491552))) (node (node (node (lf 663569) (lf 109963242962996) (lf 663569) (lf 663569)) (lf 31339772813337) (lf 1558296054712582170) (lf 3457321)) (node (node (lf 50031738724379) (lf 136353669906516) (lf 50031738724379) (lf 50031738724379)) (lf 69823350956091) (lf 13208364209916567142438) (lf 3539297)) (node (lf 774711505958748292) (lf 56630151028807) (lf 62129856929871) (lf 12885426181)) (node (lf 11879686309) (lf 14966972615) (lf 210015244501054) (lf 11275477032))))) (node (node (node (node (node (lf 1204359) (lf 475153) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 53331750412361) (lf 17249018081)) (node (node (lf 1204243) (lf 12080414772) (lf 1204243) (lf 1204243)) (lf 66524279136297) (lf 53332555816989) (lf 3211569)) (node (node (lf 10404368998033204142098) (lf 126458199326806) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705591) (lf 127558852591782) (lf 3408231)) (node (lf 30239321546787) (lf 98530627489893313900199942) (lf 69826572574799) (lf 14228168788))) (node (node (node (lf 1105927) (lf 15436226662) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 8855446076609906966672) (lf 3326211)) (node (node (lf 7822122132367603810436) (lf 131953610063926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136902151184567) (lf 53332690001999) (lf 3375425)) (node (node (lf 86441664369572614550798358) (lf 136354475212896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11806208975238779502624) (lf 62129454227497) (lf 3457393)) (node (lf 127005875314855) (lf 1646665) (lf 62129722695729) (lf 16644087928))) (node (node (node (lf 630801) (lf 117657945423896) (lf 630801) (lf 630801)) (lf 8855301943827497320592) (lf 14899929286) (lf 3293455)) (node (node (lf 100615985504407) (lf 116561118134336) (lf 100615985504407) (lf 100615985504407)) (lf 9150449853405433495704) (lf 122609909481630) (lf 3424585)) (node (node (lf 53330676293657) (lf 16644030584) (lf 53330676293657) (lf 53330676293657)) (lf 1597507) (lf 132506789159081) (lf 3187075)) (node (lf 128104447402121) (lf 58829979623499) (lf 991317) (lf 12885426183))) (node (node (node (lf 1302663) (lf 11275026472) (lf 1302663) (lf 1302663)) (lf 1396146674501730326) (lf 53332287332377) (lf 3522847)) (node (node (lf 84628054252200188107210760) (lf 13422641224) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115557138589) (lf 9445746397716005126304) (lf 3391835)) (node (lf 93469629776035) (lf 117111478853827) (lf 59930565189709) (lf 1187973)) (node (lf 1417261) (lf 15906611405) (lf 2105565) (lf 868359)))) (node (node (node (node (lf 1597587) (lf 13422960712) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 62128917192781) (lf 17248821441)) (node (node (lf 10134659219) (lf 136351522422836) (lf 10134659219) (lf 10134659219)) (lf 31339638497305) (lf 15101305045) (lf 3359031)) (node (node (lf 6241361947) (lf 14362329174) (lf 6241361947) (lf 6241361947)) (lf 106115691372719) (lf 62129454243941) (lf 3539303)) (node (lf 56628540153895) (lf 118210990497987) (lf 69826438324303) (lf 1089626))) (node (node (node (lf 581639) (lf 16107315312) (lf 581639) (lf 581639)) (lf 35737416605737) (lf 14765695172) (lf 3514795)) (node (node (lf 47830433718291) (lf 13422362682) (lf 47830433718291) (lf 47830433718291)) (lf 106115288703145) (lf 69825498701855) (lf 3506497)) (node (node (lf 14966595743) (lf 16107044964) (lf 14966595743) (lf 14966595743)) (lf 141300197744829) (lf 66528037642313) (lf 3195253)) (node (lf 8486285992611741450374) (lf 99135754527527676485877768) (lf 13577312605488510992432) (lf 1105937))) (node (node (node (lf 1679505) (lf 126454038577176) (lf 1679505) (lf 1679505)) (lf 103916265447573) (lf 122060220711062) (lf 3162391)) (node (node (lf 118209782145171) (lf 12885721152) (lf 118209782145171) (lf 118209782145171)) (lf 1414164371881811994) (lf 53332555800657) (lf 3195211)) (node (lf 106113677893785) (lf 1450199766641705027) (lf 1117020816129196200) (lf 3383707)) (node (lf 8560081976655523119240) (lf 113813212455107) (lf 696373) (lf 14227767303))) (node (node (node (lf 1695903) (lf 11275157544) (lf 1695903) (lf 1695903)) (lf 104465954168982) (lf 66526963769369) (lf 3195173)) (node (node (lf 101715631349909) (lf 117661971955796) (lf 101715631349909) (lf 101715631349909)) (lf 12685058221) (lf 7315693605) (lf 3318163)) (node (lf 55528894308389) (lf 918844288368394372) (lf 13429734148748914294828) (lf 11275378728)) (node (lf 7315267629) (lf 5302214727) (lf 1810621) (lf 16643981319)))) (node (node (node (node (lf 73733) (lf 14362484822) (lf 73733) (lf 73733)) (lf 91277957943850287122169894) (lf 101553901350691461298487312) (lf 141303419248833)) (node (node (lf 99516071190675) (lf 109963377180726) (lf 99516071190675) (lf 99516071190675)) (lf 66524279021593) (lf 14832804045) (lf 3506487)) (node (node (lf 10805813397) (lf 868442) (lf 10805813397) (lf 10805813397)) (lf 105565935485086) (lf 66528037642343) (lf 3457387)) (node (lf 56628540203047) (lf 127008023060679) (lf 132507192058063) (lf 1089636))) (node (node (node (lf 1630343) (lf 1187966) (lf 1630343) (lf 1630343)) (lf 91882494582086001678942224) (lf 120960574849172) (lf 3195149)) (node (node (lf 47830836371475) (lf 15033172026) (lf 47830836371475) (lf 47830836371475)) (lf 136901614280873) (lf 69825364451359) (lf 3424579)) (node (node (lf 14966841503) (lf 131956831289446) (lf 14966841503) (lf 14966841503)) (lf 141300197728441) (lf 136905372803303) (lf 3252619)) (node (lf 89464347790445215167578120) (lf 110514274869385) (lf 13577312604388730732592) (lf 11274616839))) (node (node (node (lf 918828892453732484) (lf 10201579544) (lf 918828892453732484) (lf 918828892453732484)) (lf 103366442524820) (lf 53332287348809) (lf 3424537)) (node (node (lf 7896026202252887867526) (lf 136352327729216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 35738222026805) (lf 12986944728738600452128) (lf 3342673)) (node (lf 8264866511433774596240) (lf 46734143692867) (lf 1630363545496281162) (lf 3506559)) (node (lf 1400875) (lf 7315497035) (lf 1693419987324829752) (lf 737287))) (node (node (node (lf 139273) (lf 100067638165556) (lf 139273) (lf 139273)) (lf 1515577) (lf 1558297154291458122) (lf 3309863)) (node (node (lf 828750302635262088) (lf 126458065109076) (lf 828750302635262088) (lf 828750302635262088)) (lf 35738356244535) (lf 1612349146718330950) (lf 3473761)) (node (lf 99517145063587) (lf 43435608825923) (lf 1957999) (lf 12214902838)) (node (lf 11879686315) (lf 14966989007) (lf 69826438225983) (lf 10200743953)))) (node (node (node (node (lf 1122437) (lf 15033573472) (lf 1122437) (lf 1122437)) (lf 16040452267) (lf 132506252353741) (lf 3195139)) (node (node (lf 117108525703317) (lf 123157516910646) (lf 117108525703317) (lf 117108525703317)) (lf 101717107974297) (lf 53332690034775) (lf 3522875)) (node (node (lf 14832345237) (lf 15033204832) (lf 14832345237) (lf 14832345237)) (lf 35738356260897) (lf 66527500754985) (lf 3285391)) (node (lf 100616656707747) (lf 127008023109831) (lf 131957436039342) (lf 1089642))) (node (node (node (lf 7379382255801213173892) (lf 10201022488) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132504104607917) (lf 1540279456911376406) (lf 3326221)) (node (node (lf 84023517546408279781031942) (lf 16107044922) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 136902151184537) (lf 123710025162911) (lf 3211591)) (node (node (lf 53328528793625) (lf 16643981418) (lf 53328528793625) (lf 53328528793625)) (lf 9445602264933595545760) (lf 136904835915945) (lf 3449251)) (node (lf 101716168335525) (lf 1044945627757707400) (lf 9445818464107209818288) (lf 12214255623))) (node (node (node (lf 9961593105864873607174) (lf 105564391079976) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1499191) (lf 48934106505241) (lf 3195163)) (node (node (lf 48930482233367) (lf 13422510152) (lf 48930482233367) (lf 48930482233367)) (lf 35738221977629) (lf 141302345474209) (lf 3473751)) (node (lf 2886000675) (lf 55531042054213) (lf 1941613) (lf 1089543)) (node (lf 58827831861283) (lf 14027432133) (lf 17181909176) (lf 819207))) (node (node (node (lf 1187977) (lf 116560312827956) (lf 1187977) (lf 1187977)) (lf 35737953558569) (lf 1558297154224209946) (lf 3506473)) (node (node (lf 50029859659795) (lf 14228111444) (lf 50029859659795) (lf 50029859659795)) (lf 35738356211743) (lf 131407277777095) (lf 3375461)) (node (lf 810740302977712260) (lf 56630687899719) (lf 62129856929839) (lf 12885991488)) (node (lf 12685025453) (lf 16040714439) (lf 1720444884026638398) (lf 12080021521))))) (node (node (node (node (node (lf 1335431) (lf 1187898) (lf 1335431) (lf 1335431)) (lf 8707709976289488486564) (lf 62128917192783) (lf 17249018049)) (node (node (lf 1543675923) (lf 126455917625396) (lf 1543675923) (lf 1543675923)) (lf 66524279136281) (lf 12839352759550854397980) (lf 3309873)) (node (node (lf 10604478619) (lf 14362165334) (lf 10604478619) (lf 10604478619)) (lf 69823216705583) (lf 1071984270166769830) (lf 3424615)) (node (lf 56627600613411) (lf 98531217785703672605851654) (lf 69826572574767) (lf 14362001413))) (node (node (node (lf 73735) (lf 868369) (lf 73735) (lf 73735)) (lf 35737416622121) (lf 8855446076609772716176) (lf 3350935)) (node (node (lf 1237015) (lf 136351656640566) (lf 1237015) (lf 1237015)) (lf 101717107875993) (lf 69825498701911) (lf 3408193)) (node (node (lf 10805829787) (lf 15033417824) (lf 10805829787) (lf 10805829787)) (lf 11806208975238511067168) (lf 66527500738633) (lf 3482023)) (node (lf 100617059360931) (lf 99135754527527676485877828) (lf 62129722499121) (lf 1032197))) (node (node (node (lf 9887797121271134814212) (lf 10201284632) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1482805) (lf 14899929238) (lf 3326223)) (node (node (lf 118208171548823) (lf 117660629778496) (lf 118208171548823) (lf 118208171548823)) (lf 34638710399019) (lf 1843297) (lf 3457353)) (node (lf 87045020344130017658339344) (lf 4765294659) (lf 136904835670185) (lf 3219847)) (node (lf 128104984289445) (lf 58829979639883) (lf 991285) (lf 12886007872))) (node (node (node (lf 1433735) (lf 123156577386536) (lf 1433735) (lf 1433735)) (lf 1396149973036613654) (lf 48933972287513) (lf 3277089)) (node (node (lf 84628054252200188107194376) (lf 131954818023496) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12953559221) (lf 1153045214564843680) (lf 3490139)) (node (lf 1351717) (lf 117111747289283) (lf 59930565189677) (lf 10200743941)) (node (lf 3288703019) (lf 8707854109071898132676) (lf 2105533) (lf 1106026)))) (node (node (node (node (lf 1597603) (lf 14227767313) (lf 1597603) (lf 1597603)) (lf 3154468903) (lf 62128917192777) (lf 141303956250849)) (node (node (lf 84672462880915) (lf 12080627764) (lf 84672462880915) (lf 84672462880915)) (lf 35737953443865) (lf 123709890928797) (lf 3408183)) (node (node (lf 4093911069) (lf 15033172058) (lf 4093911069) (lf 4093911069)) (lf 106115691372703) (lf 66527500755045) (lf 3359083)) (node (lf 30239724199971) (lf 127007083520195) (lf 69826438324271) (lf 15033171973))) (node (node (node (lf 1122439) (lf 16643981329) (lf 1122439) (lf 1122439)) (lf 62125695672361) (lf 14765695124) (lf 3547567)) (node (node (lf 30238650343447) (lf 14227767354) (lf 30238650343447) (lf 30238650343447)) (lf 106115288703129) (lf 69825364451415) (lf 3522881)) (node (node (lf 14966579355) (lf 16643981412) (lf 14966579355) (lf 14966579355)) (lf 106115691389089) (lf 66528037642281) (lf 3277173)) (node (lf 8486322024707295297670) (lf 99135754527527676485861384) (lf 111225344864161882050265136) (lf 1187975))) (node (node (node (lf 1417373) (lf 10201415704) (lf 1417373) (lf 1417373)) (lf 101716973625493) (lf 53332287348821) (lf 3227927)) (node (node (lf 118209782210711) (lf 126456722931776) (lf 118209782210711) (lf 118209782210711)) (lf 11584834534455803985946) (lf 53332555800609) (lf 3342667)) (node (lf 123708011454621) (lf 13356277955) (lf 61030211084363) (lf 3408255)) (node (lf 8560118005452542083208) (lf 1679437) (lf 1675405038791065652) (lf 14228185172))) (node (node (node (lf 1695919) (lf 131952670539816) (lf 1695919) (lf 1695919)) (lf 101167352037526) (lf 66526426767385) (lf 3227941)) (node (node (lf 6789122479188201341064) (lf 14227816532) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685058205) (lf 59930162274341) (lf 3375457)) (node (lf 88253503491431971867082756) (lf 954873085387358340) (lf 16175177933) (lf 12080021509)) (node (lf 4094009381) (lf 7449731143) (lf 17248919741) (lf 16644104312)))) (node (node (node (node (lf 172037) (lf 737297) (lf 172037) (lf 172037)) (lf 11879702695) (lf 132506252353743) (lf 1157561459784024256)) (node (node (lf 117108257235091) (lf 116560447045686) (lf 117108257235091) (lf 117108257235091)) (lf 94300641405253634983526424) (lf 14832803997) (lf 3522871)) (node (node (lf 12684894365) (lf 16107044954) (lf 12684894365) (lf 12684894365)) (lf 105015575691422) (lf 62129454243913) (lf 3506539)) (node (lf 88859811084653856798556166) (lf 118211393151171) (lf 132507192058031) (lf 15435874309))) (node (node (node (lf 40134926082057) (lf 92369177608216) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783081) (lf 1761367) (lf 3244301)) (node (node (lf 47832446984211) (lf 819258) (lf 47832446984211) (lf 47832446984211)) (lf 136901614280857) (lf 69825364418639) (lf 3178821)) (node (node (lf 8191210140627843104918) (lf 136354877866086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197728417) (lf 132506789404873) (lf 3375481)) (node (lf 89464347826474012186542088) (lf 128107132035269) (lf 132507057856721) (lf 11275395112))) (node (node (node (lf 253969) (lf 98967321215016) (lf 253969) (lf 253969)) (lf 101167217803412) (lf 66526963769431) (lf 3473689)) (node (node (lf 7896026205551422750854) (lf 12885934144) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35738222026797) (lf 12986944728738332016672) (lf 3359063)) (node (lf 8265006124671624773776) (lf 55530236715075) (lf 1630363545496281130) (lf 3539327)) (node (lf 32438613270563) (lf 5436448837) (lf 141303956185273) (lf 1106010))) (node (node (node (lf 270353) (lf 12080070708) (lf 270353) (lf 270353)) (lf 35737953558581) (lf 1558297154291458074) (lf 3375401)) (node (node (lf 1269787) (lf 14227947604) (lf 1269787) (lf 1269787)) (lf 35738356244527) (lf 1612349146718330918) (lf 3490145)) (node (lf 99517413499043) (lf 47833655337027) (lf 62129856929895) (lf 475141)) (node (lf 11611234469) (lf 16040730831) (lf 210015244632158) (lf 10201735192)))) (node (node (node (node (lf 1220741) (lf 819217) (lf 1220741) (lf 1220741)) (lf 12819226791) (lf 132506252353737) (lf 3219847)) (node (node (lf 117110136316053) (lf 12214632502) (lf 117110136316053) (lf 117110136316053)) (lf 136901614297269) (lf 53332690034767) (lf 3277117)) (node (node (lf 14832607389) (lf 126458870415456) (lf 14832607389) (lf 14832607389)) (lf 35738356162593) (lf 57731273269289) (lf 3375473)) (node (lf 127004935774371) (lf 7896134315035445444742) (lf 1080995317645164718) (lf 16107044869))) (node (node (node (lf 7379454313395251101828) (lf 105563317338136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607913) (lf 12617996333166656798742) (lf 3162383)) (node (node (lf 87421443301523) (lf 16643981370) (lf 87421443301523) (lf 87421443301523)) (lf 136901614182553) (lf 123160269340878) (lf 3227975)) (node (node (lf 53330676293663) (lf 1032298) (lf 53330676293663) (lf 53330676293663)) (lf 9445602264933595480224) (lf 128108608430249) (lf 3473785)) (node (lf 92919941079177) (lf 1044949476249747592) (lf 9445818464106941382832) (lf 12214919222))) (node (node (node (lf 1302673) (lf 109962437656616) (lf 1302673) (lf 1302673)) (lf 34638307581975) (lf 66526426882073) (lf 3244315)) (node (node (lf 48932092846103) (lf 123158724870216) (lf 48932092846103) (lf 48932092846103)) (lf 11658617006051033448476) (lf 1153045214564942032) (lf 3490135)) (node (lf 1306066984232058915) (lf 97926090784102505085681668) (lf 62129722712165) (lf 139269)) (node (lf 96218878664867) (lf 14832771277) (lf 16712007864) (lf 1106020))) (node (node (node (lf 1319057) (lf 117659824472116) (lf 1319057) (lf 1319057)) (lf 35737953558553) (lf 1810525) (lf 3522857)) (node (node (lf 50031738740763) (lf 14362034262) (lf 50031738740763) (lf 50031738740763)) (lf 69823350956087) (lf 128108608413863) (lf 3391845)) (node (lf 810742502000967812) (lf 47834057990211) (lf 69826572574823) (lf 13422362629)) (node (lf 15906250925) (lf 16040845519) (lf 1720444884026638398) (lf 12080783412))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x251e2e185c511e5 0x23ec485844f1249 0x118c22989009293 0x23b422b88f088a7) (w 0x2472229c94908a6 0x24d2231c90308ae 0x24b24a4c50f0a42 0x25264a489290a2a)) (q (w 0x24bc49b850d1281 0x116c46f49499292 0x11a446d494b88ae 0x21624a5c94b1202) (w 0x253e449894d8522 0x23324a8c5c3113d 0x27c21849538b86 0x255e2e1891c92ab))) (q (q (w 0x10c24acc17504ad 0x324224495b8132 0x257e320805c92bb 0x17430e87470c81) (w 0x64c0ca89618006 0x258e1ca84448327 0x1a324b2c3050bf1 0x1d1431949678e9a)) (q (w 0x25a600180470c32 0x13da30cc6190005 0x187c31a496b8aee 0x18d6320861f808e) (w 0x98a320c18d04c1 0x1c9c384496d8166 0x13dc4b8c69312df 0x2dc0c9497384c2)))) (q (q (q (w 0x1d3433b49758172 0x25e6111807092ef 0x1412387c74d0e1d 0x155a4bdc19f0a7a) (w 0xff44bc497d8abe 0xadc2f8825492f3 0x14ec282497f813e 0x183c2ec4981872a)) (q (w 0xa7c13749838a6a 0x261e1738342930b 0x1dbc4c4c5cb0f25 0x26362e187929317) (w 0x1d4235fc7350d7d 0x264636d898f8e7a 0xeac364c62d0d91 0x2656158898a9327))) (q (q (w 0x1dfc4cbc3950891 0x266e15285dc9333 0x1cdc2ea499d8c0e 0xc34038499f8c62) (w 0x1d6c1528271061e 0xa942ed49a18ec2 0x1cd433949a38c0e 0x1d6402e81990c86)) (q (w 0x13d2000c75f0002 0x1d343a5419986f6 0x17542fc873706f7 0xad42ef46738afe) (w 0x1d7e30285dc8eb3 0x1524d2c6070bb9 0x8fc0e849a785d2 0x8fc1a149a98576))))) (q (q (q (q (w 0x26b614c826c9357 0x17ea4d7c49b088d 0xac42ed49b18942 0x17e42bf879e9367) (w 0x69413749b58c1e 0x25de4bb874a936f 0x584129832d0bb9 0x26144d6821f035a)) (q (w 0x1e4a4dcc2a50eb6 0x17da4ddc7830b92 0x1e7a4dec6310e96 0x26fe30885f70b0a) (w 0x14f44e0c2bb0bb5 0x27161b3842c9387 0x9b24e3c62b0cf5 0x6dc3b549c9853e))) (q (q (w 0xaa40d9876a9397 0xd0611f83408367 0x273617382990679 0x273e318874b0bf5) (w 0x1e8a4e8c3cd06a1 0x14d43cf498d931a 0x6340dd87970466 0x274e2858019002a)) (q (w 0x274c3b582b51315 0x19763a3865c93a7 0x1d624eac2ff04c1 0x6343b549d78a8e) (w 0x274a4ecc7970a8e 0x1cf435449d38cee 0x18a439d49db8e76 0x6044c089d893bb)))) (q (q (q (w 0x274a4efc5d913b3 0x17742ec849b139e 0x1d3435249d3888e 0xda421649e18d1a) (w 0x18a4348826093c7 0x126c2fd89e58ea2 0xe5422549e7888e 0x26d42fd87970936)) (q (w 0x26662358998936b 0x17e24f4c5410bb1 0x27943cf87970afe 0x27ae2ec85410a76) (w 0x11bc3c786130f45 0x263c2fc49ed88d6 0x1dfc4c98754931f 0x1be432c49ef8bf6))) (q (q (w 0x276415d85de8cb3 0xe543cb818d0ed6 0x259c33b49d98892 0x27ce2b8805493e3) (w 0x177237fc7490dfd 0x27d64c68995932a 0x1772344c7490d11 0x151c4e549f78562)) (q (w 0x272e00c80150a16 0x17624fcc29f0bb9 0xc3c13649fb8a6a 0x27fe31486f293fb) (w 0x194a500c21f00e1 0x54073824b0d12 0x1bba329c019002e 0x280e2fb868986f6)))))) (q (q (q (q (q (w 0x262a502c3950a01 0x1e3c3028a0793f2 0x1dcc22f84590f46 0x129c2fd4a098166) (w 0x28360d285029417 0x13da507c37d0871 0x13e2508c57f0a1a 0x151c3cb877f06fa)) (q (w 0x284e2858181034a 0x1c2a50ac57f09e9 0x264e509837d1326 0x17024f9c56f13e5) (w 0x12ac2ff4a138ade 0x2866302878e942f 0x286e4eb877f08d6 0x286c3b5818d13cd))) (q (q (w 0x6ec298877e943b 0x18a43a58679136a 0xc9c35286a90c62 0x1e3c307879f0466) (w 0x1dac50e87971332 0x262c00c80151436 0xbfc3d349b58f4e 0x37405389b5143b)) (q (w 0x279a06ec78701be 0x1e9c06f80a713a6 0x3763c380dd143a 0x18c43a589af0bf5) (w 0x286c3b581b70cee 0x142c0c08019002a 0x262c4c2829f0bbe 0xbec3bb49af8f4e)))) (q (q (q (w 0x29c4d787a7136b 0x3743b9878701be 0x17ec1bd86fc935f 0x19e639e86788dfb) (w 0x281a4e9c5910bed 0x37606e8773135e 0x272a4d7c9d904c1 0xa944d085df0302)) (q (w 0x177c15d876a9343 0x276427d89cb0a32 0x19dc38389a10ee6 0x1d2c3a886310c52) (w 0xdcc24d857f0bee 0x11241c884470f2e 0x1e9c3cf877f1332 0x184c30889ed0f1e))) (q (q (w 0x1dec05380df13ea 0x19fa06ec78701ba 0x3744c644fb8c5e 0x51450c40dd9412) (w 0x1d2c318865101ce 0x126c00b80150bf6 0x266614f876e8cff 0x111a4ecc9cf0ca1)) (q (w 0x1e1c06e80a70cfe 0x279e14f85de8cff 0x27b63bf840f075d 0x1dca33fc67f0f4d) (w 0x19dc34889a1135e 0x1d2c3a886310c52 0x112424d83fb0bf6 0x273c36149a1888e))))) (q (q (q (q (w 0x112424d83730752 0x103c00d8015088e 0x1e9c3cf89a10efe 0x1dec30986110f1e) (w 0x1e1c06e80a70cfe 0x1dea1d4c7a7136a 0xea61d4867f8c0e 0x1dac3b9818d13d5)) (q (w 0x14ec2a38a070f2e 0x26643b949a18bb2 0x544d089ee9333 0x26862ec850b0036) (w 0x26824d7c34f0741 0x277c3b949a186e6 0xeac3bf8a071396 0x6c00a867b0d8e))) (q (q (w 0x1764285844906e6 0xbfc1258998936b 0x39c3d389a1063a 0x26d431586570d16) (w 0x111c224849b0bba 0xea400c8017002a 0x92e05380dd0f0e 0xea412589950ef5)) (q (w 0xfec09a80708497 0x26140d08449088e 0x1dcc3b7876b1392 0x1d6c13f828b051e) (w 0x26e43b7431d8ec2 0x1dac141828d0ee6 0x1b121d4c53b0a8e 0xeac26b868b93fe)))) (q (q (q (w 0x142c1d4877f081e 0x112424d85df06e6 0x9d400d8015088e 0x1e3c3cf831d0ef6) (w 0xc743bd86130c22 0xea613a85dc863b 0x29c12580db063a 0x1daa06dc78701ba)) (q (w 0xb4c0db82530382 0x6042ef83230a16 0x27244c2829f05e6 0x6ca125c019002a) (w 0x101c2bf826d0002 0x17dc17983010636 0x1e9c25385fb09ae 0x1dbc32986030f3e))) (q (q (w 0x1d2c3b980190496 0x1bcc35486510c62 0x18ac33d86550c52 0x5400b80e70cae) (w 0x44e5877e8367 0x26fc183840f0afe 0x1ddc2fd84d70bee 0x1e9c3cf85df094e)) (q (w 0x6cc3bd8611054a 0x1944318874b0ee6 0x19ec32a86290de6 0x5c07386570c56) (w 0x51433f4001802a 0x1dca000ca190002 0x3740588001140e 0x606d80b3014e))))))) (q (q (q (q (q (q (w 0x14f43bf89930f2d 0x142c00d801513ae 0x14ec36189ec8367 0x5843a581ad0c62) (w 0x1e9c3cf82531416 0x184c308832d0f1e 0x6cc3b5828f0ef6 0x27244c282f3043e)) (q (w 0x142c3ad801b002a 0x19fa0d9c2750bbe 0x6ce0d9876f0516 0x1772125c40f09ad) (w 0x413a80dd0366 0x29c06d80b30ee6 0x17431386468003 0x37612f832681b7))) (q (q (w 0x26320d9c2ad1355 0xdf427a40018002 0xc6e11981ba84bf 0x10ba18ec74d0dad) (w 0x43b3809f12fe 0xadc2ee46279376 0x191e39e86da8c57 0x18aa329c9910871)) (q (w 0x189e00087670c4e 0x129c33dc2ff0bf5 0x1e8c313898a8cff 0x18c436b84388c4f) (w 0x25fe0c0826e8db7 0x14224c5c3051415 0x1654280498d8302 0x1b1e39386c69327)))) (q (q (q (w 0xcea0cdc19b039d 0xbd41914995847e 0x268617382549333 0x26ae15c815101e5) (w 0x26d60948131067d 0x26e64a284a11231 0x26ee288851310bd 0x26ec471852b10d5)) (q (w 0x239c295886e9377 0x272e01b80e6937f 0x21a24dfc9bf1259 0x23824efc5310a46) (w 0x26fc4ef885f0a4a 0xdae1f0836a937f 0x124e1f2849300a9 0x23a24c9c39d1325))) (q (q (w 0x168c2918949072a 0xa8413549eb925e 0x269e17589a693db 0x17f24f7c1a503a1) (w 0xf144b449f585f6 0x11d407d81010792 0x281e0ec81dd08ee 0x11a30cc61b0c31)) (q (w 0xbf4193461b8c66 0x18d402e4633827e 0x28260a283288c6b 0x1a4230ec7470c39) (w 0x1ffa50cc261131e 0x1d343284a1b8b96 0x1724408468d8d1a 0x287e0c684f8943b))))) (q (q (q (q (w 0x11fc510c3530865 0x289617a82629447 0x170c4184a278166 0x28ae14a85d49453) (w 0x13da516c2990685 0x103c2da4a2f8b12 0x28ce20785aa9463 0x39a51ac29f04a5)) (q (w 0x28de0a28037051e 0x13d251cc4a70bed 0x28f61be8a3b8b12 0xc8c317c62f0d5d) (w 0xbec4d846af8eae 0x29064038819147f 0x1422125c1450495 0x4f426b4a438352))) (q (q (w 0x291e15a85da948b 0x17da524c5a10b79 0xaa44f74a4b8af2 0x16b2526c08100fa) (w 0x2cc21d4a4f8466 0x20442e4882094a3 0x29560a284d294a7 0x1b5c31886ef09a5)) (q (w 0x18c605981450876 0x1cea36bc2330371 0x170c410473b93fe 0x1b7c37c869493ff) (w 0x28c4316872894af 0x296639e87068c5b 0x1cf43484a5b8ea2 0x19ea52ec7510d23)))) (q (q (q (w 0x13424f2c2ff13ca 0x29862308a5f881e 0xefa531c18d09ed 0x1f4532c3950a76) (w 0x1d442fb4a678106 0x16fa314c7070c52 0x20c04086030a6a 0x27fe4ff883094d3)) (q (w 0xb0e161809f0589 0x1342316c62d0ded 0x13d2535c40f08d2 0x12342614a6d8aee) (w 0x294e529806300be 0x29be06482ab01e5 0x3d2538c07f00fa 0x1d3438f4a73813e))) (q (q (w 0x16ac53bc74b14eb 0x3ac04680d094f3 0x1bba075c05f0f5e 0x29c21d4a7b863a) (w 0x1f415b8a7294fb 0x2640684a7f80fe 0x2a0602f87af013e 0x175237bc6f90ded)) (q (w 0x1cee0a284d30e76 0xf2a541c68909a5 0x14cc2ea4a859496 0x1c9c38484f4950f) (w 0xdf4384c4390dba 0x2a2e14f8a1a9513 0x1723a5c99f0e95 0xac44c346438c86)))))) (q (q (q (q (q (w 0x98a4c3c08100fe 0x294417f899f94ae 0x17da546c0b304fe 0x15fc1be8a8f8ca6) (w 0x2a4e17d85f89523 0x292a54ac7270e49 0x20b254bc57914f2 0x11bc2ea4a998afe)) (q (w 0x29fe53f87fe9537 0x17ea52fc45514bd 0x2a762868a1514b6 0x18403189fb1491) (w 0x155a524c0830102 0x1b943888a9f940e 0x1d84525874f0e92 0x15e42af87ab00e6))) (q (q (w 0x201c4148a49105a 0x206423f84a10bd2 0x1794246881d1042 0x1aae54a86aa80e7) (w 0x20a2039c0731069 0xd941d147618b12 0x1ebc03183bf0782 0x1b723d5c08300fa)) (q (w 0x1cc5144a4992de 0x1ce4108a1d1042 0x11361b980a70899 0x1b1234bc6b10d2d) (w 0x18444fb46c58e7a 0x2a8e30889fa9543 0x1d4432ac73d0ca9 0x1be43aa85f6954b)))) (q (q (q (w 0x1cf43804aa78dbe 0x2aa60de85048e03 0x1eaa555c2330b69 0x261c3ff47ab8a82) (w 0x1d1431f49878c0e 0x17342e588f28c7f 0x7c0118430955b 0x28060198a00955f)) (q (w 0x982558c543148d 0x2ad613e8ab385ea 0xbc255bc1350629 0x9aa55cc05100a6) (w 0x10e2196c335065a 0xcd625284d707d6 0x2aee24b849500a9 0x514433803711bd))) (q (q (w 0x1c1a55ec0e301c2 0x117421e4707931e 0x29e44b2443d8166 0x2afe25c85fa931f) (w 0xc46189806b0621 0xc4e0988135088d 0x10f6059899f0879 0x267e028804f0ae5)) (q (w 0x224a139c1a904e5 0x25942fc8ac185f6 0x2b162928a4e9587 0x1aea563c1a504d5) (w 0x170c47946bb8e8a 0x185420f85be9593 0x2b2e2a385de8b7f 0x21f2381ca750e05))))) (q (q (q (q (w 0x2b2447d4a75955a 0x2b362c485f69593 0x16b2567c99114a1 0x157c47b4ad194ee) (w 0x2b562a385da95a7 0x2b5e105820904c1 0x10fa30ec61d0005 0x2cc13d826514ae)) (q (w 0x1c9439386f495b3 0x2b6e25784388e4b 0x18ee02386ed0c75 0xd8256ec4ad0bf5) (w 0xd861d683af068e 0x139231fc63f00b9 0x1d243884adf883a 0x2b8601c80f48e23))) (q (q (w 0x141238ac7270e29 0x9ec4b64ae3869e 0x2b9e17985f895cb 0x2ba62dc83f70b81) (w 0x3ca575ca770bf1 0xa2c1914aed8072 0x840be4aef828a 0x5ee010817a82fb)) (q (w 0xdb2010c02102fd 0x8c1b8417f8046 0x6b601981ac86db 0x55a0d7c033035d) (w 0x204122415780fe 0x35e01880d6848b 0x3520d5c0330355 0xc406940d58062)))) (q (q (q (w 0x34601880d081a7 0x5521b8c03512f1 0xbc01e415580fe 0x56603f8158807b) (w 0x54a01dc02f0075 0x204120415380fe 0x90e04082428483 0x28a052c01f0149)) (q (w 0x20c211401f803e 0x108e04184248147 0x109a210c0830841 0xbc01f44258106) (w 0xdbe011836e807f 0xe7a1d0c0350741 0xd41d1439f806a 0x109e29e8a4c8747))) (q (q (w 0x26ba011c02306d5 0x1ec209436b806a 0x105603d84148827 0xd7a208c07b0821) (w 0xb41c3435f8036 0xe260168388870f 0x65a1c2c02d0709 0xa405d41978056)) (q (w 0x2f601480bc8177 0x5c20b7c01902dd 0x1dc0a341718032 0x8d603c8234828f) (w 0x25d20c9c02b0325 0x188400149758052 0x188e31180028c43 0x11a001c6250005)))))))) (q (q (q (q (q (q (q (w 0x18dc02346258c72 0x11e31e80468c6f 0x22a02ec64500b9 0x192404546398c96) (w 0x18f633181248117 0x57a092c6650249 0x1a040f9415f8cd2 0x856341821483e7)) (q (w 0xd32322c6b50699 0x1cc42e7434d8d66 0x192e39985ce8c93 0x173a331c72d0b9d) (w 0x1c9c0f945cf8e5e 0x199637c86de83e7 0x18e2334c6f90dcd 0x1be431e46398df2))) (q (q (w 0x196e358865a8c7b 0x492340c6b10d39 0x1ac40af41258d62 0x856358821482bf) (w 0x1a6a341c74d0dc5 0x1d24372469b8e92 0xd363a4834c8d3b 0x1912045c73d0115)) (q (w 0x1d1432646458e7a 0x19b63a3866c8c9b 0x198a358c7470d99 0x1cd432746638e8e) (w 0x19be39a866e8c9f 0x188a310c7350c41 0x1c7431246238e3a 0x176376805c8c4b)))) (q (q (q (w 0x11a001c6a30005 0xc400840478d46 0x1a603480108063 0x42351c75b0021) (w 0xbc0084025804a 0xce0198010805f 0x4201ac0350021 0x19c008406580ca)) (q (w 0x1ace3d6801080cf 0x4235ac7af0021 0x1f0c00846cd8fae 0x1b8e3db80108dbf) (w 0x42372c7df0021 0x1ecc00846e78fc6 0x1be63dd80108ddb 0x4238ec7cb0021))) (q (q (w 0x1fcc00847278fce 0x1cbe3f780108e5b 0x42398c7db0021 0x1f1c00847338f7e) (w 0x1cf63e780108e6b 0x423a2c7d30021 0x1403840118fd6 0x1e0038070800b)) (q (w 0xf2004c00900e1 0x7401d403d803a 0xfe00e803e8077 0x92009c0130d45) (w 0x7401740258eba 0xbe3b186b2803b 0x1b32038c7650d69 0x1de436f46a38f1a))))) (q (q (q (q (w 0x1ad63b686e28d67 0x1b9a366c7950dc9 0x1da437646df8f32 0x1b963b886f88dc7) (w 0x1c9a373c7810e39 0x1ea439646ed8f3a 0x1c763d2872e8df3 0x1cca393c7910e61)) (q (w 0x1df439a472d8eea 0x1cc63c2873c8e5f 0x42399c7890e89 0x143450a40118f42) (w 0x19ce28a86728e6b 0x1cf60a2828f0651 0x1d1617a827d0641 0x5ea3a3c53b0bbd))) (q (q (w 0x1d2612b82550402 0xaac425474d8132 0x1434435475b913e 0x22940a289988ebb) (w 0x9d415b829f10a2 0xd401985088ec7 0x242c22c88528ecb 0x2c3a64769924a)) (q (w 0x115c23688448e9b 0x1dc6066826c8edb 0x1dd6218811d0859 0x1db4480845f1091) (w 0x2474236884a8edb 0xa3c13e883a8ef3 0x216413f88368efb 0x1f401f477d8efa)))) (q (q (q (w 0x1494297892e807f 0x1da63b687688a5f 0x2494429846b11d1 0x237c23688408edb) (w 0x11a423788488f03 0x9923b6c76d0f02 0x1b425f478194ae 0x13f422444bf8982)) (q (w 0x130c03581330b3e 0x22a2260c4bf07fe 0x167e4398939143e 0x22423c4c3050bf5) (w 0x15523c6c8ab0cf6 0x292c45147918aee 0x2b023ccc789114a 0x224a3cec5fb0f12))) (q (q (w 0x1e323d0c2fb060a 0x51426a478d8f3a 0x1ea622e8a508f4b 0x1eb601a80310891) (w 0xfe61fd83f906a1 0x87610e822102c9 0x1ebe1438285106d 0x1ebc42c82951075)) (q (w 0x1ece059843e8f5f 0x1ede05082e504a9 0x1eee20684070c69 0x1efe42e852511a5) (w 0x1f0e1fa83fb077d 0x246a3e3c9b91249 0x1f2e493890d093a 0x1f3e25084a711fd)))))) (q (q (q (q (q (w 0x1f3c48784af1201 0x19744af47cb8f96 0x220424e887e8cbb 0xe00186c08fa7) (w 0x1b0601683ed070e 0x51e0a386250ccd 0x2a7a0f9c56703e5 0x1772333c6830e1e)) (q (w 0x1c35147d7857a 0x1a8e40c8009000a 0x2474481849d1221 0x1ec03b84d68fb7) (w 0x1f8e29d85d88fbf 0x25a23f3c40f0759 0xaac2ee47eb8202 0x8b40ec81f28fdf))) (q (q (w 0x18d20f9c16b05ae 0x10823f9c309060e 0x8cc518481987e6 0x25e61fe839e92d3) (w 0xc824ccc30504c5 0x1d5a4d7c2330512 0x282c57789b98c5e 0x15fc5018a60942b)) (q (w 0x293637b84d0943f 0x2a7e49d840f11c9 0x9b2560c18d145d 0x8cc1904af18192) (w 0x120c20484d095e7 0x111a57ac61b0813 0x14cc4704af78192 0x1f8431a4af98a52)))) (q (q (q (w 0x15e42d548239046 0x103c54b4afb881e 0xd1c1c44a978abe 0x2bfe053844695fb) (w 0x11ac2684b018936 0x29844284b03881e 0x2c16363865694c3 0x2c1e48f857f1245)) (q (w 0x16aa340c6810ead 0xeba206c569081a 0x140194b09806e 0x4b419f4b0b8012) (w 0x2c3e0598836961b 0x2332588c7d71095 0x15e44694b1385f6 0x15e44954b1591a2))) (q (q (w 0x15fc4674b17925a 0x1fdc53888149633 0x1e40dd4b1b9006 0xbd44544b1d80ea) (w 0x2c042fd4b1f91ae 0x2c86347874f04c6 0x2c8e49185791241 0x2812592c5891241)) (q (w 0xdcc1d34b278a6e 0x22242bc888a874f 0x222c2bf88869653 0x12dc32989d29657) (w 0x226044843a93a7 0x5c00a800101c5 0x5e048842e802b 0x24da596c40509ad))))) (q (q (q (q (w 0x21c21d4b2f8b12 0x2cce003871c9663 0x1b9259ac0070d69 0x1ffc0028009000e) (w 0x2cde0a283228dcb 0x2ce620283790759 0x2cee184830712bd 0x1f2259ec6550de5)) (q (w 0x1f9e01680270fce 0xdc1d68afd075d 0xb3434d86a6875f 0x6dc0b687dc8d4f) (w 0x2c2257ec0270056 0xf642694b3f86a6 0x148443443d989ae 0x2d0e01b83aa9683))) (q (q (w 0x16aa5a2c0fb08ed 0x135a205c40b0ac2 0x11542078a5f0222 0x2bbe16a8aee8223) (w 0x12145a24b4785f6 0xd3c1d9817e968b 0x2d261f984228767 0x10245a5c13d0c69)) (q (w 0xbec2fd4b4d89ae 0x26be16a89ae969f 0x1a0c3774b5185f6 0x10fc18e86c28d07) (w 0x1eee03d87ba96a7 0x2cda1bbc3770871 0x61c27b4b3785f6 0xa3c0a2832696ab)))) (q (q (q (w 0x2d6611785b496af 0x177a1d7c46b075d 0xb545794b5b8a6a 0x2d744dc85fa96bb) (w 0x20c2734b5d85f6 0x123421744e780fe 0x20c52984e896bf 0x13a2273c4e700fe)) (q (w 0x161c2fc4a53822a 0x1e42d94307860e 0x296412f4b6180f6 0x2d761448b5c96c7) (w 0x138c27483f50145 0x2c165828b0896cb 0x10bc218848b0765 0x2da6309899a96cf))) (q (q (w 0x2a3a5b5c6130fad 0x16f2547c58506f2 0xffc2d04b6d847a 0x2dc6257890296df) (w 0x13a25b9c4b30bed 0x117448545b78b6e 0xfec1b54b7588de 0x240184b778892)) (q (w 0xaa40e74b79800e 0xa7c1354b7b834a 0x1c002872696fb 0xf4c1af4b7f903a) (w 0xa7c14e876886bf 0x2e06096815287a7 0x2e0e4fa8a771589 0xefa1d1c34f0745))))))) (q (q (q (q (q (q (w 0xbbc02a4b85883e 0x27c12a4b8785da 0x94a5c5c2b71713 0x2e3617685f30406) (w 0x1e163c285c90f29 0x29423cac12d02ad 0x2cc13186950cca 0xef45a483c0971f)) (q (w 0x3c409481568783 0xdf45364b4981ea 0x1d1611987449723 0x55a5c9c2bf0bb9) (w 0x184c4fb40c7818e 0x2e5e2e2871c972b 0x2a3a5ccc49d14bd 0x43c1904a8f896e))) (q (q (w 0x161450b410f864e 0x2e6e05c843a942f 0x26525cec69704c9 0x189434f49958c16) (w 0xc2c0578262973f 0xc2e2c6863e815f 0x17825d0c1ab0a11 0x177a5d1c6110a82)) (q (w 0x4a406b4ba58a7a 0x2ea62bc85f8974f 0x12de25b83790871 0x98a4edc9db0645) (w 0xbf613b82fd0172 0x16ca0f4c1e90641 0x27ea5d5c233081e 0x2abc3c24bad8c06)))) (q (q (q (w 0x84410483208f0b 0x87e10f81ac8423 0x176a557c53d16f5 0x127421d4b7b8c0e) (w 0x2ec625785fa975f 0x25fa5d9c4af0875 0xbe4092497f814e 0x14e45064bb581fe)) (q (w 0x2ee62578a4a976f 0x1b325ddc0b301c1 0xad40bd4bbd8b86 0x1b7a5dfc25504b2) (w 0x2f062ba857f0eca 0xc5a5decbbd0e39 0x45412a4bc384de 0xb9c5e1833a978b))) (q (q (w 0x5ec1294bc38c16 0x19c5e1823f047a 0xb9c03280330062 0xac45de4bc38f0a) (w 0x5525e1cbc3178f 0x2f1c19d4bc98232 0xcbc5e24bcb85ce 0x19c18b432f85ce)) (q (w 0x9bc3c28bcb00ca 0x1e140198031178e 0x71c4e08bbc978b 0x19c5c6824304a6) (w 0x1e145e28bc305ce 0x1cc42ed8b969383 0x7ec1218abb038e 0x1e14033807104a6))))) (q (q (q (q (w 0x2f145e182e71382 0x1c9c236867280e3 0xc143b2848d0dbe 0x1be42ce86b3014a) (w 0x7fc0fd85f304b2 0x90c371872d009e 0xab415782990e3a 0x2f1403882750562)) (q (w 0x44173806700d2 0x2ef2038c7851786 0x2f02038c0710c0e 0x172c36641ff8f0a) (w 0x1c9e25785f68e3b 0x1523b2c3e302fd 0x1e144d340558f0a 0x27063c289f2934f))) (q (q (w 0x2aea249c7850925 0x1e1401a49f38f0a 0x1eb63c287ac806b 0x1a2019c7850065) (w 0x1e1401840698f0a 0x1963c280648063 0x2c2a033c78500cd 0x1e145bc4abb8f0a)) (q (w 0x1e163c28b869617 0x24125bcc2310c69 0x2cc4264b878c82 0x2e1c1308263031a) (w 0x27ce03989f2971b 0x9825cbc11b003d 0x143714bbd84ee 0x1b8e3fb80070012)))) (q (q (q (w 0x2f063b387f50c75 0x6600d801909e1 0x258c4cb813301a1 0x14004872c8037) (w 0x140a5e1c803000e 0x137a5e2c5390346 0xf142aa4bc7883e 0x47c02a4bcb8ac2)) (q (w 0x11745444bcd87ca 0x19a63348754979f 0x2f4615a82b70075 0x2925e9c53d0eb1) (w 0x4740118bd5801a 0x9bc10f826c8047 0x230456088ba843f 0x157c2aa4bd79122))) (q (q (w 0x2f6e11f85b897b3 0x10ba5eec29904a9 0x23406b4bdf813e 0x12da5f0c0f501e6) (w 0x17c5f04be3863a 0x2f3a03fc07f00fa 0x172c3724be58a2e 0x2a0e0a28a8297cf)) (q (w 0x104a544c45b1511 0xc0c1854be98da6 0xbfc4b64beb8602 0x139c30289fe97db) (w 0x27fe2bc8a9289cf 0xc6e01b828f0635 0x12e421d4bef8a62 0x8ac5bc44b98162)))))) (q (q (q (q (q (w 0x2fc62578a0e96f3 0x11644b68a570f65 0x130c22347b3894e 0x205421780eb17e7) (w 0xdcc15f87f70f66 0x1b941df85df04ee 0x17c03189d70a8e 0x2074041807d00c2)) (q (w 0x1cc40182ff09ce 0x14f40d781ca8107 0x3ac54085df0042 0x5fc007834f0892) (w 0x12c026842d085e 0x1cc040807d00c2 0x1f637784d6809b 0x129c17f8145139e))) (q (q (w 0x1fdc15f807e8103 0x13440a84550102 0x2074041880d081e 0x28a450e880309ce) (w 0x1fe3018ab0809b 0x18402f806317ce 0x136514804d105a 0x2b12040c4a10cf5)) (q (w 0x2072041c57915d6 0x2042075c4e71482 0x1ece2e485cb14fe 0x20b41198b570fee) (w 0x20c43b0882514d2 0x3ac3ab862f0b86 0xbfc273881d0aea 0x3ae401804d0ff6)))) (q (q (q (w 0xc9c1198bad1059 0x1fdc3ab81450c5e 0x139c40e87b30bf2 0x1343fd827d05fe) (w 0x27524e7c0eb1006 0x13dc520c70d0d2e 0x29a613e8513031a 0x28a253fc56b0c35)) (q (w 0x3ac5348825139e 0x136401804d0ff6 0x5ec12985e70bb9 0x286c14f826b0352) (w 0x18402f804b062a 0x6c42e188310632 0x5840bd404b809a 0x1fec2138a2881d7))) (q (q (w 0x1ffa025c04d0096 0x201c18a8b4716fa 0x207418c806100be 0x18bc27b818109ce) (w 0x17e43a8875714b2 0x13412e84371636 0x170c418804b104a 0x275c3a680d29007)) (q (w 0x20443ff829f130a 0x6042e485cb0f66 0x296412f84f7101a 0x205425385ff0ea2) (w 0x20942e188311006 0x139c40e805f0096 0xbec403404b809a 0x279c5f3404b8096))))) (q (q (q (q (w 0x142c031806100be 0x12e514804d0096 0xca2030c4ab1659 0x20920f8c1ed03e2) (w 0x203453387ff8ec2 0x207440a8b1b08d6 0x2a62401c25d09ce 0x1d1c3d5c8250f56)) (q (w 0x20343fb88110556 0x10dc22a8459089e 0x113e273881d1006 0x1d1a3d9c7b31451) (w 0x13450e87ab1516 0x1eae21b8a290096 0x6ec58484ef1461 0x1bd433c86c5152a))) (q (q (w 0x8cc20784d70de6 0x14ac01b828f028a 0xe7c1a7842c89df 0x1cc03185350a02) (w 0xeac0488a209007 0x1b6c32886c301ce 0x20b4401882506fa 0xa3c01b852b09de)) (q (w 0x113c03985750ff6 0x129c21b804d0096 0x20743d987f7028a 0x28a43d5880d09ce) (w 0x13421387fe889f 0x2872213ca290096 0x2fca213c427089e 0x139c02f8063019a)))) (q (q (q (w 0x20b42bc882880bf 0xa7c3b0882516b6 0x2874217805f003e 0x29c4039804b0092) (w 0x28a40268427102a 0x12e006801e8093 0x13613289f1036d 0x12440585cb130d)) (q (w 0x17e2c285b28093 0x12641a80491451 0x18e159809f15c1 0x962039c19d04d5) (w 0x2e7c16f4427813e 0x113e22b8bae85bf 0x1b14273cb3f0859 0x1d865ce870c8db7))) (q (q (w 0x1eae217808d088d 0x1ece04f82b304ad 0x7a3fbc53115f5 0x129c52547fb8016) (w 0xdc14781ba8fff 0x3944bf81b69007 0x982403c6550cf2 0x124410480b860a)) (q (w 0x20360038aba8093 0x24da408c0491401 0x1cba40ac871034a 0x12400380050012) (w 0x1400486de8e5f 0xd7a36fc049000e 0x165c5e243498692 0x20762c485f886bf))))))))) (q (q (q (q (q (q (q (q (w 0x1b02410c5171721 0x115459c46c18696 0x1cee149873a904b 0x2f923cbc7971045) (w 0x146c54448238aee 0x1664037859a9053 0x11b6236873a8b33 0x20322cdc27f17d9)) (q (w 0x33c223473b8092 0x20b6110873a901b 0x74a418c03903a1 0x4c41b841d38072) (w 0xefc1ee836c86e3 0xf6c211436d877a 0x1458543db87e2 0x143447343f18092))) (q (q (w 0x172c45b48358a22 0x261e13b8a2492ff 0x73a4e7c3fb1021 0x4fc3dd4a01833e) (w 0x27b60d089ec9437 0x1702133c30504cd 0x170c4424a1d8a8a 0x28c62a288309453)) (q (w 0x1112533c5891111 0x4540a94a718722 0x2a2600680d29503 0x11744108a49087d) (w 0x147c27c4a4986fa 0x129c5074a8b831a 0x1c2e385866508aa 0x17fa54cc2bb1349)))) (q (q (q (w 0x296c27b4abb85fe 0x11545074aeb8bfe 0x122c247805495f7 0x8840d5448f8092) (w 0x2c2e04680d08357 0xdc42814b1b888e 0xdc6024826f0a0a 0x2cb602480091669)) (q (w 0x2cd64a182ff11a5 0x2cce02480091665 0x175259cc20304b1 0x2e2259fc29308be) (w 0x12745074b91822e 0x1560248054973b 0xea01ec0490079 0x1244d3403b8092))) (q (q (w 0x270602489c0934f 0x22249c0490925 0x12400240098092 0x1e0248006800b) (w 0x2f423c2c0490f09 0x1245e64b9f8092 0x249424089188093 0x143c294886a978b)) (q (w 0x21a428e8928979b 0x6144ea4bcd979a 0x7bc0f44bd184fa 0x94c161825883d3) (w 0xb0e1e2863483df 0x240a5f6c15309c1 0x25e42824bf38b86 0x172c48149798a06))))) (q (q (q (q (w 0x5d41294bf590fe 0x2fe61198b5697ef 0x18a62c48629145d 0x28be2748b8109bd) (w 0x2e0614982871125 0x2e0441f82811075 0x151c15485de9703 0xb94171805497f7)) (q (w 0xb962c4882885c7 0x1352185c58f0615 0x14fc28348299406 0x90e0fd82428a0f) (w 0x7440e781fb0489 0x10041ee83509407 0x21c05e43cd879a 0x2f614d89b6810f))) (q (q (w 0x2400280070e65 0x1cce14d8ac68803 0x18da4dbc52710d1 0xfc4137466f8cde) (w 0xc3c4088299061a 0x7a411681ba97fb 0x1400486f88377 0x1be62e488fc83d3)) (q (w 0x14225ffc2190b79 0x170c4984c018736 0x30160a289269807 0xd2603c5271261) (w 0x1dd400f4c098736 0x149c4944c0b8862 0x1c7638e86e4981b 0x26de57c89b710bd)))) (q (q (q (w 0x141a57cc9dd0baa 0x3ec3f54507872a 0x286e50d83268fd7 0x1e1412dc17904b5) (w 0x27c21783e113e6 0x115c21c4c0f92aa 0xf841714c11893a 0x28060ba8a009827)) (q (w 0xcec19f82a302a9 0x8fc29c81d0982b 0xf741f084e8982f 0x7a600381e89833) (w 0x28a260dc19304c1 0x2fcc4854a298b8e 0x96415980a497e7 0x129c48e40a584a6))) (q (q (w 0x307e231892e983b 0x308648584a71249 0x24c4611c5cb111d 0x24ac3148928984b) (w 0x24d41be88e6984f 0x24d4314893a9853 0x16243844c2b9286 0x24d449d8c29185b)) (q (w 0x2fe2617c9091286 0x129c4914c319372 0x2412619c9431212 0x240a61ac91f094e) (w 0x300c4a24c1d983a 0x24ac2c48928986f 0x2cbe597893c9873 0x2382157c2af1711)))))) (q (q (q (q (q (w 0x24ac4818929147a 0x30ee14c8252947b 0x17344454c3d85c6 0x221c577884c987f) (w 0x310648f88b9119e 0x21fc444882110f5 0x3c0bf4c43910e 0x311e2e5892c988b)) (q (w 0x23a448584551249 0x1c2c621494b9296 0x220c447888b10f6 0x152624c88710fe) (w 0x30f661e80a102ee 0x17e4619857f1869 0x296c5604c4b8bf6 0x24ac44f881d189b))) (q (q (w 0x2332627c8691252 0x2cc5244c518466 0x17242e2892e9493 0x182c2de4ac99592) (w 0x31560c6896a98a7 0x2e8262bc0050021 0x5f41034ba18a7a 0xedc1ee842082fb)) (q (w 0x316e159825498b3 0x317645b85c3117d 0x317e2a582a90bb9 0x1802630c0050f59) (w 0x31965728c6394ba 0x1802533ca67110d 0xb541664c678b12 0x233c41088d298d3)))) (q (q (q (w 0x1d9a410c8c71186 0xb8c12c4015802a 0x22645c3886298d7 0x22e42bf88bc970f) (w 0x2ca6594888e98db 0x2f5e45c8bd710b5 0x212a637ca5b1039 0x2232638c89f050e)) (q (w 0x31d64978c738b96 0x8f46294c779452 0x31e630387d698a7 0x28f263dc06f062d) (w 0x95263ec75114b2 0x88c5ff4c7f85c6 0x320614e825697ff 0x320e45880b31079))) (q (q (w 0x96263dc06d18f5 0x223a08ec11d023e 0xfc2642c8fd0b9a 0x162449d4c878262) (w 0x15e44994c89926a 0x2332644cc890afe 0xbec4684c8b85ea 0x16245494c8d9176)) (q (w 0x2c4e58988b6991f 0x3c2648c3b709bd 0x1d3607a874d174e 0x116e422845b1081) (w 0x2cda5d3c5c31625 0x32345054c939372 0x2f0a64ac9071242 0x2343d64c9794d2))))) (q (q (q (q (w 0xbfc4484c998892 0x5e41294c9b9156 0x327e0b98164993b 0x227a650c74f0f11) (w 0x1d22651c8b712ca 0x23401842c5858a 0x31466288868994b 0x22820b7c66f02dd)) (q (w 0x2e1a337c895141e 0x22c444c88c705ea 0x16cc0f685aa970f 0x241c528884e994f) (w 0x2414528884c9953 0x247c12f88de9957 0x32be14d8252995b 0x22c258ccb1911a5))) (q (q (w 0x32c617d88b5094e 0x2512659ca4b1179 0xbfc4554c219842 0x22e417d88ce996b) (w 0x2c7e58f88c0996f 0x138a65cc6c90e51 0x32cc45d4cbb9502 0xfec1d047998f32)) (q (w 0x32342c48cb69967 0xbec4614cbd8bf6 0x117c46d4cbf915a 0x232a22dc45b16ea) (w 0x2dd648f88b5191e 0x2c665a78b190bed 0x2ad2647c9b91525 0x17244574ab5831a)))) (q (q (q (w 0x2282661c8b71983 0x22ea662c8cf05ea 0x22c441e88911492 0x292645688b9117a) (w 0x24a4663c5cb110d 0x25fe4bf88769993 0x332e42b8a6310e9 0x313a614cc291211)) (q (w 0x29a2666c89f060a 0x1be44984ccf8afe 0x233417f8c4e99a3 0xbfc4504c4f913e) (w 0x2cd44524cd3919e 0x335e2e5888899ab 0x33661fd83ff0a11 0x336e525857915a1))) (q (q (w 0x337645182ff11a1 0x16f266fcc890bed 0x1c2c12f42418482 0x234433d88a28b7b) (w 0xa04142885c99c3 0xbfc46a494f929e 0x292c66a4ce3914e 0x17da670c5fb19c2)) (q (w 0x322c45b4cbd997a 0x339614d82549917 0x1672410c82111a1 0xac41294ce787fe) (w 0x225455a88c299d3 0x33ae456885f11c6 0x2ab443e85c91109 0x23e42e4892c90fb))))))) (q (q (q (q (q (q (w 0x31544b88ab4955b 0x24fc46b88a91182 0x225a676c93910e6 0x2362677c861031a) (w 0x2c7a678c8f1081e 0x2b0444e47a18f42 0x2cca679c8671242 0x29045604b33800a)) (q (w 0x338c4a24a41831a 0xeb41eb841499c7 0xf5e06d86d50756 0x1d4a060c0c10061) (w 0x259445244158e2a 0xa4c41b4715917a 0x2ff41364cf58522 0x21a4531889e99ef))) (q (q (w 0x33ee30485f299f3 0x13e6016802b09f1 0x33f60c5859309ed 0x13d267fc41b07cd) (w 0x145964d0187d6 0x1dc03c8326965b 0x104c09f84d49a07 0x104c52244d592be)) (q (w 0xe0c27a4a4592be 0x1b545224d058b22 0x135236ac0470c3e 0x5441a144d58da6) (w 0xb8c19d4a458572 0x341e11f82ad0c2a 0x342643b8b4f10f1 0x229c4d382a11329)))) (q (q (q (w 0xbcc17d830511aa 0xab40bc81ca932b 0x2dfe0048b7e9a17 0xba62b882e90be5) (w 0x952586c1351619 0xaba686c115022e 0x304e4aa8bdf1826 0x1cd2687c71117b1)) (q (w 0x1abc40e4d1194b6 0x1d44348859a8d5f 0x13dc10485ac903b 0x344e4b78a950b06) (w 0x1392061c0c30061 0x2ad444f44e5829e 0x1b3268ac869119a 0x2a2a68bc0070012))) (q (q (w 0xce268ccab512e2 0xab463f4d1b8472 0x4ac09880f298ff 0x234c16a888a9a3b) (w 0x34860bc8cae9a3f 0x21b2691c57717b1 0x24cc46888a3156a 0x229455a886e9a4b)) (q (w 0x22aa693c93511a6 0x34a645e885b149e 0x24c2387c70f0e3d 0x299c4474c399872) (w 0x24342c489069a57 0x34be00680d09a5b 0x34c61be84550e11 0x1d32699c5cb10ed))))) (q (q (q (q (w 0x345a3a6c09f056e 0x7f412c4d17800a 0x313438a41fd83f6 0x1c5649d886f114a) (w 0x2df262bc00718ad 0x15dc49f41ad835a 0x328c4984d359912 0x9e4146883a9947)) (q (w 0x23342e488c49a6f 0x20e2af80829a73 0x1c5269dc60513f1 0x172449447159912) (w 0x34fe2e588829a7b 0x22226a0c9b9168d 0x222a6a1c8850abe 0x351e4968d458b96))) (q (q (w 0x17026a4c51f10d1 0x227a6a5c3e507be 0x266442c4d4d8b92 0xafc2ef4d4f90e6) (w 0x289e13f8a269aa3 0x217a2f0c2bf0bc1 0x21ba6a9c8e70a32 0x147e6a9851f0a2e)) (q (w 0x10826a9c9711581 0x33b26aac5c115d2 0x24d2676c9310a1a 0x1aba38ac9430e2a) (w 0x17244814d5785f6 0x32ae65588a09ab3 0x31a2676cced1271 0x356e17d8a930d02)))) (q (q (q (w 0x230c43d8b471081 0x8d41924d5d91be 0x35862538acc9abf 0x160c6b1c19109ed) (w 0x1dc03c83288b07 0x74e15c81d29acb 0x186c4af85830c31 0x81402445838c3e)) (q (w 0x8e21580228093 0x2682102c5d108b5 0xc344f6445b8532 0xba630582e893db) (w 0x314a5cec4551739 0x13cc69a4c538ae2 0x342e11c8d0a9a6b 0x290267ec51319f9))) (q (q (w 0x14346894a418512 0x274e1c189d29a27 0x306a36ac7df0da9 0x1f7e13180b9016e) (w 0x303a60dc5a31a69 0x146462a4c0f8566 0x34d6288825e98ab 0x284a277c46b09dd)) (q (w 0x15dc47b441b8836 0x359e00387309427 0x1400480070dcd 0x140048d668dcf) (w 0x215452888a89acf 0x2e8e15e8ba29ad3 0x97a6b5ca5715c9 0x150c2f0425f8a2e)))))) (q (q (q (q (q (w 0x35b615d8ad48bc3 0x1434562870314c5 0x294452b8a269adf 0x35ce425889f1ae3) (w 0x224a56ac2b515a9 0x20e26bac85d18aa 0x2eea6bbc62f17f2 0x51413f8a270d1a)) (q (w 0x2eee2a38d508d1b 0x35e62ff831f0b65 0x135a6bdc13f09ad 0x1d4439186f31af2) (w 0x5060a084d29af3 0x135a6bec0b50c41 0x82c2d3895f0246 0x16b435583288247))) (q (q (w 0xca61c084f48417 0xe062078b790b65 0x313a2d3cc890bfd 0x24b449888690a32) (w 0x20c4334d7f9252 0x24744918d819242 0x35644764d839196 0xc4019826e91db)) (q (w 0x3616408826e9ab3 0x334c2d38acd19b9 0x157c45245a78b4e 0x98a6c3c89f1146) (w 0x350c4454d8984ee 0x36362e588749b17 0x363e13b827d10ad 0x24d4435855f1589)))) (q (q (q (w 0x28ee6378a3a9b23 0x239442784ef10d9 0x2342637c9211276 0x225a6c9c8cf0c52) (w 0x14c44714d959a9a 0x147e28f893510d6 0x216a6cbc8111391 0x26126ccc8ad1756)) (q (w 0xc0c3dd4d979b2e 0x51416a8d569b37 0x36764fc887c9aaf 0x32d613189991969) (w 0x22426cfc2b70bbd 0x22ac42d88b714d2 0x349e69388bc9b43 0xefc1de83dd0845))) (q (q (w 0x118423588429b47 0x236423288409b4b 0x24c0734da59b4a 0x369e52e878c8127) (w 0x2bc20d0c1a103a1 0x361606482ab1b0a 0x1e4c3ee881f0c69 0x1f9441386349b53)) (q (w 0x333445b46358f36 0x1f9664485f88f37 0xaf615e815117c1 0x345a413ca410dd9) (w 0x209c5e14be197ce 0x2cb439780090dbe 0x352449448278dca 0x335e66b892a999b))))) (q (q (q (q (w 0x26ee4dd8ccd11c1 0x1782666c519149d 0xafc418460f8c1e 0x172468b48318a8e) (w 0xe7c01985049a93 0x140c1fe85049b57 0xe7c4bd8daa9b5b 0x20b4280439f8a7a)) (q (w 0x172c48e482d8a0a 0x249a6d5c88312f7 0x15e447b4b239646 0x1404110859c9b5f) (w 0x1ffc4724db18a0a 0x36ce46d88df11ce 0x14126dac6071385 0x17e2019c033006a))) (q (q (w 0x21ca20ac555082a 0x24c2579c8d715e6 0x15e44724db7962e 0x36bc47c4db991ce) (w 0x227c572884a9b5f 0xffc2804ae59206 0x1a446c44dbb87f6 0x359e6a48d669b7b)) (q (w 0x1d1a6dfcd0d02ad 0x31bc4684dc1856e 0x22f4298885a9b87 0x18142ec4dc5915a) (w 0xaa41b88ac69b8f 0x1d845454dc9834a 0xdf40c682830166 0x372e2a385d88ec3)))) (q (q (q (w 0x230c42e87611125 0x3736467883f118e 0x227c45b868d1205 0x345a6e7c91d1096) (w 0x1c0c5d54dd18b96 0x374e53d84d68e07 0x212a04bc0970861 0x23826eac8390b96)) (q (w 0x10ba6ebc87b0b96 0x4660ab81150232 0x280a1d1c3a31b45 0x78c0be4dd9834a) (w 0x376e0a2884a82fb 0x233446185231465 0x50c1914ddd9196 0x37864a988d49bbf))) (q (q (w 0x378e68b85c31665 0x379644e8ab31195 0x8e419c81bd040d 0x37a6291892e9bcf) (w 0x23826f5c52d11c1 0x257a28dc50f0a36 0x34d445b466d8cda 0x34d448e4ded9162)) (q (w 0x37b44564def9202 0x227c6458ae49bdb 0x322e09e87ba95cb 0x2332576c2b915d9) (w 0x12459c4dcf9b9e 0x2b9657288848093 0x22d441e8a091155 0x14a6294886e9413)))))))) (q (q (q (q (q (q (q (w 0x2ce619f80ed0675 0x23324cfc99f0be5 0x37ce43c8df18b96 0x23326facd8d113d) (w 0x303447147bf8f7e 0xb5c30f4df78a36 0x102e20583809bf3 0x2e6a140c2811299)) (q (w 0x14846f544a98952 0x227417a88ca8a43 0x37a4474494d916a 0x149c47345218a42) (w 0x149e2908941125a 0x14be2978b4110e1 0x14bc4a085291259 0x2d060a288408a53))) (q (q (w 0x286a045c0b50115 0x5840d74a1b821e 0x3314620416183a6 0x1c0e3818a629737) (w 0x20fa523c53d148d 0x1bb2620c85d052a 0x1bb60048005000e 0x214a62bc00918ad)) (q (w 0x170c4964cc584fe 0x2f1e3048bc69bd3 0x174252837f0871 0x65c33886750c3a) (w 0x65e101805480bb 0xdfe0708b3d09ad 0x28415b8b9101e9 0x89c17b8b56894b)))) (q (q (q (w 0x2b1c0d283708c3b 0x5d40ce81ce8ce3 0x152018c03101ae 0x5341ee82e304b6) (w 0xe457083bf077a 0x204419c41cf8572 0x1bc035823703a2 0xce413481ae8ceb)) (q (w 0x7420d7c67503a2 0x1520d1c1a3046e 0xef41ee82e31a36 0x2b841c7809b077e) (w 0x2fc098814900ca 0x14fc15c80391402 0x283450280d6817f 0x73c1df809507ee))) (q (q (w 0x68c05f83f10726 0x2fe15c80390a7e 0xb8c02a8239035d 0xdb20d7cca506c6) (w 0x66c00380310722 0x682018c00f02ea 0xe341f880d7046e 0x32940d783bd0716)) (q (w 0x25404d80e90062 0x2fc15c8039013e 0x2b22018c2b91342 0xc40a4806313ae) (w 0x5d417380a48063 0x2fe2a38ac8814b 0xf8463f40318062 0xc404f843117be))))) (q (q (q (q (w 0x35e68580548063 0x250449b896b1279 0x26c0a68ae08337 0xf6c1a8409b8572) (w 0xd8c1de83bb0a8a 0x8e405f81d2829b 0x26ac0a6805502f2 0x27c04d80a500e2)) (q (w 0xae401880f1012a 0x181c56440bf8072 0x2411b82e71672 0x1c457681490716) (w 0x25404f809b014a 0xe415c803101e2 0x20444188ac8829b 0xe2c0048237029a))) (q (q (w 0x2940388aed0292 0x3c404a809f0136 0x2fc01880390572 0xe40b081d08063) (w 0x67c01040958572 0x8fc15c8c1703a6 0x379a04dc0390062 0x80c0fb82011a3a)) (q (w 0x74c39d81490136 0xae40d1823f182e 0x36dc651409b8072 0x293c53b8ac2814b) (w 0x52668e8dbe817f 0x2ebc05389c901e6 0x131c01f88e708aa 0x3f4092414d853e)))) (q (q (q (w 0x29c31f8621027e 0x9bc682832905e6 0x61c0c58a5904d6 0x24d43a887570302) (w 0x20ac66f8c891856 0x250c24e879f0fd2 0x17ec5f585f681fb 0x37040a686470ea2)) (q (w 0x6c430d863701fa 0x12743cf87e91056 0x3f64a188d3053e 0x3f40a6cb451179) (w 0x127434e862b0c0e 0x5320b0c5650ace 0x115421d414d893a 0x37044e488e7014e))) (q (q (w 0x12742fd8cdf05e6 0x61e4a1874f0db2 0x94c07e83cf0f09 0x1a740a6816702d6) (w 0xaac2ef850b0c0e 0x10d207ec1870c56 0x23e45c5809f0be2 0x3f427885c906a6)) (q (w 0x1bfc2ef850b02c2 0x3f60c3862b0556 0x2e944738455185d 0x142c07e886f1776) (w 0xaac24e84370bbe 0x53629e8dc881fb 0x1e140b0c3690869 0x2e2c04f85f1030f)))))) (q (q (q (q (q (w 0x3f607e893a8317 0x9ac196814901e9 0x1ecc2ef81c10392 0xaac5c587ef013e) (w 0x68629e85da8293 0x23cc48884811239 0x6be5e288fa8347 0x18841c28b310115)) (q (w 0x187c31b87bb0d7a 0x5740f3834b08e6 0x1214241897d0f22 0x103c1f584cd0c8e) (w 0x50624281408117 0x21520e0c61113d1 0xb545778af31776 0x35c445441c991ae))) (q (q (w 0x7462b48a7e839f 0x1f0c1ff81c30a0d 0x265c4b180cb0986 0x11645d7401b8036) (w 0x32cc22440cb8166 0x302c046800d088e 0x180c2ec408d8862 0x5fa0e9c5430387)) (q (w 0x344217800d092a 0xdac22241f79616 0x8de0fb806d0266 0x8dc11ccb77088d) (w 0xad41548269811a 0x17642ee8b930a7a 0x5141bf432d9b96 0x223c235840f0516)))) (q (q (q (w 0x235c49388eb10aa 0x26e457743639286 0x247c44388b90bfa 0x3234575436d996e) (w 0xdb4426437f8c52 0xd8c6448d9306fe 0x3c01081cb0302 0x144027817f048a)) (q (w 0x29c01e8091003e 0x2d1c4bd404f819a 0xdb62e5887886c7 0x1bc02785e5085d) (w 0x181c0e9849b0986 0xcb42eb850b0c0a 0x14f411c8237019e 0x7c217404f8a8e))) (q (q (w 0x11141d98051092a 0x8e411b80cd009e 0x1ca027c5470a7a 0xdac01a806f062a) (w 0x1bc55b438b869e 0xd9c6ac84c300e6 0xe4e64e8054871f 0x10bc050838f0f0a)) (q (w 0x33c1c584450c0a 0x175c29e8239019a 0xe2e19686070a8e 0xe2c4f985f11939) (w 0x151c11c8237009e 0x13e29e832d0bae 0x214441e87a11539 0x8de42a884d1096))))) (q (q (q (q (w 0x13c1c5c5e50859 0xc7c414404f865a 0x2274250840f19b6 0x337444d88951b0e) (w 0x232218fc2ff19aa 0x17e418f88cb0942 0xecc1c5431f8bee 0x3624468438f80a6)) (q (w 0x362c2af8d8719ba 0x10d617f8d8887b7 0x141e43d88c3112a 0x22921edc3db1465) (w 0x3354469888b1b12 0x232c21a889c8bb7 0x10d444f45fd9106 0xf6e1ed88cd110a))) (q (q (w 0x2a5428385db0bfa 0x169c3a887530d22 0x29c24d8c251912 0x181c1c78449088a) (w 0x11121c7c50b0c0a 0xc7c24d84c9074e 0x1c7c362837b0b4e 0x17f41ed840f0e46)) (q (w 0x17e218fcc890a0e 0x11141b984f519a6 0x25bc3a885a70936 0xe9e64486930d22) (w 0x30941d3831f0bb5 0x10b41a98239014e 0x1814303838f13e6 0x714138431f8a16)))) (q (q (q (w 0x1e542618a6f0626 0x257411c83fb0eea 0x303c18f80c915ee 0x151c2eb853d009e) (w 0xcb4302860703a6 0x261c4f081c8809f 0x223c45488c1163e 0x7164a188d7124e)) (q (w 0x20ec4498b471121 0x17f465a81c990ea 0x1d443ab86910c5e 0x2b0c64d85f884e3) (w 0x71464482710627 0xcb4302860703a6 0x177c154826904ea 0x29c0278d510eb2))) (q (q (w 0xc7e0998b0a84e3 0x234a0e4c1c91139 0x2e6c1b188cd153a 0x169c3ab862f0f42) (w 0x1cd445c4237846e 0x222a1b1c8bd116e 0x2e6c11b8885153a 0x296431783630f42)) (q (w 0x30942d387510eae 0x112422383730936 0x181430381d304e2 0x1d642ef82a9065a) (w 0x8211bc04f1aa2 0x144029801f0016 0x9c4571817e84e3 0x4cc0fb41bd837a))))))) (q (q (q (q (q (q (w 0x22aa0fbc449088a 0x7244ea8261060a 0x1d443ab86910c5e 0x7340c08c2519c2) (w 0x126c261806b048a 0x144029801f0f56 0x7dc1a7839d02fe 0x74c216842f037a)) (q (w 0xf413a87590c0e 0xaa430282370036 0x13c6a8832d0bbe 0x1e345808cb48037) (w 0x1a941bd86a90d22 0xcb42f2801a803f 0x2274250889a8037 0xbfc6de8750809f))) (q (q (w 0x49c0ab41bd8cf6 0xfbc6534117822e 0x1adc35c863f008e 0xdac0368b0a824f) (w 0x1e8413041c98472 0x240452a88c683a7 0xbfc4644237908a 0x172447742459136)) (q (w 0x1e8464d42719222 0x1724488432d963e 0x10cc6228bbe871f 0x15c44e0856f0142) (w 0x25e21d3c6030be6 0xd1c00143db801e 0xeb458483af0156 0x1a4436280e517a2)))) (q (q (q (w 0xe01b81450caa 0x22c41a3c81d0cfd 0x21241478abc875f 0x22d21f7c8cb10ce) (w 0x232c44e8849144e 0x10d616c8df887f7 0x2a42264c0cb1095 0x29343aa4507895e)) (q (w 0xa0423485d48b4f 0x176e25388a888d3 0x12345af8b970be5 0x19d600b80e68bfb) (w 0x96408e842b0931 0x6ac282411d87c2 0x3d430380c68357 0xadc252809f01e2))) (q (q (w 0x1af43588a84818f 0xd641aa83ed0712 0xdec58483ad08ea 0x1bc437786c50d3a) (w 0x128401b8b030de6 0x24c44258869081e 0x13cc21b85c911c2 0x369452385a3137e)) (q (w 0x3d6240862b0fc6 0x11221acc56316b1 0xe266dd882d0266 0x126622181331059) (w 0x1a941bd85fb186d 0x1ade0508b5e8d63 0xf8421746d99382 0x1c2c39a46ff8862))))) (q (q (q (q (w 0xad45ad470b86fa 0x143e2878d168f23 0x2401a850b0a09 0x1416002873b000e) (w 0x141436f85111a2d 0x2eec22c86e28f43 0xefc20f8b7f0802 0x1b7c36685130d6a)) (q (w 0xd400e850b0a0a 0x1b9c0038009000a 0xd41f884490f42 0xefe0038009000a) (w 0x443d0c50d1a2d 0x1c0048005077e 0x2cca1dfc5050dbe 0x141436f83bf0a1e))) (q (q (w 0x14162a08b84877f 0x151c5968ccf03d1 0x1b343a386df0bbe 0x2400380051bc6) (w 0x1cb44c28be68a1f 0x1b341f8873b0a1e 0x2400380051bc6 0x1c60388be68a1f)) (q (w 0x14366850f0e5e 0x10b2287c009000e 0x1cba3d5c48d1922 0x1b8c3eb87ef192e) (w 0x15fc3d58b7f08b2 0x112420081e9098a 0x1b342ec83f1006a 0x2cb40048007000a)))) (q (q (q (w 0x378c3f186df1b96 0x371c6d144c59ace 0x7428784c50bae 0x1c0048005006a) (w 0x1c72262c5a31bc6 0x1174371850f856e 0x1c00487ad0802 0x378c26286e7000a)) (q (w 0x175c2ee8de28baf 0x11543028b7e8baf 0x100426286e70bae 0x1c0048de30f5a) (w 0x14145bf44c5800a 0x7422e84590dce 0x378c3d68401006a 0x315c00280070012))) (q (q (w 0x183c4134035898a 0x3c404f811502ae 0x741f88b5b01e6 0xefc0048007000a) (w 0x131462b8de31ace 0x1b8c28780350dc6 0x1c0048de3006a 0x11545bf40f3800a)) (q (w 0x745d182bd0dce 0x246f187ad0802 0x131462b8005000e 0x7a208ac0350dc6) (w 0x3562079c11501e6 0xd437180f30556 0x2400380051bc6 0x1cec4c28be0806b)))))) (q (q (q (q (q (w 0x1d8436f40f387e2 0x1b8c0e086e713f6 0x143d687d70802 0x2f0c3088009000e) (w 0x26a208acb2d01e6 0x1400e81150a86 0x45639d8009000e 0x706004800718c1)) (q (w 0x742f0874d17cd 0x246b387ad01e6 0xaf63018005000e 0x1a8c2578d710d65) (w 0xd40048007000a 0x45439780f31786 0x100415e86e303d2 0x1400380090f5a))) (q (q (w 0x127431840f39a2e 0xfc46cb874c822b 0x240038005003a 0x140d8871d0382) (w 0x1cc437180070012 0x1c00480051a92 0x2f8c3618824803b 0x16ac30f8122857b)) (q (w 0x444653840d0b66 0xdec37a87230bfe 0x103c36186c70d8a 0x2d2a091c4a70a46) (w 0x16cc08884d70452 0x1d5454a86f7194e 0x2c241ad8a390ea6 0x129c0ff82bd0246)))) (q (q (q (w 0xd40178013004a 0x148c20781c10802 0x2407980110d9a 0x7401b8007000a) (w 0xe7c35a401d83d2 0x241d281c1003a 0x16f200ec007000a 0x1b7c28b81e90afe)) (q (w 0x240798011003a 0x7042008007000a 0x1cb44c2871c803b 0x191c21d84f712ea) (w 0x1cec2fb89d30ea2 0xd4017801307e2 0x129c00380050012 0x29640e084010652))) (q (q (w 0x7a425385f70ea2 0xca009c1c10802 0x1e8400940258a76 0x1b9c01286df0022) (w 0x1c00480f3003a 0x9436f857f000a 0x24079801103d2 0x743738007000a)) (q (w 0x2403886cc8027 0x2a9a00ec007000a 0x1772012cbb3095e 0x63450c402f856a) (w 0x29a401786b48067 0x3cc00886df0afe 0x2f0c0f4801d0e5e 0xfc46e886e51b2e))))) (q (q (q (q (w 0x1b340098b7f0c0a 0xd60048007000a 0x291c59680830dd9 0xbfc30286cd006a) (w 0x37443728d971786 0x2dfc00e872f03d2 0x3cc00883f10026 0x1600380050012)) (q (w 0x1e11f85450b7d 0x732002c0051bc5 0x15dc666400983ea 0xa140c6880a8023) (w 0xd601b83d68027 0x2392038cad311e5 0x1362079c8e10abe 0x368a091c14508d6))) (q (q (w 0x14ec4b181c18f86 0x92c47141e9872a 0x7d64268935123e 0x20c0ffcbf91095) (w 0xaf614f8254850b 0xd6e483808310c5 0x26921cfc3e30859 0x35cc45b43bf8562)) (q (w 0x23e21ebc903119a 0x172c48843f19426 0x227c28688a08803 0x12bc61644c5914a) (w 0xe9e12683a689b3 0x225c2468b5f0bba 0x18142ec85411a9a 0x115e22b84d28a0b)))) (q (q (q (w 0x17ea1a0c2b90681 0x4a109c5f70426 0x2ec2009cac112e2 0x2eca287c4af0ca6) (w 0x2d7a2decbb11322 0x295c5d945bf813e 0x17865298a2e8baf 0xe841b5800d1815)) (q (w 0xe8655c817e86d7 0x10bc1b480a100a9 0xa74578460f885a 0x247429288668c23) (w 0x212c29288368c63 0x165c2ca80048ca7 0x12bc56787888b2f 0x246445388bf1216))) (q (q (w 0x12351c94510a6 0x30da033c06900ce 0x1a639b837b0f32 0xab43db82e30725) (w 0xf8c1f2842c8727 0x19a359c39307cb 0x2ff4399406580ca 0x1ad62e1891080cf)) (q (w 0x26ca366c5791281 0x2b2429e86df8c0e 0x36b42ce46e38d66 0x9448c45038a06) (w 0x2442372c9451216 0x1b9e498891d0942 0x1bb646f84a111d5 0x5ea38ecdbb1059)))))))))) (q (q (q (q (q (q (w 0x15e4427472d8406 0xff4222472f90aa 0x167610e8ce70b3a 0x126217804913e5) (w 0x12f4223812909c1 0x214c22e88e88e63 0x1112102c2051216 0x19239dc4490932)) (q (w 0x1cea3d0c17f12b6 0xe6c3d5c4450976 0x5cc0048c9e8f5b 0x5ce30a84e48013) (w 0x6b2272cd0d02a9 0xa7c10f806b0262 0x21cc55a88c0835b 0x1f0e49c88d71152))) (q (q (w 0x23f2091c40f0245 0x207630288f10942 0x24c44968a1f11c1 0x275c64248279a7a) (w 0x2cc0e2482d8852 0x24346e382bf10aa 0x235c13b86030036 0x22a42a385d90c0e)) (q (w 0x223c41688fd17f6 0x7162a385df13ae 0x20b6036806f0629 0x10ba418cbab11ad) (w 0x1204ec09d023e 0x34042d5411f826a 0x1fba2c0c50d0b02 0x11ac584495b8c0a)))) (q (q (q (w 0x25d60b3880692d7 0x2a4a4bdc53d1aa1 0x2a4a4c3cbab14ee 0x275c43049a994f2) (w 0xbec6e0884317f2 0x210e47e88c5115e 0x1c444be808b140d 0x1d3c1158a3b0d3a)) (q (w 0x336c17d89a90ea2 0x231458c88f106fe 0x181c302881d11fa 0x23dc3c1880f0f9a) (w 0x1c41f888af11de 0x23d447988f90a1a 0x8ae53b8a4a8117 0x48c0a2847109ad))) (q (q (w 0x21f4045802e86ff 0x74a1f8c87d00fe 0x33bc4578ac112e2 0xa7c15888fd112e) (w 0x176413a850b10fa 0x218447a88f70bba 0x22c0e9c60307e2 0x1c400844719b3a)) (q (w 0x23ea3c1c8f911ee 0x1e0c47a447188e2 0x315452c8723118a 0x23d447b8471112e) (w 0x74c47c83f110c2 0x2e5443e447191f6 0x33bc045899a8f07 0x146447784a10c52))))) (q (q (q (q (w 0x218447c878311e2 0x23d40e988f707e2 0x22e47d847111fa 0x74e3ff8a770fed) (w 0x23ec1f8c3bf10f9 0x15e454988ae88e3 0x1e0e23888c511ee 0x16aa40ec5311755)) (q (w 0x210c46c8cf10a46 0x23c4479887d00e2 0x23dc2bc808b1b8e 0x1d4c54a847111f6) (w 0x210e3c187570c5e 0x23cc0388ac510c1 0x1d4c54a88430a7a 0x23ec47b85790f06))) (q (q (w 0x23f423888c50116 0x1c45d688f880e3 0x160a038c8fb0116 0xfb41e485570ac6) (w 0x11d450380ff0202 0x22e5e584f508ee 0x1a840ed82e10595 0x186c31d87f30c7e)) (q (w 0x158c0ec855688e3 0xb3407f84708f07 0x2cec31d86a105c2 0x251c03844718c3e) (w 0x2e543498d148d43 0x26ec6ce8cf912de 0x24a45588c3913d2 0x24bc45b86031306)))) (q (q (q (w 0x1a842e4887d0b8a 0x1d4404089309087 0x27dc4668d150d22 0x227c45b89111562) (w 0x367430189fb1252 0x21f42e2892f0c06 0x1a842e48843123a 0x234c5418b4e8b8b)) (q (w 0x17242e2892c9087 0x2d0446145c58d42 0x32f43348474912f 0x261a334c4810942) (w 0x70422248f18a62 0x294452b89988383 0x209a47bc0b30506 0x209e26386e70346))) (q (q (w 0x28fc25084810b4d 0x169e2d38b4e91f7 0x103c23088fb1221 0x172449888cd116e) (w 0xd32230c5c50d42 0x24ac1e3835506ea 0x19ac31f86191222 0x2bc0dd81710156)) (q (w 0x1a44317831b144a 0x1d5c0c481850cf2 0x2d3c4f287510e9e 0x207c3ee87930b9a) (w 0x24c44668b13116e 0x227c6e3850b0b8a 0x21a401b827513f2 0x18ac42585dd056a)))))) (q (q (q (w 0x21f4230891d0c0a 0x19b21a6c6a10b92 0x2f440dd81710312 0x1a44317831b0372) (w 0x1f743a887570cf2 0x12cc0528037103e 0x31441a68911096a 0x9d415a884b10d2)) (q (w 0x1774315850b113e 0x24743028dc713f2 0x17344668b1308c2 0x24c443e85c50b46) (w 0x24420b8c6a10b92 0x181c48e882701ea 0x1a842e48171172a 0xe9443e85c50b46))) (q (w 0x36a40c1821481eb 0x281c07f80fb0fd6 0x15742f9847f08ee 0x2c5c5e5878319b6) (w 0x1e4c2e285a31256 0x172445b881f0fba 0xb8c6050d42 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(1,173195732831014568127519323955050124167199543154055586549034172420),(2,13825851550),(3,8892402623947866644649),(4,8560068465856640999560),(8,111225344855154132972478505),(9,314473343932601595120811696169),(10,1261091464453488645),(11,14765694997),(12,1603340847951945733),(13,136903627808937),(14,113262651097246),(15,97024229988816878913912887),(16,98967590576290),(17,995405482033348757),(18,4685968440714922221590),(23,140754199945385),(24,905329640121639065),(25,38387453520365542636445737),(26,245448970638033262167461647934261072225885431236001798),(29,11275534473),(30,13423018121),(31,13423149193),(35,15089778950057228369924),(36,130306423562388),(37,878300893853974677),(38,257508455162160218573373620232),(39,1008906380612722742),(42,13691617436),(46,255924100857834345073420514192101551017127112266006532),(47,111225861386504544165945392),(48,106390158035979637269012512),(49,7859218298442515480729),(50,13020446866),(51,8523323609692205654185),(52,1697993415068139614),(56,14228062292),(57,855785096552456355),(62,15200554017583478210592),(63,136905372377257),(64,14093884482799194873911),(65,38387564218865824484016169),(67,10256777044239291965461),(68,12617996333166656446483),(69,18180681418212608583358022644310970793714727855081262338326532),(70,69521167687169557600305304),(73,693273021504043199034315448328),(74,4706088541220902511881684694409369),(75,117111142949011),(77,596757225156414555084433989785),(78,117110673219737),(81,1080978823360118984),(82,210022828523620),(87,11437553313642614874137),(93,10256632915856673923090),(94,1040432131384615062),(95,31905163611856771745369373099849900073),(96,873798943896707223),(97,968380583385440407),(99,636376444090066208016175407240),(101,12618009845614806229017),(104,819742003801809042),(105,963857191877664914),(106,963870386017198226),(107,61662338058802992224895112),(109,15089787958356128956422),(110,792301272253495174285400211479),(117,94569275646117),(121,109958746972232),(122,136903627800649),(126,41377089600251146862027629920005087319),(135,11806208975238511067165),(136,106389641527148872473321501),(138,240188176272918695816913674265),(139,1008911882332151963),(140,1008923427405570206),(142,8265136748854041288868),(143,122609372487854),(145,106389641527147772022104089),(146,130869688240410236721250326),(147,33618161683530439779935596736722432317171003604996),(160,106389051217826065684865049),(163,1541621599501957116888347532460036),(164,75263897371723026096529561),(166,136904701305001),(169,864779649745649816),(170,1008894837821505688),(171,1008911880453079196),(172,1008911880453062808),(175,1950081730946039843),(176,990909029768831124),(183,1541591888941272553707278082113540),(184,21746099723853321157791578912048474168553864348582959821226025),(185,72846082666534654589804701),(189,94569275629730),(190,584364524697841973062576439458),(191,112163609419970),(195,8117526769666436276372),(197,9482747967305403506841),(201,2089281327771555914135819929124868),(203,130305819451548),(204,13208364209916567216201),(205,108208011521560233533833254),(208,1153058409308160169),(209,123159530209373),(213,72241878051664672209567906),(214,75264118597542821405933727),(215,1117015867118256221),(217,77380144655277889508679840),(222,4685896368825018261526),(224,72544109475052479235801224),(225,16712081640),(226,136902687924350),(228,569517405213673166895515369621),(231,450648258931580531340007137305),(232,117269973957727574904930308),(233,314470926117869361512107810857),(244,75264487748620720365183112),(247,614082641869839596455638401188),(248,11806407135271382786080),(249,128452316392185424108691497),(250,58490900162361300105224836388607426625),(251,64987622018090508756631704),(254,99517682000020),(255,792327568493203305795850584105),(258,1117010368755073113),(261,2292184664666115886695801392857120),(264,11806208974138999431207),(265,210015244501039),(266,130870278536229392593797158),(270,131403384914083),(271,8486331036854419472534),(277,1661898089072255070),(282,11216124826914795126824),(283,7139962842307603423298379156488278),(284,1035946125218586774),(288,5192893617573557248950511798157480),(289,1080961229026295973),(290,864791192536825919),(293,871543943390403563851205845017),(301,6936804533563641110676),(303,13208377724013984276553),(307,11437553315291882373142),(308,69521167687169556660781208),(312,1736794),(313,1040435979809480854),(320,819747499278868537),(322,6490747445328041510130315206049833),(343,959372836119945369),(350,1121499673590669460),(353,145655974592827369775372087065332959723524),(354,614076294640320205283031974036),(367,188185324230183448801647394820),(369,112163139592373),(370,38387859366772105294831689),(372,132505916678317),(382,11437373174605322559519),(387,1720444884227678255),(389,117572721930475793989894150),(392,12886466742),(393,1720480622986649710),(398,3383639),(399,1004402782663532693),(404,13208364209916567281731),(406,12886392895),(407,869299743590981789),(410,106398090135931332913127456),(416,77380144655278988214927513),(419,4685909891719199383577),(420,1459212463790161989),(428,111225344850648882533998633),(429,529889116384548529093390901310),(431,132506654728361),(432,446504301243718766543898334137896784691204),(433,13208949747138968469562),(437,69521093868668065571831960),(438,105565196689472),(439,116561655931074),(440,8560329686730864517286),(443,12617996333166656823363),(445,3383679),(447,58488323967009384977272709015541391385),(448,275380615581335613240420343180608564062020228350001156),(450,12027664488512367419458),(451,12027736546106405347394),(452,1044962122110001350),(453,17248723140),(455,737365),(457,959378883769442473),(463,130306893586637),(464,7379584945275926978740),(465,4868352778576129051264676372455560),(467,616566985462277927423951937685),(468,17181909049),(471,64682217259262284948496409),(473,128106796474565),(479,16711688373),(480,72544109475046431921832072),(486,8781650092016235233475),(489,8265105217059244384345),(491,64684615718845667091398744),(492,12986944728738331992096),(493,8560329699376321839267),(498,15906545869),(503,46527523607457323878092432146369265684),(504,16711844033),(508,122609439637699),(509,93700016026269977133449303),(512,737333),(516,106389051217826065685258313),(517,275380615581339697792283261488201052227716684684771332),(518,111225344864159682825822285),(520,12396644407632502292552),(521,12396716465226540220488),(522,4685968450062046019646),(525,9445818460806594502832),(528,1008921229322191048),(529,1080987069898670284),(530,1080987069898653896),(531,959370086870974617),(538,118779765975004035110010884),(542,26296830116539008679338009),(550,122060219670551),(551,12618117935304666701846),(553,1117015867253227609),(555,106389936675054052161806368),(557,106115154485396),(561,1008923972396154969),(564,930985921866049433854026522689),(566,36573843403010711197589529),(568,234974297092874658260145385114318560736193226112811012),(583,123709890928812),(585,130307229196460),(588,8560329704325131124887),(594,9187437914944326279304),(596,12618009843965538787359),(603,12618144951954360098889),(604,12618144951954359705625),(607,15034212566),(608,1080995317846638815),(610,1080990366620786742),(612,103368765837662497299685431),(618,35810715198224682062466819711858944584239661842438),(620,314469112581547969281692196934),(626,8264970106869923430552),(627,6653175107994170679982741749309465),(631,279804977834532940315026071577),(636,196819561537543),(637,3547433),(641,1080991469421314214),(642,9187564039924826415158),(643,38387564200845929960104009),(647,4685882870672667492414),(653,109959283810407),(655,1080990367829262441),(656,136352864542825),(659,136355549610089),(660,136355549347945),(663,136350717059177),(704,111234383782268798545731663),(705,267897727131297790417200844082690896016707963490189316),(715,132507192058014),(716,16108085478),(717,11437553330685716389913),(718,1080995316638187683),(719,108207347177530717144678470),(723,314466089898014509988858830907),(731,77380144853461015077814432),(734,4685882870672667426838),(735,123709353795737),(738,1736816),(743,1801505828357439540),(747,11474446821033702514710),(749,819708464871432246),(752,77379554481075716596367509),(766,77379960331966084317118610),(775,990909029500231852),(776,968378385771700377),(780,14351864145614343290884),(781,14315015698961427202052),(782,96717644530287048156061721),(783,14499483139698522718212),(784,14647012050793696116740),(785,14794586003383372529668),(786,14794631044877875544068),(787,8053252101),(788,4685954937063872380966),(789,140754199945369),(790,106691873031597623897301040),(791,3547457),(792,1008898683091886176),(793,96717644530285399425548319),(794,32039412254162035220398108),(795,14610163604140780027908),(796,1932058535269662739),(797,14942204997467551956996),(798,129660762420795607546544150),(799,14351918195407746891782),(800,11437445230550160171049),(801,14610172612439680614406),(802,1896056129751384131),(803,3449175),(804,1819520226866921524),(805,1837534625376403508),(806,3186967),(807,3252503),(809,756688307866116120),(810,3449113),(812,3514649),(813,3547417),(814,10441208451781321949190),(817,1769980630965846068),(818,3514711),(819,562164749229097569010686127702842412154884),(820,69520318749575967111028810),(823,846820507485345285507501449270),(824,1044962119492493481),(825,38387859393793702656196664),(826,693312920778601081504069263368),(828,3449129),(829,1720444882952658999),(831,14093884482798926438455),(832,3137851),(833,2892123),(836,3137889),(837,2892105),(838,240186967199421530412798910484),(840,3449143),(843,3547447),(845,3416379),(846,3416411),(848,1736788),(849,9150548930945954545752),(851,1445689569273405466),(853,3023169),(855,314469112544483328403635109920),(856,176488260026430),(857,1067470222628659369),(858,991322),(859,123709353795741),(861,3187015),(863,3252551),(864,30830375736082308503060484),(866,3449161),(867,3481929),(868,3514697),(870,9150665994297548857451),(874,263407902679500066772555986083840735655887474259968004),(875,732894659248564768110910160904),(876,1085497817425420469),(877,8539439201133776029409836118908953),(879,136904768495797),(881,1067480118233309353),(882,9150548896858275250198),(883,15033204831),(886,1008916274069856328),(891,3514721),(892,14228111461),(894,196271349153854),(895,14295867540),(896,3449189),(897,2292184663457153317715360304521257),(899,197370860912702),(900,33249297426092078463115334),(901,38387564200851428122222665),(903,3023211),(904,3416427),(906,8855473083361713324136),(910,1044962122109862046),(914,3023201),(915,1720444884026613847),(918,130303403532450),(919,83570467921944),(920,1013430876867526815),(921,1040435979809628329),(922,13208440776058035019846),(925,1044962121573056710),(926,96717644530287597978984473),(930,96718234826097957422948393),(931,136904701452472),(932,828761848514101396),(933,1724945184716423224),(934,616558824954601489610138919048),(940,136904768397481),(941,1121498018752151576),(942,8486258940773246214184),(943,16711950520),(944,3800421132487614603289),(945,53174170745655082536453364999493484603),(946,130305551278274),(948,1117015867252736089),(950,1117015866313211993),(952,968378385838825619),(954,14295793821),(956,1008889887535693913),(958,819747501359243321),(960,1544765462204956694),(961,13355951676603928895533),(962,13691756725),(964,1720444882952609847),(966,1720480622986649694),(968,1121528813870031017),(970,1008928924963709084),(971,569483248557709473859642834972),(972,1720507011265716318),(973,8486322021406075584612),(974,14094177263506634293307),(976,7859231819688435949730),(978,106389051217826614904102937),(980,12617996332615961337881),(981,1044962122244219078),(982,1044962122244219075),(983,819747501359702073),(985,959366237774971033),(987,959372835851509917),(989,2292152470062705267505270049783812),(991,1080969474960334912),(993,11438017259179548672126),(995,136354475212895),(997,15034138719),(999,117656267792479),(1001,963869282814124084),(1003,140754200043673),(1005,123159664427103),(1007,51509674140279809521464314950674677764),(1009,140754200355017),(1010,1720507014486941758),(1011,99139296414993015154343943),(1013,15121510078609214046209153087049875460),(1015,140754199961753),(1017,21103076649220553042591711637287256068),(1019,911162256478263255050549272617),(1021,810737553594581141),(1023,14093884491596361900119),(1025,732891938021772498227228344345),(1027,573066081850701901132260924682485511692296),(1029,11437553315291949621286),(1030,122060220588191),(1032,113262516822174),(1034,9150409311109021220904),(1036,1008921229187940551),(1038,111225344864155832655814697),(1040,108207716328610267183710272),(1041,34156102471267492534231065),(1042,99135754568063921825587208),(1044,38387453493361539474391072),(1046,13893107903),(1048,7464402141204233079512767224422441),(1050,1080973868778971237),(1057,39880734410662000788363148369993359385),(1086,1736884),(1099,7379562404181669642273),(1142,14363033686),(1144,314470926191611288615056269353),(1147,314465182982266336189729808409),(1187,1736825),(1188,136355549855849),(1189,1117015867253129305),(1190,1008911881861857343),(1191,864791195288543289),(1192,12214804534),(1193,12885893184),(1194,117111143178393),(1195,15033376864),(1196,828761848581218452),(1197,136904298651801),(1198,118210789040281),(1199,14462598659850004201478),(1200,1582191371073917402547305542893572),(1201,127008492937417),(1202,1720444884026351671),(1203,3383607),(1204,911158025053409143213663985705),(1205,812120101421548119098948657177),(1206,11437373172956122243097),(1207,3481959),(1208,2941239),(1209,33249297426074484129325094),(1210,573066081850852934653937678712000504602632),(1211,3137833),(1212,8560329699376322068646),(1213,136904701190297),(1214,13355951676603929239594),(1215,1474618),(1216,1121523315238314150),(1217,136905372786913),(1218,1121496924677259414),(1220,434181),(1221,14093884482798926389303),(1222,130857387474983),(1223,314470926191660845254394208311),(1224,3137879),(1225,1085495069049020623),(1226,614091104793213157995306278971),(1227,127008023060630),(1228,11437553315291949621270),(1229,140754200043703),(1230,16711688375),(1231,1153053460767670429),(1232,106115221594260),(1233,136904768495799),(1234,16711688376),(1235,13691789501),(1238,869299193969549462),(1239,96718234826099056934559785),(1240,1720444883154198590),(1242,9445602263833278406807),(1243,109962438058089),(1244,3137857),(1246,227057674862686),(1247,131954818482281),(1248,16175177884),(1249,1153058409308233897),(1250,120960574922947),(1251,3481897),(1252,1121500773102297238),(1253,693273021061321334668216442900),(1254,9445602264933259976864),(1255,1004412131129745566),(1256,932357836096700611),(1258,11437553318590484504614),(1259,136902688022697),(1260,154489907298366),(1261,13909137799641668452384),(1262,3449209),(1263,92366560895049),(1265,120960574922953),(1266,4685896368825085386790),(1267,136904768413877),(1269,9150553443889283211369),(1270,106115154436265),(1271,70126220762173494508462216),(1272,2548009),(1273,14832804012),(1274,14093884489946221781051),(1275,140754200043701),(1276,140754199961781),(1277,140754200436967),(1278,869295895434485910),(1279,14093884491596361637947),(1281,594281343638898662748470952072),(1282,1071984270166909129),(1283,57491281268285738268900803298793144324),(1284,792349332072776099606292791344),(1285,1720444883154165822),(1286,1071984270166646953),(1287,12618036868861905264713),(1288,13208440776058035019814),(1290,314466089639638481471992668185),(1291,14093884491595690663998),(1292,4685968424769855873062),(1293,3568273055513280451852146636764294151839727620),(1294,77380144848943669944123561),(1296,120960574455877),(1297,117107921231941),(1299,11437373174605591011353),(1300,1474681),(1301,13872496536165005205529),(1302,77378373745326066475860128),(1303,77379554481075716596400280),(1304,72845197051658138817970329),(1305,111225344864161882050404425),(1306,1121499673590669476),(1307,693275741697894364183554891796),(1309,4685954937063872184382),(1310,108207347321663497473687652),(1311,14093884482799194873915),(1312,314469112581547954985826164777),(1313,1071983718196240547),(1314,77379554359467530467483801),(1315,1153058409308135593),(1316,594280739987717656668046868538),(1317,1720444884228071518),(1319,111225344864161882050142249),(1320,12617996333166656675865),(1322,106389051217826615440973849),(1324,3449191),(1325,3137895),(1326,3137847),(1327,106389641527148872808980553),(1328,7140002437647005208856540536709144),(1329,13208364209916567019561),(1330,9187518998432739565704),(1331,1035926878865449012),(1333,106389936747113295601434697),(1334,13208377722364784074822),(1335,9187446923243293974664),(1336,122060220784841),(1337,7859141737248246145160),(1338,14228553812),(1339,3137905),(1341,2892119),(1342,1540314091997560919),(1344,864779649745617045),(1347,13872496527367905673257),(1348,963877533245440151),(1349,13208332667674530603049),(1350,38386863157014934019563545),(1351,4685981949864469717065),(1353,1720444884026400827),(1354,3481969),(1355,314470926080962364765501112393),(1356,16711688361),(1357,13872496536163998695449),(1359,1080973868846030929),(1360,136905372475573),(1361,136905372786881),(1362,3137817),(1364,8560329690579222208677),(1365,111225344855152482161532969),(1366,16107864176),(1367,9187518980837935972488),(1369,11437274092115052650534),(1370,11437445232199628939305),(1373,14093884489946221781047),(1375,1720444882482872351),(1378,111225344864161881848815657),(1380,2031828),(1381,136902688047273),(1382,1720444883825385566),(1384,14130714927699797540912),(1386,1153058407294869673),(1387,1396146674501820463),(1388,232759326963731764562383650841),(1389,12618144953603694714950),(1390,1720444883153960991),(1391,77380144799411771899748512),(1394,93699647091388504821923940),(1395,210019539738734),(1396,9445818463007429746864),(1397,38387453524891684802379814),(1402,528176721460737523381472192836071548125188),(1403,122060220588185),(1404,15533059322356014186552),(1405,12618036870511575359561),(1406,10920940896787183771655),(1407,14899929111),(1408,14429184023),(1409,106389641527148872808865817),(1410,695753737396680979931659051033),(1411,8855473106448706035808),(1412,812120101089506725772176728089),(1413,819742003801809045),(1414,9445737374571684036767),(1415,6198790603742216781847),(1416,1153058406757335064),(1417,105561639911487),(1418,1080969472208920640),(1419,131949919068260),(1420,115461271246285942704291899),(1421,8191322742713088147605),(1422,10920940896786378424337),(1424,15348659413069381173303),(1425,131956428628064),(1426,1008876142969282656),(1427,1085498367583903945),(1428,131953475838004),(1429,8855473082259450224692),(1431,1117019159948886127),(1434,1080969471201894455),(1435,792320012116377257676477235225),(1437,118479416146543790858043398),(1439,13872496536164938293273),(1441,812120101089475198925517692953),(1442,12765583799854018551837),(1443,96718751479049958145302553),(1444,67706930276891641863372936),(1446,2157826314143824837549357088167646152077864753058023522308),(1447,1720444882952659003),(1448,96718751551107552183230505),(1449,12138380987250208456726),(1450,13208364209916566904867),(1451,96717644530288697490612249),(1453,136905372786872),(1454,38387564160299237716172841),(1455,15101239444),(1456,1657386792662138897),(1457,15532653963203970785353),(1458,77380107905922523895234720),(1459,1049462422531268756),(1460,136904298733751),(1461,136904298733721),(1462,77380144857966262831554733),(1463,131407076384942),(1464,963840145957314651),(1465,1720444884026613839),(1466,115460902284382870749143136),(1468,18776927656597554358921924727409786884),(1469,136904768495800),(1470,1121500773102297254),(1472,864791194214801465),(1473,2576145827362085630820895456452649),(1475,767592345487634866357978972216),(1476,959370087072440473),(1477,1121513417821560985),(1478,767592345487454656394670039081),(1479,28413003779748014686920729),(1481,140754199847065),(1482,136904298733749),(1484,106389641527147773230243913),(1486,12618036870511374032969),(1487,136901614280841),(1488,616566079247609626062098907298),(1490,136904701313193),(1491,105561640083519),(1492,1720444884228071486),(1495,12618009845614873600022),(1496,1720444882751512638),(1498,1072084487135500449676905406486),(1499,1085498367583641769),(1500,14093884491596361850967),(1501,136902687924377),(1502,11437274093764252966950),(1504,14942547288632491999256),(1507,1085491220154384585),(1508,1008927823371681944),(1509,13355951676603929157709),(1510,126455112474729),(1511,33249297426092078395891737),(1512,11437553318590417281059),(1513,136904701288617),(1514,954870333856481429),(1515,13208904684757167439930),(1516,13355951676603929239626),(1517,77380144857966264442167465),(1518,869298094457921684),(1519,120960574726297),(1521,15237582610421116428361),(1522,34156213151731934791540761),(1524,14462751801482010001480),(1526,557140121178913982342218612888),(1527,89464679944441726964629529),(1528,103367843513966311968006217),(1529,16644751446),(1530,14362771542),(1531,846777897163497635),(1532,96718234970215894479085593),(1533,136902688039081),(1535,9445818463005819003055),(1536,1071983719337189542),(1537,1032313),(1538,1008875590125887513),(1539,69277353582665),(1540,1040449724778561682),(1542,1035894441795960905),(1543,117110136447129),(1544,12618117935304666701894),(1545,117110941851801),(1546,5192851514010108884824865518108828),(1548,1153045213423902880),(1549,7584211047),(1550,1008923972798808159),(1551,1117015867252310105),(1552,1117015867252473951),(1553,12080627813),(1554,1474686),(1555,8486074288240386097190),(1556,8855473100956046852167),(1559,594280739987717618181918670936),(1560,115758816629146303980707865),(1561,1080987070233444447),(1562,8486511197879192567903),(1563,2031742),(1564,15435948132),(1565,869298094457921700),(1566,64382827035356422594650261),(1567,131953475846229),(1568,7084306412612870471737),(1569,108207347321663501030531124),(1570,112163609419939),(1571,16107044917),(1572,72544035688075634574524468),(1573,115461271246303540729077822),(1574,115759333183037807350177833),(1575,69520318997312981695266916),(1576,864783495015989297),(1577,1085498366040219821),(1578,13208377722364716572713),(1580,1049461872507076805),(1581,846776247090618516),(1582,2031674),(1583,77380440014876993648132279),(1585,1400689310483333182),(1586,314470018906905725240210792473),(1587,14093884488297558556734),(1588,11584848046354197815322),(1589,918840439003709588),(1590,1080990362929848378),(1591,4868332962466490523456144516300865),(1592,819738703186133049),(1593,136351522422885),(1594,16644472952),(1595,2031796),(1596,16711688345),(1597,13893099702),(1598,115763133694254929815601252),(1599,918840439003750548),(1600,824258248618221716),(1601,963853887033761815),(1603,113262516879511),(1604,131956831412335),(1605,18777313034753681551416683047986184196),(1606,105561639960639),(1607,1445725306756800571),(1609,948300457066335172313766887449),(1610,14094321396291258540138),(1612,968382784556253333),(1614,846777897163530409),(1616,1873567270283206711),(1618,106663500767381),(1619,13577312605488242360365),(1620,103371053468119765911011383),(1621,846820508001854151458145681496),(1622,886434589628002243432791408727),(1623,846777347407683748),(1624,8265105185167500648511),(1628,3023177),(1629,633893310382813289848211964053),(1630,1720501514378666078),(1631,900825487113781311),(1632,14227906618),(1633,1736762),(1634,9150269673678358126647),(1635,126455917625445),(1636,15436513382),(1637,886420080894709274208178593844),(1638,111225344864161881983033385),(1640,1736830),(1643,1474666),(1644,127008559980710),(1645,38387564223372725263777840),(1646,864791192536956991),(1647,1720507014486941790),(1648,14094393441789997473886),(1649,1116998272918945855),(1650,846777347407683732),(1652,1121502422705283236),(1653,93700237423233158239027272),(1654,8486367065101682327665),(1657,886432774689602213455200051296),(1658,756688308402659385),(1659,7600927854263769931926),(1661,1085497267669663932),(1662,13208440770560342220841),(1663,72846488485888830205403332),(1665,1441187619047669777),(1667,72846082585455016682102953),(1668,14094177262407122665524),(1671,15385093524711979917386),(1672,14130777979743512600646),(1673,15680241428791552679983),(1674,93698835389605563578744891),(1676,31132533394999174846930985),(1679,8855301945472603103291),(1680,846777347407716521),(1681,13355951674954393362506),(1682,93700237387198862721892411),(1683,93700606493222621251174512),(1684,911196411547523149598492000314),(1685,126455917699124),(1686,117655194099798),(1687,878301993499820183),(1688,33249297426093728133210185),(1689,12080422970),(1690,13208364209366677250121),(1691,819738698890780713),(1692,14228652096),(1693,136904298651829),(1695,123157382733920),(1696,115759333137980367646924825),(1697,98963630694452),(1698,131953475846245),(1699,16107602032),(1701,9445818460807668277424),(1703,93698466391613768066203670),(1704,136904768299161),(1705,93998668429974482205466665),(1706,633898146602654643219580125360),(1707,2576130969965588031413545358237721),(1709,4685968426419324624922),(1710,6490925730759509727213542756122683),(1711,53175285961234361156121588086444720160),(1712,14093884488297558581335),(1713,13208364209916566954019),(1714,1441187618913452049),(1716,103369872876510043615985751),(1717,12654858281820885524505),(1718,1153058407294967977),(1719,279807698323495990642088534057),(1722,886423103283045288725422334016),(1723,8782729062738666576869592633081897),(1724,69787045924535445265488724573532323905),(1725,106389051217824415880847391),(1726,982950687764291913615419686916),(1727,8855473088860211445860),(1728,554647917170256134592044474430),(1729,72543814183006268316975166),(1730,9187446935889221238937),(1731,131953610039350),(1733,131953475821620),(1734,100067638550582),(1735,810740296265965623),(1736,7464521014882104927849273736601665),(1738,14228570166),(1740,7464421960938582751550771944759354),(1741,172882219708871498864044395258267230584836),(1743,136904768397465),(1744,58035154713019594432110650),(1746,954873082366664793),(1747,1400725049443344478),(1748,30226023524740091458338844),(1749,15033860192),(1751,1080980467325198420),(1752,1080991469421576390),(1753,115461271219276444467191880),(1754,136904701386921),(1755,16107036772),(1756,1080973870255431752),(1757,127558852796623),(1760,1121523314298626201),(1761,4868332962467376039254565715746910),(1762,1080973873006846010),(1763,16712007905),(1765,140754200109225),(1766,569517102982186729793553367104),(1767,554661822215569208821899001876),(1769,12654903335411560087584),(1770,12080840728),(1771,13423247432),(1772,4868352778877179779426981237825672),(1773,684602125451796513),(1774,911191576139500684301604585536),(1775,96717644530288698296041501),(1776,16644571200),(1778,767590531287203621888407830566),(1780,16107118704),(1782,13208832637054841839674),(1783,108207125960685133325140041),(1784,12885426229),(1785,12886376512),(1786,12215287862),(1787,126457259958377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2174531,get4 s2174531 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2174531 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227c147895b1095 0x5c416987450642 0x291c43489bf18a2 0x22dc2e285a30c0a) (w 0x172443e8b13119a 0x2e620b8c62f0d42 0xddc0b8891d0346 0x191c34e87110dee)) (q (w 0x1d443a787550eae 0x12bc2838bb11252 0x23b42288a8f074a 0xfc458985c501ea) (w 0x189207ac6a10b92 0x197c330862103ae 0xb341658089020a 0x172407a8910820b))) (q (q (w 0x1a842e489310d42 0x16940c8821481eb 0x155c07f87eb0c7e 0x186c1e483c70116) (w 0x19a45a28a0708ee 0x244437381a31796 0x207c3ee87931252 0x1d4452c87571626)) (q (w 0x1d3c38887830d3a 0xfc446689311526 0x168c6db88b71256 0x1a842e4891d0b8a) (w 0x3d447087e30117 0x35fa0b8c6a10b92 0x5c469d87e315aa 0x3d4470887d0b46)))) (q (q (q (w 0x171435085c907e2 0xa144eb886882e3 0x181448e808b1b82 0x2a4c3ab862f02e2) (w 0x24ac4988db71626 0x21f445b85c50b46 0xfc446680f511c2 0x17ca045c6a10b92)) (q (w 0x5c617380f58c1a 0x1342045c08b1591 0x48a0c8c4d31916 0x26e45ab41a38c5a) (w 0x14020ddc2fb147e 0xb1c5fc41ab8356 0x1cac388862f0aae 0x15dc008820b0e42))) (q (q (w 0x33ea008c233028a 0x32fc5d441d7891a 0x2d3a105c8e711ca 0x4a42724285895e) (w 0x257a136c26d139a 0xffc39d42c7886a 0xc6e29d839512c6 0xd3642b85cb10d1)) (q (w 0x244a1aacb711221 0x319a1f8c905095e 0x20448a4451860a 0x118645188d11242) (w 0x21fc43c8a271071 0x1922d2cae50b96 0xbec459408f811e 0x1ac2d045c59192))))) (q (q (q (q (w 0xc144b645cd80da 0x21540e788d68c5b 0x172c43d41cf9182 0x198620088808cbf) (w 0x332a334c5cb10ad 0x25bc2e5888f14ce 0x14d42a1850b0d26 0x363c320466b8386)) (q (w 0x215c43a887905fe 0x172c0e18543111e 0x70c29a8cc70cd6 0x24c4520892a8cd7) (w 0x21a444f88cd1252 0x150c285866b110a 0x9a2335c1c30a6a 0x70c2a085351542))) (q (q (w 0x298a336c6030fae 0x2ad4349896f1a5a 0x226443189051162 0x2c2c21846a1918e) (w 0x111422481f70266 0x2194040885c83ef 0x1d44545859f19e6 0x167e349869112de)) (q (w 0x2d7a349ca3b10d9 0x70c2a0848d074e 0x10240308796874f 0x180c315866a8e77) (w 0x14c2b782408cd7 0xecc03783fd07e6 0x2a042db424186d6 0xdae2468b5f0bfa)))) (q (q (q (w 0xff600280c513f9 0x22a248c491134d 0x1d8448145b78852 0x23cc44f884b04d2) (w 0x150c43488e11252 0x16dc0e185410a6a 0x21fa413c5cb0bfb 0x9a441388390ec2)) (q (w 0x197c0e185410a6a 0x19a40e185410bfa 0x36340e185fd0a86 0x14d4663808b0bfa) (w 0x1a4a2fec5fd0386 0xdcc2cf87c30c82 0x7dc1968275074e 0x150c285866d0bba))) (q (q (w 0x180c2fe808b0a82 0x20f22cfc1c30a6a 0xdf421e88371a32 0x167c6e686a10efa) (w 0x14d42a085430a16 0x17f4550832d0386 0x23ac6a988e4887b 0x142c21e8ceb10be)) (q (w 0x70c29a85410a86 0x7da21ec5fd1542 0x2f3c51d86a106e6 0x22a4451804f0b12) (w 0x10f444a85051076 0x142c0458aa1065a 0x70c2a085350a86 0x2d1439d443d8bfa)))))) (q (q (q (q (q (w 0x7cc37b861d015e 0x1d5400f86910d3a 0x5143a8874f0ea6 0x247c250846b0102) (w 0x238c49485dd074e 0x21ac42682830a82 0x228445c89130a86 0x24cc49c8aa1119e)) (q (w 0x180c2fe85b711ea 0xe9e21e81c30a6a 0x24141f8845d1519 0x2a844678939074e) (w 0x10f447188a1109a 0x70c2a085350bfa 0x180c3eb866b074f 0x12bc43943a7874e))) (q (q (w 0x27e46eb43f190ca 0xe9c0e185410c06 0x180c4fc83a6887b 0x167e2e588388a0b) (w 0x2f3c61c85cb1a55 0x142c61284af1baa 0x2fd430183a70fde 0x70c29a843d0a0a)) (q (w 0x14140e185351992 0x39221ec5050cc2 0x34240a287510caa 0xdc69f85cb10f2) (w 0x308c2ee82751baa 0x37542358d3e8a0b 0x20f423588b48bfb 0x19a42fe85048cbf)))) (q (q (q (w 0x24746ab89308a0b 0x221445b884b119a 0x126c28245fd9256 0x904222836b0bfa) (w 0x8e405380cd019e 0x29d42ee808d04ea 0x70c2a085350a86 0xe9c21e87ef0b6e)) (q (w 0x70c29a8cc90c06 0x27e40e185411bae 0x266a046c3a70c06 0x2361d3808d0c06) (w 0x2b320e1c3c70585 0x157c49142418942 0x2212161c91d1242 0x222443c888b0106))) (q (q (w 0xce17f803286d7 0x21e442b888f1656 0x29ec52843a789e6 0xafc0d0443d89ae) (w 0x14165b18d788343 0x46c100825105e1 0xbc615a895884a3 0x20722fecba91929)) (q (w 0x22b42bc8ba914ee 0x22d445e88ab10b6 0x25a447546039176 0x19a646b892710e6) (w 0xd0c19d812b1791 0x27bc0fd80208cd7 0xc6c5024021955e 0x22742ed889883f7))))) (q (q (q (q (w 0x14f415480208637 0x27bc19887328043 0x247c59289268663 0x19b604f8b488bb7) (w 0x110e604844304e5 0xe7457b81351b09 0x1dc4221469392ba 0xaac57b895d0d26)) (q (w 0x5e23f80168887 0x2f7c06384dd14e5 0xfc04580c7856e 0x13766a3862b17a6) (w 0x13740fdc53b03f5 0x177415b8d4489bb 0x3f43a64693925a 0x25ec01f8917125a))) (q (q (w 0x222c6e084dd1212 0x3f662389230116 0x3f607e86050d25 0x351c315818b1559) (w 0x326064823889bb 0x152c30281491a89 0xaac2ef87ef125a 0x320207ec0fd09ba)) (q (w 0x31c3154693813e 0x1a8601f874d018f 0x25c5ef83e10f41 0x15204bc00b001a) (w 0x5e40328367013a 0xadc3d98b8905e2 0x3f43508097013e 0x351c04f843109ba)))) (q (q (q (w 0x86412140978116 0x10dc2638c32813b 0xc1c1148ad081fb 0x1dc4039806485e3) (w 0x137632f88ac860f 0x2761a1809d0679 0xcf642484a1108d 0x197e43384a110c9)) (q (w 0x233c48f82330375 0x22e4489886b109a 0xbfc463473b926a 0x224a3a6c4af1132) (w 0x1df441f885d0506 0x283c05988408ec3 0x19be655866f0876 0x230a08ac4590229))) (q (q (w 0x29823b8ca33149e 0xcf64208849067a 0x31b23bec09710a1 0x34a3d0c5f71632) (w 0x2c06840d38016 0x34600680d48017 0x192006c00d0211 0x3340324085810a)) (q (w 0x19604c8064819b 0x1a3204cc48d178d 0x147400940d588b2 0x42604689948027) (w 0x19ba21ec4590879 0x97400f451d886e 0x160e27c8582803f 0x1112337c49b0889))))))) (q (q (q (q (q (q (w 0xfce05183f30976 0x2ed2115c22b1465 0x11c442980b10276 0x22340898bdf0386) (w 0x11cc2e5847f059a 0x76c50383c5078e 0x20bc4be8bd903b2 0xc142bc87a30fda)) (q (w 0x1a7434d8757125e 0x2464525874f0e22 0x31ca238c941117e 0x252429786710536) (w 0x229c2858941125e 0x36ec6d8447188e2 0x25044a489eb12c6 0x12bc48c468d8a16))) (q (q (w 0x1a344858471104f 0x1eaa238c527127a 0x11c4045468d872a 0x25f44974471928a) (w 0x18fc0e88aaa8f57 0x8cc319810f1436 0x2bdc458487d8a4a 0x2afa476c49b094e)) (q (w 0x88c00e48f38606 0x53c1ff8b0d067e 0x15c44e0849302e6 0x107c2a280070b82) (w 0x15ac6cd4007847e 0x34a42d9814117f2 0x2a5437b862f19fa 0x1d4c3aa875714b2)))) (q (q (q (w 0x1ddc3e085f70ea2 0x216c29282330632 0x111200ec8bd0afe 0x14ec1ca81c109b6) (w 0xec0b9c7e314ca 0x1ba424341c193ae 0x12843d043ff8c7e 0xce1448032890f)) (q (w 0x28c03683f51975 0x136e3028b928927 0xef41d1806f1405 0x22e46f680390a8e) (w 0x330201cc4db057e 0xdcc0c080390036 0x15fc45b83631422 0x121c3a88a59117a))) (q (q (w 0x22cc26d88b5011a 0x224201cc8b91182 0x216c4bf8d6f053e 0x22ec2bb88b70abe) (w 0x33f43dd43a39156 0xe42d6885b0ad6 0x4fc203883d16f2 0x134c26881450286)) (q (w 0x10343bb88050f82 0x22e4460857f0a1a 0xca46be43bd9156 0x22c43dd8637175e) (w 0x2d544ae856b0b66 0x3684694823319fa 0x20143e0803910b6 0x143420686470eee))))) (q (q (q (q (w 0x1214455836306e6 0x2a543aa86f7077a 0x17dc3a88a590ea6 0x22e446084a10afe) (w 0x22421dec8b7117a 0x22c46f6859b17f6 0xef441e801d0036 0x1a4466188b71156)) (q (w 0x15fc2fb875114b2 0x230425088b9117a 0x266c6b68bd6803b 0x22ec2af8a33115a) (w 0x296454a801d0c0e 0x12842fb87510ea6 0x22f42bf88b70a1a 0x34ca00ec8c11172))) (q (q (w 0x29221dec8b7172a 0x151c15488b1095e 0x22e41d182bf0036 0x17642ee88bd1986) (w 0x22d41d1c3bd0c0a 0x22ea00ec8c1003a 0x22c400d8d290abe 0x22dc286883d08b2)) (q (w 0x230445a88bd0afe 0x11c07c80da877b 0x11d423b83cb0d9e 0x22c420384cd0652) (w 0x25742b5855f0b66 0x3684694823319fa 0xdcc1de803910b6 0x1a7454a8363081a)))) (q (q (q (w 0x1d443a7875314b2 0x20143e088ab090e 0x22dc2868cc30eee 0x22d425088bd0afe) (w 0x230445c801d0746 0x28cc6b688ac803b 0x296454a855f17ae 0x266c3a887531176)) (q (w 0x128400e85f70c0e 0x22dc28683a3116a 0x22e446088bd0afe 0xca00ec08d1166) (w 0x18fc0e840338afe 0x2de41c085b50b0e 0x35ea01cc523081e 0x2f8c03e40db895a))) (q (q (w 0x20f426e88b1028a 0xe9400e897b0036 0x1f645a84ab081e 0x110c458845517c5) (w 0x20f41bd8abb1122 0x148c6cc84ef0e3e 0x161425583a5003a 0x22d403e88b710b6)) (q (w 0xcb46c7832680fb 0x110c06382331122 0x25ec458885b007e 0x7426e84cf08aa) (w 0xc6445a85b7115e 0xcb43014363874a 0xe0600e897b0632 0x22dc09c8a731a65)))))) (q (q (q (q (q (w 0xe0415588ed09ae 0x22bc00e897b007e 0xe061d288b50b6e 0x51426b84a11165) (w 0x18bc1b18381107a 0x168c394872b0dee 0xb7a1b1c8b5081e 0x2fbc39e81f10492)) (q (w 0x196c27d862f01ce 0xa3c01b8233028a 0xe4093836083e3 0x1bec36580db075a) (w 0x2aac01b858703e2 0x1f0442d8dc51b32 0xe942d18777100a 0x1ffc45d4127881e))) (q (q (w 0x129c26b86ef06f6 0x514093801b1162 0x103c1d2883d09ba 0x16dc457807d116a) (w 0x15e445d412786c6 0x25ec6e283631b32 0x22d42d1801d024e 0x26044584127874a)) (q (w 0x1a444ea82fd0302 0x7c600e86330d52 0x2754040818907fd 0x1aa4352869106f6) (w 0x257c0c489e48493 0xc8426582db0c3e 0x20143e08249064e 0x25ec42d82330eee)))) (q (q (q (w 0x22da124c01d0b6e 0x1d4c54a85b30a4a 0x9242038585142e 0x2244196823303e2) (w 0x3704155885b10ee 0x1d1c13a831912f6 0xa7c4bf41f1803a 0xd1c448801d0e8e)) (q (w 0x6c401d81e91162 0x22d441e85a3003a 0x6c1d788908493 0x20f4124885b17f6) (w 0x22bc09388ad03e2 0x72093c8b50b6e 0x7c609388ab1b6a 0x22cc25089bd0d85))) (q (q (w 0x137420784e70af2 0x216c2d188ad1b8a 0x22d423f88bb03e2 0x22bc30387d7107a) (w 0x1f8c09388ab0b6e 0x7409388ab0c0e 0x7c624288b2824f 0x7c409384831165)) (q (w 0x22f2093c8b51182 0x49e09381f1811a 0x28bc124c3dd07e5 0xbf65ca842d0d6e) (w 0x2442018b0501c5 0xdc35b842f145e 0x11741b1c42d06a6 0x20f417e88b11906))))) (q (q (q (q (w 0x216c4bf86a1172a 0x22b4285853d04ea 0x11fc3f185d90bba 0x16dc45781271306) (w 0x49c3028891003a 0xbf469d897e85fb 0x4c40694127824e 0xe06135898505fb)) (q (w 0xe021c5c38b13f1 0x2a221c0c29f0352 0xa7c13589850262 0xcdc30281568747) (w 0x3c42528a73018a 0x1fbc04f8b8b007e 0x31614f874712f6 0x1284584868b1605))) (q (q (w 0x22b445a84dd081e 0x22cc4608605107a 0x3141a988bd024e 0x2d6c5e98dc510b6) (w 0x27e400e829f0e8e 0xc35440f18716 0xcb41a38bf900fa 0x13cc3bb87c11156)) (q (w 0x14c445a840f003a 0x181c46088910506 0x1d1c4568b5b117a 0x137441e80f1003a) (w 0xe00e87470ebe 0x740018bd310b5 0xd1c46040038bba 0x39406e86d680fb)))) (q (q (q (w 0x1bec32a86790c5e 0x137401b81230de6 0x22c40f488ad1b8a 0x742d1823300fa) (w 0x22d40a2885b024e 0x3c444881f1107a 0x22ac15a8b9f04ea 0x22da03ec0030562)) (q (w 0x230419688bb0106 0x22ac15a885b01e2 0x260c45e80030562 0x1a82001c01d00fa) (w 0x3764bd807d9b82 0x25fc00e80f10006 0xaac3a340038116 0x3c630287e2803b))) (q (q (w 0x49e0a886150681 0x55e25a83030bf5 0x28720ccc5910331 0xc3c00241f18476) (w 0xf7c210430d861a 0xd06245842e866f 0x2d6a1c5ca5d1315 0x2ba42d043af853e)) (q (w 0xd9c4e843bd8b72 0x33c0668005072e 0x27b415089ad00e6 0x146c60642a18726) (w 0x8fc20f8a1c8797 0xf8451743ff8c2a 0x1112203c051083a 0x10b40e48239063e)))))))) (q (q (q (q (q (q (q (w 0xa745c441c9885e 0xa7625e880c8473 0x2b7218fc4bb14e1 0x2c421d44878606) (w 0x29dc39344ab8962 0x12c629e8a0c895b 0x34dc41c828310e9 0x88e1118c86896b)) (q (w 0x221c43a8d8f074d 0x92421643a790f2 0x2d7c24680ed09d2 0x18142ee808b0c0a) (w 0x34bc0bf84308493 0x112425e84bb9616 0x123421644cb888a 0x28bc19985f289b7))) (q (q (w 0x1d940288c1907ba 0x136c1a780230766 0x2d9c2ee85d90492 0x30641f943338bb2) (w 0x10b42178a8109d2 0x1fec64c44db8492 0x123426d44dd8096 0xccc22284bd16d2)) (q (w 0x132c585834089b7 0x111422484bd09b6 0xcce30282490666 0x1902004c19f0011) (w 0x2074449434192e2 0x10c2265c859112a 0xd4c1b9877509ba 0x235a26dcb09075a)))) (q (q (q (w 0x12cc32e44dd894e 0x70c23d84750206 0x18fc1858b728207 0x274129447b82ae) (w 0x15e45ec409d85ce 0x249c591896489cf 0x306c49c44e9913a 0xadc252866c8a8f)) (q (w 0x184c4fb8c22894b 0x12740888b4c8b23 0xefc33445a188d6 0xdcc1d686c50e46) (w 0x21540fb803708d6 0x103c439803f018e 0x31e2af8c2311d6 0x2a5437983590b41))) (q (q (w 0x21546b486dd0c8e 0x11542e58b290d42 0x23f406387cb121a 0x142c591840f0b92) (w 0x246c41987a70fe2 0x14f4439857d0af6 0x151c6db853b11d6 0xd8a1acc93f1286)) (q (w 0x1a8442a845d0166 0xea448685cb1652 0x142c1998591091a 0x14ec475853d10e6) (w 0x22a44a185471b6e 0x36dc1ac86f90c0a 0x27418784e486b3 0xa94611826d84da))))) (q (q (q (q (w 0x36427788d70c0e 0x308a152c94310e6 0xa921b1c99d094a 0x11fc36d42a5893a) (w 0x19a411981a30e46 0x2154235899d11ae 0x103c2e488fd06c6 0x21cc01f850b1646)) (q (w 0x157c29d88eb0a7a 0x24fc4a185471b6e 0x27e461141a386b2 0x36dc1ac81a30c0a) (w 0x24ac2bb892c8347 0x2c45da43599252 0x22946b580ca86c7 0x245c49189091116))) (q (q (w 0x6c04543a98efa 0x24542508dc2875b 0x245c2bc89148aef 0x11ec0a08af48af7) (w 0x11ee250846b045a 0x12942bec5cb1651 0x36dc01f84c70aee 0x14f418c808b0a76)) (q (w 0x228a2bbc1a31912 0x27e4348884f0c5a 0x2d3c5948751056e 0x9d425780030b96) (w 0x181419985dd120e 0x36dc29d85771242 0x68c644808b0af6 0x94c4ba87508aef)))) (q (q (q (w 0xa7c00185e7147e 0x15f40a2828f13f2 0xdc2bd8db70a16 0x2c8c235853d10de) (w 0x1df4644853b1b72 0x16460d185770af2 0x11ee379875108f5 0x1bdc073801709a5)) (q (w 0x33843a887550caa 0x128423581450b22 0xc64045857b1646 0xa3c29d8db9006e) (w 0x15dc2bc886f0efa 0x5e0d18c890a7a 0x22942e589f91651 0xc257845d11ee))) (q (q (w 0x5c30283331212 0x15dc2bc877d10de 0x14ec6dc8db70a7a 0x22c0d1857b1912) (w 0x36dc1df857c802f 0x68c00b8b150aef 0x2ca42e58b16802f 0x68e00b85df056e)) (q (w 0x241c5fc801b10d9 0x33743ab83470c5e 0x36da230c4611146 0x1646594857d8b96) (w 0x68c397846113ce 0x2c540458dc71646 0x68e00b85790aee 0x12e2230c9f10dad)))))) (q (q (q (q (q (w 0x279a25cc8f31322 0x350451f4603802e 0x180e30185908c27 0x242400d803b03d1) (w 0x11ac22c8daf11ce 0x5c6e38b2308ca 0x68c3be80971912 0x1d8c05782c688cb)) (q (w 0x1a4437b862f0812 0x1d543ab8db90006 0x2c5467081e90ea2 0x181c13a803b0582) (w 0x1fa42ec85df0036 0x1df404b882b0f3e 0x229449d858d0b1e 0x2c8c25084650c06))) (q (q (w 0x15ec00b8c891b8e 0x1b7c61f42c78346 0x119445e877d1086 0xb1c6d784810942) (w 0x5c6e38b230af6 0x266445e42c78346 0xd1c58a8b7b04ea 0x1b8434b8dc71646)) (q (w 0x242405984af0876 0x180c4528465058e 0x5c0d1877d0af6 0x29c07b808e8347) (w 0x10260d18942858f 0x119620481a30a8d 0x223a2a3c1a3127d 0x15f60d1857b8afa)))) (q (q (q (w 0x277c6db80c719a1 0xa7c15a8b2311d6 0x15d46e38a050afa 0x119420481a3002e) (w 0x31e00b85df0a8e 0x23944908123109d 0x68c668454791a2 0x24343e5843c8afb)) (q (w 0x51425888a90c07 0x11942ba897b10aa 0x1024207857711ae 0x68c4758b23018e) (w 0x103c0a286028c83 0x102459180c70346 0x2154252857a8813 0x15dc46b88a90812))) (q (q (w 0x23ac320803f0afa 0xaac2ef44098346 0x246c15289308557 0x190420482ab10aa) (w 0x5c4758b23121a 0x288a152c0c70346 0x39c58481230122 0x103c32c86c90dee)) (q (w 0xdc298814508d6 0x92c4634409851e 0x73a125c8db108a 0x37040e7c85508b2) (w 0x36dc2e5888f0dbe 0x68c00b8b230f96 0x15de15280c708ca 0xa943a3829f0b21))))) (q (q (q (q (w 0x68c486857708ca 0x5c6e340c7818e 0x1b7c6124017818e 0x309403e81ce818f) (w 0x1f6493890d0f96 0x2fe447584090d59 0x2e7c196885503d2 0x1f42ef8c251b3e)) (q (w 0x21cc46b89271286 0x68e204872880fb 0x7a447585311062 0x73e46b89271286) (w 0x1f603e89e71849 0x12c44f7821b1bb1 0x51421e88a90552 0x24343e58855081e))) (q (q (w 0x6c4bd88eb007a 0x249c4a1807d038a 0x243203ec0c711ae 0x76c1e381cf0b42) (w 0x2f64001885503b2 0x1c4437b84a512fa 0x172c3908729111e 0x1fc449f80171062)) (q (w 0x142c48d88330f4e 0x24c429e803f10e6 0x1f429d88eb081e 0x223a03ec9271286) (w 0x552063c5cb077e 0xcec1a1812b065e 0x73e30382b105ce 0x7a605880ad12c1)))) (q (q (q (w 0x23f449880c700f9 0x24343e58be480fb 0x31e0e2801b11d6 0xa3c498855f0021) (w 0x24fc1df800311ae 0x250c4398519124e 0x21540638c251272 0x1f449c80171286)) (q (w 0x1dd43ca401191fa 0x22a40648af714de 0x249c475803f0e06 0x235c49c85190362) (w 0x3260c5862a818f 0x31c49885cb111e 0x27e2063c94318f2 0x35bc44788a90316))) (q (q (w 0x235c498855f0b96 0x24fc00b8c791286 0x62c69888ea8317 0x1464063890d0f96) (w 0x24e44938943002e 0x1f2c28b8d30818f 0x71400d88eb121a 0x24e400880c710e6)) (q (w 0x23f44a1801700fa 0x2e82008c5b7124e 0x5fc03783f7001e 0x28bc1ee80a30766) (w 0x33b435b842d01e2 0x250c6e385dd056a 0x18144fc8b95091a 0x18ac2db88fd0022))))))) (q (q (q (q (q (q (w 0x24c461180110c0a 0x1f625685b28023 0x42051c48b145d 0x107405140118b46) (w 0x4404689428147 0x112409984ba8023 0xa3c07240c7888a 0x102433e418b828a)) (q (w 0x229447b8908838b 0x91210dc86f10a2 0x128449142458e9a 0x1ac12142a5922e) (w 0xb9c04e825309ca 0x164c1808706813b 0x9142fc430199fa 0x25dc5f742458bee))) (q (q (w 0x30c04743439526 0x265c099800a87ef 0x2b42c1400b92c6 0x123c4f144098282) (w 0x4461b443d80aa 0x122e2e1882e88cb 0x16c02085c31b51 0x10c022805700b2)) (q (w 0x12c62e4880e895b 0x36a425dc5cb0ff9 0x15c02c805b0082 0x20022bbc043008a) (w 0x20222bdc2f5146a 0x15f616982e71aca 0x27c40785c9103d 0x16c42af881e8b07)))) (q (q (q (w 0x168c00b807900f6 0x16402080570c6a 0x1646021805b008a 0x15ea2c9c2e719d1) (w 0x1cac3178d030afa 0x20144048591051e 0x20bc04685931056 0x160c2bdc7f5095a)) (q (w 0x95c15b857a8afb 0x15dc256882f0afa 0x15ee13a85de8aef 0x206c2bec4a119b5) (w 0x177403c86051066 0x14d4415855f102e 0x36a413a857b0a16 0x16402080570c6a))) (q (q (w 0x14d6021805b008a 0x20ac00b855f0b5d 0x2c7433c8723011a 0x15c31a807900f6) (w 0x16c02280590082 0x234415457b8086 0x59c29a857b0a4a 0x16c0208da90aee)) (q (w 0x10c022805700b2 0x16c0208da90916 0x10c022805700b2 0x15de1b2842c8a6b) (w 0x2df22bdc57f00f9 0x60440084bb15ce 0x1c8c52c8a1114c6 0x14645b0871f06f6))))) (q (q (q (q (w 0x1e5c046882b0afe 0x16c02080450a6a 0x207c02b80590086 0x4b408c44bb9066) (w 0x27e208ccaf714de 0xfc25286a10c0e 0x207c25d848a825b 0x12ee1738c3a8917)) (q (w 0x269a29ac2b91461 0x1e1ff80070ade 0x24a1ffc23f0a69 0x260440d880f1b4a) (w 0x204c0c08dc70036 0x1954348859b177a 0x200417f83270d52 0xaa43fe87f51012))) (q (q (w 0x9d415a82bf0576 0x14f403c807500ee 0x122c3fc84ad105e 0x12b44178ba51066) (w 0x36a203ac48b0ff2 0x104021801b0962 0x16c02c8057008a 0x122c3fc84ad105e)) (q (w 0x1e403d857a80ef 0x10402280750f2e 0x15c02c804300b6 0x207a03bc0771026) (w 0x1e5c41980770a1a 0x16c020804500ea 0x20ac02b80590086 0x205c256882f011a)))) (q (q (q (w 0x245c04689188083 0x1162a28bda8087 0xdc202bc7d31105 0x1660d287330536) (w 0x1fa202dc5c30fb9 0xb42204075811a 0x1e625380778052 0x1f0202dc05b0fd9)) (q (w 0x181c3a987c51526 0xac2bf8a1112de 0x16c03a87f10fba 0x1ee457e87b480f7) (w 0x9943de829f0552 0x13e438684fb0d2e 0x17642ee850b04ea 0x16c03d802b0052))) (q (q (w 0x1ed400d87cc80f7 0x1fa43ee84ef0b92 0x128430387c5011a 0x24e3f886050fb2) (w 0x9f404089770dad 0x110c4bd87bd0f6a 0x9c29180930f62 0x1f7403d87e10056)) (q (w 0x2343f486050fb2 0x24e30387c50fe2 0x1f8404981fb0f91 0x132049c7d500f6) (w 0x1ed413c852b02da 0x18ac3de87b90342 0xac01380290886 0x24c3f187c90fba)))))) (q (q (q (q (q (w 0x992026c07b0fc2 0x19dc4b3802b0052 0x1343d8828d15fa 0x1f8c3e487dd0a56) (w 0x5b603d87e10126 0x1ee40b6899b0f79 0x270c3da809313ee 0x5b603d87e10126)) (q (w 0x1f84049853d0bb1 0x7143ec41a180f6 0x27ec3f483330dae 0x1f74295802b004e) (w 0x1f8404987e30f92 0x6843da828f00f6 0x5b43e2804d0f62 0x1f644c187e8838b))) (q (q (w 0x196c27d818b0dae 0x119c1ae83ab0d96 0x14ac14781c50f9a 0x5b43e281a10f6a) (w 0x1f8c3e4804d0f62 0xa401687dd0126 0x1ec3f0802b004e 0x24e29187dc809b)) (q (w 0x1d41d2816d8fce 0xa421f86dd0d8e 0x686016804d0fa2 0x1ed40e2c5310dad) (w 0x2da43e2814d0516 0x2b643de81a10fb2 0x1ec3f0802b004e 0x10fc36e89c700ea)))) (q (q (q (w 0xb402687d10052 0x1ed414781c48343 0x9c5ca87c517a6 0x1d403d87e10056) (w 0x7140b687d8838b 0x271c36381a10f72 0xa4016843f0dba 0x1343e88075074a)) (q (w 0x24e049807482db 0x5b40d0c4af0fa9 0x5b63f8804d0fa2 0x256c19685bd0fa9) (w 0x2dac02687d10052 0x7163f8816d0f62 0x1f642538b530fcd 0x25ec3da8531038a))) (q (q (w 0xa4016816d0f62 0x1d41d2807b0fc2 0xb602687d10fe2 0xc7402680770fa1) (w 0x1343e887f10342 0x1ee434987bc80ef 0x6d4144827d02ce 0x8cc03b86770dae)) (q (w 0x24c4bd87c50f6a 0x11743ec87b116d6 0x22c03a802d08aa 0x1ec3f0802b004e) (w 0x1f82016c04d0fa2 0xb43e4807b01e2 0x1f6422c818a80eb 0xaac3da87b100ea))))) (q (q (q (q (w 0x1f44013802917f6 0xb43e4853b009a 0x1de328807b0fc2 0x51413f845901c9) (w 0x1fc2013c0270052 0x99434887510cfe 0x1ec46e087b904ee 0x1ef403a87d9004e)) (q (w 0x1f84015802900ee 0x1f2402687d100f6 0x1f8a013c651005a 0x1f8401687c90c0e) (w 0x9e01387c500f6 0xc7402680790fa1 0x1fc403a87d9004e 0x14b4519402780b6))) (q (q (w 0x6341828aea8053 0x21c44a288a70afe 0xae4a48941126e 0xdec4b3878d0f85) (w 0x136203817e805b 0x10b202dc48f0c1d 0xbf4135404d809a 0x2f7c3b4407584de)) (q (w 0x296c69a407788a6 0x232c26e88c680f3 0x24e1a3883880f7 0x281a072c0410325) (w 0x186a078c0270082 0x10430f416d8082 0x68602086368327 0x18ea023c041008d)))) (q (q (q (w 0x10431241b58082 0x104013863e838b 0x9c020864284cb 0x9c020895e84f3) (w 0xa2e01386188513 0x188a146c0270c41 0x9c3dd42a9804e 0x10401387f285fb)) (q (w 0x9c0208b3a86bb 0x9c020866686e3 0xb7e02082de8757 0xc2e01380410615) (w 0x101e01380410fd5 0x135221fc0270da9 0x2de2220c0270082 0x1f7a229c0270082))) (q (q (w 0x10420544678082 0x1040b7440b804e 0x9c020803482df 0x9c020805c806b) (w 0x9c020810480bb 0x6460138190820b 0x10d20e8c04103a1 0x9c43e44358082)) (q (w 0x10401c448b8082 0x9c0e14039804e 0x1042d041c38082 0x9c23d448f804e) (w 0x1040f4447b8082 0x9c08141e9804e 0x1040a340278082 0x10602084088207))))))))) (q (q (q (q (q (q (q (q (w 0x2134059845d0049 0x51e47189051226 0x233443480331109 0x9940b640339252) (w 0x12b6046892c8813 0x377a258c28b02d9 0x172c49442dd85ba 0x1376146827889ab)) (q (w 0x13e646683471239 0xe1435e8b450325 0x246425f88bf086e 0x13ee24d89250f46) (w 0x214c3b481e90dc9 0x2232286c90b0f46 0x11fc0d785cb17be 0x1a743d1850d01e2))) (q (q (w 0x1d4c54a85811a26 0xf242af875114b2 0x25f40ae891909ce 0x1d3c3888579125e) (w 0x22fc2388629159a 0x79c27d84450b46 0x10342c08cdb0792 0x24bc2af84e712fa)) (q (w 0x1a742bc8919074a 0x1d4c54a874f0e22 0x1d4452c8a6d06e6 0x168c4928471159a) (w 0x1d3c34d82d0835f 0x79e203835d0bfe 0x40a27dc7110f55 0x1b3449e41038816)))) (q (q (q (w 0x212c22f89028a1b 0x143600b850c88bf 0x2c4c1668681169d 0x2a6a298c8b7119a) (w 0x14d60a2829313b6 0x29c4a480bd0a5d 0x191c4ee8baf0baa 0x14cc209457b8ba2)) (q (w 0x1a1436981db046a 0xb5c21a85a905a2 0x135c191832708e6 0x1bdc31785d509a6) (w 0x1d543ab89dd0d36 0x51451f87510e9e 0x1e4c4668b130526 0xf141e385c3116e))) (q (q (w 0x11cc07844138d6a 0x160e16685338596 0x7141ae869f05c2 0x1a743888b450f06) (w 0x36dc525874f0d36 0xb9c2f9860b125a 0x1b9c3bc84130632 0x22dc3c985c7123a)) (q (w 0xf141e389311452 0x170c42586b51256 0x1ad4299853085c3 0x1a7434d8b130f26) (w 0x22dc4668b4f0e9e 0x1a344a445318b86 0x16ca299c50b0a4e 0x11dc20880ff08a6))))) (q (q (q (q (w 0x1bac29984891536 0x11c369892d1b6e 0xb5c16c843503ae 0x1a7454a853105a6) (w 0x1d443a7875313ba 0x17440458429169e 0xf141e388b70f26 0x24c426386b51256)) (q (w 0x12262e188cd0526 0x27744b18a9b11c1 0x2ea451d87511252 0x16462e8892d0a66) (w 0x164430480990099 0x126c2228373069e 0x2c4c21682930912 0x212c1708171119a))) (q (q (w 0x24ac514808b17be 0xe1a04cc5c31262 0x2b6c59f852d0a2a 0x1af432389dd125a) (w 0xb4c21a875103ae 0x14c4425845f169e 0x22c0b885bf119a 0xf2451488b70f26)) (q (w 0x240c49583c5078e 0x170c498809906aa 0x2d414540998d6a 0xb440ed81dd04ca) (w 0x14c205ac16d06ba 0x28a412a89a105a6 0x12262e189311256 0x22c04c8bdf05c1)))) (q (q (q (w 0x2f7c04540999452 0x1cb429c8aa885c3 0xb94007834f1252 0x21a2172c8e10eca) (w 0x116c63f889f11ee 0xb9402d891d0826 0x9641f182030ae6 0x22dc04584330912)) (q (w 0x17ac170884b1256 0xb962e18a290132 0x76c244c1dd03d1 0x1d3c38885570a2b) (w 0x24b46db8a4b004a 0x117c17280a11382 0xf241e382e11096 0x28a435a808b1256))) (q (q (w 0x240c04c855d0f26 0x293a170c5c3116e 0x30da172c8690a5e 0x14ba170c5d105c2) (w 0x30da296c5d50dc6 0x170c2e882e106aa 0x138c0948b1a85c3 0x178c373842f088e)) (q (w 0xb845148bdf0132 0x164624d85c30116 0xd3c27083b10ec9 0x10b414e84451502) (w 0x126c04586e7085e 0xb845ef80990b22 0x16462e18a290116 0xb921cfc39f0115)))))) (q (q (q (q (q (w 0x80c3a98caf152a 0x15742b98db70bee 0xe7c3c2892d1262 0x170c4668a290ba2) (w 0x24743bc841285cb 0x24c417286d91256 0x22c5ef884b0132 0xb962c885c31452)) (q (w 0x24c216fc1eb05bd 0x24ac48e87790826 0x2f7c42580990db2 0x170c2c88a290116) (w 0x83c0ae84dc873f 0x36dc1e483c70aae 0x98c05780ab1256 0x1d443a786910e22))) (q (q (w 0x24c417f867b13ca 0x2642ae87930d6a 0x22c5ef884b0526 0xb9444f85911452) (w 0x83e2e188cd073e 0x170c4988305116d 0x24a44ee852c85cb 0xb942fd86730ea2)) (q (w 0x2f7c42585d1050e 0x28a4498892d0116 0x2a5401442878b86 0x278c52588e10ea6) (w 0x80c02a892b1b6e 0x227c22d8c3b0142 0x1574045891d050e 0x28a4498892d05ce)))) (q (q (q (w 0x277451540298b86 0x292c1c9875110d2 0x10b4299892b07c6 0x2f7c42585d10052) (w 0x28a4498892d0116 0xec422240298b86 0x10b426f83e307e6 0x22c24d86e70c1a)) (q (w 0x12ec005879a850f 0xd941c9820300ca 0x10b447083e300b6 0x174c3bc846f085e) (w 0x2f7c42582870052 0x170c51489310116 0xa1e050842e8053 0xb8410780291382))) (q (q (w 0xa6514808b0132 0x2a1c5a28189087d 0x277434e86f71016 0x1d443a787550d22) (w 0xa5414c889f0f12 0x21a442587790cd6 0xabc45b83c7078a 0x8f4305892b0726)) (q (w 0x79424a87850f26 0x1ad437385a313e6 0x123448e8a291262 0x2662e1808b0052) (w 0x15b407f830b0aad 0x1c4438d847701e2 0x1d3c0b680470d3a 0xf142988b4f05b2))))) (q (q (q (q (w 0x11fc3c9892b116e 0x1b9c2d189f303ca 0xa424689310d6a 0x170c04c88cd0116) (w 0x212c3bc8a54841f 0x5dc1fb42e1923a 0x27c218836504b2 0x29ac17080f711c2)) (q (w 0x1d5434e86f708ee 0x24740458a290e9e 0x292c49540f78b86 0x30dc172c5c3125a) (w 0x24b42e880f7073f 0x1b9c07bc5c3119a 0x12543c2847f0d6a 0xa424689f31452))) (q (q (w 0xfde2e1820f0116 0x642209c48d0dcd 0xdec37b82130282 0x28aa0c8c7370e82) (w 0x6441c988690a5e 0x22c42587790323 0x24b43c98a290ba2 0x24c460985c3123a)) (q (w 0x1ad410783f70826 0x79424a847f1452 0x22c014848d13e6 0x1e1415743f78b86) (w 0x22c0148a29092a 0x212c0c889308827 0x174404c892d0826 0x28a424a847f0f26)))) (q (q (q (w 0x1f6c48e89f303ca 0x170c1fb84630d6a 0x2660458029091a 0x227c107857b1259) (w 0xb8414981150de6 0x240c514847f1096 0xfdc23186b50fb6 0x123448e8099119a)) (q (w 0x4562e1808b0052 0x21a41458bd1113d 0x50c031816d0472 0x115c04488e10272) (w 0x1bdc1e2847714be 0x1d3c3aa892b0d3a 0x11fc3c9893105ca 0x79451484950f0a))) (q (q (w 0x247404c88cd13e6 0x1a44107892d022a 0x118c32384390696 0x22c014848d0fb6) (w 0x170c1fb89030d6a 0x18c3a8839e80c7 0x12341fb87db041e 0x170c2e8808b0052)) (q (w 0x18e23980b48053 0x2261e2878301e2 0x2664398a3f10b5 0xf6a05ac40705a1) (w 0x29744ea4115833e 0x64c22041398102 0x134c1e883e908d6 0x227a0c8c1450f4a))))))) (q (q (q (q (q (q (w 0xadc329820f89f2 0x177c3ac89e71262 0x1b7c6e384ad1206 0xd1c42c42e18a16) (w 0x86a172c5250c62 0xb9449180fd08b2 0x218c292890881fb 0x3f4329877c8437)) (q (w 0x4415b87bf0436 0x2342ef875913ce 0xc28586df1b8e 0x144c49a40fd85c2) (w 0x14943ae421b90de 0x7fc434421b8436 0x7c10d84ad123a 0x440e082fb098a))) (q (q (w 0x26fc3df89e704ea 0x3f400d85df1b3e 0x2346e386df0006 0x1c7200fc50b0116) (w 0x258c07ec9970266 0x168c4f585211292 0x3f20ffc01f0a16 0x96207ec963072a)) (q (w 0x10bc4f985f102f2 0x42c19142b78116 0x11dc37b862f0322 0x1a743aa8757032a) (w 0x9fc590867b0272 0x5e465788a719c6 0x27cc2f8891903ca 0x23540a287a308fe)))) (q (q (q (w 0x303c42989410c16 0x79a085c0290116 0xf241e383c505b2 0x75413a86af0b12) (w 0x327449e891902b6 0x8ec0bc82070212 0x15445f806503ca 0x10b44f183650f0a)) (q (w 0x23540a287a30216 0x270460788530c16 0x250404582b70142 0x100c3d241098052) (w 0xe4c0f886ef11aa 0x12544f985e90756 0x246449287a308fe 0x42e04588bf127a))) (q (q (w 0x183c3c285710be5 0x24f42c4810b13c6 0x250449287c70212 0xa40458c0f10a6) (w 0x18240f8860e8213 0x424246841f0db2 0x250428580fd126e 0x24da084c08b0052)) (q (w 0x21c428980fd81fa 0x24bc275850b0212 0x7c01481ff186e 0xa2421a82de8213) (w 0xc9c19182090226 0x984269806107b2 0x1a4437b862f015e 0x19ec3a887550eae))))) (q (q (q (q (w 0x1644538ce304fe 0x1f1c3b688d5028a 0x142c304860b124a 0x214c47487a3048e) (w 0x42e0458c0f0052 0xc8c56b84350511 0x1d5c348862f064e 0xbec0a28a3f0ea2)) (q (w 0x1eb4026411384fe 0x229c0898925091a 0x30dc3d188d500b2 0x22fc48c8c0f10a6) (w 0x264c1af80050242 0x352c2f9404d8116 0xb9c371823f0726 0x24f41e383c5009a))) (q (q (w 0x21c449b810b1232 0x424474852b0a22 0x22c0ff8941186e 0xa400f892f0a16) (w 0x1acc24a85f2809b 0x14ac43881098726 0x24bc29388e90c16 0xb9c084410b85ce)) (q (w 0x229a089c08b0213 0x1da402c86e50166 0x182c30689490a1a 0x142c01888530226) (w 0x22c00f810b1216 0x27cc11e866a8063 0x284089c9c10be6 0x23dc453845b0532)))) (q (q (q (w 0x182c173890b0ed2 0x4e6429808b117e 0x4e424682e900b5 0x21c42978941055e) (w 0xb9c48584af0062 0x2464045801f0216 0xc600f8029009a 0x11c2085c09f18b5)) (q (w 0x27cc1434195803e 0x7c604585711382 0xa6c64e89f30c1d 0x75c4928347114e) (w 0x7c6014808b03e2 0x16445388271519 0x23a41028511126e 0x242c285885303e2))) (q (q (w 0x22c0ca810b0052 0xc446a804d125e 0xb320cac029003e 0x1a6c0ba843b058e) (w 0x1d443a787b30c8e 0x249461083671416 0x242c2df80770866 0x27c46a82fb092a)) (q (w 0x43408241f18116 0xb34269834b08e6 0x191c34d86f70872 0x12e43a8874f0eaa) (w 0x30843b481451416 0xbec48587a3124a 0x416014885311aa 0x24dc45381a512f1)))))) (q (q (q (q (q (w 0x12bc2888367151a 0x2464474820507ce 0xf0c2b7805b083a 0x22c24a890b0a16) (w 0xf9a086c02910a6 0xda420c8a2f0bde 0x7c4082810d0a4e 0xbb445f83cf092a)) (q (w 0x654169878505de 0x13449783c30116 0xa400f803111aa 0x15bc1b48cfe820b) (w 0x15c4307410d892a 0x18740e141958116 0x1a740f9862f168a 0x1d4c3ab88530972))) (q (q (w 0x2f7c03b893d0e9e 0x249461088bf147e 0x1e8c0ca81d71232 0xc446a804d1216) (w 0x14ac474810d0f0a 0x14bc4a0892f10e2 0xf0c014801f020a 0xf4c0d540778116)) (q (w 0x170420183b10b4e 0x249423f85e5117e 0x9540fe81771842 0x24dc46a842b023a) (w 0x4343c2850b0a26 0x24bc438852b11d2 0x250424b89c10786 0xc44f981050a5e)))) (q (q (q (w 0x7c0458077091a 0x64208ec04d0052 0x255442941958c3a 0x1bdc3178b45032a) (w 0x1d3c3aa87570d3a 0x308408e88bf169e 0x123448c81e5124a 0x14bc03b847f13e6)) (q (w 0xc446a810510e2 0xa402687a30116 0xa400f8945003e 0x441a38878803f) (w 0x2a6443a883917ea 0x215c5fd8bbb0036 0x220c291852510f6 0x371c04685cb1116))) (q (q (w 0x42018c08b0a16 0x212c303804d89f2 0x2fec5dd8dcb113e 0x36d402640779b8e) (w 0x212c01e8021113e 0x145c494897b022a 0x6c5fa807711c2 0x142c6e38031095a)) (q (w 0x184c00140218116 0x371c48e884b1222 0x1efc0088031110a 0x8428585d90c0e) (w 0x9c495404d811a 0x10e416d84cf1222 0x2d4416e83270642 0x191c34e862f0d82))))) (q (q (q (q (w 0x2dc05c81850312 0x27943a8874f0eae 0x1e4c253867f037a 0x240a013c2ff095a) (w 0x3643ad802703f6 0x9d43df8c51009a 0x177c49480110c0e 0x21a44ef85190bb2)) (q (w 0x24744428021137e 0x2346e38031095a 0x142c014801f18ea 0x21d4049887e803f) (w 0x9e05488528043 0x227a010c02110f1 0x2252018c9110992 0x20ec42c831b09de))) (q (q (w 0x13644f8893114a 0x232c433803708c1 0x248c46f8de51092 0x2cc3c040778ec2) (w 0x13ba049c84b0062 0x215c43d88810942 0x221444588791072 0x240c1ad88c6820b)) (q (w 0xc4065859e822b 0x12b208ec6611bea 0x22720cac88b0b96 0x14c0f0404d809a) (w 0x6f614c88d48357 0x96a0f0c065085d 0x17dc00841f18566 0x191c3a88661093a)))) (q (q (q (w 0x5c30387d7023a 0xc0c058863c823b 0x64c1c280f90276 0x1b4436986bb04ca) (w 0x16ac11883d10822 0x2a542bf85ad1a26 0xdfa058c34b07da 0x1a9c19140f9881e)) (q (w 0x7c20f9c2d901f6 0x7f604f89f30be2 0x3ec0e1858b1ac5 0xf2400f80ff080e) (w 0x4fc20541ff878a 0x132c45241438286 0x96e65689008463 0x30ba020c4ab0081))) (q (q (w 0x9fe3be88e708d6 0x241c3c381990285 0x103c52f8829120a 0xa1e0dd89208287) (w 0x313c6ba80831a9d 0x2df4692832d0ec2 0x130c3a8882d0d22 0x126c09980a71632)) (q (w 0xdcc0c084450892 0xc00b84f509ee 0x232a159c0110e76 0x17e454985c50942) (w 0xacc4b787530bee 0xace0018011002e 0x28ca15bc69d1689 0xd0462a42c78e4a)))))))) (q (q (q (q (q (w 0x7d216eccc905b7 0x275c4828c3508b2 0x18bc5fc886b0036 0x2343aa87570dee) (w 0x147216fc84d123e 0x11ac12542e188b2 0x2c4c17d836c85cb 0x275c61443038006)) (q (w 0xca190c08d0036 0xce6fa83a70b96 0xd061f083b3018d 0x6b603281ad1511) (w 0x27242248135139d 0x65209ac447130a 0x36ac6eb8df311e2 0x32e43fb434b869a))) (q (q (w 0x23442358b090abe 0x103c478883f119a 0x292c34480f886b7 0x21b4432885d08d6) (w 0x3e61ad88370cbe 0x2124465834310cd 0x32fc04140f981f2 0x239442f88e11186)) (q (w 0x11ea07cc00301f2 0x5141478227100e 0x239c0dd803708d6 0x21bc469893b1246) (w 0x3e43cf877d0086 0x10b4129835302ce 0xa7c4fc85e50bce 0x4401f81190696)))) (q (q (q (w 0x267419980170006 0x7c014808d0036 0x6ec3c541198116 0xb640238bc10f1e) (w 0x8cc3c185530596 0x1d3c388869b05f6 0x24821a1c3d51526 0x192c3248343153e)) (q (w 0x18bc52785b316a2 0x8cc3a98757152a 0xa404584291526 0x11c35c4343803e) (w 0x1c441b08b450f06 0x1d443a786c50d3a 0x12841e2840f1496 0x2324465803708d6))) (q (q (w 0x1dec41f88c311a2 0x7c04584290686 0xd7e0fb808a8687 0xc00888f11be5) (w 0x36ac6eb8c79002e 0x46404586a1069a 0x6c04680970492 0xd0421842498116)) (q (w 0x1c521a0c08b085e 0x152c2ef82b10566 0x23419983ad003e 0xace08c82490116) (w 0x1de50c823100ed 0x151c4be834310d1 0x239c23588428687 0x10b423f83430efa))))) (q (q (w 0x5940ea81ab02fe 0x140c1a0824f00ca 0x111c24d84c300d6 0xe6c1188999014e) (w 0x1a441af82b3073a 0x1bdc3a787110ea2 0x2a5403b81810eaa 0xc19683130ea6)) (q (w 0x9d41588011002e 0x9241d6808b0666 0x360c00f8119011a 0xccc1d68119065a) (w 0x44158808b011a 0xef 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(1,2039866),(2,13825851550),(3,9445818456958035304617),(4,8560329676834253070472),(5,8523364146486831243416),(6,13087506587),(8,2039934),(9,38387859366772102945759273),(10,1261091464453488645),(11,16712073327),(12,1603340847951945733),(13,136903627808937),(14,1121523314298642585),(15,860235),(16,529896371968909834191821873204),(17,995405482033348757),(18,4685968440714922221590),(19,9150269673676076146707),(20,991307),(21,614090803521047515506053726267),(22,15238046538363716304990),(23,140754199945385),(24,12618392685119110127703),(25,594280739175979851533096312945),(26,3657474676341314050070369957897977117089710105),(28,4103509998749424698797861559027123566319730692),(29,11275534473),(30,13423018121),(31,13423149193),(32,1206602434930878510776937197151231050738908891886815537238936001896452),(33,8053981274),(34,77380144857966262361792681),(35,1842014031989407748),(36,130306423562388),(37,878300893853974677),(38,4868332966698911663913835072520246),(39,1008906380612722742),(42,13691617436),(43,1008923976355536948),(44,1044962119425368233),(45,1013427027637084332),(46,3813566280273114816448398145915590986864672772),(47,111225861386504544165945392),(48,106390158035979637269012512),(49,1924909441784851518908820577858474909284237892789637144580),(50,959373385405841557),(51,8523323609692205654185),(52,1697993415068139614),(56,14228062292),(57,855785096552456355),(58,7896035226495579611288),(59,9187446932590820761675),(60,14130701413052154830921),(61,1008923977160843328),(62,314470926191642823709529079856),(63,136905372377257),(64,14093884482799194873911),(65,38387564218865824484016169),(66,13020446739),(67,10256777044239291965461),(68,1220079938601632886624118534208677176427077965619757156190947039698948),(69,212),(70,2040049),(71,873787398487720084),(73,450656117170809487710199668774),(74,4706088541220902511881684694409369),(75,136905305038960),(76,14094069130383917064232),(77,596757225156414555084433989785),(78,5192891137460651781455982697447576),(81,633898146196740694758883819672),(82,210022828523620),(87,11437553313642614874137),(88,176501706697191964000614274225627542402998039912998561961868468228),(90,52174044722018715848546451191994007556),(93,10256632915856673923090),(94,1040432131384615062),(95,31905163611856771745369373099849900073),(96,873798943896707223),(97,968380583385440407),(98,9187518997331550052505),(99,64987622036106006844850328),(100,1121513418693976217),(101,12618009845614806229017),(102,968380584794800279),(104,963877534856052887),(105,963859941059395735),(106,29319661151889998011899924),(107,61662338058802992224895112),(109,106390158035979637336055839),(110,9187518997331482943641),(114,255039224581488759049782706180),(117,94569275646117),(120,856686849419560108615469981700),(121,109958746972232),(122,1062973221883093180),(123,39881383665670946430099157376796688475),(124,22747117186682210510807491534230687629726271963172),(126,9150630013884477407334),(129,2255918002842334804314384478118773078453337951605453160452),(130,4868273538927195979914344588386356),(132,1153038615548698793),(133,959370086871015577),(134,1085484621943619785),(135,11806208975238511067165),(136,106389641527148872473321501),(137,5192893613341468262515726284456088),(138,64684615655781529285214270),(139,1008911882332151963),(140,1121514518138511435),(142,75264487577460842431258711),(143,122609372487854),(145,106389641527147772022104089),(146,130869688240410236721250326),(147,8892344059559786389657),(150,75263897371732371945357465),(154,1121514516997644438),(156,337600155522733624238476357859357064151081),(160,106389051217826065684865049),(161,275402997523718933467442258259737467104698610896937025),(163,569517102982006555567996059703),(164,75263897371723026096529561),(166,136904701305001),(169,864779649745649816),(170,1008894837821505688),(171,1720444882751332383),(172,1008911880453062808),(175,1950081730946039843),(176,990909029768831124),(182,1747438439814627332),(183,188182603630526434778720468996),(184,1062973221883093173),(185,9187559539625948684424),(189,94569275629730),(190,584364524697841973062576439458),(191,112163609419970),(195,8117526769666436276372),(197,693275741697858322191322628104),(200,3925083617560566476540403209700416939431763972),(201,1769956437951479812),(202,136905305260144),(203,130305819451548),(204,13208440771110232514633),(205,108208011521560233533833254),(208,1783467236833591300),(209,913664128461906171837857210393),(214,338959457099096598894094861594618643013781),(215,5030592239596422564625996254601310),(217,77380144655277889508679840),(218,1823999633479925764),(221,314466089787212432411596234777),(222,9150418327108462772288),(224,75264487748615771623170200),(225,264946674236686412472698241028),(226,1805985234970443780),(228,69521352163624641044594840),(231,9187487461138907922584),(232,14315182367886666858500),(233,314470926117869361512107810857),(235,1085497267669606588),(240,990909029030469794),(243,11601895915261252610455584424728233821282337259524),(244,215425143324316055107249823748),(247,614082641869839596455638401188),(248,6936791018366443921556),(249,27505460752218012214624285),(250,58490900162361300105224836388607426625),(251,7933059328380188934296),(253,136904701567177),(254,9482621866514494857369),(255,7261367588408902583452471358873604),(258,1117010368755073113),(261,14094393446188715073608),(263,67706930267868496132759577),(264,11806208974138999431207),(265,210015244501039),(266,130870278536229392593797158),(269,1080990365681262693),(270,131403384914083),(271,8486331036854419472534),(273,131405465510039),(277,2576145827362085657847992926584905),(282,11216124826914795126824),(283,7139962842307603423298379156488278),(284,959370087005331609),(288,14093884488297558581339),(289,1080961229026295973),(290,14094276348199685841006),(292,1121514518138265675),(293,58490372745425529627051006022365413462),(296,105565801193621),(301,886434589628065343306000564320),(303,13208377724013984276553),(306,213860246470686),(307,11437553315291882373142),(308,69521167687169556660781208),(310,5192891137460651781457082477510808),(312,1736794),(313,1040435979809480854),(316,217708537167902),(319,5050914272049253653181047488913502),(320,819747499278868537),(322,14093884479500391555131),(323,4543574220027844481529511527391257),(324,215509513912350),(325,1751936541212688388),(326,1787965338231652356),(334,123709488029855),(336,64987621986560912378994857),(338,1080987064394973279),(340,1805979736741134340),(341,136904768413849),(343,959372836119945369),(347,15385021458320774881309),(350,1121499673590669460),(353,131956428611680),(354,614076294640320205283031974036),(355,106691873040607022645256265),(365,34156102471249898267664425),(366,569506823902603664673565237289),(367,4270931664975916252298415127772357203696558142),(368,6937153597319948840091178532266009),(369,112163139592373),(370,479153133530525938704801841335217332756505),(372,132505916678317),(376,314470926191660845252984823849),(382,279803768318201326599764410372),(384,4685936921013544935465),(385,1121501872412155967),(387,7932973754488771240105),(389,1751970081485447198),(390,113262651236535),(392,12886466742),(393,1720480622986649710),(397,1008923976489754678),(398,3383639),(399,123709488226505),(400,75264118732650810293747783),(404,13208364209916567281731),(406,12886392895),(407,869299743590981789),(408,5213153742139295070122232398553224),(409,9187559536327413899464),(410,106398090135931332913127456),(411,1008927826593300680),(414,7140002459411470252427070159888408),(419,4685909891719199383577),(420,1459212463790161989),(421,41377089701767973920224301309972299835),(422,12080971816),(426,117656267817055),(428,131956831281252),(429,261362115703346480703394909684105912737833),(430,314460346836157933512206548996),(431,968383884336480408),(433,8782516118614831367528893548584985),(437,72542633537319811026419753),(439,116561655931074),(440,1765480878152605755),(443,12617996333166656823363),(445,3383679),(448,75264155630643657657573528),(451,12027736546106405347394),(452,1044962122110001350),(453,11474446824332170059831),(455,737365),(457,959378883769442473),(464,7379584945275926978740),(465,75263528355776758612803736),(468,616566683378401470060021284926),(470,16711868585),(471,1121528813870047413),(473,128106796474565),(478,77380144848956866029813934),(479,16711688373),(480,72544109475046431921832072),(485,1035937873579024457),(486,8781650092016235233475),(491,64684615718845667091398744),(492,12986944728738331992096),(493,8560329699376321839267),(498,15906545869),(503,46527523607457323878092432146369265684),(504,92365352788008),(505,8855450583508270547144),(508,122609439637699),(509,93700016026269977133449303),(510,7600927854263769874585),(511,8892235973167320187033),(512,737333),(515,225328059175747842285173432324),(516,23576857594774246886965252),(518,111225344864159682825822285),(522,4685968450062046019646),(525,9445818460806594502832),(528,1008921229322191048),(529,1080987069898670284),(530,1080987069898653896),(531,959370086870974617),(538,14499483151245609754628),(542,1013427027637010588),(545,1121523315238166681),(550,122060219670551),(551,12618117935304666701846),(552,115457101728133599696740407),(553,279798025736176287515788148740),(555,106389936675054052161806368),(557,106115154485396),(559,963853891261988953),(562,126),(563,6287802019077125185725624383627268),(564,930985921866049433854026522689),(566,36573843403010711197589529),(573,4683329372914218759143896688120881838712627204),(579,1720444883153985567),(580,17780189206397363076881257029521563652),(581,275399523792215616206317459565868105676170671402852356),(583,3925084978689973300687557352345234569200607236),(584,123709890764989),(585,42540164200561700643981368677119492245),(588,8560329704325131124887),(594,75263897371727973898723464),(596,12618009843965538787359),(598,16711024740),(600,22972025741072761161400324),(602,819754098428944425),(603,12618144951954360098889),(604,4685869359322552852505),(605,106115154485412),(607,15034212566),(608,1080995317846638815),(618,15435874357),(620,314469112581547969281692196934),(621,3657614890788920800157685976669765098711228424),(622,23576488659887275137712132),(626,8264970106869923430552),(627,13356014728647979868234),(628,14094393459382183264315),(636,67706930020155672347729945),(637,126039666820379736475000874),(642,1416251146015537401359344594085409553285455937),(643,38387564200845929960104009),(646,131949919141999),(647,4685882870672667492414),(650,2170433252734053109969206095568900),(653,109959283810407),(654,846820507485345317393741316183),(655,1080990367829262441),(659,136355549610089),(660,136355549347945),(666,299612925157369155694870626329),(675,871577494882368536945510662236),(699,120960574890179),(702,314470926117869365361069744176),(704,111234383782268798545731663),(705,57495479759260739649080322884125548548),(713,136902151151780),(715,132507192058014),(716,16108085478),(717,11437553330685716389913),(718,1080995316638187683),(722,767587508972654631501200580663),(723,314466089898014509988858830907),(731,85),(734,4685882870672667426838),(735,123709353795737),(738,105561639829567),(742,16040902815),(743,1801505828357439540),(747,11474446821033702514710),(749,126458870489184),(752,77379554481075716596367509),(766,115460680878417989960867902),(775,990909029500231852),(776,968378385771700377),(777,38386973850978080128409625),(782,96717644530287048156061721),(787,8053252101),(788,4685954937063872380966),(789,140754199945369),(790,93696436884974090198638617),(791,3547457),(793,96717644530285399425548319),(796,1932058535269662739),(802,1896056129751384131),(803,3449175),(805,1837534625376403508),(806,3186967),(807,3252503),(810,3449113),(812,3514649),(816,1474650),(817,1769980630965846068),(818,3514711),(821,633893008114343298656281952408),(823,14430027871),(824,1044962119492493481),(826,693312920778601081504069263368),(833,2892123),(840,3449143),(841,959367338091905177),(843,3547447),(845,3416379),(846,3416411),(848,75263491484806059574755481),(849,9150548930945954545752),(853,3023169),(855,314469112544483328403635109920),(856,176488260026430),(857,1067470222628659369),(858,991322),(859,123709353795741),(863,3252551),(866,3449161),(867,3481929),(876,1085497817425420469),(879,136904768495797),(886,1008916274069856328),(891,3514721),(894,196271349153854),(895,14295867540),(896,3449189),(900,33249297426092078463115334),(901,38387564200851428122222665),(903,3023211),(904,3416427),(906,8855473083361713324136),(915,1720444884026613847),(918,130303403532450),(920,1013430876867526815),(921,1040435979809628329),(922,13208440776058035019846),(925,594280740356616501648637812838),(930,96718234826097957422948393),(931,136904701452472),(932,828761848514101396),(933,1724945184716423224),(943,16711950520),(944,864791195288797241),(946,130305551278274),(948,1117015867252736089),(950,1117015866313211993),(952,7464421968192137669240746486276137),(956,1008889887535693913),(958,136905304703000),(961,13355951676603928895533),(962,13691756725),(964,1720444882952609847),(966,1720480622986649694),(968,1121528813870031017),(972,1720507011265716318),(974,14094177263506634293307),(976,14094393462681389490270),(980,12617996332615961337881),(983,819747501359702073),(987,959372835851509917),(993,11438017259179548672126),(995,136354475212895),(997,15034138719),(999,117656267792479),(1009,140754200355017),(1010,1720507014486941758),(1015,140754199961753),(1021,810737553594581141),(1023,14093884491596361900119),(1025,732891938021772498227228344345),(1029,11437553315291949621286),(1032,113262516822174),(1034,9150409311109021220904),(1036,1008921229187940551),(1038,111225344864155832655814697),(1040,108207716328610267183710272),(1041,34156102471267492534231065),(1042,99135754568063921825587208),(1046,13893107903),(1050,1080973868778971237),(1057,39880734410662000788363148369993359385),(1099,7379562404181669642273),(1144,314470926191611288615056269353),(1147,314465182982266336189729808409),(1187,1736825),(1188,136355549855849),(1189,1117015867253129305),(1190,1008911881861857343),(1191,864791195288543289),(1192,12214804534),(1193,12885893184),(1194,117111143178393),(1195,15033376864),(1198,118210789040281),(1201,127008492937417),(1202,1720444884026351671),(1203,3383607),(1205,812120101421548119098948657177),(1207,3481959),(1209,33249297426074484129325094),(1213,136904701190297),(1214,13355951676603929239594),(1218,1121496924677259414),(1220,434181),(1221,14093884482798926389303),(1222,130857387474983),(1223,314470926191660845254394208311),(1227,127008023060630),(1228,11437553315291949621270),(1230,16711688375),(1231,1153053460767670429),(1233,136904768495799),(1234,16711688376),(1235,13691789501),(1238,869299193969549462),(1239,96718234826099056934559785),(1240,1720444883154198590),(1242,9445602263833278406807),(1243,109962438058089),(1244,3137857),(1247,131954818482281),(1248,16175177884),(1250,120960574922947),(1251,3481897),(1253,693273021061321334668216442900),(1259,136902688022697),(1260,154489907298366),(1262,3449209),(1265,120960574922953),(1266,4685896368825085386790),(1267,136904768413877),(1271,70126220762173494508462216),(1273,14832804012),(1274,14093884489946221781051),(1275,140754200043701),(1276,140754199961781),(1279,14093884491596361637947),(1284,792349332072776099606292791344),(1285,1720444883154165822),(1290,314466089639638481471992668185),(1292,4685968424769855873062),(1296,120960574455877),(1302,77378373745326066475860128),(1303,77379554481075716596400280),(1305,111225344864161882050404425),(1306,1121499673590669476),(1307,693275741697894364183554891796),(1309,4685954937063872184382),(1310,108207347321663497473687652),(1311,14093884482799194873915),(1313,1071983718196240547),(1314,77379554359467530467483801),(1317,1720444884228071518),(1320,12617996333166656675865),(1324,3449191),(1326,3137847),(1327,106389641527148872808980553),(1329,13208364209916567019561),(1338,14228553812),(1342,1540314091997560919),(1344,864779649745617045),(1348,963877533245440151),(1351,4685981949864469717065),(1353,1720444884026400827),(1354,3481969),(1355,314470926080962364765501112393),(1361,136905372786881),(1362,3137817),(1369,11437274092115052650534),(1378,111225344864161881848815657),(1381,136902688047273),(1387,1396146674501820463),(1389,12618144953603694714950),(1391,77380144799411771899748512),(1396,9445818463007429746864),(1403,122060220588185),(1404,15533059322356014186552),(1405,12618036870511575359561),(1407,14899929111),(1408,14429184023),(1411,8855473106448706035808),(1413,819742003801809045),(1415,6198790603742216781847),(1416,1153058406757335064),(1417,105561639911487),(1418,1080969472208920640),(1420,115461271246285942704291899),(1421,8191322742713088147605),(1424,15348659413069381173303),(1425,131956428628064),(1427,1085498367583903945),(1429,8855473082259450224692),(1431,1117019159948886127),(1434,1080969471201894455),(1435,792320012116377257676477235225),(1441,812120101089475198925517692953),(1442,12765583799854018551837),(1443,96718751479049958145302553),(1447,1720444882952659003),(1448,96718751551107552183230505),(1450,13208364209916566904867),(1453,136905372786872),(1454,38387564160299237716172841),(1455,15101239444),(1458,77380107905922523895234720),(1460,136904298733751),(1462,77380144857966262831554733),(1463,131407076384942),(1466,115460902284382870749143136),(1470,1121500773102297254),(1472,864791194214801465),(1473,2576145827362085630820895456452649),(1475,767592345487634866357978972216),(1476,959370087072440473),(1477,1121513417821560985),(1478,767592345487454656394670039081),(1479,28413003779748014686920729),(1481,140754199847065),(1482,136904298733749),(1486,12618036870511374032969),(1491,105561640083519),(1492,1720444884228071486),(1495,12618009845614873600022),(1496,1720444882751512638),(1498,1072084487135500449676905406486),(1499,1085498367583641769),(1500,14093884491596361850967),(1501,136902687924377),(1510,126455112474729),(1511,33249297426092078395891737),(1513,136904701288617),(1514,954870333856481429),(1516,13355951676603929239626),(1518,869298094457921684),(1519,120960574726297),(1524,14462751801482010001480),(1526,557140121178913982342218612888),(1528,103367843513966311968006217),(1529,16644751446),(1530,14362771542),(1531,846777897163497635),(1532,96718234970215894479085593),(1533,136902688039081),(1535,9445818463005819003055),(1536,1071983719337189542),(1537,1032313),(1538,1008875590125887513),(1539,69277353582665),(1543,117110136447129),(1544,12618117935304666701894),(1545,117110941851801),(1546,5192851514010108884824865518108828),(1548,1153045213423902880),(1550,1008923972798808159),(1551,1117015867252310105),(1552,1117015867252473951),(1555,8486074288240386097190),(1560,115758816629146303980707865),(1566,64382827035356422594650261),(1568,7084306412612870471737),(1569,108207347321663501030531124),(1570,112163609419939),(1571,16107044917),(1572,72544035688075634574524468),(1573,115461271246303540729077822),(1574,115759333183037807350177833),(1575,69520318997312981695266916),(1576,864783495015989297),(1577,1085498366040219821),(1580,1049461872507076805),(1582,2031674),(1583,77380440014876993648132279),(1585,1400689310483333182),(1586,314470018906905725240210792473),(1588,11584848046354197815322),(1589,918840439003709588),(1591,4868332962466490523456144516300865),(1592,819738703186133049),(1594,16644472952),(1595,2031796),(1596,16711688345),(1597,13893099702),(1598,115763133694254929815601252),(1604,131956831412335),(1606,105561639960639),(1607,1445725306756800571),(1609,948300457066335172313766887449),(1616,1873567270283206711),(1618,106663500767381),(1619,13577312605488242360365),(1620,103371053468119765911011383),(1623,846777347407683748),(1624,8265105185167500648511),(1630,1720501514378666078),(1631,900825487113781311),(1634,9150269673678358126647),(1636,15436513382),(1638,111225344864161881983033385),(1643,1474666),(1644,127008559980710),(1645,38387564223372725263777840),(1647,1720507014486941790),(1648,14094393441789997473886),(1650,846777347407683732),(1658,756688308402659385),(1659,7600927854263769931926),(1667,72846082585455016682102953),(1671,15385093524711979917386),(1672,14130777979743512600646),(1674,93698835389605563578744891),(1679,8855301945472603103291),(1680,846777347407716521),(1681,13355951674954393362506),(1682,93700237387198862721892411),(1683,93700606493222621251174512),(1692,14228652096),(1697,98963630694452),(1699,16107602032),(1704,136904768299161),(1706,633898146602654643219580125360),(1709,4685968426419324624922),(1710,6490925730759509727213542756122683),(1711,53175285961234361156121588086444720160),(1712,14093884488297558581335),(1723,8782729062738666576869592633081897),(1728,554647917170256134592044474430),(1731,131953610039350),(1733,131953475821620),(1735,810740296265965623),(1736,7464521014882104927849273736601665),(1738,14228570166),(1746,954873082366664793),(1747,1400725049443344478),(1749,15033860192),(1753,115461271219276444467191880),(1754,136904701386921),(1755,16107036772),(1761,4868332962467376039254565715746910),(1763,16712007905),(1765,140754200109225),(1767,554661822215569208821899001876),(1769,12654903335411560087584),(1771,13423247432),(1772,4868352778877179779426981237825672),(1773,684602125451796513),(1774,911191576139500684301604585536),(1776,16644571200),(1780,16107118704),(1783,108207125960685133325140041),(1784,12885426229),(1785,12886376512),(1786,12215287862),(1787,126457259958377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2174531 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248c473846b1685 0x1b1407c877d10de 0x10b40b3875106a6 0x179412980170626) (w 0xccc1d6801f0bce 0x9241af8373011a 0x22c03b85dd0232 0x2c044cc40778022)) (q (w 0xefc03b41ab8f12 0x8c635f827880ef 0x61434d87930169 0x2c842af85630aa6) (w 0xf141e4898f1432 0x198425a840f060a 0x375c6fa819519ae 0x441a683331b56))) (q (q (w 0x22c00f80170006 0xeb4124808d0232 0x1154420407780ee 0x11a05ac2e10a3a) (w 0x158c34e864b168a 0x292c4c7874f0abe 0x23fc001840f078a 0x242448380170f96)) (q (w 0x22c2148247011a 0x1e1c263801f0052 0x2fd403b88db1132 0x40c26b411980ee) (w 0xf1420787830222 0x32a43b3877d108e 0x1bdc52884b70952 0x1d543238711152a)))) (q (q (q (w 0x18043a8874f0ea6 0x23400b8003060a 0x1dc22a84a7003e 0x2346d941038232) (w 0x116452886470ea2 0x131c03b81031082 0x297a081c119094e 0x1bdc5a2878300c6)) (q (w 0x1d5434d869d0e22 0xf243ff80250e9e 0x226c0018a8f078a 0x23445288a3002e) (w 0x225422c8773094e 0x18e08c81031076 0x2e5442c80bf1125 0x228429e8df51b0e))) (q (q (w 0x226c00184af179e 0x2346e388a5002e 0x7c41d8895113a 0x23dc42e410380c6) (w 0x46646484af17a6 0x9262cd8a5d1525 0x4642578bcf119d 0x27208cc45d1192)) (q (w 0xac42c986df038e 0x4645ca8607039e 0xc0468017003e 0x220c3e58c64813b) (w 0x294401b83f08233 0x1a5432c866501c6 0x269413a82bb0c5a 0x37cc071c45d0166))))) (q (q (q (q (w 0x27408c8b5f0122 0xc1404680170116 0x23400b82490006 0x62426e409d8006) (w 0x213429e8837030a 0x98423380b9016e 0x9d43a886911332 0xf2425785dd0c02)) (q (w 0x211c3028dc7078e 0x2743b38849109e 0x23400b8003060a 0x18c03b8841013b) (w 0x1a4431641198206 0x177430082750ea2 0x23741828605095e 0x27400b800311be))) (q (q (w 0x1dc0818119011a 0x2e5408a409d80c6 0x394482853d17ea 0x98413180af0156) (w 0xf1c1e4830504ea 0x242448380030bba 0x1e1c04686051b8e 0x226442287510d22)) (q (w 0x18c03b809d1202 0x231c5ca8bf48157 0x23400b80031526 0x27448088ff0156) (w 0x2d92031c06300ee 0x10b42ee80ed1832 0x234246860516be 0x2ae031809d8116)))) (q (q (q (w 0x25ec51e85cb1885 0x25c03b80e5803e 0xd2a076c063011a 0x1dc6d58bf5023a) (w 0xc04680170156 0x2ae3a88a5901da 0x3b65ef81fd0c55 0x2ac12241038d42)) (q (w 0x23400b8c790206 0x18e03b808b00c6 0x1d4452c80e5012d 0x1dc30287cb0bee) (w 0x18c3f7808d002e 0x181400b80030696 0x18c3f7808d133a 0x2a4c4dc8b508157))) (q (q (w 0x6541a6830306d6 0x5c5b4814d1be6 0x212a072c003011a 0x189c37b8229091e) (w 0x1d5403e855f03da 0x103c0e983c7004a 0x335c33084550bee 0xa46d5819517ea)) (q (w 0x1dc3e58017003e 0x18c072808d0156 0x18c0a68dd7069a 0x356c239884680fb) (w 0x357413f8143168e 0x1bdc317825b1042 0x1d543ab8a59152a 0x312458c87510ea6)))))) (q (q (q (q (q (w 0x7c6e389a30f96 0x5c055806300ee 0x2ae03e8003011a 0x172c0018c7d1631) (w 0x7c3e58c49133a 0x1f4046806300ee 0x2343028c5e81cb 0x18c03e80ab01ca)) (q (w 0x73c0e3826c80fb 0x23414f84bb0c0e 0xaf42f389f88157 0x26141d18075194a) (w 0xbec16f84f70302 0x296412d882104fe 0x22c0558b190ea2 0x18c03e829f003e))) (q (q (w 0x1f2c001808d002e 0x524096407580ee 0x1f4031808b00ea 0x18c03e829f0ebe) (w 0x1d6031807d13ce 0x2ae03189e700f9 0x234c32a8455146d 0x1df4473890910de)) (q (w 0x17dc07c87511246 0x181451a87cb02ce 0xd9c2ee899d0f0a 0xe8c27f835106a6) (w 0xe043a4809100ca 0x5340558017018a 0x1f414f8075075e 0x7c1e1808b00c6)))) (q (q (q (w 0x18aa031c01100ee 0x1d60458b8b0bce 0x9d41a6830505b9 0x372c6fa819519ae) (w 0x181c1df89a50fc6 0x169203bc08d133a 0x37d4045801b1776 0x2ae5a8836a80fb)) (q (w 0x2ac1a68bfb00f9 0x1d443ab86910c5e 0x37cc0ca83031526 0xc03b808d002e) (w 0x13c435c834880fb 0xb3416c816f008e 0x1e0c4be81dd080e 0x1d3c380869b0e22))) (q (q (w 0xf1454982fb0ea2 0x21743b5855f0792 0x10a4434886510da 0x23400b83a5003e) (w 0x275c123800300ee 0x18c045801100fa 0x123435b8a2e8157 0xa1c42740e58c0a)) (q (w 0x6ec48e40f9922a 0x3e4041884b1222 0x2a542d9840301ca 0x7c54982330ea6) (w 0x23403e8075002e 0x18c001801100ee 0x49207cc0ab0116 0xa3409e80ff0152))))) (q (q (q (q (w 0x16ac0d082fd03ba 0x2a541178b4512fa 0x1d5c66d869d0e22 0xbc4250874f0ea6) (w 0x1dec00888cb0bf2 0xedc21641038abe 0x1d42468dc701ca 0xc008807700fa)) (q (w 0xadc0e140e58116 0x336c184874f045e 0x128408182f10bee 0x232c1e483c50abe) (w 0x20fc464877b119a 0x1f403a8017003e 0x4403b80e5011a 0x1d605580630006))) (q (q (w 0x4400182fb01f1 0x2ac03a88d08157 0x18c001801100ee 0x29c09a88a480eb) (w 0xd8c5da80af1212 0x89c11681c30d22 0xbec0f987510eae 0x51451f828f0376)) (q (w 0x21bc49d88d3054a 0x10c491877d0f3e 0x1f44eb80e500ea 0x234001801100ee) (w 0xa2a031c02900c6 0x2ed416880a903ba 0x8b40e1816d01fe 0x1e8c0dd81450c3a)))) (q (q (q (w 0x18bc34d83c50792 0x1d3c34e8b450eae 0xa449284a1147e 0x11fc5ef407580c6) (w 0x3fc6348477111a 0x22c113822d0386 0x1a6c01480630f46 0x28fc3a7869d168a)) (q (w 0x2e24446407d8942 0xc94634827505a6 0x22c09f80ff064e 0x2ae0318029124a) (w 0x76c10a818303cd 0x3e60b682650616 0x3e40ec82d70595 0x1d4429807d0156))) (q (q (w 0x1a6c34e862f168a 0x128451f874f0eae 0x1e8c1e383c9078a 0x24640318029124a) (w 0x160a03ac0630052 0x1f601480630f46 0x79c2ab84ed02bd 0x8d4106820903b6)) (q (w 0x10d402386850c96 0x2d1403e82d705aa 0x1d5c34d869d0e22 0xf142508a3f0e9e) (w 0x10a448c83c70792 0x1d449287a30116 0x229a07cc02900c6 0x8540c7853900b2))))))) (q (q (q (q (q (q (w 0x101c0e1830b126e 0xf2416880ff03fe 0x18c3d183c502da 0x2ac01341038052) (w 0x70c146813f176a 0x223408181db03ba 0x1f416b82d50342 0x1a6c34e862f168a)) (q (w 0x1d443a7875714b2 0xf241e284a1147e 0x1d4438891901f2 0x18c4a087a3124a) (w 0x1b6444640278052 0xa416982d503ae 0x70a03ac08b00c6 0x3fc03ec1db03b2))) (q (q (w 0x1e8c16682cb01f6 0x2a02055c02900c6 0x111c27180e90252 0x126c257890b16be) (w 0x1a6c3a78b4f091a 0x246430480750156 0xa403189410116 0x18c4a280270632)) (q (w 0x21c07340278052 0x1d60a2828f0316 0x18c01382fb1289 0xa403188bf0052) (w 0x16c2b881d6804f 0xabc25788710272 0x43417389450726 0xf0c0458c750086)))) (q (q (q (w 0x242c01388d51282 0x12ea043c0630052 0x15bc5ee8c3d02f6 0x12340eb88a705d2) (w 0x242c438813911ee 0xb9c1578853128a 0xa40318c750116 0x12542b785f28157)) (q (w 0x12bc10280ab0726 0x10c1738945055e 0x25040458c750c16 0x2ae03180291216) (w 0x2aa074c37d09b1 0x9c46a88bf010e 0x1142043c02900c6 0x15346aa40ab989a))) (q (q (w 0x27cc2f48393047a 0x229a07cc60b092a 0x284438845b0156 0x17cc2b789c10726) (w 0x7c045893701f2 0x251445f89410c16 0x9c46a8c7505ce 0x3e601480630f8e)) (q (w 0x31ac2198c4502f5 0x17cc2b789c10142 0xb9c305808b05d2 0x206427e8c528207) (w 0x19ac14c81f70233 0x27cc2f4823d1aaa 0x3e40848103092a 0xabc4a0860b010e))))) (q (q (q (q (w 0x235463a808b05ce 0x3e60148063004e 0x3e4081c6d903ad 0x25040458c7505ce) (w 0xa4031802711aa 0x15c42f4860e81f3 0x14dc2ca84988213 0x4765938963132e)) (q (w 0x8f445382990cd5 0x21c43e389f30156 0x25141c981030be6 0xb9c6098109117e) (w 0xf0c63a860b021a 0x24dc01388d5003e 0x250404380f9023a 0x9e01480630116))) (q (q (w 0x202c54981bd114d 0x1c344b786970ea6 0x59413a81810336 0x80c0fc806504a6) (w 0x124216860f06ca 0x168c00f85e90bd6 0x15e445f8c750116 0x9c0318029128a)) (q (w 0x5c43e3802a8093 0xae45f83930976 0x1d541b9866f0161 0x2a4c2638a3b0ea6) (w 0xac46a861705f6 0xd942f9806502ee 0x183c217878510a6 0x7c4f18bdf085a)))) (q (q (q (w 0x22c1d285a30f46 0x2464497855f18ea 0xa44a28579117e 0x13cc024802700c6) (w 0x12343e381ae8057 0x2514013808b0056 0x3f4015c0630052 0x229a024c0630052)) (q (w 0x13c413381670976 0xeec380869106a6 0x14241fa87510302 0x168c26084c30bee) (w 0x14fc4388b8311aa 0x21e24d88bf128a 0x5c458582030975 0x21c02d848d085e))) (q (q (w 0x2e0c46a8c130076 0x126c09980a710e2 0x265c1ca853f0af2 0x24dc45f894512c6) (w 0x24bc63a802b0abe 0x9c031801f0052 0x3d2015c0490116 0x1f1c1154049934e)) (q (w 0x21e4a28579124a 0x604438819f0335 0x19446a81651706 0x168c1f1836702e2) (w 0x2964045848d117e 0x1d4438084f102ce 0x7542af801f06a6 0x15e43a7871112fa)))))) (q (q (q (q (q (w 0x9c0318029128a 0x7dc25d8a2e8163 0x5fc103834f0bc6 0x1adc2df878500aa) (w 0x3d6045848d085a 0x2c40b8849b17d9 0x89439880f507c6 0x2d7c2d585ad0806)) (q (w 0x2a5463a86b70b7e 0x1c0427881670ea6 0x123421683530ea2 0x22c01588e9010e) (w 0x25f40ea855f003e 0x25142bc874f0e22 0x9c0148063125e 0x1cb425d81f68163))) (q (q (w 0xf8c007834f0726 0x2a4c46a81710eca 0x12342df842d0162 0x22fc4a28579010e) (w 0x22c4978c750abe 0xac4748027003e 0x16f2007c02900c6 0xd7404485ab099a)) (q (w 0x2d143c1855301e2 0x1a7438884fb152a 0x2ee43a787530d36 0xf1c1e483c50af2) (w 0x7c48c88bf128a 0x3c610890b0f46 0x9c0318029124a 0x2d1434181408057)))) (q (q (q (w 0xa42868944810f 0x22601385a300c6 0x2c61828c630c59 0x12ec4388b8311a9) (w 0x9d405888a71a42 0xbb4032817704a6 0x214c102805b06ca 0x24bc63a855f0b7e)) (q (w 0x22fc4a2842d095e 0x2242468b5f1232 0x3c48580270116 0x22601580630052) (w 0x157c4be82f10911 0x22fc42987a3003e 0x15e401283c9078e 0x2ee43a787110112))) (q (q (w 0x24644a2800f1216 0x3c6013802900c6 0xdc40ee80fb05a1 0x173c33182a9038a) (w 0x1a6c388878301e2 0x2ee4012874f015a 0x1e8c0458429048e 0x15e41e283c9078e)) (q (w 0x242c45f8919004e 0x25144298089001e 0xa463a802900c6 0x32bc35140ad80c6) (w 0x19402d878502ee 0x10bc63a836506d2 0x1234044800f085a 0x2b4438808b0056))))) (q (q (q (q (w 0x2f202dc02900c6 0x242c3518025014e 0x9c2bc89451232 0x3a449b80ad10e2) (w 0x2514044805b11d2 0x7c007890b1232 0xa463a802900c6 0xa463a400f80c6)) (q (w 0xac00785bf00c6 0xa4031893d0116 0x103c6e98afa801f 0x9652c825e803f) (w 0x443e585a71191 0x115420786070006 0xbc4eb88dd121e 0xbc302891711fe))) (q (q (w 0xe3c477801b011a 0xa656588dc804f 0x1982013c0270cc1 0x1814015c5dd056a) (w 0xd1c464402f921e 0xa45fd82bb1136 0xbc488870b11ba 0x10045e98880805f)) (q (w 0x10c017801080b7 0x16c489802f8ba2 0x18c0e488fe80c7 0x364013847f00b6) (w 0x9e200888113ae 0x244c00d802f11fd 0x27bc10c8dd8805f 0x1e4429e87330662)))) (q (q (q (w 0x275c01e8027005e 0x3642008881056a 0x6c47f40278056 0xa448880110e16) (w 0x245c4bd8913057e 0x9c4238d510a86 0xa4302890e8053 0x9c401388471726)) (q (w 0x121c4dc8632804f 0x244404189148053 0x1714464802710ca 0x27dc33040278022) (w 0x174402180270c0e 0xae3278278804f 0xbe15380c104dd 0x117a021c4971381))) (q (q (w 0x37bc48f405b8b86 0x28cc42f406391be 0x170c47040898ee2 0x18740158074815b) (w 0x129c008402b806e 0x3a6007841480eb 0x126c1b98d110bed 0x2662078caf712ba)) (q (w 0xc2c0b640f58716 0x161c0c48a1881f3 0x42600784e681fb 0x224c46782db10b9) (w 0x224a092c8d111a6 0x27e425782750162 0x4419988c70bba 0x23400b809d107e)))))))) (q (q (q (q (q (q (q (w 0x37cc0138d390c0a 0x38c43a41298006 0x375c2e5883910fe 0x12345b4842f0122) (w 0x274046808b0666 0x38e5ca80110006 0x4ce0728b690251 0x20ec44a88231141)) (q (w 0x11742eb41359146 0x227c13d862d0166 0x221442588e11206 0x9c04e80110266) (w 0xc09480e3172a 0xccc04540b381ca 0x2ce072808d0166 0x4a62f083dd0925))) (q (q (w 0x22c246842d085e 0x39404e80b30632 0x267a04ec08d0c0a 0xd1c41b40b38236) (w 0x13405f811510ce 0x12c4fc82b503ee 0x15741f187650766 0x176428585dd013a)) (q (w 0x4417d808d002e 0x93402583a0809b 0xc2ee804d0be6 0x272a025c08d0166) (w 0xad43a8886f0caa 0x239c23581451526 0x12c491877d1116 0x4404885dd04ea)))) (q (q (q (w 0xc0468017013a 0x248c309877c809b 0xc008809d011a 0x12e013804d0096) (w 0x2172026cbd506dd 0x37cc28582b506b6 0x12c46588c311a6 0x5c0598003009a)) (q (w 0x27404683530022 0x22a025c5dd0bb2 0x240a025c04b085a 0x8fc52240318062) (w 0x2ce24e8456809b 0x35a05fc00f0aa9 0x6cc095814f1022 0x107430a8d0705c6))) (q (q (w 0x33d462040d7882e 0x4561cb83cc81cb 0x37d208dc00f08e9 0x7f45ef41338c56) (w 0x1a82099c08b0266 0x37d404581330192 0xaec56581348267 0x226404688a50266)) (q (w 0x225209acd950036 0x37d40a289d7003e 0x229445081351126 0x1164263831b011a) (w 0x20ec6ca801b1132 0x275c6fa401f8266 0x7c04e889c826b 0x4e600d8d94803f))))) (q (q (q (q (w 0x168c00b8d871465 0x51426b86f5152a 0x103c00f8db51126 0x20ec44e889908b2) (w 0x27409c831b0266 0x225200fc89f0a46 0x229200fc01f026a 0x1e7200fc01f011a)) (q (w 0x20ec448832d1862 0x22a400f88590266 0x27444e804f1126 0x37d200fc08d114a) (w 0x7e454801f077e 0x9e01386b51231 0x2c2a027c9c503c1 0x258c4cb842f097a))) (q (q (w 0x8fc156833a8267 0x185456f8048826b 0x4e62bb81e08093 0x98209ec46f1395) (w 0x29c139413f931a 0x50e14c826a8283 0x26b419c80cf09c9 0x3a2067c2990c22)) (q (w 0xe1a0a4c3050aba 0x8e4045414f8462 0x5be22985ac82bf 0x5ee0f5819317d1) (w 0x21720c1c23b040d 0xf1425841858132 0x444a2418b8792 0x66e00188be831f)))) (q (q (q (w 0x67e17f8ddd1669 0x68622a846b1089 0x12b4494851910d1 0xb1a0d7c08d0436) (w 0x236c125855f0a46 0x6f648389091206 0x1344269840f112d 0x5fc1a780c6838b)) (q (w 0x218a063c6ff0862 0x212a065c8370196 0x71e1aa89030f52 0x375c6a38a331b55) (w 0x1a7408d41cf937e 0x18040f3c74f03c3 0x1df4147886e83d7 0x26645878b8683db))) (q (q (w 0x7ce001801f171a 0xb3a0fec37d0a1d 0xbec0c741ff81fe 0x80e00185d117f2) (w 0x323a103c09d1b55 0x4b2106cb510afe 0x27442482070192 0x8561d6812d8116)) (q (w 0x312c3a88a5900c5 0xc00882fb160e 0x4b45dd808d1196 0x25ec04e82151092) (w 0x4b604e8849025a 0x1d44348814d07f5 0x36404689230bfa 0xc46582fb025a)))))) (q (q (q (q (q (w 0x85604e89010022 0x1a443a88c4b0021 0x4b406c894d07f6 0x86e10a809d1202) (w 0x2c1c10d8bfb00c5 0xbec625875114b2 0xc008809d1196 0x8561d6808d042a)) (q (w 0x343a041c0831239 0x6b410f421b801e 0x8546c041ad8e92 0xc465801105f6) (w 0x2745ad8923123a 0xfac09d8264843f 0x16cc193810f03a2 0x2a543178735199a))) (q (q (w 0x1d443a9875714b2 0x248c58382331526 0x247c2898301011a 0xa3c3c7891d043e) (w 0xbec096821510ce 0xc04e88cb0022 0x232c0418920825b 0x234491821510ce)) (q (w 0x4b414f809d129a 0x20e10385d1031e 0x2b14096c21b0e41 0x4ee2d1855f002e) (w 0x191c3a885f7031d 0x74604180750ba2 0x32c41f813b0ef9 0x5c0e88a511952)))) (q (q (q (w 0x9c0418075086e 0x10dc1eb808d003e 0x32e5e9808300ea 0x230c2af81d3031d) (w 0x174442e88d111a6 0x14544be41d18106 0x1bdc00c8baf066a 0x1ca438086470e22)) (q (w 0x157c04487230e42 0x89c0f44019828a 0x6e44128baf02d2 0x271c363831d036e) (w 0xdc07386570ca2 0x7b4437879f11ce 0x74463781450032 0x20c03a809d0006))) (q (q (w 0x207200cc9bf002e 0x21a449688e10346 0x5c0418019119a 0x2104478818e8033) (w 0x6441f877d106e 0x1941a283a30302 0x1d1c3a480170122 0x53414f83af0702)) (q (w 0x20c00185d10196 0x212a00cc027086e 0x20dc046877d0276 0x11645e9883f109e) (w 0x37200cc0830032 0x22c00c80c5818a 0x8cc0dd80268033 0x20c04689090006))))) (q (q (q (q (w 0x31404540cb918e 0x2f4c43180cb108a 0x1f42aa40198032 0x640c7407d8aae) (w 0x11ac42540198ba2 0x7142a3855f01e6 0x1d5454a86f70112 0x4425089650ea6)) (q (w 0x7c063804b08fe 0x27400189f9004e 0x3140e089bf0106 0x12e00c801b011a) (w 0x16cc628855f1b85 0x26fc04480f3081e 0xd4c4b5883e8113 0x230c2f2840f085a))) (q (q (w 0x1b141bd89f510ba 0x128404487230e3e 0x26fc041809d004e 0x6c04680c50382) (w 0xc02580110032 0x236447888608097 0x12c04540c5918a 0x195423f86748097)) (q (w 0x1284113847b1086 0x9c49d80110376 0x6c0f6886f006e 0x514473846b0116) (w 0x234c3be879f0382 0x20c001804b012e 0x23e200cc019011a 0x714421404b818a)))) (q (q (q (w 0x1bdc0258481067a 0x27400185f70eaa 0x20c01384a11b4a 0x6404680168097) (w 0x1d846d381f28033 0x2112062c011065a 0x1d5401286f705ca 0x31e2bf87a10ea2)) (q (w 0x298a065cddb1199 0x3760468017035e 0x34946938d231a29 0x1c1438687110d2e) (w 0x6406e80190006 0x376046800f003e 0xbd42e880e9031d 0x157c00b801f0006))) (q (q (w 0x21a4436808d10de 0x3764eb80dd10ba 0x6b209dc6ab0405 0x4c4261844501a6) (w 0xdcc4c28b7d105a 0x296427b84f50302 0x4425087a10ea2 0xa7c00c8083013a)) (q (w 0x142c2a080d3802e 0x3744eb808b13ce 0x4ec6c840dd804e 0x20c0468017126a) (w 0x644358933119e 0x21344eb80191252 0x4206ec01901ba 0x5c06e808d0096))))))) (q (q (q (q (q (q (w 0x147c069413b811a 0x4ec06e8019011a 0x274008873b004e 0x48a069c08d0032) (w 0x1bbc41b885f08fe 0x314016818d0392 0x2864092804b0e76 0x4419687150942)) (q (w 0x147c00b8083013a 0x9c06e8019011a 0xb6069801f0ec2 0x5ba025c4591081) (w 0x1bdc1b1872107b2 0x2f6438b87190e22 0x23840a28087001e 0xdf4420877f11ca))) (q (q (w 0xc03a87090642 0x34e23588da818b 0x7d2091c7cf0105 0x4960d081bd17e2) (w 0x20d42c084590189 0x239c47088db01e6 0x22c09288e31082 0x27400b8821004e)) (q (w 0x296432380dd0106 0x1bdc3a98a950ea2 0xb40918cbd0eaa 0xb403f80190022) (w 0x1fe387807c8033 0x6601683ad0031 0x27425280ed007d 0x22a016c08b0032)))) (q (q (q (w 0x6600c802d0192 0x2112016c4550095 0x20e2016c02d01a6 0x37cc5ae85fb1862) (w 0x1d41a68303032a 0x4404680190106 0x7401fcbf50006 0x6401f401d8032)) (q (w 0x36c2b48038807f 0x2a5437b85b50222 0x1dbc44287530eaa 0x17ec2c2840f08aa) (w 0x37cc6eb8b5d0466 0x1d41a683030696 0x26fc01f809717ea 0x27404680190106))) (q (q (w 0x7600e80030022 0x11f2025c0191be5 0x2d542b58027080e 0x1dbc442840d0652) (w 0x8cc5ae857f0b5a 0x2fd41a68cc900ea 0x3c28580190106 0x1d3c34e875114b2)) (q (w 0xbec6258753152a 0x44001808d013a 0x12c04680970556 0x135200ec01d007e) (w 0x64443801d029a 0x230a062c01d029a 0x128406388410c26 0xc008808d0106))))) (q (q (q (q (w 0x740a68bfb004e 0x3ec01c40c7818a 0x356c0cc840d01fe 0x15fc46388db1206) (w 0xe45ce8dd68073 0x191c52c8a951312 0x1f3c58c87510ea6 0x35442858011004e)) (q (w 0x23400c8083018e 0x31400e814d17f6 0xbec50a40398006 0x1df468f8909031e) (w 0xc2e8803911a6 0xe604680190106 0x103c0088b2b0a09 0x15c43d84550a2e))) (q (q (w 0xe443c887f1116 0x745fd814d018a 0x23400c8083013a 0xe600c8a74803b) (w 0x22143ab80f11aed 0xc0c2bf820d0bf2 0x440ca8df3069a 0x23400c80830006)) (q (w 0xe400e801b003a 0x23400c8d468073 0xdec4fa8df080af 0x128408280890e3e) (w 0x20c0018017004e 0x5cc04e80110032 0x234221814d0076 0x64664401d803a)))) (q (q (q (w 0x16dc02b8039003a 0x25c0fd8032803b 0xeb404685df0582 0xe600c801d0022) (w 0xe429d80330329 0x23400c8011075a 0x6ac0c74033803a 0x1aa4352869106f6)) (q (w 0xbd42e889af0073 0x7400f82770006 0xd3202bc08d188e 0x15e00c80570036) (w 0x7c00185d10071 0x1fc40e4039803a 0x20c00b88891b16 0x64046888b0ede))) (q (q (w 0x18cc08780270006 0x363c42b82330072 0x7c00182f50106 0x21ec046888b003a) (w 0x15c00d80190066 0xce04580191be6 0xb5c17e805f0915 0x18bc2928745021e)) (q (w 0xa43b78885152a 0x3f45ae87530eae 0x1d44c5827d0466 0x2fd41a68df3012e) (w 0xc008832d007e 0x7400f808d0106 0x221a014c0330032 0x2eec43d870b12f6)))))) (q (q (q (q (q (w 0x222c01480830042 0x64019887f011a 0x22142e8818f003a 0x15fc01240198032) (w 0x2eec470845500ba 0x18bc165821102ba 0x2e405b86470d36 0x212c3a8874f0eae)) (q (w 0x13e44c580f513ca 0x240c4968c1d0f26 0xa40d88033013a 0x9dc00182d505ea) (w 0x7c041808d0032 0x63c00c85cb003a 0x269400cc04b0ba2 0x641df8dd6803b))) (q (q (w 0x4403b80028043 0x9a2010c0210032 0x62012c021074a 0x2674012402998f2) (w 0x28f2012c0190052 0x337c3a88a590b96 0x9462480270942 0xe9410384c7011a)) (q (w 0x644d1850b0042 0x263c2af81c68053 0x141c28b8647120e 0x103c2fb81470ea2) (w 0x31e41d48017005a 0x841d28019011a 0x9c10384a1098e 0xa400f8305004a)))) (q (q (q (w 0x22c2e8818f0006 0x8401b84da804b 0x2f642078b1108d6 0x6541a68cd70d8a) (w 0x1c443a8800f1b56 0x441828b210bf2 0x5c4df801f04ea 0x181c63c899d134a)) (q (w 0xc55183330036 0x9401083a50032 0x329c412848e8007 0x2a5436386f30312) (w 0xdc36e86470126 0x212c00f840f0062 0x31e44ce891d004e 0x240c0108019013a))) (q (q (w 0x26fc00b87930006 0x73a001c021074a 0x5c6a18889025a 0x38c2e58021074a) (w 0x841d280190006 0x19ac2f94003869a 0xc13a801c8023 0x646da808d1a8e)) (q (w 0x641df808b004a 0x62a00bcde10007 0x22fc49e810101f6 0x235200cc0030f46) (w 0xc5c088a7198a 0x7600189488037 0x24ba00fc0030a91 0xc49b40218006))))) (q (q (q (q (w 0xa60018852804b 0x242a016c0031119 0xc47440318006 0xe600189408067) (w 0x24f201fc003114d 0xc30b404b8006 0x17600188d480af 0x249202fc0030f45)) (q (w 0xc43840758006 0x1fe00187c680ef 0x1db2041c0030ed1 0xc40a40898006) (w 0x24e001894a811b 0x7ba04bc00317e5 0xc62e409d8006 0x2e60018c1e816f))) (q (q (w 0x812062c0030d61 0xc29340c78006 0x1a600180688193 0x14a2069c0030589) (w 0xc63b40db8006 0xe0018b2e81bb 0x38e00e85c3184d 0xf2a076c7790041)) (q (w 0x12544f140f1874a 0x3d622f802081e7 0x33da003c60d000d 0x14fc04d40fd8532) (w 0x600081e88137 0xff2080c2950279 0xfcc21241058546 0x14602880a2821f)))) (q (q (q (w 0xfba051c0b91b9d 0x3d41eb40b98112 0x14e029811881eb 0x11ea011c0230251) (w 0x20c11b4111844e 0x14e29b80528233 0xa0401f827d00ed 0xbe407f82cc8247)) (q (w 0xe42af8020824b 0xe0c02041298096 0x212c19485630ac2 0x741ac892b1252) (w 0x4a4608844f093a 0xd5c1ba86448083 0x77407f84070512 0xb2c166855303b6))) (q (q (w 0x1a6c2b285670326 0xc940ed8234825b 0x2cdc0a2855b051e 0x2f7c08680290786) (w 0x1c442af812d0066 0xbec15b81b50d0e 0x1d442b3805f0aca 0xc2a086c7570c5e)) (q (w 0x17fa096c55103fe 0xadc0b6812d021a 0x159c2b2805f0d36 0x1d3c51f410d85f6) (w 0x3743c2810d025b 0x1fc03a82d30bda 0x63c02e819b004e 0x66c0968074821b))))))))) (q (q (q (q (q (q (q (q (w 0x102209dc18f00ba 0x153c23c80ff01f6 0x4ea07dc58d0b1e 0x4342f9847f03c2) (w 0x4a42ae807f004e 0xa3c6af410d8096 0x2f7c0148b37028a 0x6d4164868701ba)) (q (w 0x11d40ed848508fa 0x1d5c317800f0ab6 0x15942af805f0bfe 0x1d4250804b0ace) (w 0x1a740c7805d05f6 0x43608685e50e22 0x64c14480ff08f9 0x163c2a780fb090a))) (q (q (w 0x3ee34e84a10b1a 0x12c2b28567021a 0x4b40c7807500be 0x66c03a818f00ba) (w 0x1e46b0410d80e2 0x1e602580250006 0x3052086c10d004d 0x79c228412d861a)) (q (w 0x9c03f812d007e 0x125c23f80250336 0x182c2f989f3047a 0x1dc15c8154825b) (w 0xc5c055833f0676 0x4ee0cd807f007e 0x37209ec2af01b9 0x4ec09e8155145a)))) (q (q (q (w 0x4b40378ae90a16 0x27cc11e8497004a 0x5f2096c60b0be6 0xfc08280fd0ff6) (w 0x151421880770156 0x2db4285842118b2 0x1ac2e689b5077a 0x125411e812d00da)) (q (w 0x12c2f9849713e6 0x940cd807f0c16 0xb9c06e406d831e 0x4342ae806d01fb) (w 0x4fa036c12900e2 0x3ec2dc868f00a6 0x8f4305855d0aea 0xfc18281eb060a))) (q (q (w 0xabc00882750532 0x1d402f85cb005a 0x1fc0c785670aca 0x8f423f819b004e) (w 0x1b407e85f313e6 0x1c4305855d0096 0xb62db8129021a 0x11e023871b0ad9)) (q (w 0x134a016c02d0041 0x1e12029c4750d06 0x37404f806d80a2 0x75c2468609085e) (w 0x4a40eb80fd00e3 0xb6045802d0aba 0xeec1ef83f50845 0x25541ca89630076))))) (q (q (q (q (w 0x165404d40fb885a 0x151411f8221012a 0x47c024409587fe 0x124420e8c7b17fe) (w 0x18544d382eb1382 0x11604a80448093 0xc5c2f9833717fd 0x256305832b18f6)) (q (w 0x192024c049024d 0xe24222409b97ee 0x6416c82cc81fb 0xb42aa805f00fa) (w 0x9a03ec19b0096 0x253c02e41059362 0x6e00d8c0f0246 0x66a086c2ed03e1))) (q (q (w 0x31a08fc5bd05f6 0x9c08f80930b7e 0x47e0c7805d086e 0x95410089f3085d) (w 0xc52091c27504ae 0x9bc0e581310432 0xd9c0278307033a 0x9d43c28251085a)) (q (w 0x27c014828f00ee 0x49e02e801b0246 0x60404685110c51 0x5d40278054811b) (w 0x9d409382531a42 0xa414780770142 0x17400d8123013e 0x4a61768d20824f)))) (q (q (q (w 0x1dc09489f3024d 0x27c014803d051e 0xc400d805d0246 0x95208fc11f0247) (w 0x3cc02a4127830e 0x4a44f981270142 0x49e13a801b023e 0x8043c289f302c1)) (q (w 0xa4349809f0472 0x47c0938077051e 0x9a08fc05d0036 0x2f401280df03fa) (w 0x47c053828f00ee 0x63c019801b00ba 0x1740c782fb0246 0x48e17d80e881bf))) (q (q (w 0x3cc01480df0335 0x154050825481bf 0x1dc09480df0f0a 0x6c13a8029051e) (w 0x48408340df80ba 0x1934042808f0176 0xa5c219869906ce 0x97412381b102ea)) (q (w 0x1e1406c811f014e 0x1a4c10089f305de 0x37c04f801b0472 0x214075826e810b) (w 0x37c34982390402 0x6c13a811f014e 0x1540bc80e4810b 0x8e412a82530142)))))) (q (q (q (q (q (w 0x21400d82750f0a 0x3662e1884a8177 0x21206fc9530526 0xa4c4a940e581b2) (w 0x3962df808501ca 0x5c14885c310d1 0x6fc01740eb810a 0x304047811701de)) (q (w 0x3ac0ba843306ce 0x9d4349809f0472 0x2ec24a80e50036 0xbe17d85bc8037) (w 0x6e042801b01bd 0x216285867101e1 0x11f2039c073009d 0x2b5c0e185590592))) (q (q (w 0x2cdc19382d705b2 0x2f7c0148145015e 0x1c4431780270336 0x1d3c3ab86910d3a) (w 0x6c24d85fb0ea2 0x17417f802d00be 0x2ee03a804b007e 0x1d443488aff04c5)) (q (w 0xbfc00d807f0f1a 0x2ee05d803f00ba 0xc41a38bdf0051 0x1d401f805d0176) (w 0x20425081e68177 0x1d405d847f004e 0x1c2040c03f00ba 0x1c604086b71382)))) (q (q (q (w 0xbfc038850d01d1 0xb4025803f00ba 0x1bf42784071831e 0x1dc1a981670a56) (w 0xb4672843304b2 0x32f2040c033031e 0x29c60080e1154a 0x9bc04d882d0446)) (q (w 0x6c414d808d04d6 0x236048818f0096 0x1dc01b89d901cd 0xbec0408091011a) (w 0x51400d819b00fe 0x63c03a805d0052 0x8403880890066 0x19544e58076806f))) (q (q (w 0x29c3a88091017a 0x66c0178a3f085e 0x514038801b004e 0x63c03a807900ba) (w 0xa401080370062 0x9a017c0890066 0x2cdc352837b147e 0x6c01782d30336)) (q (w 0x63c03a805d0052 0x1f40548638805f 0x1a6c388818b0032 0x2440ad81e505b2) (w 0x1abc20a874f0eaa 0x32f421781390c1e 0x17c08e80250006 0x66c17d804b005a))))) (q (q (q (q (w 0xc9a00cc05d031e 0xcd426b8b3702f6 0x191c37b862f07b2 0x1d443aa8757010e) (w 0x6401880831416 0x66c013807f05f6 0xa40a2805f0036 0x63c2d1807500ba)) (q (w 0x9a00cc02f074a 0x48c0cd402f8942 0x1740c7850d006f 0x2f7c00c802d0096) (w 0x182403681028033 0xdc025406d8032 0xde0c7850d005a 0xda03cc175195d))) (q (q (w 0x642df805d00da 0x134c0f086f08033 0x64201bc0750112 0x10543aa82d90dee) (w 0xc12083010d5e 0x12c016805f004a 0x63c17d84a1028a 0x168c0f2819b023a)) (q (w 0x5140c784a1006e 0x1dc03a805d0052 0xbb401082391a42 0x11fc246802713e6) (w 0xe00d80710032 0x2b6c1208213029d 0xf241e3864706f6 0x134c02986f30dde)))) (q (q (q (w 0xc01880830972 0x63c2508037074a 0x514025802708fe 0x27cc17682390052) (w 0x123403a805d00e2 0x15f40c740038032 0x1dc11980270096 0xc01c8d2101b6)) (q (w 0x1d403889f305da 0x1740168019091a 0xbec6498a0a8007 0xde6fb85d48033) (w 0xcb44d885db0625 0x1cdc1bd846500bb 0xa22036c089006e 0xc8c19384350412))) (q (q (w 0x120c0308ab3015e 0x238444f80cb116e 0x542e1811b1096 0x1954348869d0dee) (w 0x1d443a78755018a 0x255c19689b10942 0x9c23280618112 0xc5ef80170036)) (q (w 0x212c23788e080e3 0x1a403ec5d50b86 0xf743988b1b0936 0x3240fb834f02fe) (w 0x1c45af8103085a 0x1a6001801b17be 0x352038c5c3189d 0x215448688c10122))))))) (q (q (q (q (q (q (w 0x18421788a9124e 0x26c45d889008103 0x1cdc1bd8c03011b 0x20408589b70baa) (w 0x6c0498027065a 0x20603480170006 0x226448482ff1751 0x12bc6704093920e)) (q (w 0x175439b837b0126 0x6c08180938192 0x31c01380170006 0x1194034808117be) (w 0x32345dc88bc80d3 0x2062578bb1169e 0x241c48489ff1161 0x2ee446940818102))) (q (q (w 0x20604088d1118e 0x175439b837b08ca 0x6c08180c9014f 0x8e406380270006) (w 0x51408040a980d2 0xbec45a885b107a 0x2ee5d3808c815f 0xdc2858059136d)) (q (w 0x1d444ee80c18baa 0x300c11c80c70176 0x1a4001801b0152 0xf7408740a9804e) (w 0x2d3c58a85f68177 0x1d444ee807c818b 0x126c60180b7018a 0x10b40a980bb09c2)))) (q (q (q (w 0x2d7c06480a1053a 0x8e4001801b0206 0x2a4a03ec0a900d2 0x22f205bc8b51646) (w 0x28fc5898c8d152e 0x5c05b81050942 0x175439b837b0416 0x224001801b0192)) (q (w 0x113401a40b78472 0x163c5db88670172 0x22d454985750bb6 0x1bb425989211092) (w 0x168c044849b0942 0x1d0432c873f0d8e 0xd639b837b02ae 0xbcc65f8733015d))) (q (q (w 0xdec01a8cbd0bf6 0xd63a086590e6e 0x20f445681111005 0x255c51f81851176) (w 0x244672825902ce 0x271c4ee8239006a 0xd639b837b0e7e 0xa6c02c808511c5)) (q (w 0x21628589b70a36 0x196400a8035002d 0x21411c80890e82 0x8e404480850baa) (w 0x2162508cbc806b 0xc00d8035016d 0x1a403e80a9004e 0x24c00b403588ca))))) (q (q (q (q (w 0x170c051406988ca 0x18e2ed806280fb 0x24e24e84a11219 0x18c04980b50231) (w 0x1d044b7831d0dee 0x22401b873f0e6e 0x10c4048807c80c7 0x1f60018035091a)) (q (w 0x232a048c17901a5 0x962051c92700c2 0x11b400b40918122 0x24c280850b01b2) (w 0x3409b85970146 0x5fc068834f0622 0x12fc034806300fa 0x9c23f80030036))) (q (q (w 0x125c0ac8089092a 0x17e2006c035091a 0x2c8c161889d033e 0x2a541bd8ce10942) (w 0x11942ea873f0e6e 0x14e400440638192 0xe6c0328177013a 0x27cc036803d03ee)) (q (w 0x9c0448063001a 0x6c0018035091a 0x9640bb80908013 0xd44f98009001b) (w 0x18e2e180ca8013 0x1ce434e84a10235 0x128c24f802a80d3 0x235c42a88c108da)))) (q (q (q (w 0x255c0c2806911d6 0x1cdc1bd89b70112 0x1d0c31787410cb2 0x18e031895680d3) (w 0x255c03180b300d1 0x26dc2ea87410dee 0x224004825d1a42 0x123423f80030036)) (q (w 0x2601a89f3004e 0x1cdc1bd89b108c9 0x11a40564063865a 0x26dc4ab8063002e) (w 0x2404f8239021a 0x27cc013848d0006 0x170c07a4009806a 0x9c6018097095e))) (q (q (w 0x36c05340358006 0x16c01a810300f2 0x6c2468139004e 0x240a01ac0090006) (w 0x170c232884b041e 0x7202dc0350006 0x175428580db00b2 0x9c040875113ba)) (q (w 0x32c403d405988ca 0x1552031ccbd011a 0x1c440b680470616 0xb5c029874f0906) (w 0x640a280871416 0x240c45b8b130972 0x212c48e892b183a 0x170c00b84650f26)))))) (q (q (q (q (q (w 0x1642d18027001e 0x16c04180030036 0x7540b24019806a 0x24a44b9855b0302) (w 0x3c2e1892b113e 0x32243f2874f0e22 0x4e4099832d003a 0xc004848d1806)) (q (w 0x59200ec1030036 0xc7c00281a703be 0x4e40bb801d053a 0x640798055091a) (w 0x592002c0a10012 0x12840fc80e30302 0x15c23289570be6 0x16ec5b78444803b))) (q (q (w 0x77c0e683b9076a 0x151411d818302c6 0x2c04e801d1382 0x4e40bb80270006) (w 0x6421680f300aa 0x2e05080050012 0x167400e83951485 0x2145ba8920803b)) (q (w 0x11e2e180ec806b 0x300a029cbcd0baa 0x14c39b837b006a 0x348400e8057823a) (w 0x4e401381770016 0x3cc02a80030036 0x2400280a10032 0x3ec29f80fc8017)))) (q (q (q (w 0x128407b401d872a 0x154001846512ae 0x16600480a101e6 0x1ac58584c30895) (w 0x1940f1838d00de 0x46c250891c80b7 0x1963a7869d0b86 0xef42dc821d00b5)) (q (w 0x5e42a2823b0306 0x1743e1405b823a 0x14c39b837b12ce 0x10c08e85e500b6) (w 0x154001801b00b2 0x14050801901e6 0x2c013847f0012 0x7400f83c08087))) (q (q (w 0x10c690803b00ae 0x1400580270856 0x28400c80f300aa 0x1600480030036) (w 0x1c9c2fb84a11201 0x76002842e8017 0x23c1c8812f0985 0x5dc0668449088e)) (q (w 0x10c41b28259001a 0x2d7c00e89f30032 0x2f7c002c009000a 0x300c032808c801b) (w 0x11945e680708033 0xcb400c80c3132e 0x27cc0bb843106ca 0x109c006847f004e))))) (q (q (q (q (w 0x27c11c8b5f0216 0x160048003000a 0x2d7c21685e70045 0x260028785092a) (w 0x3617782ed0879 0x34004860900a1 0x23aa004c0050f0a 0x14d446b400d980e)) (q (w 0x1cdc1bd89b111d6 0x6604485d501b2 0x640068061002d 0xc00d80270146) (w 0x24002832d05a6 0x36002878501e6 0x215200cc9b112ad 0x76422883d050a))) (q (q (w 0x740468c050645 0x1cdc3a1837b0c5e 0x6a428583da803f 0x22c2011c0370baa) (w 0xbec2fa827314fa 0x2e179800b00c6 0x113c1bb83790001 0x249c17b849d1822)) (q (w 0x2c46088eb121a 0x56c044801f003a 0x639b831d06f6 0x18c22782f30281) (w 0x235c46588c7011a 0x1cdc18e837b0002 0x6c02780270046 0x1e1424a82d30006)))) (q (q (q (w 0x24044800d000a 0x6460288548003 0x1d0c1bd862f0646 0x4440c2400b8e6e) (w 0x1ccc45a883d1412 0xd465f8c8d05f6 0x127c26b401985e6 0xa6c039401d880a)) (q (w 0x49400e802b0132 0x23044758927028a 0x2c179801910aa 0x277421b825d05a6) (w 0x1cdc1bd87390d36 0x543a1862f0dee 0x125406087410cb2 0x2404480030f0a))) (q (q (w 0x3400080270036 0x1e140798017000a 0x1e1424a8bdf000a 0x3e2000c0dd000a) (w 0x4045400381fe 0x5fc1cd81f68003 0x5c41f2842d0266 0x65a002c48d0002)) (q (w 0x5c425d80a107ca 0x265af848d0002 0x1acc0b8400b81ba 0x22da006c48d0002) (w 0x24ac44f81710292 0x170c06e848d1b6e 0x22a00ac0010116 0x2e23280150016)))))))) (q (q (q (q (w 0x1e6401784e91169 0x56005873706f6 0x542e18c710ba9 0x3cc1c940158192) (w 0x5406e80178002 0x564a3800b008e 0x170c076874b0149 0x2c00a80db0f5e)) (q (w 0xb9c1578946802b 0x5600a800101ba 0xd9c18683f90229 0xa641c9809b0542) (w 0x33642228a888033 0x6941878ca50732 0x6e39980bd00ce 0xb9c22d80190115))) (q (q (w 0x10401340198002 0x296438886f70aaa 0x1d3c3aa800f0c8e 0x30744818a4b0ea2) (w 0x24ac00d85990032 0x1e4c48e80ed1b6e 0x116c00581750b86 0x5400080dd0976)) (q (w 0x6e10b82428033 0x307417980cf04d6 0x1cdc1bd8a4b1752 0x24ac43482950baa) (w 0x36c2e180ed1096 0x12ec173800b0032 0x5400080dd0532 0x374173801502be)))) (w 0x2e2328de90002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,192),(1,21103746045498219091403442641982152708),(2,69823768085969034225819800),(3,1085491218744877225),(4,123709353812149),(5,1966201),(6,123709353795753),(7,75),(8,633896635002482606986063380632),(9,38387859366772102945759273),(11,117111478722729),(13,1080961228623634597),(16,983140),(18,15436021862),(19,90),(20,10201530392),(22,983149),(24,14362280022),(25,13422755912),(28,16107110512),(30,13423018121),(31,12214796342),(34,633898146602515014587224760473),(36,596755108134201108240815882393),(37,983146),(38,77380144799395826833367193),(39,990909029768667298),(47,983045),(58,15033368672),(59,11275272232),(63,15033368671),(65,123159664853081),(68,123158725328985),(69,212),(74,4888645089885820737009501208846494),(85,314469112581547970929013219369),(88,314470018906905723591010476057),(95,199018987487339),(100,16107765865),(103,554662124483953649220410843312),(107,72846082607973014214877320),(110,180),(118,123155503677529),(129,1085491219550142645),(132,1630372891680661605),(137,5192893613341468262515726284456088),(141,190221820592219),(142,132506655056073),(154,77380144655278989490167977),(161,869299193969549478),(199,1032312),(205,983098),(217,77380144655277889508679840),(343,959372836119945369),(365,34156102471249898267664425),(407,869299743590981789),(457,959378883769442473),(525,9445818460806594502832),(562,126),(605,106115154485412),(646,131949919141999),(846,3416411),(896,3449189),(904,3416427),(964,1720444882952609847),(987,959372835851509917),(1023,14093884491596361900119),(1147,314465182982266336189729808409),(1192,12214804534),(1195,15033376864),(1235,13691789501),(1248,16175177884),(1273,14832804012),(1296,120960574455877),(1317,1720444884228071518),(1355,314470926080962364765501112393),(1404,15533059322356014186552),(1442,12765583799854018551837),(1479,28413003779748014686920729),(1535,9445818463005819003055),(1616,1873567270283206711),(1680,846777347407716521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2174531 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x3606e800d0115 0xe401980c9152d 0x63c03f80170042 0x12c006807501ba) (w 0x422006c08b0016 0x13a00ac74f0e22 0x34841c9817513e6 0x22c06e82e70976)) (q (w 0x12402640178002 0xb9c081401982a2 0x269c008401d8002 0x182c2a2841b008a) (w 0x270404a8001047e 0x6cc09a832f0256 0x430582e7055a 0x4600b800d01ba))) (q (q (w 0x66000860b0031 0x52c4e08bff062d 0x6cc09a832f01ae 0x374000860b05ce) (w 0x440038019007a 0x1e0068001002e 0xbcc067801b0285 0x543ff85f90062)) (q (w 0xb9c25d850d0096 0xe4000818f01ba 0x2c010800700ea 0xabc3db8112801b) (w 0x4600082e70c16 0x3406e82990116 0x47457c400d8002 0x23dc49487511206)))) (q (q (q (w 0x3b442580130f12 0x170c434892b116e 0x11944ab84a112a2 0x2c00882af04ea) (w 0x374173800d000e 0xca009c08b0002 0x144c2958025023a 0x2fc2418002802f)) (q (w 0x1c4408d8b4508fa 0xe00784a10d3a 0x1c040508a2109e1 0x15642f987131382) (w 0x7940b581d913e6 0x6600082e70c16 0x5c00c80031941 0x128402f8b8f0062))) (q (q (w 0x3c014830500ea 0x66c157801104ea 0x3401f800700ee 0x406e82e70116) (w 0x47405580248007 0xc0418089002e 0x374173819b055e 0x3401f808b0002)) (q (w 0x1d4250800700ee 0xe400a8a4a8007 0x1d40c784a10006 0x4c0258021005a) (w 0x740454003804e 0xc06e800b001b 0xc00680dc8017 0xc425780b0801b))))) (q (w 0xa0c16d8025000a 0x66c004803f060a 0x143404582af0052 0x12c0068039031e) (w 0xb9c013800b00ee 0x4001800701ba 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h58 h64 h108 h114 h123 h125 h126
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2174531 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3985,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u70 Z1100 70),Z2005,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4054 u109 109),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1382,Z2330,Z3531⟩,⟨⟨Z599,Z4124,Z599,Z599⟩,Z1543,(R (R Z2641 u113 113) u123 123),Z3778⟩,⟨Z898,Z1760,Z2812,Z3916⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4002 u114 114),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1155 71),Z2059,Z3321⟩,⟨⟨Z466,Z4071,Z466,Z466⟩,Z1406,Z2385,Z3603⟩,⟨⟨Z686,(R Z4142 u117 117),Z686,Z686⟩,(R Z1609 u64 64),Z2658,Z3827⟩,⟨Z929,Z1795,(R (R Z2858 u117 117) u127 127),Z3932⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4020,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1210,(R (R Z2196 u41 41) u59 59),Z3384⟩,⟨⟨Z503,(R (R Z4089 u93 93) u127 127),Z503,Z503⟩,Z1422,(R (R Z2431 u109 109) u127 127),Z3651⟩,⟨⟨Z752,Z4162,Z752,Z752⟩,Z1638,Z2690,Z3863⟩,⟨Z981,(R Z1851 u108 108),Z2911,(R Z3951 u93 93)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4037,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1344 u25 25) u59 59),Z2234,Z3446⟩,⟨⟨Z550,(R Z4106 u114 114),Z550,Z550⟩,(R Z1507 u62 62),(R Z2483 u108 108),Z3724⟩,⟨(R u65 Z821 65),Z1718,Z2756,Z3900⟩,⟨(R (R (R Z1054 u69 69) u93 93) u117 117),(R u70 Z1949 70),(R (R Z3104 u108 108) u122 122),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3989,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1116 7),Z2022,(R u126 Z3304 126)⟩,⟨⟨(R u1 Z379 1),(R Z4058 u117 117),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1386,(R Z2355 u62 62),Z3564⟩,⟨⟨(R (R (R Z631 u69 69) u93 93) u109 109),Z4128,(R (R (R Z631 u69 69) u93 93) u109 109),(R (R (R Z631 u69 69) u93 93) u109 109)⟩,Z1550,(R (R Z2646 u113 113) u123 123),Z3789⟩,⟨Z903,Z1772,Z2817,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4006 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1170,Z2117,Z3333⟩,⟨⟨Z475,(R Z4076 u127 127),Z475,Z475⟩,Z1410,Z2389,Z3616⟩,⟨⟨(R u71 Z717 71),(R Z4147 u114 114),(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1613 u64 64),Z2662,Z3831⟩,⟨Z939,Z1821,Z2878,(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4024,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1286,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3405⟩,⟨⟨Z510,(R Z4093 u109 109),Z510,Z510⟩,Z1436,Z2436,Z3658⟩,⟨Z771,(R u1 Z1647 1),(R Z2695 u114 114),Z3875⟩,⟨Z993,Z1869,(R u58 (R u57 Z2954 57) 58),Z3955⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4041 u114 114),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1365,Z2240,Z3486⟩,⟨⟨Z554,Z4110,Z554,Z554⟩,(R u126 Z1522 126),(R Z2487 u108 108),Z3742⟩,⟨Z849,Z1730,Z2765,Z3904⟩,⟨(R u6 Z1069 6),(R u7 Z1962 7),(R u126 (R u125 Z3192 125) 126),Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3994,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1127 7),Z2033,Z3308⟩,⟨⟨Z421,(R Z4063 u93 93),Z421,Z421⟩,Z1393,(R u126 Z2369 126),Z3575⟩,⟨⟨(R u6 Z648 6),(R (R Z4133 u109 109) u114 114),(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1582 u93 93) u127 127),Z2650,Z3803⟩,⟨Z911,Z1777,Z2823,Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4010,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1178,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3341⟩,⟨⟨Z481,(R Z4080 u93 93),Z481,Z481⟩,Z1414,Z2395,Z3620⟩,⟨⟨(R u71 Z729 71),(R (R Z4152 u114 114) u127 127),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1622,Z2666,Z3848⟩,⟨Z951,Z1826,(R Z2883 u64 64),Z3943⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4028,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1312,Z2225,Z3432⟩,⟨⟨Z521,(R Z4097 u117 117),Z521,Z521⟩,(R (R Z1454 u25 25) u61 61),(R Z2456 u64 64),Z3689⟩,⟨Z784,(R (R Z1687 u105 105) u113 113),Z2704,Z3883⟩,⟨Z1002,(R u6 Z1909 6),Z3052,Z3959⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4045,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1373 u123 123),Z2278,Z3500⟩,⟨⟨(R Z577 u108 108),Z4115,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1528 u93 93),(R Z2564 u49 49),Z3759⟩,⟨Z870,(R Z1744 u114 114),(R u126 Z2794 126),Z3908⟩,⟨(R u6 Z1077 6),(R u71 Z1988 71),(R u126 Z3200 126),(R Z3977 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3998 u109 109),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1144 71),Z2048,Z3317⟩,⟨⟨Z457,Z4067,Z457,Z457⟩,Z1402,(R Z2377 u109 109),Z3581⟩,⟨⟨(R u70 Z674 70),(R Z4137 u109 109),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1587,Z2654,Z3809⟩,⟨Z924,Z1784,(R (R Z2853 u117 117) u127 127),Z3928⟩⟩,⟨⟨⟨Z187,Z4016,Z187,Z187⟩,Z1200,(R (R Z2191 u41 41) u59 59),Z3376⟩,⟨⟨Z493,(R Z4084 u93 93),Z493,Z493⟩,Z1418,Z2401,Z3641⟩,⟨⟨Z739,(R Z4157 u127 127),Z739,Z739⟩,Z1634,Z2680,Z3859⟩,⟨Z976,Z1838,Z2907,Z3947⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4033,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1320 u89 89) u122 122),Z2230,Z3437⟩,⟨⟨Z527,Z4102,Z527,Z527⟩,Z1484,(R Z2461 u64 64),Z3718⟩,⟨Z791,Z1704,(R (R Z2725 u49 49) u61 61),Z3895⟩,⟨Z1013,(R u6 Z1920 6),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3963⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4050,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1377,(R Z2300 u61 61),Z3510⟩,⟨⟨Z584,Z4119,Z584,Z584⟩,Z1537,(R (R Z2618 u49 49) u59 59),Z3763⟩,⟨Z882,Z1751,Z2808,(R Z3912 u93 93)⟩,⟨(R u70 Z1093 70),(R u71 Z1999 71),(R (R (R Z3233 u59 59) u61 61) u64 64),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3986,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1102 70),Z2011,(R u126 Z3301 126)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4055,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1383,Z2331,Z3543⟩,⟨⟨(R Z601 u5 5),(R Z4125 u114 114),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1544,(R (R Z2642 u113 113) u123 123),Z3784⟩,⟨Z899,Z1763,Z2813,Z3917⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4003,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1156 71),Z2060,Z3323⟩,⟨⟨Z468,(R Z4072 u117 117),Z468,Z468⟩,Z1407,Z2386,Z3613⟩,⟨⟨(R u7 Z694 7),Z4143,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1610 u64 64),Z2659,Z3828⟩,⟨Z931,Z1798,Z2859,Z3933⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4021,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1212,Z2214,Z3385⟩,⟨⟨Z504,Z4090,Z504,Z504⟩,Z1423,(R (R Z2432 u109 109) u127 127),Z3652⟩,⟨⟨Z755,(R Z4164 u127 127),Z755,Z755⟩,Z1639,Z2691,Z3864⟩,⟨Z985,Z1852,(R u58 (R u57 Z2948 57) 58),(R Z3952 u93 93)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4038,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1345 u25 25) u59 59),Z2235,Z3465⟩,⟨⟨Z551,Z4107,Z551,Z551⟩,Z1518,(R Z2484 u108 108),Z3733⟩,⟨(R u65 Z830 65),Z1720,Z2757,Z3901⟩,⟨(R (R (R Z1056 u69 69) u93 93) u117 117),(R u70 Z1950 70),(R u126 (R u125 Z3186 125) 126),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1118 7),Z2023,(R u126 Z3305 126)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4059,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1387,Z2366,Z3568⟩,⟨⟨(R u6 Z641 6),Z4129,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1553,Z2647,Z3791⟩,⟨Z905,Z1773,Z2819,(R Z3921 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4007,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1172,Z2161,Z3335⟩,⟨⟨Z477,(R Z4077 u93 93),Z477,Z477⟩,Z1411,Z2390,Z3617⟩,⟨⟨(R u71 Z720 71),(R (R Z4148 u114 114) u117 117),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1616,Z2663,Z3832⟩,⟨Z945,Z1823,(R Z2880 u64 64),Z3940⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4025 u114 114),(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1290 u25 25),(R (R Z2221 u108 108) u123 123),Z3408⟩,⟨⟨Z513,Z4094,Z513,Z513⟩,(R (R Z1450 u25 25) u61 61),Z2439,Z3660⟩,⟨Z775,(R u1 Z1653 1),(R Z2696 u114 114),Z3880⟩,⟨Z998,(R Z1875 u5 5),(R u58 (R u57 Z2955 57) 58),Z3956⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4042,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1370 u89 89) u123 123),Z2241,Z3488⟩,⟨⟨Z556,(R Z4112 u127 127),Z556,Z556⟩,(R u126 Z1523 126),(R u58 Z2552 58),Z3749⟩,⟨Z858,Z1741,Z2766,Z3905⟩,⟨(R u6 Z1071 6),(R u7 Z1965 7),(R u126 (R u125 Z3193 125) 126),Z3972⟩⟩⟩,⟨⟨⟨⟨Z35,Z3995,Z35,Z35⟩,(R u7 Z1130 7),Z2034,Z3309⟩,⟨⟨Z437,Z4064,Z437,Z437⟩,Z1394,(R u126 Z2371 126),Z3577⟩,⟨⟨(R u6 Z653 6),(R Z4134 u109 109),(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1583 u93 93) u127 127),Z2651,Z3805⟩,⟨Z913,Z1778,Z2824,(R Z3925 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4013 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1181,(R (R Z2168 u105 105) u122 122),Z3372⟩,⟨⟨Z484,(R (R Z4081 u93 93) u109 109),Z484,Z484⟩,Z1415,Z2396,Z3623⟩,⟨⟨(R u71 Z730 71),(R Z4153 u117 117),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1625,Z2667,Z3849⟩,⟨Z972,Z1828,(R Z2884 u64 64),Z3944⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4029,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1317 u89 89) u122 122),Z2226,Z3433⟩,⟨⟨Z522,Z4098,Z522,Z522⟩,Z1481,(R Z2458 u64 64),Z3690⟩,⟨Z786,Z1693,Z2710,Z3884⟩,⟨Z1003,(R u6 Z1912 6),(R u58 Z3066 58),Z3960⟩⟩,⟨⟨⟨Z315,(R Z4047 u127 127),Z315,Z315⟩,(R (R Z1374 u89 89) u123 123),Z2285,Z3501⟩,⟨⟨(R Z578 u108 108),(R Z4116 u114 114),(R Z578 u108 108),(R Z578 u108 108)⟩,Z1534,Z2594,Z3760⟩,⟨Z872,Z1746,(R (R Z2802 u114 114) u117 117),Z3909⟩,⟨Z1079,(R u71 Z1991 71),(R u126 (R Z3210 u122 122) 126),(R Z3978 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3999,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1146 71),Z2049,Z3318⟩,⟨⟨Z459,(R Z4068 u109 109),Z459,Z459⟩,Z1403,Z2382,Z3591⟩,⟨⟨(R u70 Z676 70),(R (R Z4139 u109 109) u127 127),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1589,Z2655,Z3817⟩,⟨Z925,Z1786,(R (R Z2854 u117 117) u127 127),(R Z3929 u117 117)⟩⟩,⟨⟨⟨Z188,Z4017,Z188,Z188⟩,Z1202,(R (R Z2193 u41 41) u59 59),Z3378⟩,⟨⟨Z495,(R (R Z4085 u93 93) u117 117),Z495,Z495⟩,Z1419,Z2413,Z3642⟩,⟨⟨Z745,(R Z4158 u117 117),Z745,Z745⟩,Z1635,Z2681,Z3860⟩,⟨Z977,(R Z1847 u108 108),Z2908,Z3948⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4034 u93 93),(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1321 u122 122),Z2231,Z3439⟩,⟨⟨Z533,Z4103,Z533,Z533⟩,Z1492,Z2469,Z3719⟩,⟨Z792,Z1705,(R (R Z2726 u49 49) u61 61),Z3896⟩,⟨Z1019,(R u70 Z1935 70),(R (R Z3100 u122 122) u123 123),Z3964⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4051,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1378,(R (R Z2301 u41 41) u61 61),Z3512⟩,⟨⟨Z590,Z4120,Z590,Z590⟩,Z1538,(R Z2619 u59 59),Z3764⟩,⟨(R Z894 u114 114),Z1752,Z2809,Z3913⟩,⟨(R u70 Z1095 70),(R u71 Z2002 71),(R (R (R Z3234 u59 59) u61 61) u64 64),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3987 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1103 70),Z2016,(R u126 Z3302 126)⟩,⟨⟨Z368,(R Z4056 u114 114),Z368,Z368⟩,Z1384,Z2333,Z3546⟩,⟨⟨(R Z602 u5 5),Z4126,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1547,(R (R Z2644 u113 113) u123 123),Z3786⟩,⟨Z900,Z1768,Z2814,Z3918⟩⟩,⟨⟨⟨Z88,Z4004,Z88,Z88⟩,Z1163,Z2061,Z3327⟩,⟨⟨Z469,Z4073,Z469,Z469⟩,Z1408,Z2387,Z3614⟩,⟨⟨Z709,Z4144,Z709,Z709⟩,(R Z1611 u64 64),Z2660,Z3829⟩,⟨Z933,Z1799,Z2872,Z3934⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4022,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1213,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3388⟩,⟨⟨Z506,Z4091,Z506,Z506⟩,Z1426,(R (R Z2434 u109 109) u127 127),Z3654⟩,⟨⟨Z758,(R Z4166 u127 127),Z758,Z758⟩,Z1640,Z2692,Z3866⟩,⟨Z987,Z1860,(R u58 (R u57 Z2949 57) 58),Z3953⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4039 u109 109),(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1346 u25 25) u59 59),Z2236,Z3467⟩,⟨⟨Z552,(R Z4108 u117 117),Z552,Z552⟩,Z1519,Z2485,Z3735⟩,⟨(R (R Z840 u89 89) u113 113),Z1721,Z2759,Z3902⟩,⟨Z1057,(R u70 Z1951 70),(R u126 (R u125 Z3187 125) 126),(R Z3969 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1120 7),Z2025,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z396 65),Z4060,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1389,(R u126 Z2367 126),Z3572⟩,⟨⟨(R u6 Z642 6),(R Z4131 u127 127),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1565,Z2648,Z3792⟩,⟨Z907,Z1774,Z2820,(R Z3922 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4008,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1174,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3337⟩,⟨⟨Z478,(R Z4078 u93 93),Z478,Z478⟩,Z1412,Z2392,Z3618⟩,⟨⟨(R u71 Z721 71),(R Z4149 u114 114),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1617,Z2664,Z3843⟩,⟨Z947,Z1824,(R Z2881 u64 64),Z3941⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4026,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1307,(R (R Z2222 u105 105) u123 123),Z3422⟩,⟨⟨Z516,(R Z4095 u114 114),Z516,Z516⟩,(R (R Z1451 u25 25) u61 61),Z2446,Z3663⟩,⟨Z777,(R (R Z1661 u41 41) u49 49),(R Z2697 u114 114),Z3881⟩,⟨Z1000,Z1879,(R u58 (R u57 Z2956 57) 58),Z3957⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4043 u117 117),(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1371 u89 89) u123 123),Z2242,Z3489⟩,⟨⟨Z565,Z4113,Z565,Z565⟩,(R u126 Z1525 126),(R u58 Z2559 58),Z3756⟩,⟨Z860,(R Z1742 u114 114),(R Z2779 u62 62),Z3906⟩,⟨(R u6 Z1073 6),(R u7 Z1971 7),(R u126 (R u125 Z3194 125) 126),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3996,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1132,Z2035,Z3310⟩,⟨⟨Z450,Z4065,Z450,Z450⟩,Z1395,(R u126 Z2372 126),Z3578⟩,⟨⟨(R u70 Z670 70),(R (R Z4135 u109 109) u117 117),(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1584 u93 93) u127 127),Z2652,Z3806⟩,⟨Z916,Z1780,Z2838,(R Z3926 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4014 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1186,(R (R Z2169 u108 108) u122 122),Z3373⟩,⟨⟨Z487,(R Z4082 u93 93),Z487,Z487⟩,Z1416,Z2398,Z3625⟩,⟨⟨(R u71 Z732 71),Z4154,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1626,Z2678,Z3854⟩,⟨Z974,Z1829,(R Z2885 u64 64),Z3945⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4031 u127 127),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1318 u89 89) u122 122),Z2228,Z3434⟩,⟨⟨Z524,Z4099,Z524,Z524⟩,Z1482,(R Z2459 u64 64),Z3696⟩,⟨Z787,Z1695,(R (R Z2721 u49 49) u61 61),Z3885⟩,⟨Z1004,(R u6 Z1915 6),(R (R Z3077 u59 59) u64 64),(R Z3961 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4048,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1375,(R (R Z2297 u41 41) u61 61),Z3505⟩,⟨⟨(R Z579 u108 108),Z4117,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1535,(R (R Z2615 u49 49) u59 59),Z3761⟩,⟨Z873,Z1747,Z2806,Z3910⟩,⟨(R u70 Z1086 70),(R u71 Z1993 71),Z3231,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4000,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1152 71),Z2051,Z3319⟩,⟨⟨Z460,Z4069,Z460,Z460⟩,Z1404,Z2383,Z3596⟩,⟨⟨(R u70 Z677 70),(R Z4140 u114 114),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1590,Z2656,Z3823⟩,⟨Z926,Z1789,(R (R Z2856 u117 117) u127 127),(R Z3930 u117 117)⟩⟩,⟨⟨⟨Z189,(R Z4018 u93 93),Z189,Z189⟩,Z1204,(R (R Z2194 u41 41) u59 59),Z3380⟩,⟨⟨Z500,(R Z4086 u93 93),Z500,Z500⟩,Z1420,Z2415,Z3644⟩,⟨⟨Z746,(R Z4159 u117 117),Z746,Z746⟩,Z1636,Z2682,Z3861⟩,⟨Z979,(R Z1849 u108 108),Z2909,Z3949⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4035,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1322,Z2232,Z3443⟩,⟨⟨Z534,(R Z4104 u109 109),Z534,Z534⟩,Z1493,Z2477,Z3721⟩,⟨(R u1 Z804 1),Z1707,Z2753,Z3897⟩,⟨Z1022,(R u70 Z1944 70),(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z3965 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4052,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1380,(R (R Z2302 u41 41) u61 61),Z3514⟩,⟨⟨Z593,(R Z4122 u127 127),Z593,Z593⟩,Z1540,Z2626,Z3775⟩,⟨(R Z895 u114 114),Z1754,Z2810,Z3914⟩,⟨(R u70 Z1097 70),(R u71 Z2003 71),(R (R Z3235 u61 61) u64 64),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3988 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1105,Z2019,(R u126 Z3303 126)⟩,⟨⟨(R u1 Z370 1),Z4057,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1385,(R Z2354 u62 62),Z3550⟩,⟨⟨(R (R (R Z630 u69 69) u93 93) u109 109),(R Z4127 u117 117),(R (R (R Z630 u69 69) u93 93) u109 109),(R (R (R Z630 u69 69) u93 93) u109 109)⟩,Z1549,(R Z2645 u123 123),Z3787⟩,⟨Z902,Z1769,Z2815,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4005 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1168,Z2063,Z3328⟩,⟨⟨Z474,Z4074,Z474,Z474⟩,Z1409,Z2388,Z3615⟩,⟨⟨(R u71 Z714 71),(R Z4146 u127 127),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1612 u64 64),Z2661,Z3830⟩,⟨Z935,Z1820,Z2875,(R Z3937 u127 127)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4023 u109 109),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1269,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3390⟩,⟨⟨Z507,Z4092,Z507,Z507⟩,Z1430,Z2435,Z3656⟩,⟨Z760,(R u1 Z1644 1),Z2693,Z3868⟩,⟨Z990,Z1866,(R u58 (R u57 Z2950 57) 58),Z3954⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4040,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1348 u25 25) u59 59),Z2238,Z3472⟩,⟨⟨Z553,Z4109,Z553,Z553⟩,(R u126 Z1520 126),(R Z2486 u108 108),Z3739⟩,⟨Z845,Z1724,Z2760,Z3903⟩,⟨(R u6 Z1060 6),Z1952,(R u126 (R u125 Z3188 125) 126),(R Z3970 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3993,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1122 7),Z2028,Z3307⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4062 u127 127),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1392,Z2368,Z3574⟩,⟨⟨(R u6 Z647 6),(R Z4132 u109 109),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1566,Z2649,Z3801⟩,⟨Z909,Z1775,Z2821,Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4009,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1176,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3339⟩,⟨⟨Z480,(R Z4079 u93 93),Z480,Z480⟩,Z1413,Z2394,Z3619⟩,⟨⟨(R u71 Z727 71),(R Z4150 u114 114),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1619,Z2665,Z3847⟩,⟨Z950,Z1825,Z2882,Z3942⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4027 u117 117),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1309,Z2224,Z3425⟩,⟨⟨Z519,Z4096,Z519,Z519⟩,(R Z1452 u61 61),Z2448,Z3670⟩,⟨Z781,(R u65 Z1670 65),Z2703,Z3882⟩,⟨Z1001,Z1905,(R (R u58 Z2972 58) u62 62),Z3958⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4044,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1372 u89 89) u123 123),Z2243,Z3491⟩,⟨⟨Z574,(R Z4114 u109 109),Z574,Z574⟩,(R u126 Z1526 126),Z2560,Z3758⟩,⟨Z866,(R Z1743 u114 114),(R u126 Z2793 126),Z3907⟩,⟨(R u6 Z1074 6),(R u7 Z1977 7),(R u126 Z3199 126),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3997 u109 109),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1142 71),Z2045,(R Z3315 u127 127)⟩,⟨⟨Z451,Z4066,Z451,Z451⟩,Z1399,(R u126 Z2374 126),Z3579⟩,⟨⟨(R u70 Z673 70),(R Z4136 u109 109),(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1586 u93 93) u127 127),Z2653,Z3808⟩,⟨Z921,Z1783,Z2839,Z3927⟩⟩,⟨⟨⟨Z161,Z4015,Z161,Z161⟩,Z1194,Z2170,Z3375⟩,⟨⟨Z490,(R (R Z4083 u93 93) u114 114),Z490,Z490⟩,Z1417,Z2399,Z3632⟩,⟨⟨Z735,Z4155,Z735,Z735⟩,Z1629,Z2679,Z3858⟩,⟨Z975,Z1837,Z2897,Z3946⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4032,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1319 u89 89) u122 122),Z2229,Z3436⟩,⟨⟨Z526,(R Z4101 u127 127),Z526,Z526⟩,Z1483,(R Z2460 u64 64),Z3716⟩,⟨Z789,Z1696,(R (R Z2722 u49 49) u61 61),Z3886⟩,⟨Z1009,(R u6 Z1918 6),Z3096,(R Z3962 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4049 u93 93),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1376,(R (R Z2299 u41 41) u61 61),Z3508⟩,⟨⟨Z580,(R Z4118 u117 117),Z580,Z580⟩,Z1536,(R (R Z2616 u49 49) u59 59),Z3762⟩,⟨Z876,Z1748,Z2807,(R Z3911 u93 93)⟩,⟨(R u70 Z1089 70),(R u71 Z1994 71),(R (R (R Z3232 u59 59) u61 61) u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4001 u114 114),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1153 71),Z2054,Z3320⟩,⟨⟨Z463,(R Z4070 u114 114),Z463,Z463⟩,Z1405,Z2384,Z3602⟩,⟨⟨(R u70 Z679 70),Z4141,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1595,Z2657,Z3826⟩,⟨Z928,Z1794,(R Z2857 u127 127),Z3931⟩⟩,⟨⟨⟨Z190,Z4019,Z190,Z190⟩,Z1207,(R Z2195 u59 59),Z3382⟩,⟨⟨Z501,(R Z4087 u93 93),Z501,Z501⟩,Z1421,(R (R Z2429 u109 109) u127 127),Z3645⟩,⟨⟨Z749,(R (R Z4161 u117 117) u127 127),Z749,Z749⟩,Z1637,Z2683,Z3862⟩,⟨Z980,(R Z1850 u108 108),Z2910,Z3950⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4036,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1339,Z2233,Z3445⟩,⟨⟨Z537,Z4105,Z537,Z537⟩,(R Z1506 u62 62),(R Z2482 u108 108),Z3722⟩,⟨(R (R Z814 u25 25) u49 49),Z1715,Z2754,Z3899⟩,⟨Z1031,(R u70 Z1946 70),(R (R (R Z3102 u108 108) u122 122) u123 123),(R Z3966 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4053,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1381,Z2329,Z3515⟩,⟨⟨Z596,(R Z4123 u109 109),Z596,Z596⟩,Z1541,Z2630,Z3776⟩,⟨(R Z896 u114 114),Z1757,Z2811,Z3915⟩,⟨(R u70 Z1099 70),(R u71 Z2004 71),(R (R Z3236 u59 59) u64 64),Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
