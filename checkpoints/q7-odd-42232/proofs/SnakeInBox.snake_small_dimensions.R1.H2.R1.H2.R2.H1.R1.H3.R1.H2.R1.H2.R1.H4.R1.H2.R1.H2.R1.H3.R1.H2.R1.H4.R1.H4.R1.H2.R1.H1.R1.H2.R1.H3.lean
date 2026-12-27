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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1187975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243495) (lf 14966972615) (lf 1024101)) (node (node (lf 1204243) (lf 16643981329) (lf 1204243) (lf 1204243)) (lf 35737953443865) (lf 999920078253801626) (lf 3449251)) (node (node (lf 10537361557) (lf 131953610063926) (lf 10537361557) (lf 10537361557)) (lf 34638576148527) (lf 1612345848116068390) (lf 3408193)) (node (node (lf 56628003282983) (lf 136354072559706) (lf 56628003282983) (lf 56628003282983)) (lf 47834058006599) (lf 139104396091627) (lf 3539313))) (node (node (node (lf 1122437) (lf 14630469639) (lf 1122437) (lf 1122437)) (lf 62125695672361) (lf 132506252353741) (lf 2089179)) (node (node (lf 117110136316053) (lf 10201366552) (lf 117110136316053) (lf 117110136316053)) (lf 106115288703129) (lf 123709890928797) (lf 3326223)) (node (node (lf 10805829787) (lf 139650460008506) (lf 10805829787) (lf 10805829787)) (lf 140200551833775) (lf 62129454243913) (lf 3490121)) (node (node (lf 8486285992611741450374) (lf 128658296356966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7896134315035445444742) (lf 69826572574823) (lf 3416479))) (node (node (node (lf 368657) (lf 17046683655) (lf 368657) (lf 368657)) (lf 103916265447589) (lf 188022327394326) (lf 2089087)) (node (node (lf 118209782161559) (lf 11275108392) (lf 118209782161559) (lf 118209782161559)) (lf 855787295844155546) (lf 69825498701855) (lf 3277083)) (node (node (lf 53330676293657) (lf 123158724870216) (lf 53330676293657) (lf 53330676293657)) (lf 106115557105825) (lf 132506789404841) (lf 3473755)) (node (lf 6789194545579406164104) (lf 12175328519692063703115) (lf 140203773452495) (lf 12080021509))) (node (node (node (lf 1695889) (lf 14227767313) (lf 1695889) (lf 1695889)) (lf 101167352037526) (lf 16711852233) (lf 141304224686273)) (node (node (lf 1269787) (lf 126455917625396) (lf 1269787) (lf 1269787)) (lf 106115557138605) (lf 1585320401457348688) (lf 3309873)) (node (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (lf 111063963566275) (lf 1630363545428901930) (lf 3506535)) (node (lf 4094042157) (lf 14832771277) (lf 132507192107217) (lf 15033475168)))) (node (node (node (node (lf 1204359) (lf 12080021511) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 1712209) (lf 827445)) (node (node (lf 10134659219) (lf 17046683665) (lf 10134659219) (lf 10134659219)) (lf 94300641405253634983526424) (lf 68725987057755) (lf 3383707)) (node (node (lf 14832378013) (lf 105565599039546) (lf 14832378013) (lf 14832378013)) (lf 69823216705567) (lf 128108608413863) (lf 3522881)) (node (node (lf 56628540137507) (lf 126458870415456) (lf 56628540137507) (lf 56628540137507)) (lf 56630687883331) (lf 139104127639725) (lf 3252619))) (node (node (node (lf 1105927) (lf 819207) (lf 1105927) (lf 1105927)) (lf 91882494649641645491191824) (lf 8855446076609772716176) (lf 1794235)) (node (node (lf 17044108140563) (lf 136349643374616) (lf 17044108140563) (lf 17044108140563)) (lf 136901614280857) (lf 139103053717661) (lf 3227925)) (node (node (lf 10671579287) (lf 119859653066816) (lf 10671579287) (lf 10671579287)) (lf 1581121) (lf 66528037642341) (lf 3211601)) (node (node (lf 89462576903014139050622984) (lf 139653412798566) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12101532526851584983048) (lf 69826572574767) (lf 3441023))) (node (node (node (lf 1417361) (lf 11274616849) (lf 1417361) (lf 1417361)) (lf 103366442524820) (lf 122060220711062) (lf 1720444884026638398)) (node (node (lf 118209782210711) (lf 136350717116456) (lf 118209782210711) (lf 118209782210711)) (lf 35738222026781) (lf 69825364451407) (lf 3522851)) (node (node (lf 123708011454621) (lf 131954818023496) (lf 123708011454621) (lf 123708011454621)) (lf 9445602264933595545760) (lf 136905372803241) (lf 3408225)) (node (lf 8560118009301034107016) (lf 129206509461699) (lf 9372026984762365821102) (lf 12482723845))) (node (node (node (lf 1433759) (lf 14630469649) (lf 1433759) (lf 1433759)) (lf 35737953558581) (lf 16711950489) (lf 141303956119745)) (node (node (lf 10404368998033204142098) (lf 138550545711156) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139101174472861) (lf 1585320401323032608) (lf 3424567)) (node (node (lf 55528357437477) (lf 14362116182) (lf 55528357437477) (lf 55528357437477)) (lf 46734412161093) (lf 62129722712165) (lf 3441003)) (node (lf 11611234469) (lf 8707854109071898132676) (lf 132507057660081) (lf 15436128358)))) (node (node (node (node (lf 1597587) (lf 12483354682) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 62127843418185) (lf 206716307046456)) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (lf 136901614297269) (lf 68725987057749) (lf 3260685)) (node (node (lf 1302559) (lf 119859250413626) (lf 1302559) (lf 1302559)) (lf 106115691405495) (lf 1071984270166769830) (lf 3227973)) (node (node (lf 100616656707747) (lf 138553498501216) (lf 100616656707747) (lf 100616656707747)) (lf 98531217821735768159698950) (lf 1135039063399415980) (lf 3449251))) (node (node (node (lf 581639) (lf 15704342535) (lf 581639) (lf 581639)) (lf 132504104607917) (lf 14832803989) (lf 68726792364093)) (node (node (lf 47830836387863) (lf 100066832859176) (lf 47830836387863) (lf 47830836387863)) (lf 136901614182553) (lf 53332690034775) (lf 3408153)) (node (node (lf 14966841503) (lf 128655746220096) (lf 14966841503) (lf 14966841503)) (lf 11806208975238511067168) (lf 66527500738601) (lf 3408215)) (node (node (lf 89464347826477860678582280) (lf 139653681234026) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13490512009) (lf 69826438324271) (lf 1105925))) (node (node (node (lf 1679533) (lf 12214255633) (lf 1679533) (lf 1679533)) (lf 1499191) (lf 14430150809) (lf 1153061708313116862)) (node (node (lf 10330428900450345598996) (lf 102266661453876) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 68723839311917) (lf 123710025162959) (lf 3424553)) (node (node (lf 8265006124671624773776) (lf 117661971955796) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1597507) (lf 1117020816129196200) (lf 3514795)) (node (lf 58827831894059) (lf 5436448843) (lf 62129722499121) (lf 13422362629))) (node (node (node (lf 139273) (lf 819217) (lf 139273) (lf 139273)) (lf 66524816023607) (lf 1794139) (lf 3162371)) (node (node (lf 1286173) (lf 109963377180726) (lf 1286173) (lf 1286173)) (lf 1564735) (lf 123709890896033) (lf 3178809)) (node (node (lf 99517413531813) (lf 136353804124246) (lf 99517413531813) (lf 99517413531813)) (lf 97926681115943859833552900) (lf 68726792478821) (lf 3342701)) (node (lf 15906250925) (lf 6375989319) (lf 8892402629997261095088) (lf 16107217008)))) (node (node (node (node (lf 73733) (lf 14227767303) (lf 73733) (lf 73733)) (lf 35737416622121) (lf 101553901350691461298487312) (lf 2072811)) (node (node (lf 83417800140907063963435012) (lf 116558433779736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101717107875993) (lf 139103053766869) (lf 3211535)) (node (node (lf 4228112407) (lf 128655343566906) (lf 4228112407) (lf 4228112407)) (lf 140200686117039) (lf 66527500755045) (lf 3342663)) (node (node (lf 127005875314855) (lf 16107044964) (lf 127005875314855) (lf 127005875314855)) (lf 118211393151171) (lf 62129856929895) (lf 3187075))) (node (node (node (lf 1630343) (lf 16643981319) (lf 1630343) (lf 1630343)) (lf 8855301943827497320592) (lf 52232641372183) (lf 16980484285)) (node (node (lf 47832447049751) (lf 116559507521576) (lf 47832447049751) (lf 47832447049751)) (lf 33539064422427) (lf 53332690001999) (lf 3522841)) (node (node (lf 53330676293663) (lf 139650862661696) (lf 53330676293663) (lf 53330676293663)) (lf 106115691421857) (lf 62129453998121) (lf 3539287)) (node (node (lf 92919941079177) (lf 138555109113976) (lf 92919941079177) (lf 92919941079177)) (lf 58829979639883) (lf 132507192058063) (lf 10200743941))) (node (node (node (lf 647185) (lf 12885426193) (lf 647185) (lf 647185)) (lf 1396149973036613654) (lf 16711868569) (lf 141304224751857)) (node (node (lf 10268893333) (lf 117659824472116) (lf 10268893333) (lf 10268893333)) (lf 106115557187765) (lf 9371954918371161194654) (lf 3457325)) (node (node (lf 11208532131) (lf 126458065109076) (lf 11208532131) (lf 11208532131)) (lf 1450199766641705027) (lf 59930564976683) (lf 3359079)) (node (lf 1053944579064430763) (lf 6241755205) (lf 111225344864161882050265136) (lf 14362001413))) (node (node (node (lf 1187977) (lf 15704342545) (lf 1187977) (lf 1187977)) (lf 35737953542185) (lf 1558297154291458122) (lf 3227907)) (node (node (lf 6241394717) (lf 123157516910646) (lf 6241394717) (lf 6241394717)) (lf 69823350956091) (lf 13134568226422339960868) (lf 3309885)) (node (node (lf 25841275035683) (lf 14630551642) (lf 25841275035683) (lf 25841275035683)) (lf 1630279) (lf 62129722662989) (lf 3441009)) (node (lf 3288719403) (lf 16040730831) (lf 1024121) (lf 16912523388))))) (node (node (node (node (node (lf 1204357) (lf 10200743943) (lf 1204357) (lf 1204357)) (lf 7449600047) (lf 16040714439) (lf 1024085)) (node (node (lf 1543675923) (lf 16644186232) (lf 1543675923) (lf 1543675923)) (lf 66524816023593) (lf 1810525) (lf 3482023)) (node (node (lf 12684861595) (lf 136351656640566) (lf 12684861595) (lf 12684861595)) (lf 34638576148511) (lf 1612349146650951718) (lf 3440961)) (node (node (lf 56628540153895) (lf 138553095848026) (lf 56628540153895) (lf 56628540153895)) (lf 56630151028807) (lf 132507057873101) (lf 3195253))) (node (node (node (lf 1220741) (lf 14630838362) (lf 1220741) (lf 1220741)) (lf 62126769446957) (lf 132506252353737) (lf 2089147)) (node (node (lf 117110136348821) (lf 126454038577176) (lf 117110136348821) (lf 117110136348821)) (lf 136902151184565) (lf 139103322218701) (lf 3424531)) (node (node (lf 10805829783) (lf 109964048269376) (lf 10805829783) (lf 10805829783)) (lf 140200551833759) (lf 62129454243881) (lf 3539273)) (node (node (lf 1384489) (lf 131956831289446) (lf 1384489) (lf 1384489)) (lf 8486466157489772093574) (lf 62129856897103) (lf 3359103))) (node (node (node (lf 630801) (lf 17046757502) (lf 630801) (lf 630801)) (lf 103916265447573) (lf 1540282755446259734) (lf 210015244632158)) (node (node (lf 100615985488019) (lf 126455112319016) (lf 100615985488019) (lf 100615985488019)) (lf 1548349) (lf 52232909938767) (lf 3408159)) (node (node (lf 87045020344130017658339344) (lf 13422592072) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 141300197728433) (lf 136904835915977) (lf 3490139)) (node (lf 8560118009301034123428) (lf 113813212455107) (lf 140203773452463) (lf 12080685108))) (node (node (node (lf 1302663) (lf 14228267092) (lf 1302663) (lf 1302663)) (lf 855785096552431766) (lf 14295834777) (lf 141304224555201)) (node (node (lf 50031738724379) (lf 128654940913716) (lf 50031738724379) (lf 50031738724379)) (lf 106115557138589) (lf 12986944728738600452128) (lf 3391797)) (node (node (lf 24741763391523) (lf 139652204838996) (lf 24741763391523) (lf 24741763391523)) (lf 1613893) (lf 131407546245291) (lf 3539303)) (node (lf 7315267629) (lf 15906513101) (lf 132507192074417) (lf 819205)))) (node (node (node (node (lf 1335431) (lf 12080701492) (lf 1335431) (lf 1335431)) (lf 12819243183) (lf 53331750412361) (lf 696373)) (node (node (lf 10403094675) (lf 17046839422) (lf 10403094675) (lf 10403094675)) (lf 106115288719541) (lf 53332555816989) (lf 3178765)) (node (node (lf 12684861589) (lf 109963645616186) (lf 12684861589) (lf 12684861589)) (lf 69823216672815) (lf 130857454854342) (lf 3547567)) (node (node (lf 56628540203047) (lf 128657893703776) (lf 56628540203047) (lf 56628540203047)) (lf 56630687948871) (lf 139104396091597) (lf 3375481))) (node (node (node (lf 73735) (lf 1106020) (lf 73735) (lf 73735)) (lf 106114751783081) (lf 1744981) (lf 1144052859522465978)) (node (node (lf 30238247673875) (lf 138548666662936) (lf 30238247673875) (lf 30238247673875)) (lf 106115288604825) (lf 8265136760400524181660) (lf 3162391)) (node (node (lf 12819095707) (lf 123158187999296) (lf 12819095707) (lf 12819095707)) (lf 11806208975238779568176) (lf 62129454227529) (lf 3342673)) (node (node (lf 89464347826477860678582308) (lf 131957099724906) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12101532530700077023240) (lf 69826438324327) (lf 3473791))) (node (node (node (lf 1679505) (lf 11275477032) (lf 1679505) (lf 1679505)) (lf 101167217803412) (lf 15101255893) (lf 1720444884026638398)) (node (node (lf 7895918115861830975622) (lf 138549740404776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723839311931) (lf 69825364451359) (lf 3211559)) (node (node (lf 123708011454617) (lf 136352864600136) (lf 123708011454617) (lf 123708011454617)) (lf 9445602264933595480224) (lf 132506789159081) (lf 3440993)) (node (lf 32438613270563) (lf 1053955576194228418) (lf 9372022478413690945710) (lf 12483338298))) (node (node (node (lf 1695903) (lf 14630920282) (lf 1695903) (lf 1695903)) (lf 31339772813337) (lf 16711753881) (lf 141303419248833)) (node (node (lf 837756402579759250) (lf 139650057355316) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905971885) (lf 123710025212065) (lf 3473719)) (node (node (lf 55528894308389) (lf 126458199326806) (lf 55528894308389) (lf 55528894308389)) (lf 55530505183301) (lf 68727060930667) (lf 3457387)) (node (lf 12684992683) (lf 5436465223) (lf 132506789224625) (lf 15704342533)))) (node (node (node (node (lf 1597603) (lf 12886007872) (lf 1597603) (lf 1597603)) (lf 16040452263) (lf 62128917192781) (lf 17249018041)) (node (node (lf 29138736029715) (lf 102264782405656) (lf 29138736029715) (lf 29138736029715)) (lf 106115288719529) (lf 68725987057741) (lf 3293453)) (node (node (lf 2214846487) (lf 123157785346106) (lf 2214846487) (lf 2214846487)) (lf 106115691372719) (lf 130857387475110) (lf 3260741)) (node (node (lf 127004935774371) (lf 139653010145376) (lf 127004935774371) (lf 127004935774371)) (lf 127007083520195) (lf 1080994218401956012) (lf 3473785))) (node (node (node (lf 1122439) (lf 15704580202) (lf 1122439) (lf 1122439)) (lf 132504104607913) (lf 14295802005) (lf 1711436585126035516)) (node (node (lf 47832447000599) (lf 102265856147496) (lf 47832447000599) (lf 47832447000599)) (lf 7084382990303170461848) (lf 53332690034767) (lf 3424537)) (node (node (lf 1318945) (lf 131954281152576) (lf 1318945) (lf 1318945)) (lf 11806208974138999439392) (lf 57731139051561) (lf 3424599)) (node (node (lf 89464347826477860678565896) (lf 136355548954736) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15638077641) (lf 69826438291535) (lf 1089543))) (node (node (node (lf 918828892453732484) (lf 12215001142) (lf 918828892453732484) (lf 918828892453732484)) (lf 1396149973103861798) (lf 15101255881) (lf 141304359002361)) (node (node (lf 10330428896601853558792) (lf 105565196386356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 68723839311901) (lf 123710025162911) (lf 3457321)) (node (node (lf 2617548835) (lf 119860995244116) (lf 2617548835) (lf 2617548835)) (lf 4765294659) (lf 1117024664621220008) (lf 3539297)) (node (lf 58827831861283) (lf 5167996997) (lf 62129454063665) (lf 13422862408))) (node (node (node (lf 270353) (lf 1187940) (lf 270353) (lf 270353)) (lf 31339772715033) (lf 52233044189259) (lf 3187075)) (node (node (lf 2214830107) (lf 116560447045686) (lf 2214830107) (lf 2214830107)) (lf 35738356244535) (lf 9445746397716005126304) (lf 3391803)) (node (node (lf 774711505958748292) (lf 138552827412566) (lf 774711505958748292) (lf 774711505958748292)) (lf 117111747289283) (lf 59930565189709) (lf 3285391)) (node (lf 12684992677) (lf 7449731143) (lf 9445818464107209818288) (lf 16643981317)))) (node (node (node (node (lf 172037) (lf 14228185172) (lf 172037) (lf 172037)) (lf 62125695688745) (lf 132505178595533) (lf 2072795)) (node (node (lf 83418980840616371454885892) (lf 117657945423896) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 136901614297257) (lf 121510733455517) (lf 3244303)) (node (node (lf 6375596055) (lf 131953878499386) (lf 6375596055) (lf 6375596055)) (lf 140200686117023) (lf 57731273498697) (lf 3375433)) (node (node (lf 127005875298467) (lf 16643981412) (lf 127005875298467) (lf 127005875298467)) (lf 127007486173379) (lf 69826572574827) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 16644104312) (lf 40134926082057) (lf 40134926082057)) (lf 1482805) (lf 188022797295686) (lf 16980353213)) (node (node (lf 84022336846697872777953286) (lf 117659019165736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1414164371881812010) (lf 69825498701911) (lf 3162395)) (node (node (lf 35736342732825) (lf 116561655005256) (lf 35736342732825) (lf 35736342732825)) (lf 141300197744829) (lf 66527500509225) (lf 3359067)) (node (node (lf 128104447402149) (lf 139654620758136) (lf 128104447402149) (lf 128104447402149)) (lf 58829979607107) (lf 132507192058031) (lf 10201636888))) (node (node (node (lf 9961593105864873607174) (lf 12886089792) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 105015642742935) (lf 15101239497) (lf 141304224751841)) (node (node (lf 10268893321) (lf 119858847760436) (lf 10268893321) (lf 10268893321)) (lf 139101174472891) (lf 9371954918370892693662) (lf 3522863)) (node (node (lf 11476967587) (lf 128657088397396) (lf 11476967587) (lf 11476967587)) (lf 13356277955) (lf 1630363545496281162) (lf 3408231)) (node (lf 1417261) (lf 13758980293) (lf 13577312605488510795824) (lf 14362386518))) (node (node (node (lf 1319057) (lf 15704662122) (lf 1319057) (lf 1319057)) (lf 35737953542169) (lf 1558297154291458074) (lf 3260675)) (node (node (lf 6241361941) (lf 12214632502) (lf 6241361941) (lf 6241361941)) (lf 35738356211759) (lf 1892455) (lf 3277119)) (node (node (lf 30239321546787) (lf 126458467762266) (lf 30239321546787) (lf 30239321546787)) (lf 43435608825923) (lf 62129722662957) (lf 3457393)) (node (lf 3288719399) (lf 13893198023) (lf 991333) (lf 17046683653))))) (node (node (node (node (node (lf 1335429) (lf 10201653272) (lf 1335429) (lf 1335429)) (lf 91277957943850287122169894) (lf 16040845519) (lf 1024053)) (node (node (lf 1812127763) (lf 16912449553) (lf 1812127763) (lf 1812127763)) (lf 66524816023577) (lf 53332555817045) (lf 3514795)) (node (node (lf 10805813397) (lf 138550679928886) (lf 10805813397) (lf 10805813397)) (lf 69823216705591) (lf 131407277777095) (lf 3473729)) (node (node (lf 30239724199971) (lf 139652607492186) (lf 30239724199971) (lf 30239724199971)) (lf 56630687899719) (lf 132507057873069) (lf 3277173))) (node (node (node (lf 1351813) (lf 15033171975) (lf 1351813) (lf 1351813)) (lf 62126769446953) (lf 8265082710607389065360) (lf 1925339)) (node (node (lf 7822122132367603810436) (lf 128653061865496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101716973658265) (lf 139103322218653) (lf 3490067)) (node (node (lf 12819112095) (lf 116561118134336) (lf 12819112095) (lf 12819112095)) (lf 9371810785588751483038) (lf 66527500755017) (lf 3162443)) (node (node (lf 57728185999399) (lf 136354877866086) (lf 57728185999399) (lf 57728185999399)) (lf 1646665) (lf 62129856897071) (lf 3383707))) (node (node (node (lf 9887797121271134814212) (lf 10200743953) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 103915996881045) (lf 14967038151) (lf 210015244632126)) (node (node (lf 118208171532435) (lf 128654135607336) (lf 118208171532435) (lf 118208171532435)) (lf 35738222026805) (lf 69825364451415) (lf 3522847)) (node (node (lf 123705863954589) (lf 126457259802696) (lf 123705863954589) (lf 123705863954589)) (lf 7121298999747529801888) (lf 136904835915945) (lf 3318163)) (node (lf 8560118005452542083208) (lf 120410282221763) (lf 9372026984762366017742) (lf 12214255621))) (node (node (node (lf 1433735) (lf 14362001425) (lf 1433735) (lf 1433735)) (lf 104465886920854) (lf 16711852185) (lf 141303956250849)) (node (node (lf 50031738740763) (lf 131953475846196) (lf 50031738740763) (lf 50031738740763)) (lf 139101174472885) (lf 1585320401457348640) (lf 3359031)) (node (node (lf 29139809902627) (lf 119861129461846) (lf 29139809902627) (lf 29139809902627)) (lf 46734143692867) (lf 1071986469458493610) (lf 3359083)) (node (lf 7315365933) (lf 15906480325) (lf 141303419363505) (lf 1089636)))) (node (node (node (node (lf 1597575) (lf 12214919222) (lf 1597575) (lf 1597575)) (lf 16040468655) (lf 62128917192783) (lf 13724936103171109584948)) (node (node (lf 10403111059) (lf 92369177608216) (lf 10403111059) (lf 10403111059)) (lf 101717107974313) (lf 68725718605909) (lf 3195149)) (node (node (lf 14832345237) (lf 116560715481146) (lf 14832345237) (lf 14832345237)) (lf 69823216672799) (lf 130857454854310) (lf 3424579)) (node (node (lf 88859811084653856798556166) (lf 131956428636256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 98530627489893313900199942) (lf 139104396091565) (lf 3408249))) (node (node (node (lf 188423) (lf 15435874311) (lf 188423) (lf 188423)) (lf 132504104607919) (lf 1531274456545656852) (lf 2072701)) (node (node (lf 47830433718291) (lf 139648178307096) (lf 47830433718291) (lf 47830433718291)) (lf 136902151184553) (lf 9298167940976811278492) (lf 3227927)) (node (node (lf 12819095703) (lf 12885721152) (lf 12819095703) (lf 12819095703)) (lf 11806208975238779568160) (lf 62129454227497) (lf 3391829)) (node (node (lf 89464347790445215167578120) (lf 136355146301546) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 12101532530700077006856) (lf 61030076833839) (lf 3506559))) (node (node (node (lf 1417373) (lf 12080021521) (lf 1417373) (lf 1417373)) (lf 103366241058964) (lf 14430150857) (lf 1720444884026638398)) (node (node (lf 1253401) (lf 139649252048936) (lf 1253401) (lf 1253401)) (lf 35738221977645) (lf 69825364418639) (lf 3309863)) (node (node (lf 7084274890716363292816) (lf 138551887888456) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9445602264933327044768) (lf 136904835670185) (lf 3473761)) (node (lf 58826892337187) (lf 1053962173398221003) (lf 1974385) (lf 12885426181))) (node (node (node (lf 1695919) (lf 15033171985) (lf 1695919) (lf 1695919)) (lf 35737953558569) (lf 1008923978503880856) (lf 9482770506746634698944)) (node (node (lf 981871590655615122) (lf 102266795671606) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905971869) (lf 15101321425) (lf 3506487)) (node (node (lf 99517145063587) (lf 128657222615126) (lf 99517145063587) (lf 99517145063587)) (lf 55531042054213) (lf 62129722712141) (lf 3506539)) (node (lf 11879686309) (lf 5302214727) (lf 9445818464107210014928) (lf 15704563818)))) (node (node (node (node (lf 873787397950718084) (lf 13422362631) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040583343) (lf 62128917192777) (lf 140754200363192)) (node (node (lf 46731190542357) (lf 105563317338136) (lf 46731190542357) (lf 46731190542357)) (lf 106115288719513) (lf 68725987057693) (lf 3326221)) (node (node (lf 4228128799) (lf 12483067962) (lf 4228128799) (lf 4228128799)) (lf 106115691372703) (lf 1908841) (lf 3342661)) (node (node (lf 100617059377319) (lf 15435874404) (lf 100617059377319) (lf 100617059377319)) (lf 127007486189767) (lf 1135037413930401964) (lf 3506553))) (node (node (node (lf 1237127) (lf 16107044871) (lf 1237127) (lf 1237127)) (lf 7084346957107568115856) (lf 120960574849172) (lf 17249050813)) (node (node (lf 47830836371475) (lf 105564391079976) (lf 47830836371475) (lf 47830836371475)) (lf 9150449853405433495704) (lf 69825498701915) (lf 3473689)) (node (node (lf 35736342749209) (lf 136352327729216) (lf 35736342749209) (lf 35736342749209)) (lf 106115691421881) (lf 66528037642313) (lf 3473751)) (node (node (lf 97318121824421) (lf 138554572243056) (lf 97318121824421) (lf 97318121824421)) (lf 1663051) (lf 132507192090855) (lf 1089553))) (node (node (node (lf 253969) (lf 12482723857) (lf 253969) (lf 253969)) (lf 1396149973103861782) (lf 16711950551) (lf 141304358969585)) (node (node (lf 10330428900450345598984) (lf 109963242962996) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 95509714816837451367415836) (lf 9371954918371161194702) (lf 3506473)) (node (node (lf 2886000675) (lf 123159530176596) (lf 2886000675) (lf 2886000675)) (lf 5033730115) (lf 1925227) (lf 3375461)) (node (lf 837765199746654370) (lf 5436448837) (lf 13577312605488510992464) (lf 14227767301))) (node (node (node (lf 401425) (lf 15435874321) (lf 401425) (lf 401425)) (lf 66524279136297) (lf 52233044189211) (lf 3195139)) (node (node (lf 6241361947) (lf 117659958689846) (lf 6241361947) (lf 6241361947)) (lf 35738356244527) (lf 7315693605) (lf 3522875)) (node (node (lf 810742502000967812) (lf 139652339056726) (lf 810742502000967812) (lf 810742502000967812)) (lf 117111747322053) (lf 59930565189677) (lf 3375473)) (node (lf 15906218149) (lf 7449862223) (lf 9445818464106941382832) (lf 16644087928)))) (node (node (node (node (lf 303109) (lf 14362001415) (lf 303109) (lf 303109)) (lf 62126769446959) (lf 132506252353743) (lf 2072763)) (node (node (lf 83418980840616371656237060) (lf 119856968712216) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 136901614297241) (lf 123709890928845) (lf 3260687)) (node (node (lf 6375858207) (lf 136351925076026) (lf 6375858207) (lf 6375858207)) (lf 105015911309471) (lf 57731273498665) (lf 3424585)) (node (node (lf 127005875364007) (lf 16912449636) (lf 127005875364007) (lf 127005875364007)) (lf 127008023044291) (lf 62129856929871) (lf 3375485))) (node (node (node (lf 7379382255801213173892) (lf 16912449543) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 33538661720085) (lf 1540282755446259734) (lf 141304224653533)) (node (node (lf 84023517546408279781031942) (lf 119858042454056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1414164371881811994) (lf 53332690001951) (lf 3195163)) (node (node (lf 53328528777241) (lf 117661166649416) (lf 53328528777241) (lf 53328528777241)) (lf 106115691389089) (lf 136905372803303) (lf 3391835)) (node (node (lf 128104984289445) (lf 139654889193596) (lf 128104984289445) (lf 128104984289445)) (lf 12175256455500821782594) (lf 140203773485287) (lf 11274616837))) (node (node (node (lf 1302673) (lf 13422362641) (lf 1302673) (lf 1302673)) (lf 104465954168998) (lf 16711950549) (lf 141304224751809)) (node (node (lf 10805780629) (lf 123157382692916) (lf 10805780629) (lf 10805780629)) (lf 103916399665309) (lf 9371950412022486253726) (lf 3178801)) (node (node (lf 11476983971) (lf 131955623329876) (lf 11476983971) (lf 11476983971)) (lf 13624713411) (lf 1630363545496281130) (lf 3424615)) (node (lf 3288703019) (lf 15906480331) (lf 13577312605488242360368) (lf 14630821978))) (node (node (node (lf 1450129) (lf 16107044881) (lf 1450129) (lf 1450129)) (lf 31339638497305) (lf 12765570287955624935450) (lf 3326211)) (node (node (lf 6241624093) (lf 126456051843126) (lf 6241624093) (lf 6241624093)) (lf 69823350956087) (lf 1612349146718330950) (lf 3350935)) (node (node (lf 56627600613411) (lf 128657491050586) (lf 56627600613411) (lf 56627600613411)) (lf 47833655337027) (lf 68727060930605) (lf 3482023)) (node (lf 4228259887) (lf 14966972619) (lf 991317) (lf 17046741118))))) (node (node (node (node (node (lf 1597573) (lf 11275395112) (lf 1597573) (lf 1597573)) (lf 11879702699) (lf 8781650092566125297862) (lf 827477)) (node (node (lf 1234000593027235859) (lf 16912621692) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 66524279021593) (lf 53332555817037) (lf 3547567)) (node (node (lf 12684894365) (lf 139650191573046) (lf 12684894365) (lf 12684894365)) (lf 69823216705583) (lf 131407277777063) (lf 3506497)) (node (node (lf 56628003266595) (lf 15033204832) (lf 56628003266595) (lf 56628003266595)) (lf 47834057990211) (lf 139104127639757) (lf 3342709))) (node (node (node (lf 1613957) (lf 15033491552) (lf 1613957) (lf 1613957)) (lf 91882494582086001678942224) (lf 8855446076609906933904) (lf 1925307)) (node (node (lf 1237015) (lf 131951596797976) (lf 1237015) (lf 1237015)) (lf 136901614280873) (lf 139103053717709) (lf 3178773)) (node (node (lf 14966595743) (lf 117660629778496) (lf 14966595743) (lf 14966595743)) (lf 9371806279240076607646) (lf 57731273269289) (lf 3195211)) (node (node (lf 57727649128457) (lf 138553901154406) (lf 57727649128457) (lf 57727649128457)) (lf 99135754491495030974873608) (lf 69826572574799) (lf 3408255))) (node (node (node (lf 1286289) (lf 10201735192) (lf 1286289) (lf 1286289)) (lf 103366442524836) (lf 14430036119) (lf 210015244501054)) (node (node (lf 118209782145171) (lf 131952670539816) (lf 118209782145171) (lf 118209782145171)) (lf 35738222026797) (lf 52232909938719) (lf 3277089)) (node (node (lf 123708011454623) (lf 128656283091016) (lf 123708011454623) (lf 123708011454623)) (lf 9445602264933595545776) (lf 136905372803273) (lf 3375457)) (node (lf 8560118009301034123400) (lf 120410416439491) (lf 9372026984762366017710) (lf 12214902838))) (node (node (node (lf 1695879) (lf 14362484822) (lf 1695879) (lf 1695879)) (lf 1515577) (lf 16711950537) (lf 141303956250817)) (node (node (lf 50031738707987) (lf 136351522422836) (lf 50031738707987) (lf 50031738707987)) (lf 139101174472877) (lf 1585320401457250336) (lf 3408183)) (node (node (lf 55528088969251) (lf 123159664394326) (lf 55528088969251) (lf 55528088969251)) (lf 55530236715075) (lf 1941613) (lf 3391851)) (node (lf 90673421238059478307651620) (lf 15906611405) (lf 132507057856689) (lf 15435874309)))) (node (node (node (node (lf 1335443) (lf 12482723847) (lf 1335443) (lf 1335443)) (lf 11745452199) (lf 53331750395977) (lf 2039929)) (node (node (lf 84672462880915) (lf 98966247473176) (lf 84672462880915) (lf 84672462880915)) (lf 101717107974297) (lf 53332555767885) (lf 3244301)) (node (node (lf 14832607389) (lf 117660227125306) (lf 14832607389) (lf 14832607389)) (lf 96111964126363120197550110) (lf 127558852591782) (lf 3178821)) (node (node (lf 88859811120685952352403462) (lf 136354475212896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 98531217785703672605851654) (lf 1135039063399416012) (lf 3424633))) (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (lf 106114751766697) (lf 14832804037) (lf 8389500989)) (node (node (lf 30238650343447) (lf 98967321215016) (lf 30238650343447) (lf 30238650343447)) (lf 136902151184537) (lf 1826911) (lf 3375385)) (node (node (lf 14966579351) (lf 126456722931776) (lf 14966579351) (lf 14966579351)) (lf 11806208975238779502624) (lf 66527500738633) (lf 3359063)) (node (node (lf 89464347826474012186542088) (lf 138554169589866) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13490512069) (lf 69826438324303) (lf 3539327))) (node (node (node (lf 1679517) (lf 12080783412) (lf 1679517) (lf 1679517)) (lf 846777897163456660) (lf 16711868629) (lf 141304358887615)) (node (node (lf 31338296188951) (lf 100067638165556) (lf 31338296188951) (lf 31338296188951)) (lf 68723839311925) (lf 69825364418591) (lf 3375401)) (node (node (lf 8264866511433774596240) (lf 139651399532616) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9445602263833815416992) (lf 1080992019110232232) (lf 3490145)) (node (lf 58827831877675) (lf 1679437) (lf 62129722695729) (lf 12885991488))) (node (node (node (lf 927837191354318982) (lf 15033573472) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737953558553) (lf 1117015867253129368) (lf 9482770504547611443392)) (node (node (lf 981886983952629915) (lf 105565330604086) (lf 981886983952629915) (lf 981886983952629915)) (lf 7084401006900703232156) (lf 15101304993) (lf 3522871)) (node (node (lf 99517413499043) (lf 131955757547606) (lf 99517413499043) (lf 99517413499043)) (lf 97926090784102505085681668) (lf 62129722712109) (lf 3539307)) (node (lf 12685025453) (lf 7449731147) (lf 9445818464107210014896) (lf 16107044869)))) (node (node (node (node (lf 1089541) (lf 13422878792) (lf 1089541) (lf 1089541)) (lf 1450033) (lf 101553901283135817486237712) (lf 2089213)) (node (node (lf 46732801155093) (lf 109961363914776) (lf 46732801155093) (lf 46732801155093)) (lf 136902151184567) (lf 121510733455565) (lf 3162383)) (node (node (lf 4228112411) (lf 126456320278586) (lf 4228112411) (lf 4228112411)) (lf 140200686117047) (lf 62129454243941) (lf 3211591)) (node (node (lf 127005338443943) (lf 15704342628) (lf 127005338443943) (lf 127005338443943)) (lf 127008023060679) (lf 1957999) (lf 3539321))) (node (node (node (lf 1368199) (lf 16107233392) (lf 1368199) (lf 1368199)) (lf 8855234388183685070992) (lf 1761367) (lf 16980484317)) (node (node (lf 47832446984211) (lf 109962437656616) (lf 47832446984211) (lf 47832446984211)) (lf 1531963) (lf 53332690034719) (lf 3490073)) (node (node (lf 53328528793625) (lf 138551351017536) (lf 53328528793625) (lf 53328528793625)) (lf 106115691421873) (lf 66528037642281) (lf 3490135)) (node (node (lf 101716168335525) (lf 139654083887216) (lf 101716168335525) (lf 101716168335525)) (lf 58829979623499) (lf 140203907735783) (lf 1187973))) (node (node (node (lf 385041) (lf 12483436602) (lf 385041) (lf 385041)) (lf 1396146674501730326) (lf 16711868617) (lf 141304358969537)) (node (node (lf 10330428900450345582600) (lf 116560312827956) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 95509714830349899516968988) (lf 8265145767599913156766) (lf 3522857)) (node (node (lf 1306066984232058915) (lf 14227898452) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 5033746499) (lf 61030211084363) (lf 3424613)) (node (lf 1053937981860438178) (lf 6241787981) (lf 13577312605488510992432) (lf 14228168788))) (node (node (node (lf 663569) (lf 15436226662) (lf 663569) (lf 663569)) (lf 66524279136281) (lf 51133398212635) (lf 3219847)) (node (node (lf 4093911069) (lf 119858981978166) (lf 4093911069) (lf 4093911069)) (lf 35738356244511) (lf 59930162274341) (lf 3277117)) (node (node (lf 1368103) (lf 123159932829786) (lf 1368103) (lf 1368103)) (lf 918844288368394372) (lf 68727060930661) (lf 3408241)) (node (lf 15906349229) (lf 14027448519) (lf 9445818463007429755056) (lf 16912449541)))) (node (node (node (node (lf 565253) (lf 14362402902) (lf 565253) (lf 565253)) (lf 35737416605737) (lf 132505178579145) (lf 2089195)) (node (node (lf 117110136283283) (lf 123155503644696) (lf 117110136283283) (lf 117110136283283)) (lf 106115288703145) (lf 139103322218709) (lf 3293455)) (node (node (lf 86441664369572614550798358) (lf 138550948364346) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551866551) (lf 66528037642343) (lf 3457353)) (node (node (lf 6715398561535624495238) (lf 17046683748) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023109831) (lf 62129856929839) (lf 3391869))) (node (node (node (lf 237585) (lf 16912539772) (lf 237585) (lf 237585)) (lf 11363464596172608667668) (lf 188022797295638) (lf 1153060608667254972)) (node (node (lf 100615582834835) (lf 123156577386536) (lf 100615582834835) (lf 100615582834835)) (lf 1414164371814563866) (lf 69825498701903) (lf 3244315)) (node (node (lf 53330676293661) (lf 119860189937736) (lf 53330676293661) (lf 53330676293661)) (lf 141300197744817) (lf 132506789404873) (lf 3440987)) (node (lf 128105521160357) (lf 12175328513094859710530) (lf 131407411994799) (lf 11275378728))) (node (node (node (lf 1433745) (lf 13422960712) (lf 1433745) (lf 1433745)) (lf 104465954168982) (lf 15101239449) (lf 141304224686305)) (node (node (lf 6789122479188201341064) (lf 12080414772) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100906021045) (lf 1843297) (lf 3211569)) (node (node (lf 93469629776035) (lf 136353669906516) (lf 93469629776035) (lf 93469629776035)) (lf 13624729795) (lf 1630362445917274154) (lf 3457383)) (node (lf 3288703013) (lf 14027432133) (lf 13577312604388730732592) (lf 15033171973))) (node (node (node (lf 1712273) (lf 16107315312) (lf 1712273) (lf 1712273)) (lf 66524279119913) (lf 1558297154224209946) (lf 3350935)) (node (node (lf 10805813403) (lf 128655075131446) (lf 10805813403) (lf 10805813403)) (lf 69823350956063) (lf 1612349146718330918) (lf 3375425)) (node (node (lf 30239724216359) (lf 131956025983066) (lf 30239724216359) (lf 30239724216359)) (lf 56629748359235) (lf 110016824881924623227781164) (lf 3506545)) (node (lf 7449485359) (lf 16040714443) (lf 991285) (lf 1105937))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26fe2fd85fd12ad 0x270628c85291345 0x27044ca851f1331 0x269428b89b29383) (w 0x216a4e0c9c11336 0x14c423885304de 0x22c24e1c0a30142 0x271e47789c58506)) (q (w 0x9c44e4c5fb11f5 0x27362fd892c9397 0x143a4e7c5fb130d 0x16a1cbc3970332) (w 0x1e6c34c49d18d32 0x274e000805b0cea 0xd820c4c1890316 0xc14322418b878e))) (q (q (w 0x16242c38052878f 0x16263ac84fc8b0f 0x1a2a4eac7a50dc9 0x402286710f32) (w 0x19c6338800093af 0x1a324ecc59909fd 0x1a6433bc0450cee 0x276e0c182528d1b)) (q (w 0x1d7a4eec0b304a9 0x278637589df8efa 0x62605c80b70311 0x1d924f1c21500dd) (w 0x15c42ad47658f4a 0x64c2a2850e93cb 0x27a62b4855c93cf 0x1c3a4f1c40313c5)))) (q (q (q (w 0x982392c7250f32 0xb941a749eb8522 0x1f0430487e293db 0x130c1c5843a93df) (w 0x27ce2fd87e293e3 0x27d63e883850751 0x27de15186670c29 0x1ccc4fcc7910f51)) (q (w 0x27f6342872093f7 0x27f436a49ff8752 0x280e14b86149403 0x1e943d14a058cba) (w 0x1914504c78b140f 0x1fda505c5a10c22 0x281c38d4a0d8c0a 0x283e2d083ad0c8a))) (q (q (w 0x14a396c7a10e59 0x8cc0e34a1185ce 0x8cc1a74a13855a 0x285e145825e942b) (w 0x185250cc4b50c8d 0x287632b8a1b8546 0x97a50fc19904c1 0x1f52510c297062e)) (q (w 0x181c3f14a238c06 0x289e2278a258faa 0x75a3cfc7a10f3d 0x1e8c3214a2982b6) (w 0xab430a4a2b8d12 0x1b4a517c545145b 0xa4412f4a318d06 0xe140cc87e69467))))) (q (q (q (q (w 0x1ef251ac3a90f7a 0x18043f14a37835e 0x196c51dc7f71473 0x28fe22e8a24947b) (w 0xd22520c2330699 0x191a521c2e50516 0xd82522c6890f46 0x7b40b94a478786)) (q (w 0x91c1a781590376 0x185400b82e513d6 0x1fca524c2970cba 0x1e6c35e49f393e6) (w 0x12d402d80e90d32 0x1af617e82528d33 0xfd632383f50c89 0x292e3c787910e05))) (q (q (w 0x1e3a35dc7990d75 0x1e9437f4a4d8d02 0x1ba41294a4f8dca 0x140a528c7a90d02) (w 0x27e432245038b56 0x1ade3a886b693f3 0x1b8a529c58d00a5 0x153451b46e38f42)) (q (w 0x28de00e80190a2a 0x1d2a52ac17713d5 0x8440374a578d02 0x8fc37186b094b3) (w 0x7400d801901ae 0x1ac65038746847f 0x18143e046e38c86 0x191a52dc2f11466)))) (q (q (q (w 0x28d43e84a5d8976 0x185428a8a37035e 0x644f5829102ee 0x143251ac01f003a) (w 0xc4412f4a378332 0x29861c2843a94bf 0x298e2d0851709fd 0x28ea511c45d1445)) (q (w 0x1f9a51dc7cd0cba 0x64517854d13ea 0x27d2532c515003e 0x92c17180a508c2) (w 0x6840078159048e 0x7c00c801709f6 0x174427c49f58f62 0x1f443f187ef075a))) (q (q (w 0x27d43f385430a7a 0x145453287bd035a 0x28cc0bb83130c2a 0x7c00e801913d6) (w 0x299e3aa871b0d9e 0x9f43de8a650c29 0x33438d8a670f82 0xe142804a6584ce)) (q (w 0x6642a687e70fa2 0x5ca534c51502ee 0x168427e4a6b83ea 0x1f443f7838514db) (w 0x14542a685490fce 0x1d82537c615145e 0x1f44534838513fe 0x18543f385150a9a)))))) (q (q (q (q (q (w 0x1f043de89eb0332 0x7c00c827b0502 0x18743fb49ff84ce 0x19745064a698f92) (w 0x29c618b8a16941b 0x17da529c58b14a5 0x281c3aa4a738b16 0x1e4436847558c8e)) (q (w 0x29d62d986428da3 0x1f7a36bc6870dad 0x29143574a3d947a 0x10542908a0e94ef) (w 0x1f62507c01f0032 0xb2c3e44a27944e 0x1fec329831f0fee 0x97c178832d14ba))) (q (q (w 0x1c0c35786890f46 0x6c06b86b30d02 0x296c52e4a798032 0x197432b87f70ff6) (w 0x1a243d18a790f9a 0x6c00c80d70d5e 0x296c0a08a3a94b7 0x8fa51dc7c50c26)) (q (w 0x28ec51e42cf859e 0x191c21c83a89477 0x1a2434287a30e42 0x7c00c86cf0daa) (w 0xb3c1628a688873 0x1c7c51a87c1047e 0x35c35a86830da6 0x1f7a11fc01b0032)))) (q (q (q (w 0x8fe11f8141147e 0x1f9c2a184390fa1 0x1b54342872113ea 0x1d6453787bd035e) (w 0xc4c0bb86890ff6 0x27ac53382f1062e 0x64066801d142e 0x1f3414b86150a2a)) (q (w 0x1f140538a3b047e 0x8fe4f78a270166 0xb3e3ac87a50e35 0x1f0413d8a0d0f99) (w 0x1f442308a248873 0x194c3f787fb141e 0xbc451c87f70cb2 0x1ef40cc87e7147a))) (q (q (w 0x11843ea46d38502 0x139420a84910fa2 0x1e8c344874709ce 0x1fec3f784bb14ba) (w 0x195c33387df0fee 0x1b4c3e686690cba 0x1b4e51989eb05e2 0x10e2390c41509cd)) (q (w 0xbc452e44398da6 0x1b4e51983170ff6 0x1e8c3698a230fbd 0x27fc3e68a650d12) (w 0x1f1411f80cf0872 0x1ef60538a270166 0x13bc0ac8a6b0c7d 0x1fdc1728a49048e))))) (q (q (q (q (w 0x29bc36987df0f7a 0x28cc4f583170ff6 0x1a243d18759002e 0x10e44ff87cd14ca) (w 0x1f1411f8267019e 0x27bc0538a270166 0x16c33f86a0847f 0x19fe16c82468873)) (q (w 0x27ca350c29f1429 0xe1427e423f847e 0x1a743b986fa8da7 0x6ca187c05b061e) (w 0x1e9439746fb844a 0x1ee42328a248eb3 0x1e4439947bd847e 0x27be4fd843a8f9b))) (q (q (w 0xe144f9c4bb14ba 0x27fe17e864693eb 0x1ef43f94a0d8976 0x1a24397843a8f7b) (w 0x28560bb8260941f 0x2972511c2a90c29 0x5dc2894a25860a 0x28d62dc850a944f)) (q (w 0xd1a38fc77d0e3d 0x16dc2854a398466 0x28f617282489477 0x186c4dd84b51301) (w 0x147445b4a3f8c2e 0x14cc4614a498a36 0x231a524ca49128a 0x258a52dc9490a66)))) (q (q (q (w 0x35a532c975089e 0x296c4cc4a678076 0x253c299899e94b7 0x29ae2dd85f494d3) (w 0x29be29c852b1181 0x29bc45b852d1285 0x11544b44a5b94b6 0x12942ca4a6f930e)) (q (w 0x28d253cc3e700a6 0xa4c12e439f873e 0x28461748a10946b 0x192253dc199038d) (w 0xedc4eb464985f2 0x11e407180e70776 0x29f60e781d308f6 0x112338c6730ce1))) (q (q (w 0xb1419646738d16 0x1dd43d285888d17 0x16261c284150baa 0x17c253fc0b304ad) (w 0x1a3402d45958b2a 0x2a060a083328d1b 0x19d2541c59d0d19 0x165c28546758f36)) (q (w 0x94c4fc86e8950b 0x2a1e304884e93f3 0x1b9637287a50d5d 0x2a2629e86590c29) (w 0x113c545c60710c5 0xd8c21a4a8d90ce 0x992548c483151f 0xbcc12a4a938a0e))))))) (q (q (q (q (q (q (w 0xdf41d44a958166 0x17ec4414a9786ce 0x2a6e14386109533 0x13fa54ec28b069d) (w 0xa6c0e44a9f8b56 0x177a550c07d00f2 0x10542ea4aa3882a 0x2a9e1488246954b)) (q (w 0x35a554c601110d 0x2aae0a0803b0502 0x13f2556c4bb0c85 0x2ac61c28aaf8b56) (w 0xcb4343c6870e11 0x97c52e89c30f5e 0x185c445832505f2 0x32c42b885b0282))) (q (q (w 0x90c04f82df05ca 0x1824303884f10c6 0x200402580490f6e 0x2aa421b805f00ba) (w 0x2a2a384c0cd0586 0x1c2443789c388ba 0x2862384ca99151a 0x215c4358ab385f2)) (q (w 0x2a6255ac61d0c36 0x5043904ab78cb2 0x118442d885f1573 0x1a243a38a990cba) (w 0x181c43186430f46 0x12d455b887f0b36 0x21bc32d8a98956f 0x222c30d886b156e)))) (q (q (q (w 0x10c45454ab790f6 0x12c02485930c7e 0x2a62384cab70e12 0x66c28949c39386) (w 0x540cd89ea9577 0x2cc1b0887710a6 0x10ec21f8379070a 0x21da55ec8010f6e)) (q (w 0x2afe28a853d1562 0x17d4560c5970c85 0x1a0c3d4875f157e 0x2af439987350d02) (w 0x27c42f88670196 0x220c4278461089e 0x218c21985fb0c12 0x21ac1e684b50c0e))) (q (q (w 0x1c244e1886f0c36 0x2004025888b156e 0x1fc03e806100ba 0xf3630b80cd10f6) (w 0x1852341c13709cd 0xf345544709854e 0x2a2c2328a98879b 0xf361e68847156f)) (q (w 0x190a55ec2f10c8d 0xa6c53d4ac38b36 0x175a562c07d00f2 0x1cbc21f4ac7844a) (w 0x2cc21f4ac98d12 0x218c30388729597 0x2b3e0a084e4959b 0x1cbc344874709c9))))) (q (q (q (q (w 0x2cc0a0843f0d13 0x2b4611281b08e5f 0x21ca3c7ca570f1d 0x1d443764a578bf6) (w 0x1a143bf4ad38e6e 0xc1432646859546 0x2b5e3c8875c95ab 0x1e443744ad98f52)) (q (w 0x27fa56dc7a90dd3 0x1382528c2fd14a2 0x60c27f4add882a 0x1a043d4864295bf) (w 0x14f42fa46818eba 0x1d7603f807d0cb2 0x1f42fa863d0be1 0x1a143a7463d80fe))) (q (q (w 0x2b862cc84fc8d0b 0x2b8e443860110e5 0x1e8e3d187a50ee9 0x1d643a34ae58baa) (w 0x2ba614b834c95cf 0x1d3a564cac90e8d 0x1e3c3084aeb8ea2 0x2bb60a084e50f1f)) (q (w 0x17ca577c6b109c9 0x2b0c1df4af18b2e 0x2bce29d8610877f 0x2bd63be875f09f9) (w 0xe1457bc43b0e6a 0x2b0c30c887a95f3 0x13843a787510f5a 0x222c258887f082a)))) (q (q (q (w 0x2b06560888a8e9f 0x17cc2c08abf10f5 0x1d7c3d68ac10c7a 0x1cd439b877d0ea2) (w 0x1f443b83850876 0x18f632c888b00fe 0x18f429e86370bed 0x12c430b874f0cb2)) (q (w 0x1184227885f10ce 0x1f42418a571106 0x222a31ec86f00fe 0x18f4256474f8c2e) (w 0x21ac023804b0956 0x221c24f8862808f 0x16a256c5f90bfa 0x12b4023463d8d36))) (q (q (w 0x1ec15189ec895b 0x2b4c12a469b80fa 0x9bc56582fd0ebf 0x27bc321488b8166) (w 0x295e2d0838513db 0x12b4441845d1599 0xbe43224047808e 0x2afe3be877a895b)) (q (w 0x166c560cae51585 0x2bf653e855c95f7 0x21ea57fcabf0e09 0x165c2d585f30b02) (w 0x1cd243dc07f00fa 0x29c2244b0193be 0x1c2c377444986f2 0x2c0e04f82488ddf)))))) (q (q (q (q (q (w 0x1c72582c6e904a9 0x2bd43d5471d8f22 0x1ace3c886b295eb 0x12645664b078f52) (w 0x10ea023c04715c6 0x1eb43214acd8f9a 0x1d5a571c7370ea2 0x6dc28747578f22)) (q (w 0x2c2e11285de9613 0x1a6e32e869b109d 0x2604586c461127d 0xf2e1ae83ca961f) (w 0x255a34bc7990d2d 0x2962588c60b0c12 0x181c46b4a59806e 0x2c562a487089627))) (q (q (w 0x9b458bc2f304a5 0x2c6e1f184249633 0x2c764c286231221 0x2c7e31086291241) (w 0x92c123810b0149 0x14842b585d49643 0x10ea591c4150b32 0x2c9625c84e707d6)) (q (w 0x2c9e25184a500a5 0x2ca625484a700a5 0xe841fb84030be1 0x22fc01d89409657) (w 0x2cb606980d10282 0xf1a597c0b30881 0x133c3234b3195ca 0x2cc3af8b2e9667)))) (q (q (q (w 0x2cd617c88ee8ebf 0xaf259bc3c70c8a 0x14b45634b39860a 0x2cf60cc825c9677) (w 0x163e2c780510b21 0x255a2c8c79f0eed 0x108c2fa4b3f8bf6 0xf241b04b418cd6)) (q (w 0x1e44399843e9687 0x2d1658888d68e67 0x257a5a3c5490c29 0x3fc0a74b3f967e) (w 0x1abc06a40ff8242 0x2d2e2d586429693 0x2b2a5a6c17704ad 0x2cc44c4b4f93f6))) (q (q (w 0x2d4e3d185d696a3 0x256a5aac3790a15 0x153430a4b578ad2 0x7f40fd825296b3) (w 0x1c463c4871096b7 0xd2a33ac6750001 0x2b4c2214b5d8292 0x2d7e059826b04ae)) (q (w 0x1dee3bd877d0e99 0x2d8620a8ae51559 0x10ea5b1c48912a5 0x1d143494b65898a) (w 0xd4c1b84693808a 0x16a5b3c3ab075a 0x161402946978d2e 0x108427945838b06))))) (q (q (q (q (w 0x2da629589568b0b 0x1daa3b3c7a10ecd 0x1ac4273476b8efa 0x2db613589dc96d7) (w 0x17da5b7c2f10c89 0x19121fcc5ef07f2 0x9ec1964b718f46 0x2c7c58e427b8282)) (q (w 0xf2e1ed83ca963b 0x5ca07fc07b01fd 0x940ba4173804a 0xdde013837682eb) (w 0x5420d0c0370341 0x1f411c415180f6 0x67e01b819e8473 0x278a065c0350195))) (q (q (w 0x1ec0a749e38072 0xf6019803c829f 0x8d203dc07b0299 0x1f411b414d80fa) (w 0x29601180a4846b 0x10a211bc07f0849 0xe41d1442580fe 0xe8601c83a08747)) (q (w 0x2b12213c07f084d 0x1fc58d44298a8a 0x2c6e151867e958b 0x105a04cc01b0131) (w 0x1dc20c441780ee 0x27600d809c8833 0xdba1b8c01f06e1 0xc41c7436f803e)))) (q (q (q (w 0xe460188390871f 0x63a1c6c0310719 0xbc0c6418f805e 0x2ee01680ba831b) (w 0x26a05ec02d0179 0x1cc0a1409b8036 0x89e03a82268287 0x2caa114c0750451)) (q (w 0xb40c44b1f8072 0x19e633c80008313 0x233dc67b0001 0x1a4402240018cfa) (w 0x1a3e34780448cfb 0x16a022c6950089 0x1a7c02d46918d3a 0x1a56352808680b7))) (q (q (w 0x47a043c6a3010d 0x1b1408f469d8d86 0x55e3648156823f 0x8120f3c6d903cd) (w 0x1c341ac42058db6 0x1a7e3c3860c86b3 0x1832351c7830c19 0x1df40f3460d8f0a)) (q (w 0x1a963a8873683cf 0x1a52361c7510e85 0x1c2c35c46958ea2 0x1b1638586f48d73) (w 0x55a08fc70b023d 0x1c2c10241578e16 0x1b263d2873a840b 0x1cf236cc7a10de5)))))))) (q (q (q (q (q (q (q (w 0x1e4404346db8f42 0xd663c88358810f 0x1c9a355c7990d55 0x1e6c35146f38f36) (w 0x1aa63c486a88d47 0x19e2356c7890d59 0x1dcc38946798f12 0x19ee3b9867a8deb)) (q (w 0x1a4233ec7730cf9 0x1d1402d46918ee6 0x637e800080b7 0x52022c6fd0089) (w 0x19c00a4035806a 0x1bf63d8801480cf 0x52014c0290029 0xdc00a40338066))) (q (q (w 0xe601c8014806f 0x52031c0630029 0x1ffc00a406580ca 0x1c3640080148e17) (w 0x52389c8230029 0x201c00a47279022 0x1cee41580148e6f 0x5239ec82f0029)) (q (w 0x202c00a4743900a 0x1d4640b80148e8b 0x523b9c8330029 0x20ec00a477d9086) (w 0x1e1641380148f07 0x523c3c83f0029 0x204c00a4789901a 0x1e6640d80148f23)))) (q (q (q (w 0x523cdc81f0029 0x240374015906e 0x2e005806e8013 0xf2006c00d00dd) (w 0x5c37e403d8042 0xa63d98028802f 0x1c2a010c0210065 0x1edc38640338f6a)) (q (w 0x1bf63ee871280df 0x1cda385c7cb0e4d 0x1f9439d470d8f7e 0x1c9e3f4873c8e27) (w 0x1d1239bc7bb0e85 0x1f4c3a8473b8f86 0x1d0e3f687728e7b 0x1e0a3a2c7fd0ef9))) (q (q (w 0x1f843c247518fea 0x1df63fc87868ee7 0x1e423c1c7c70f11 0x1f5c3cc47858f9e) (w 0x1e263ed879a8f0f 0x29b200ac7f10029 0x147c50547918a2e 0x50414083328f33)) (q (w 0xbcc136832a8f37 0x1e960f981728f43 0x27c3d8c24b0492 0x23ec14e88a08f6f) (w 0xe401b85128f7f 0x1ede00787b68fbb 0x23da3f4c0c704bd 0x233a3f6c89d0166))))) (q (q (q (q (w 0x12244bc47f18c0a 0x15dc4cb47f5930e 0x9b444847f98ad6 0x9bc44647ff8502) (w 0x266a3ffc7ff1162 0x32a29bc52d0a6e 0x1ac26a4801825e 0x8c12544d589b2)) (q (w 0xec1d544d9804a 0xc143234805882a 0x26ac2b88998900f 0x27fc47647f98ff2) (w 0xf34439480b9212 0x20362cc855a879b 0x201c4808ac311fd 0x26c42b8899e9023))) (q (q (w 0x191c4038b349027 0xbe418288ee902f 0x202e40b880a9037 0x229c4518b23112d) (w 0x10041fe8360902f 0x264c244898487fb 0x23fc2b888fa903f 0x9dc13a888c9047)) (q (w 0x22c41438890904f 0x2cc2214827904e 0x28c17182489057 0x104c206868c905f) (w 0x20ce51f898e881b 0x264c4ba84b11309 0x12d425d8964906f 0x25dc26289669077)))) (q (q (q (w 0x236241bc8371076 0x1c6241fc8db0962 0x19f436347198002 0xa7430a48438286) (w 0x79e2ba81e6853b 0x282e364876515f9 0x1bf2000c0010e29 0x21ac00680090016)) (q (w 0x25a4258897890d7 0x1cc2734a3f930e 0x10541d54a6d80ee 0x2cae07389d695fb) (w 0xb1c10f81cf03cd 0x14f430a41e782d2 0xc24183868c966b 0x2dd610d85dc96e7))) (q (q (w 0xe825bbc3f7046d 0x1e9c3214b798806 0x2df6182825496f7 0x9ec5bfc6870f5d) (w 0x2b9c56e4b8194ba 0x16843718adc9707 0x2e1657584e08dc7 0x2e1e4d58415128d)) (q (w 0x63a5c4c183153d 0x54e0d981b102a6 0xcaa060c0c104bd 0x103c270418f844a) (w 0x19cc5c5c487081f 0x6040be89d2971b 0x14c429d894282fb 0x21d4416868c971f)))))) (q (q (q (q (q (w 0x10542cd85d4905b 0x15a420a8afa90eb 0x2e461a9839095f7 0x103a5c9cadd114d) (w 0x16844c6448f891e 0x1b143d74b959312 0x2e5e2cd83c68d8b 0x17525ccc5b50a15)) (q (w 0xeb2209c5790826 0x2401b4b9b8076 0x49c1a54b9d801a 0x2e7e059888c824f) (w 0x2e8616281390659 0x175c2ea821b0819 0x2e9617c892c9747 0x2e9e498859b1265))) (q (q (w 0x2ea64cc859b132d 0x219a5d5c5a1125d 0x6ca5d6c84708b2 0x241a5d7c07100ea) (w 0x7525d8c93905e6 0x166c4c541d582ba 0x16ac4c54bb3931a 0x2ede25d843e976b)) (q (w 0x2ee6471859b11c9 0x2eee26689ef14e9 0x34a042c085087d 0x6600d8019047e) (w 0x6e22784651135 0x26925dec40b09cd 0x20c21f4bbf8b56 0x103e249840e9783)))) (q (q (q (w 0x1c325e1c00b0ea1 0x12445b14bc58016 0x34005873a96c7 0xcb25e3c84f0012) (w 0x2f2e1658bc98282 0xe041d54bcd85f2 0xc1c4e84bcf8816 0x16a45ba43098612)) (q (w 0xac57e881497a3 0x2e441d6402b8062 0x1c0257ec03b0756 0x6742894b918db2) (w 0x139c1eb84e497a7 0x50c34886c687af 0x1a4629488c08287 0x11ea363c03b0751))) (q (q (w 0x15b42ea4bd581c6 0x3e427344118822 0x9ea07cc41515ba 0x2f6617c8bd7858a) (w 0x1a325eac48b17a9 0x139c5c58bdb826e 0x2f7e17c864697bb 0x1c6a5f0c6c90e8d)) (q (w 0x1dc2064be38eb2 0x8842be85d6881b 0xe0c57a8a748afb 0x24421a4a758b66) (w 0x4fc07d84e495eb 0x2f961be843a81f7 0xdda5f3c2f91791 0xcc21aec35d07b6))))) (q (q (q (q (w 0x177a1edc2810282 0x1c443474be98442 0xa045e6471186e2 0x63e162818e979b) (w 0xbe40c78b7f0c8d 0xc1c2d48644831f 0x1dc03a85dc860f 0x2fb655f85d497d7)) (q (w 0x8d20c7c279031d 0x1ae439c427983de 0x27b25f8c0d517df 0x17ca4f6c5a70702) (w 0x13144b44bf38462 0x2fde264864297eb 0x1dc03883ad10b9 0x2c006803497f3))) (q (q (w 0x66414d81c497f7 0x2ffe1be844097fb 0x19dc1f8811d13a1 0xa4412e411d8062) (w 0x2c004877287e3 0xf4c1b7477390de 0xb4c09d833286df 0x300605988ac85a7)) (q (w 0x300e17582ed00a5 0xeaa5f1cbe30755 0x2c0428042cf859e 0x922603c441180b) (w 0x7d41234c098142 0x202a605c2eb0c7e 0x1a945654c0d8976 0x303e05982550dda)))) (q (q (q (w 0x1f92608c6030fad 0x1cea609c73b0c12 0xe14570473b8c12 0x3056302877c95c3) (w 0x1e8260bc45d1821 0x1c741d647a1844a 0xeb601d836d0e06 0x142c28785bb033d)) (q (w 0x306e4fe87069833 0x1d4260ec5f90ef9 0x17f43a84c1f8bf6 0x308e2ff87509843) (w 0x27b2612c4b115b9 0x3dc19549ed899a 0xbdc5d040f78662 0x309e151824a9743))) (q (q (w 0x8c01282e50499 0x30ae608877c9853 0x304c0118025184d 0x304e0028003000e) (w 0x1c00280031846 0xc6148c1c984f 0x304c3a88007000a 0x1f0c00380050006)) (q (w 0x2e421f4c13984e 0x309e3778256983b 0x9321dec3550779 0x1e1a19ac24b066a) (w 0x1c002800308ba 0x113c3c34c298c16 0x28e2616c7890c16 0x19f437b4a398cc2))))))) (q (q (q (q (q (q (w 0x8c24c8434985f 0x2bc12a4027804e 0x46c32340af861a 0x1a5a08dc30d04aa) (w 0xe145af430d8b5e 0x185c3fe4b5f8306 0x9c37e84b11116 0x14001860b0f0e)) (q (w 0x30a43f087c7000e 0xc6168c130f9e 0x1c60a8007000a 0xc6118003000a) (w 0x1912013c007000a 0xbcc3454c158b36 0xe0421d468b84d2 0x292c19644cd899a))) (q (q (w 0x1e1c2328c229497 0x1c00280030c16 0x1772013c0270f76 0x1a323ddc225082a) (w 0x99c26c4c2382fe 0x30aa614c0270f86 0xc002844f0c2e 0x188c3854c2b800e)) (q (w 0x1c002800305e6 0x30b660987cf0f8e 0xb0c6098bc90f9d 0x30b45828703049a) (w 0x1415487370166 0x30ac3ed80070006 0x9401387c30496 0x2c163e38c290046)))) (q (q (q (w 0x1f8422e86070fad 0x1f6a582c7e5160a 0x5043f084551596 0x1ebc3e68687065a) (w 0xb0c61489ff0f52 0x92c1548737049a 0x9c3e18023004a 0xbf40038003000a)) (q (w 0x30ae60987cf0f8e 0x30ac25d8c170fc1 0x1e242278c10982f 0x1c0018005182e) (w 0x2540bf86989823 0xaf41fa86470156 0x35406b82530236 0x1acc37486d9140e))) (q (q (w 0x2f9c38187010dfe 0x1f843e981410076 0x113c22a84570fae 0xb0c61487b50f66) (w 0xaa439b82a70e1a 0x304c3e782fd0496 0x1df416f87cb0f8e 0xc00280071822)) (q (w 0x1f0c0118025049a 0x186c37e4095804e 0x2543ed8c0f098a 0x1ff417e8c110efa) (w 0x304c3e787c7160a 0x92c15487371852 0x9c3e18023004a 0x307c0038003000a))))) (q (q (q (q (w 0x8e00380050006 0x1f92012cad30881 0x7ec19540238046 0x8440d040278402) (w 0x46e5808440812b 0x8060d080690195 0x2ff234cc20b0471 0x197430a46fd8a8a)) (q (w 0x1c26c873a8e03 0x13663f280050006 0x191a3d9c4b1087d 0x131421f47b5898a) (w 0x1f1e0538a148f87 0x307a3e5c1230699 0x13643f280230522 0x1cec0018007000a))) (q (q (w 0xc00380050fca 0x87c0b481aa8007 0x39417b811e800b 0x8e258843a800f) (w 0x2b0a08fc541146d 0x4a406544d9898a 0x1f3e05980d08e77 0x1f4e0b4816713ad)) (q (w 0x1c4a3ebc4bb09c1 0x181c3c347db8bf6 0x1f9625d888a8fc3 0x92412682a702e5) (w 0x16843ee87268ffb 0x1f6c3a849d78b2e 0x185c13083268fb7 0x2c160828248942b)))) (q (q (q (w 0xb9430e8a15068d 0x5cc1234a158cc2 0x19450a82330462 0xb940318037006a) (w 0xa8c3ed4a158006 0x53a50aca1517fb 0x187419341098212 0xb945fe83469823)) (q (w 0xb9419e8b049827 0x2c1630b8c10867b 0xc609806300ca 0xdc01a8bfd04c2) (w 0x28b43ed4bfd8006 0x302c11a8247037a 0x2ff450a82e500ca 0x18546104c0b8006))) (q (q (w 0x8d459481bd0f0e 0x194037824703da 0x28541728c0b0006 0x1e64393406f97fa) (w 0x172438583050fba 0x186430b861d0e8a 0xa8c14587510f06 0x194033806f04ce)) (q (w 0x1be0018a15002a 0x1be037865d0fb5 0x1c4a3a8c00313ad 0x40c07547db8c12) (w 0x1f7626286428207 0x161a4ebc3e506ed 0xc02945878006 0x28460018a1080a7)))))) (q (q (q (q (q (w 0x29e250ac00314a5 0xc5904a538006 0x160e001858294f3 0x2ca2590c003164d) (w 0xc01c4b278006 0xde00180368073 0xd2033c00300cd 0xc03140358006)) (q (w 0x196001806480c7 0x2fea594c0031739 0xc6014b9d8006 0x2fee111868c8007) (w 0x228a5fec9db12d5 0x94c12a81830166 0x11c5934c0397fa 0x302e09680ca964f))) (q (q (w 0x2c00680090e6d 0x165c5134737908e 0x7c00e84f89823 0x240068782803f) (w 0x28ba609c8530016 0x65c2864c178cae 0x156a610c541183f 0x14a614c56d076e)) (q (w 0x1eb2087c3e7021e 0x25412f46c38d86 0x15a42ad409584c2 0x30b614d86149857) (w 0xa2c1244c318a92 0x81c51482469867 0x41416083450c4e 0xa2c0268c330202)))) (q (q (q (w 0x5dc28742078622 0x30d63ac84cc9453 0xc2e18585a90c95 0x2f1a61bc52115f1) (w 0x14845524c398c12 0x30f60a08aee9877 0x17c261fc6591551 0x1d742ca4c418b96)) (q (w 0x1fc03e80490096 0x165639484168097 0x310e125808914f1 0x27724e1c9c310e5) (w 0x166c2564c4585fa 0x3126168832a988f 0x14e401d82810df5 0x2c4267843e8df7))) (q (q (w 0x2fee10e8bfa899f 0x139a625c4c514c1 0x5045228c4d8e8e 0x211a627c4bb05fa) (w 0x113c4338c4f08ca 0x21bc230885f082a 0x2a6454588531386 0x30e461f8b14989f)) (q (w 0x21fc02f805d00c2 0x27fa61fca99189e 0x5640e34c4f896a 0x314603e80790392) (w 0x314e2cd8b711675 0x270c4378ab51551 0x21fc32c887a956b 0x1194431487b8b42))))) (q (q (q (q (w 0xf6c4238c558c0e 0x21dc3ae887f044a 0x1a1c2fd888310f6 0x21bc2cb8ab50f5e) (w 0x30fc42582fd1386 0x1ea23aecaa910a6 0x113c43347338e66 0x211c3d486e913ba)) (q (w 0x181c62a864510c6 0x30fc425826d05fa 0x1af23aec75d10a6 0x60c27f87630dde) (w 0x19ca429c26d0a3a 0x1d7454c4ab58af6 0x66c1e687b08ebb 0xc94543829104ba))) (q (q (w 0x17c02e86190c3a 0x17ec44186410652 0x5ca1e6c75d0346 0xf345544a8782b2) (w 0x212c2148a98879b 0x213a1e6c75d079a 0x215c1928bd907e2 0xca4320805f00ba)) (q (w 0x2aa2427c9c310de 0x5dc4278c3f8c3a 0x1ebc56b868709fe 0x10dc5d686450f52) (w 0x220c1e688770eba 0x1184431484f8bf6 0x1b4c42f8bad8c0e 0x12ec32587a915ae)))) (q (q (q (w 0x17ec441884f10ce 0x270c43783cd10ee 0xbe461f8856879b 0x10a442543cd879a) (w 0x217c28d853310ee 0xa3453d484f88ae 0x14c428c884b10ee 0x1f403c884f1106)) (q (w 0xe5c42f40798a2a 0x1464297884b10ee 0x217a1cbc5150a62 0x10a422b884b0a66) (w 0x5d2427c3971106 0x212c14d8aa118a2 0x220c42788770a3a 0x14540248079072e))) (q (q (w 0x12445778aac80f3 0x211c1cbc8870282 0x5d458a846b0cb2 0x2a842308c5110c6) (w 0x212c43f885f0536 0x21dc28e85170a36 0x219c25d85150092 0x270c43783cd00f2)) (q (w 0xe5c43140498eba 0x11ac2308659108e 0x21bc25d82910c2a 0x17c02e8c391386) (w 0x217c296887f00c2 0x124214884b0a66 0xf3428a807910ce 0x2ef2024ca990eba))))))))) (q (q (q (q (q (q (q (q (w 0x7941994079897e 0x2eb454c41e583c6 0x2e6c27b8aa2872f 0x1b4438e8abf0366) (w 0x1054273874b0e9a 0xec1408141044a 0x184c12f43cd8a66 0x4431380cb064a)) (q (w 0x17d4025850b0742 0x17c02e80610a7a 0x2a3a025c07f00fa 0x1c6c06b83a90122) (w 0x21dc1c28a0f0d5e 0x14cc1e6887f0096 0x190442582810076 0x12402385970652))) (q (q (w 0x50425d84370eba 0x270c4378ab7108e 0x11e54c839710be 0x10a443b887b1551) (w 0x12654c80490eba 0x2a3402480471515 0x1a6c44340479532 0x11c42d86010c12)) (q (w 0x11e554874f1532 0xb52024c19104b9 0x56c0b9404b985e 0x17e613876280bb) (w 0x18605082a50495 0x21d203ec2cb0f41 0x3c04a407f8a72 0x29720adca791886)))) (q (q (q (w 0x97216ac44313f6 0x12ec561431f863e 0x10a60ac850e872f 0x6ce01d82810365) (w 0x13de25a848909c1 0x1b4406a87c7035d 0xc14129469b8d66 0xa2c18b825c8e9f)) (q (w 0x11e02388728ebb 0x29623d0c00b1651 0x6644d24847808e 0x23439d484b9192) (w 0x2400687848e77 0x1c9a3c2c0470016 0x11c0058009001a 0x75610781d48e4f))) (q (q (w 0x144a1b7c35506dd 0x16ec610484f8b7a 0x216e2d5864490af 0x2bb242fc52115c1) (w 0x1f9c4164863850a 0x50e03981428fcf 0x2be2416c599186d 0xbc0be48678a4a)) (q (w 0x7600e87d282fb 0x17162e2806d0b8d 0x30322e3c26f1889 0x11c3d047d38652) (w 0x278a109c2130f43 0x243be486f825a 0x21ce023800b001a 0x70a43ac19504b9))))) (q (q (q (q (w 0x25da43bc177042e 0x12365b18955091a 0x21ee02380091739 0x21fe28d85171291) (w 0x220e13782f31795 0x221e48d85771229 0x214a4e1c6091229 0x67428648538b56)) (q (w 0x29660c981c493c7 0x97a51ac1951469 0x962545c12f0262 0x3140314259860a) (w 0x2c84508863e818b 0x17bc2f682310842 0x4c42794a8d808e 0x2a86118834e9533))) (q (q (w 0x237a554c54b0bed 0x16ac4714ab78bf6 0x1ee082807a95db 0x1432594c0110195) (w 0x2c042214b638a8a 0x60c29385009603 0x1a9425d8a60973b 0xbf43254bad8ec2)) (q (w 0x192c56c84fe977b 0xa4404487b0981b 0x2582610c00f13d6 0x12840294c278c0e) (w 0xdda24ec047093a 0xeaa250c43508b6 0x247a617c3830816 0xbf418289371636)))) (q (q (q (w 0x143c437850c9637 0x2f12437c04704c2 0x24ca5e2c047001a 0x2f0a61fc9b705fa) (w 0x18425e1c047001a 0x12c45304c45850a 0x126c24b805298a3 0xe42884497808e)) (q (w 0x1e84004800d0016 0xe54288449b808e 0x161e0238586872b 0xf2029c04700a5) (w 0x11c508403d808e 0x28560238a149423 0x160a529c04714a5 0x11c5904583808e))) (q (q (w 0x36023800c9643 0x2a004c0470011 0x11c001400b808e 0x11e023810e8007) (w 0x43e300860511bd 0x5ee136817b0d79 0x25a262ac3b70d19 0x18044b44c578bf6)) (q (w 0x316e30288d898b3 0x2de62868b790a1d 0x317646c860912d1 0x313a62fcc5912e5) (w 0x91a630cbe716fe 0x8941ed4c6382da 0x319e2b4896c98cb 0x1a062d58681153d)))))) (q (q (q (q (q (w 0x20da634c5430e01 0x7ac0ec4c6b8c36 0xa1413b88ee83b3 0x2254138889098db) (w 0xb840294c6d98da 0x16ac43342e385c6 0xc362d8830c90cf 0x31be0ce832104b9)) (q (w 0x8d21fbc3f70741 0x1340b9423583da 0x21d2638ca79014a 0x7b411c4875851a) (w 0x29211cc1c7038a 0xf7c1b04c73821a 0x2f21e1c3c3080e 0xa3450f40bd8106))) (q (q (w 0x24005878898eb 0xa3459e4789801a 0x31e629788c098ef 0x17d42f681f10299) (w 0xc4c43d826083e3 0x31ee18a88470516 0x1d16004800d0e89 0x17ca63ec60712c5)) (q (w 0xe742894c7f8416 0x320e2fd899e9903 0x3216064831504c9 0x267a643c1411325) (w 0xe7401c4c898a5e 0xe562e083949917 0x2652646c52f1329 0x1f6c5e34c8f8c02)))) (q (q (q (w 0x2e3c63c88b68fb7 0x31e65268611171f 0x22ac4da88051321 0x8440cf48059196) (w 0x2cae0718b2a9923 0x2962649c171049d 0xa540a74a5982da 0x1d1214ac3470696)) (q (w 0x16b427f47458016 0xc0c4e84c958302 0x14f451d43018602 0x28ee2fd899c8607) (w 0x21cc64bc6010e25 0x266c30089b89933 0x2ade2ff8ab69937 0x3276300860312ad))) (q (q (w 0x327e64e8c271339 0x261a62bcc5712e1 0x12ec4c74ca18976 0x18244754ca392e2) (w 0x2522653c99f194b 0x2292654c9a3070a 0x16ac57b4817902e 0x268c4d58ca91957)) (q (w 0x217a656c96f136e 0x26bc4c889a7175a 0x3192657c9bd12e6 0x12ec4c64cb196fe) (w 0x25aa659c9b712de 0x25a265ac9890976 0x32de3008ca19942 0x26f44b984bb1321))))) (q (q (q (q (w 0x267430488e89973 0x32f630089989977 0x26d265fc601133d 0x32ea657c94d195e) (w 0x320c4dd4c9d993a 0x265c2d589949983 0x2efe5df89ac9987 0x3022662c10f1975)) (q (w 0x17e451d4cc78542 0x250a64dcc9b1477 0x265c4b489951562 0x332665f89bc9563) (w 0x91a665c61b193d 0x333e1718ccd8516 0x2352668c60b11c9 0x238446c88e310be))) (q (q (w 0xdde009837699a7 0x334a66ac3ff0be5 0x23ac47288d5175a 0x334e47088d911ba) (w 0x14a080c10101d5 0x335e66780a302de 0x120266cc61b1989 0x17ca66dc1310256)) (q (w 0x168465a4cdd8cd6 0x337e32386451966 0x216c670cad91711 0x23044ca899711f6) (w 0x26bc2b489b499c7 0x339e30089bc99cb 0x33963fc8ce51339 0x2f32674c69b0f51)))) (q (q (q (w 0x186c64d4ceb96fe 0x33be112892c99db 0x402222c4450741 0x17f44cd408b8116) (w 0x17ca080cb3f0c0e 0xa2c3d84b3f8cc2 0x33ce0c189d899e3 0x269a67ac2a50491)) (q (w 0xe8267bc9af0b56 0x33ac5ef4cf986b6 0x33ee56d864c99d7 0x2bb44704cfd96da) (w 0x261c03f899895db 0x33fe4a189971182 0xaf2680c5ab0c99 0x217c4994d03858a))) (q (q (w 0x34164938923125e 0x341e4d8856b136d 0x1ee2402c8051299 0xb8c12640198032) (w 0x23d45fe88ba9a13 0x245c2d0891a97fb 0x2ee65dc88ea9a17 0x216a203c425080d)) (q (w 0x9dc450442595b2 0x1824473485b91f6 0x2adc687c99b1a1b 0x344e30288e49a23) (w 0x325a59fc231167d 0x244398c978016 0x1b41934d15801a 0x346617182489a2f))))))) (q (q (q (q (q (q (w 0x18a63fc21518fd 0x4b4095c12b011e 0x3476147824a9a37 0x347e48780b31125) (w 0x345a690c28d0495 0x82c0e04d1780d6 0x3496556890e9a47 0x922693c12d10f5)) (q (w 0x16ac4d54d298546 0x1b4c4b74d2b9346 0x2afc2ee89a31292 0x2682696c6450f56) (w 0x34ae69585a10b36 0x34ac3228ad91a59 0x34be179892c9a5b 0x34c648c82f91261))) (q (q (w 0x2452699c5ab0959 0xc144824ba5974a 0x8b466e4d35923e 0x17ec5d24cdd8b76) (w 0x34e65bf8be69a6f 0x297269dc30511e5 0x34f64b6898b1a62 0x25cc4d38a611299)) (q (w 0x249c556892a9a7f 0xbf44764d419272 0x180447d4d439212 0x351e0b882469a8b) (w 0x1ec26a4c7a7100d 0xbcc4924d4b856a 0x353e04480349a9b 0x23026a8cd371905)))) (q (q (q (w 0x35344794cef99de 0x24cc17989009a9b 0x259c24889509aa7 0x355e536886c9aab) (w 0x35664788a6111f9 0x23d449382f317f9 0x78c2ea4bfd921e 0x2b2c4524d5b8bba)) (q (w 0x2b2c4514d5d92da 0x1b4c4a04d5f92d6 0xa341234d619312 0x2eae5d589329ac7) (w 0x35042568d251225 0x3506561891a9a4b 0x26ea6b2c1290901 0xbf44844ca39946))) (q (q (w 0x35960978d649acf 0x35a648b82f9125d 0x247c48984911219 0x2ec65d889209ad7) (w 0x2462046c08d0069 0x175a408c8111a82 0x16ac6b44d418ad6 0x248a6b4c6471a62)) (q (w 0x22926b6c90b05f2 0x262c49888c5179a 0x24aa6b7c919135e 0x34ce4c489131a66) (w 0x2eae5ef8bab0c85 0x25ca58cc1831631 0x181c4864d559aaa 0x180448a4d71922a))))) (q (q (q (q (w 0x35d630488e09ae7 0x270c4684d77932a 0x32a6654896e9387 0x338e47d830519c5) (w 0x261a6bcc45d193d 0x35940654d7b8c02 0x35f603f89969acb 0x1eac55f860119fd)) (q (w 0xe9e01d83a699ff 0x23d26bfcc7d133d 0x22ec493896d10a6 0x15c4498485392d6) (w 0x30fc4804d81925a 0x26d42cd89bc987f 0x361630488e29b07 0x361e561859b16a5))) (q (q (w 0x362647f82fd1261 0x190a6c5c6171989 0x2eb43694d8d9a56 0x2ac45d689869b1f) (w 0x36464b48943133e 0x364e49889ff11fd 0x271c13882751169 0x24b44ff88fa84eb)) (q (w 0x240c17e8934938f 0x364c5618c3e9b2b 0x35a43214c3f8c8e 0x34be69789149ad3) (w 0x29fe4798a7f1131 0x250a6c9c28d0491 0x34144984d978c02 0x366615182469a0b)))) (q (q (q (w 0x22c081804d0ff9 0x2c64491408b81d6 0x242c45b894511e2 0x366e6bd899081d7) (w 0x36463008d911329 0x2c4446b860711bd 0x1b4c1c28b009623 0x367668989b49603)) (q (w 0x23044a18d7d130d 0x367e65e89b49afb 0x24b26d0c60b11b9 0x60c4794da38ae2) (w 0x13c41a54da59172 0x255420a893a89e3 0x206e40d8bb09b4f 0x8a26d4c2a30f61))) (q (q (w 0x11ba114c6970dba 0x2f0a36ec4350142 0xe144b94bc38012 0x36544dd4dab929a) (w 0x2fb620a8bec9b2b 0xea41d583d50831 0x24e049817c8753 0xea621c872b0751)) (q (w 0x1eaa05fc0bf0069 0x2e1c2ea44198ed6 0x10d221cc9ab1316 0x16ac48c4dad813e) (w 0xa144464daf922e 0x31ec12f4db18506 0x36d632f863e9b67 0x312202ec1e900b9)))))) (q (q (q (q (q (w 0xbc2804c49843e 0x107c1f4402f8062 0x36e61f584fc9b6f 0xcc25e2c0091789) (w 0x1a0a6ddc07300ea 0x13f2341c9d1082e 0x1a0a2d9c5b30716 0x1a0e02286770e56)) (q (w 0x1cae33581470d41 0x36f6155814b069d 0xa7c33582e3068d 0x2f7c4694dbf8466) (w 0x1cc2744dc191a2 0x5c40e04dc380ee 0x343b94dc5853e 0x1634173863e8ee7))) (q (q (w 0x49e09881269b8f 0x372608281070491 0x2ef26e5c7671855 0x5242794bbd8976) (w 0x373e0a087ce9b9b 0x37464ca8a6112d1 0x24144b98dcf1155 0x125a6e7c9371322)) (q (w 0x10d43d8824b02de 0x2c00687129ba7 0x44e08981429bab 0x50e58c89e11739) (w 0xc6618c831b10e5 0x239218dc29f1a31 0x358a439c933058a 0x5044524d1982e2)))) (q (q (q (w 0x1d943ba4d639316 0x2b1c2c886328ecb 0x7cc1a545918596 0x18044d34dd783da) (w 0x330c4cf4dd9932a 0x251c2d5894e9987 0x2bb657688ea9bb7 0x37764ba85ab12d9)) (q (w 0x2d2a69dcd3b1219 0x56401b4ddf95b2 0x584048824a9bc3 0x37560048dd49bc7) (w 0x37960f681ef0499 0x27626f3cd4f0f61 0x28cc0bb82f1084a 0xb3c27e4de993d6))) (q (q (w 0x37ae0d083f0859f 0x37b669585991361 0x37be4cc85a1133d 0x269a6f8c60511c1) (w 0x181c4924df38c0a 0x15a46294df5925a 0x37de303899498a7 0x2f62589c6091625)) (q (w 0x31c04a4df996fe 0x37f630587869bf7 0x15a44714dff8012 0x18244724e0191be) (w 0x182c4a84e039332 0x381e29388c09c0b 0x38261f383e10bed 0x2252705c60711f5))))) (q (q (q (q (w 0x2a52135c26904d6 0xa4430a4a9584de 0x293e5278a949c1b 0x249447988991796) (w 0x2264137895512a2 0x2f2e6a688f3124a 0x9ae135826f111d 0x28926a6c6570c29)) (q (w 0x148c45b4e0f93f6 0x14844634e119292 0x722708ce110a4e 0x27845c44e138686) (w 0x2d465a8895093c3 0x236235dc6bb01d1 0xfe411b4e059c0a 0x181c4cf4e158bee))) (q (q (w 0x38667068b109c2f 0x228270dc60712d1 0x181c4c34e1d8c0e 0x388630389149c3f) (w 0x23ca711c3dd0b25 0x25444928899152a 0x357e6af88fc9c4b 0x2d2a713c227065d)) (q (w 0x61c27f4e298976 0xcca2d2c5a51c57 0x19c2716c07300ea 0x19dc33989d10b4a) (w 0x11e0fb80468b4b 0x11120fbc3d30779 0xa2c51e43bd8802 0x11161898a348803)))) (q (q (q (w 0x9aa51ac6611b8d 0xadc40d426b8652 0x2cfe2c68b3e9037 0x37126e3c4fb1bd9) (w 0xadc3e94dc5845e 0x2a363358a8c8fa7 0x2eea114c0750451 0x19046924bbb8716)) (q (w 0x30fe3208c3e9a4b 0x1a0a5d1cbeb1745 0xb74103468394da 0xb762e68dc6840f) (w 0x33ca6e3c5c313c5 0x146c3694cf38a46 0x37ee0078dfa9bdb 0x29ca66fc64119bd))) (q (q (w 0x16644ad4a73883e 0x38c600587869c5f 0x24006800b0e79 0x240068e308e7b) (w 0x22b456589069c63 0x38d66b9891e9c67 0x17d62fa8ac50bdd 0x1b4a71bcad316d9)) (q (w 0x2b4c54a4e398a42 0x228447d8e3b9596 0x2d661538b589c7b 0x2ede3d487cd176d) (w 0x9bc54a86e50f9d 0x351448246e58282 0x38fe300892c8f9f 0x325a720c9fb100d)))))))) (q (q (q (q (q (q (q (w 0x139a64bc009001a 0x4f42724e438272 0x274408a84e6827b 0xcca08ac1fd0ba2) (w 0x13f2199c5d715fe 0x2fec2ee43898712 0x195458a45d1882a 0x391670d895095ff)) (q (w 0x37be4cf8def1559 0xd341a38107029d 0x139c3588b4a9c8f 0x23fc2b489009c93) (w 0x9a412a4e4b91f6 0x393e30488ce9c9b 0x2312212c425155d 0x26ac4a388a5079a))) (q (q (w 0x382c4794e519316 0x358c5c384e69ca7 0x14e44a24b879316 0x358e70889a31186) (w 0x22ca708c8471465 0x255272ac90b0f76 0x38444f54da19b42 0x395e17f840c9c23)) (q (w 0x24c270fce1f12a9 0x2df46b34b87970e 0x17940e34d6784aa 0x1fc63f889048bcb) (w 0x30c204bc09701ad 0x18044504e598cb2 0x238e2b888e29cb7 0x191a72ece3f126d)))) (q (q (q (w 0x8340a64e5f987a 0x202a730c5f70bda 0x199c5a34e6395b6 0x21c43464b47855a) (w 0x1a32732c7e31052 0x1fae3f5883110f2 0x20c611683131c8d 0x238243ccce31229)) (q (w 0x4141a74ce39be6 0x37ce30e8c9e820b 0x1cc2723c601123d 0x30e46ea4e678ece) (w 0x362417e8da29cd3 0x381c4ca4d899046 0x36166c289969b47 0x29265248da31285))) (q (q (w 0x2b1a1e2c3c507d1 0x396c4554da38a46 0x376e6ed89449c0f 0x143a735c6071ba9) (w 0x143a736c3a1006e 0x142a201c50d0806 0x39b21fdc3ff07f6 0x279e2a283a113ce)) (q (w 0x71a5dec9ef1779 0x12ec5de43b18762 0x23743048986977b 0x2ece5d989929cdb) (w 0x251a737c59b12b5 0x24f44a08949072e 0x39ce32e8a2e9ce3 0x143a0c5c39b0315))))) (q (q (q (q (w 0x191273ac0370072 0x267a20cc55b0832 0x166c4a34e779752 0x29fc4a84e799292) (w 0x39be737895c94ff 0x25a447d8b6d1141 0x834104850c9cf7 0x39fe3338a029cfb)) (q (w 0xec2740ce6b1c61 0xf3445543b1854e 0x24dc465894d1322 0x3a1672889309d07) (w 0x1ec224dc5b70935 0x14e44594c7198e2 0x2342743c90b1236 0x21bc59e4e898c0a))) (q (q (w 0x307a745c1990536 0x14f424d45bf8b7e 0x2cc02f8b9c8937 0x17e1c2818304e6) (w 0x17c4774c1f9156 0x22544938923116a 0x1b944b44e8d925e 0x261c45088fb122a)) (q (w 0x1852748c6011d1f 0x2b9c2734e938a9e 0x220e52788829d2b 0x22822c4c5210b11) (w 0x18244a14a4f8c12 0x66411c4e9791aa 0x3a6632a8b348473 0x30aa74dc3a10a15)))) (q (q (q (w 0x3a4471f4e9d8eca 0x3a7e1af850a9d23 0x3a42750c1411141 0x273449a4ea38122) (w 0x266c2b889b89d4b 0x62c0064ea7935a 0x37542fd8bc29d53 0x3aae295899a9787)) (q (w 0x1752756c5351285 0x1d9620a855b0eca 0x250a757c13917f5 0x326a28cc5190a4a) (w 0x37b448a45258c32 0x37b44c34eb1921e 0x3ac44854eb392ce 0x23ec6978e7a9d63))) (q (q (w 0xe4e1c983609a5f 0xf561ec83d509c1 0x7de1b7872503ed 0x24b21b7c1370819) (w 0x20344d343d99d1e 0x237a392c9af136a 0x2a044844d2f9a5e 0x231a540c9131126)) (q (w 0x6641ca45318a62 0x24ec5708958872b 0x2572570c95112ba 0x3abc2734e7b9b4e) (w 0x3a3e20a83811546 0x24b2637c29118dd 0x22c2757c8d30c12 0x258275ac88d1c76)))))) (q (q (q (q (q (w 0x25125e5c90d1796 0x16fa75bc519191a 0xb1c33b45bf8a8a 0x104620885d09d73) (w 0x3072138c2711389 0x14a475644bd897a 0x23e4179892a8a53 0x3aac4a549c59226)) (q (w 0x14bc4a445298a52 0x14be29489b31332 0x14de29b86911191 0x14dc4d985311331) (w 0x1a460a088968a63 0x30762b782210bad 0x21a5bac59f16e9 0x15bc2eb4eab816a))) (q (q (w 0x7a40eb42238446 0x7a636c8d0283af 0x23cc5a880251c49 0x1c22012c951121a) (w 0xa1c44a4ead8a8a 0x2c3a14ebb916a 0x22a23a1c00d0012 0x17ec4cc4ebd84de)) (q (w 0xf561ea87109d7f 0x1c92388c5fb132d 0x188448841f783ee 0x12e41c3843a8e4b) (w 0x1b2c366867500b6 0x2fbc3d9418d831a 0xe1e0488b1d01a2 0x261441b84890e5d)))) (q (q (q (w 0xf6a25cc4df086e 0x21ba17ac21905ea 0x402365cb3d0332 0x71a5f7c46b08c6) (w 0x14a0cbc1970456 0x188426d422b9b8a 0x18044bc44d789ae 0x714117817489b7)) (q (w 0x187448d422f838e 0x287e0538a1e9b8b 0x1852760c5451d15 0x12144b04ec38a8a) (w 0x123624689831322 0x255c4bc8485130d 0xe345e08eaa9d8b 0x1a3c20687170cf2))) (q (q (w 0x7741ab84770cee 0x121c4f4880d02aa 0x10541f587cd0916 0x1407b868e83bb) (w 0x18f417d817f0432 0x1625e80b70cf2 0x299207bc48b0279 0x4f621584651802)) (q (w 0xbee009815916f1 0x2ad21c6ce3b120d 0x2cc3d943eb8af2 0x1a046988c0c881b) (w 0x2ad630488d2901b 0x3932600cd4700a5 0x237449588f905fa 0x23bc5ec88ec9c9b))))) (q (q (q (q (w 0x39346b388cf1122 0x2cdc6a186449acf 0x23e425a88f6966f 0x41c09081509c9b) (w 0x1141f98d5a820f 0x48638787150d2e 0x14342f88e7d033d 0xfce2198d1a82a3)) (q (w 0x94a2f8ce7d14d5 0x2b3c493470f9036 0x7c238ac89b12ce 0x29dc6e74a6b8b72) (w 0x373e4828b1b1972 0x3aae47b82fd1251 0x1ea4374870f1c15 0x1c3e710881b0c9a))) (q (q (w 0x23cc4a8888b1131 0x2482387c70f124a 0x241c4ba88ad1c76 0x13cc257870f1272) (w 0x187450a84a5028a 0x11a44fb85e1193e 0x99c22e8e0d08aa 0x165c29e86650c2a)) (q (w 0x43431f41458b6e 0x129612180a5814a 0xc2f0c4211cc1 0x1296252824d05d6) (w 0x1c3e4bc860712a5 0x25e44c1857112f9 0x204e40989bc9c17 0x350a411c8231209)))) (q (q (q (w 0x327a40dcbb11036 0x84c0bb8145094a 0x3c285850f0b72 0x1174384846913ee) (w 0x306429e86650c2a 0x14f433287091c1a 0xfdc0368a6a828b 0x119c60c82138742)) (q (w 0x383438489f708aa 0x514214853d0cca 0x1c2422a89f70426 0x51629e866508ce) (w 0x8442f884ed0ca1 0x14f42db850d033e 0xdb41d342118cca 0x22c447888910a66))) (q (q (w 0x1c7c377825311f6 0x17c21d3c7350e72 0x5dc0cf83a70812 0x1ea432685970a1a) (w 0xde42628b650f9a 0x1d7c45643a79832 0x1c3c70d83a7120e 0x187430d881b004a)) (q (w 0x30641bc82111af2 0x117413381450026 0x3834384861508ce 0x27dc332846908aa) (w 0x51623680258a7a 0xaa4108ca89193d 0x387444c4145828a 0x1f4c2428aee874f))))))) (q (q (q (q (q (q (w 0x50471d890711ee 0x1cba1fbce3b11e6 0x23b44848911090a 0x37d2214c90f121a) (w 0x20dc2148e4507ee 0x38ec48943f7874e 0x259c214c92b11f2 0x186c41b83a707ee)) (q (w 0x27dc0a2846b193e 0x5166f980250a7a 0xfde25a8aef189d 0x50430388fb133e) (w 0x13b63038978894b 0xfdc4a944a5894a 0x50425288f312c6 0x27dc6fa8e1f074e))) (q (q (w 0x186c29e8459004a 0x387a1d3c145193e 0x185c24643f7804a 0xee461144a58c42) (w 0x1eac20c89f903ce 0x38c41e384870222 0x258c486895312b6 0x218440c88f31172)) (q (w 0x165c30389250faa 0x2b1407885f103e2 0x3c640d8567142a 0x258c4868c6112a5) (w 0x17c649288f31132 0xeb24fcc71d1735 0x22f449f8be70a66 0x261444e89291222)))) (q (q (q (w 0x398420485f1090a 0x3c431f82c305d6 0x3b141338457073e 0x2a2432c861d0c32) (w 0x51464f84590c36 0x14f44fb83f7094a 0x2d22078c483004a 0x1fb401d8a450282)) (q (w 0x259444e8929117a 0x1ff20a2cb0f130a 0x162c051843506ee 0x196431f858d142a) (w 0x39841ef8434875b 0xbac12186390006 0x2a2432c8461075a 0x5321fbc53d13ee))) (q (q (w 0x39841ef8e151cfa 0x3c4241843487bf 0x1446f28e14894b 0xd6c60c43df87be) (w 0x12941ef89d70026 0x14f44fb86150486 0xf7e0788461004a 0x24144de826f1b9d)) (q (w 0x512252c8ab126e 0x22744948eab04de 0x24820a2c98511ee 0x3a422f8c8ad0dca) (w 0x183c0a286e58c52 0x20da3f6c44f08ca 0x366c24487ed0dca 0x92c04884a50dcb))))) (q (q (q (q (w 0x119422783df0c26 0x9424180f107ee 0x2de2252c53d13ee 0x1ec454387ed8026) (w 0x184c252824503e6 0x1184227853d07be 0x2c7c60c43df81e2 0x2a1c0ac81ed03ea)) (q (w 0x113c37244a596f2 0x2ef44b9461388ca 0x184c49b8905137a 0x2440a885971b36) (w 0x1440fa8435046e 0x5cc1bc835b0736 0xfdc25280131832 0x14f44fb80250906))) (q (q (w 0x546078844f08c2 0xec0598a451691 0x253458d814104de 0x24144de8cb912e6) (w 0x22ac4658991126e 0x2dc0428086894b 0x1a3c3548679013a 0x225c0bd8c4917ca)) (q (w 0x29b42e3888d1006 0x1f3457586870032 0x1eb43d786b30dd2 0xbf450684bb0f52) (w 0x2ac1a98718810f 0x5ec1d58b9b15fa 0x1acc374871d01aa 0x316204ec03b0282)))) (q (q (q (w 0x1194215823b010e 0x124c24a8461089e 0x33ac31488ec8c27 0x22c444888f70976) (w 0x11943ff861311ea 0x2df2309c489089e 0x202c48487a90dd2 0x9cc05984bb0c52)) (q (w 0x23bc45a89271252 0x113c2328613112a 0xe1c12646138912 0x35435789d5152a) (w 0x4f43ff81410076 0x233453288ad129e 0x10ac3098939120e 0x12946cd846108ca))) (q (q (w 0x113c23083df02a2 0x120c07883f708ca 0x4f629e89f7004a 0x103401d80b317e1) (w 0x260c4a689730282 0x232c4c88937120a 0x122426d41519156 0xc0a1efc621070f)) (q (w 0x244a309cb2f06f2 0x1ce43778a950c46 0x23e444f89670c26 0x113c0a883df1256) (w 0x3a6423082670552 0x3c41fb813d0c42 0x120c012853d13ee 0xde42f2851081e3)))))) (q (q (q (q (q (w 0x1f3412c882b02ee 0x2cc51287a90dd2 0x24e449389090976 0x2b6c54a413d912a) (w 0xfde62f83df941a 0x381c1fb87e5121d 0x1796441892087ef 0xfdc4de8975115a)) (q (w 0x27dc230803d027a 0x2c541538a8915fe 0x32e471d413d8a7a 0x35ac24888ab126e) (w 0x366c09e8d551796 0x3c457f82a71512 0x4f629e89f7004a 0xfde4de8cb91115))) (q (q (w 0x1f94248c6291309 0x2592309c3f70912 0x1aa64b984890c52 0x22ac24486291139) (w 0x122431489288dcb 0x1aa43728613126e 0xa9c5448d9b027a 0x27dc01280f115fe)) (q (w 0xa9c54487cf0a7a 0x119464f413d81e2 0x3c41538a89027a 0x184e2278c9e827b) (w 0x3c41538a89027a 0x1ec40448c70827b 0x4f414882108113 0x1aa629e8e8a8423)))) (q (q (q (w 0xe6c28546e5827a 0x9842dc819b006e 0x113c23280cb1c22 0x84437287b70a7a) (w 0x259238cc13d0522 0x1ff64b389730912 0x2cb240fc81f1379 0x24a445e8a458502)) (q (w 0x291444f4a6b913a 0x24da536c92b117e 0x122445588cb148a 0x2d52522ca6b14da) (w 0x190c2218ac58b2e 0x29143578a070eb2 0x66c05387b10122 0x291614883f11466))) (q (q (w 0x1740ea81eb048d 0x16d42c1835f0aca 0x1ec4051862b1732 0x21bc18e819b006e) (w 0x20dc3fe881f148a 0x2a2474c802513ee 0x14f4227846108ca 0x84437287b70e32)) (q (w 0x28ca02ec13d0522 0x25320eacd6519b6 0x232c4c889371556 0x2f3448a41eb9156) (w 0x261c49688a11182 0x1a1c6b781eb13ca 0x1e9c3d786b30ece 0xda18ecd250f52))))) (q (q (q (q (w 0x1434285819b06be 0x3324227831c806f 0xc741e58af4863b 0x7541da80370b2e) (w 0x1ac02e86290c4a 0x113c37287b70e32 0x2a24108846508c2 0x120c09e82911d32)) (q (w 0xde012853d13ee 0x374c04886290639 0x165c230835d076a 0x241c2f8897480bb) (w 0x16d402e413d9272 0x2a2474c802513ee 0x3a6a02ec4650a7a 0x14f402e8e9f07f6))) (q (q (w 0x374a02ec44f08c2 0x1a40cf81d50862 0x12020cfc7b7089e 0x374c21886290116) (w 0xe6c0cf84d70f6e 0x4c285850d06b6 0x10c4240408b889e 0x1ac12586290206)) (q (w 0x37841de83a1048e 0x1184045850d0a16 0x1292045c7b7089e 0xbec12586291d46) (w 0x1edc73a8b790336 0x7aa081c461089e 0x19143d486b30c02 0x206c1ec8d9b027a)))) (q (q (q (w 0x244218862903aa 0x1edc22784610f62 0x24dc1fb8904827b 0x4c09e800c833f) (w 0x165c2dc85bb0206 0x944fb805d0116 0x119429e8a891d32 0x227c54a891280bb)) (q (w 0x2242045c92b11f2 0x139450681038282 0x190a09ec74b0f52 0x21c44841d5950a) (w 0x13841e880f30282 0x2bac23c847b09ca 0x7543d387ad0db6 0x4f43e6843b06f2))) (q (q (w 0x20dc72e87ff02a2 0x1c543588c4e810f 0x514043892711ea 0x21e6cd88370856) (w 0x26f44ba84b91159 0x21c4c98939120e 0x1a6c6f180d6810f 0x1394079c74b0d66)) (q (w 0x253c14081410076 0x4f64668a69115a 0x1ec43e1809114d5 0xfc4519819b014e) (w 0x1f34503864705e2 0x7563a587470d66 0x75427281411c0d 0x1740438837027a)))))))))) (q (q (q (q (q (q (w 0x2a242328461089e 0x27dc01280371d32 0x3974307853d0476 0x4f629e89f71512) (w 0xec0a0853301e5 0x6c49e87150502 0x4f44b489271176 0x113c02e8087106e)) (q (w 0x3a64544846508c2 0x8ec4fb8025006e 0x946cd860f0a7a 0x27fa02ec6a91512) (w 0x249c47a87150d62 0x18044e3408792ea 0x14f44fb8747140e 0x3974627810281e7))) (q (q (w 0x40c3148eaa8207 0x23ea081c80b14ba 0x180421f88a10166 0x1ea40eac7cd027b) (w 0x21c07984e50206 0x2a24232844f00ba 0x27dc01280371d32 0x67c45540f38a7a)) (q (w 0x40c0798cbe8207 0xdc01289f7010e 0x119429e8a891d32 0x1792043c05d089e) (w 0x24e448388ad0922 0x32e42388c590976 0x944fb8087106e 0x14f42278a891d32)))) (q (q (q (w 0x946cd805d08ca 0xb2475c405d9512 0x3ce0e882ba810f 0x176544805d193d) (w 0x67e40986211c15 0x7ae11b80510299 0x363a108c4c514ad 0xc762d082fb8a42)) (q (w 0x18421aecb850f59 0x188447b435f84e2 0xe8625d84b1120e 0xef643486211111) (w 0xe9a1e5c6011305 0xe9e02e80370522 0xfc450b819b0111 0x1bcc1df43d18546))) (q (q (w 0xd941f683910e2e 0x2e6c1d5847906d2 0x1d1c38e86db140e 0xec56e874b0e92) (w 0x22844608415096a 0x10dc3038943133e 0x3ab42e68a5b09f6 0xd96242845908ae)) (q (w 0x7c21b4c56f17d1 0x33020f5c5f503d6 0x7c637f8a070c8e 0x1e42081c10312e5) (w 0x1721c8c385175a 0x2f944e943bf854e 0xf6638e87cd179e 0x30e21fbc5171ba9))))) (q (q (q (q (w 0x37fa1fdcd1500de 0x39a2248c00b001a 0x129643d87a113d6 0x2d7c393853d1831) (w 0x129460980390976 0x342278789178a 0x119439b80090016 0x1dca25cc4610e7a)) (q (w 0x124425c84d788ba 0x152450944b98e8a 0x2f1c0378c988acb 0x2401085650972) (w 0x1be3d0800d0016 0x12e603786170c25 0x1cdc62884690ee5 0x301c3b080b30d4a))) (q (q (w 0x12e43c483850a02 0x21ac28a85470e7a 0x126c39381830c42 0x2f142528c1300de) (w 0x2c00480210aca 0x124225cc7a1001a 0x2f1402f873708ca 0x2c00480210aca)) (q (w 0x126c39387a1001a 0x27dc5e384a51826 0x37f2010c06f0972 0x24010873d08c2) (w 0x27dc5e3800b001a 0x185c64e40218972 0x27dc0108789089e 0x1df2010c06f0972)))) (q (q (q (w 0x24037cc970c2e 0x3a02248c00d0016 0x1f9426b449b88ca 0x843c284a51826) (w 0x1cdc24887451d02 0x3a0422787890936 0x1246258872e8043 0x24005844f0fc1)) (q (w 0x1cda24dcdd5001a 0x24735878708ca 0x2f3a252c00b001a 0x45225ccc350e36) (w 0x104c2ee85d50cee 0x1de432580f91ab6 0x1c7c38e8a070e9a 0x12ec29584150e36))) (q (q (w 0x139c10d8bda822b 0x2bac6ad85dd01f2 0x2ab43d587ad157e 0x12e408a8b9b06d6) (w 0x5c01484bb0ea2 0x105424d87890066 0x8400a87130a56 0xec0058009001a)) (q (w 0x29c43c14115894a 0x1f34304840d178e 0x2c004800d10f6 0x1884435849b0f12) (w 0x2dd409b8a8286d7 0x139c5c585d506d2 0x1cfc3a5877917aa 0x1e14311870b06d6)))))) (q (q (q (w 0x1d0c2588569079a 0x1d14310884f10d6 0xa43d084a5022a 0x126c3c48033002e) (w 0xe4389852b082a 0x240068021002a 0x279c38640298016 0x341d2849b0052)) (q (w 0x1d0a014c00b0012 0x1cd44ef885f0c3e 0x1e24310886b18a2 0x5401487270936) (w 0x2c004800d0042 0x1d142d08d8e8073 0xa439385210072 0x240068021002a))) (q (q (w 0xa624d87890016 0x6243c189eb0fb5 0x1ea43e6843f09fe 0x21ec3d086431776) (w 0x240068033002e 0x1e241c484bb0016 0x190c3d48ad70936 0x126c3c487450976)) (w 0x2f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11990680904179520684036),(1,139101912670389),(2,9442667522048737696416412012982168735860280940008339034940349413943459844),(3,1072084487135500449676905406486),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,5152348595733188295779776256073825),(12,153941828894725),(13,136903492550680),(14,2048711556803578913924463196241926),(15,1603340847951945733),(16,1121528812192252062),(17,1540284404982276166),(18,1121528813870391477),(19,11806208974138999431207),(20,9187406385898710638665),(21,12101964894408327045127),(23,196819561537543),(26,106663500767378),(27,1121528813870030941),(30,13423018121),(34,15089778950057228369924),(35,15906611389),(36,855785096552456355),(37,2515206976177037316018260806860804),(41,13691617436),(45,14942214005766452543494),(46,1121528813870055605),(47,3800421132487614603289),(48,959366237774971033),(49,106663500832914),(50,106664373272722),(51,113812473921682),(55,77076621932784974317207698),(60,12987079838375816536096),(61,864779649745617045),(62,96718677764131257345040425),(63,911162256478263255050549272617),(66,1540282755445907475),(67,118779765975004035110010884),(68,64079857656638373778096279),(69,767590531287221683572158758999),(70,106663500800151),(73,140209296483155817754774280879816640167940),(74,8486331036854419472534),(75,84627943571747291191779336),(76,10182836931263069331474),(77,10182981059645553156114),(78,21142057230348458023376100469084763062833358928173525838643204),(82,633901773380023395319857455250),(87,11437553313642614874137),(93,10256632915856673923090),(94,10256777044239291965461),(95,873798943896707223),(96,968378385838825625),(98,968380583385489559),(101,963857191877664914),(117,767592344971126034494074978376),(120,75264524642085775758131293),(121,11585037197538614534191),(123,12986944728738532925465),(124,12987016787982039982109),(125,12986944728736788094997),(127,123156108107928),(128,2031828),(129,628949710548714122194229330044),(130,77378373745326615895974037),(131,1008911882332151963),(132,1008927823371681944),(135,1474685),(137,193137990638882245914814242822),(141,197368176230422),(142,1927017100693637863179502787624964),(143,1085498367583641769),(144,33618161683530439779935596736722432317171003604996),(147,9445737374571684036767),(149,7158196977199247179924),(158,12618392685120787824727),(161,31132533394999174846930985),(162,2832491401998513713231241098430275115853529178),(166,864788446912544936),(167,1008894837821505688),(168,343041848662283141201776556270332375171128),(169,49187399129987718734583328971937882120),(171,1950081730946039843),(173,569516497928940579173858312344),(185,94569275629730),(186,98967590576290),(189,11437553318590417281059),(190,2089281327771039405301756061679620),(197,1040451924338966723),(198,31240734967997189591252155164250556077986669445124),(199,38387564160299237716172841),(203,70126220802706440843501704),(207,1135035757414424666),(208,1035923583082487970),(217,732891938021772498227228344345),(234,15532978248766896980055),(235,1053937981793280162),(236,1053946229137195179),(238,95221848736342230961849946060913757338190017903211029885621394596823367204868),(242,11806407135271382786080),(243,128452316392185424108691497),(244,15384877325538365448218),(245,42540184515161372647941853069813596328),(248,1445795135006425150),(251,4036777925441485621473765523532130150613844037),(256,569517101801482508089267773586),(258,130870278536229392593797158),(259,869297544702107805),(264,4685981958111075426377),(265,42540184500305789576100482492153725096),(273,111225344864161332294328365),(275,11216124826914795126824),(276,277322145214811609954594832390),(277,61662338058802992224895112),(279,574462515688425413388788842632),(282,1080961229026295973),(283,1008921229322191048),(284,4868352778877179779426981237825672),(287,1677910021),(300,11437553315291882373142),(309,810731500172943415),(312,819747499278868537),(314,864791195288543289),(316,1080967826297438376),(317,96717644530288698296016921),(330,5192851514010108884824865518108828),(334,1153058409375260825),(359,33249297426084380874948616),(361,96718677547953526690521113),(362,38386973864500974376697878),(366,1144042955796766823),(369,112163139592373),(378,96717644530287048156061721),(381,38387564232377725025443913),(384,118477608298068373619736582),(385,1148554810352263366),(387,1720444884227678255),(388,118479416146543790858043398),(389,14093884491595489140783),(390,117572721930475793989894150),(391,1582186424452580546205703156662278),(396,9408974497960619925628),(397,918840439003750548),(398,4685981958111478079561),(399,1148520721666203814),(409,2292184664666115886695801392857120),(410,869299743591006356),(414,9334921801040624099485),(428,1896056129751384131),(430,1724931989905834064),(431,13872771290928862003265),(434,42540448213720598420326795621979349077),(436,111225344850648882533998633),(439,18777313034753681551416683047986184196),(440,11953940565911115702338),(443,112163609419939),(451,119855156830301),(452,13208364209916567281731),(454,628928550730768538049102438425),(455,12027736546106405347394),(456,38387564200851428122222665),(457,1040442578087477443),(458,77077581330128137985908905),(459,14093884491596361900119),(463,1085495069049020623),(464,819708464871432246),(465,1035945575865450695),(467,9372067518258322505909),(468,3657474676341314025310057904127293701553717254),(470,626472924402994982322519376053),(472,616564264678144458866598158502),(478,8456454161),(479,1121528813870031017),(481,8781650092016235233475),(482,71334740911058234872725699),(483,1720444884026351671),(485,138553095659610),(486,279804977834532940315026071577),(488,5050891983687605519822213774377112),(490,479134189942255157676428587317898684530692),(491,1585320401457225760),(492,315039101772307539449141676202604738745620794045415428),(493,96717644530288697490612249),(495,38386973832963681618944025),(501,117269973957727574904930308),(504,1121500773102297254),(505,7859200291192307990687),(506,210015244378174),(507,7600842271572500488295),(508,9445818463007429746864),(509,510089936209054910631508066405),(510,122609439637699),(512,1139516820879220884),(513,127558852665510),(515,4868367632043137927903439725592774),(518,12618009845614806229017),(519,12987070831177568460873),(520,275380615581339697792283261488201052227716684684771332),(521,111225344864159682825822285),(523,12396716465226540220488),(524,4685968450062046019646),(530,4685954937063872184382),(531,1080987069898670280),(532,554655172902200368690195259417),(540,7464521016093097188125774514569320),(546,106115154436265),(548,122060219670551),(582,1135030266031145053),(583,12986944728738130665545),(584,29319845736439719253172249),(587,121510733455532),(590,123709890928812),(592,8302025742198999892116),(598,1720444884026400827),(606,1540284404713578527),(614,1540300897388191817),(615,1540300897387798553),(618,1144037465621479638),(620,14093884491596361850967),(621,14630756442),(630,14630469717),(632,633893310345870262656795377840),(635,12987079853770187432016),(641,13208440772759499882534),(652,109959283810407),(658,2031851),(660,136352864542825),(663,136355549610089),(664,136355549347945),(667,136350717059177),(702,111225787599531549472956457),(706,77380144799411771899748512),(707,139104127639708),(708,34156213174254881401921609),(711,138554573168874),(712,2535581008154782303482700324364329),(714,14462751801482010001480),(722,267897727131297790417200844082690896016707963490189316),(729,13208440771110232580175),(735,1121525515335098537),(738,1144046262788374758),(739,11437553330685716389913),(744,275380615581335613240420343180608564062020228350001156),(752,5192893616968946841758949233229992),(774,14757953771298844475444),(798,14610172612439680614406),(804,14093884489946221781051),(824,14351864145614343290884),(825,14315015698961427202052),(826,14499438098204019703812),(827,14499483139698522718212),(828,14647012050793696116740),(829,14794586003383372529668),(830,14794631044877875544068),(831,869297544769216676),(832,4685954937063872380966),(833,32154284995056160291867726638441184718714346455044),(834,106691873031597623897301040),(835,3547457),(836,1544788004811014176),(837,11806208973589176557600),(838,1582216129875072045039775274549252),(839,14610163604140780027908),(840,7379382229958327279649),(841,14942204997467551956996),(842,1932058535269662739),(843,14351918195407746891782),(844,1080969476504428716),(846,125731753507048062728749078),(847,15053101676478197301300),(848,77380144655277889508679840),(849,14499699354266910752820),(850,3514711),(853,3186967),(854,3252503),(856,3137889),(857,3449113),(859,3514649),(860,3547417),(861,14351972229807048187922),(862,11437553318590484504614),(865,3137883),(866,3137851),(867,99135754459968184181399577),(868,3383643),(869,1044962119492493481),(872,3449129),(873,13208364209916567281737),(875,3547433),(876,3416379),(877,3416411),(878,614085967448978315447620894901),(881,38387564200849228897681481),(884,3449143),(887,3547447),(889,3219787),(890,3285317),(893,89464679944441726964629529),(894,9187518980837935972488),(896,1139547610493231288),(900,1153058409375244457),(903,14631469146),(904,15704465514),(905,106663500726372),(906,871577495398877371008102924374),(910,3449161),(911,3481929),(912,12987016787982039982112),(914,140200215527482),(915,1035941175671111782),(917,72846082535912671397879967),(918,3416405),(921,210562785665046),(925,117658147291287),(926,927851486079336520),(930,1144027566728003710),(935,11437553315291949621286),(938,196271349153854),(939,3449189),(940,3383639),(942,1148524020133961894),(943,3210048754887996923929),(946,279807698323514006692013097033),(947,3416427),(949,3481963),(953,1008919577906888800),(957,3023201),(967,194071923327032),(972,4686017992406457630776),(973,96717644530287597978984473),(975,3416445),(977,3137905),(978,103915124465826),(984,828761848514101396),(985,1540284404982276118),(986,1720444882751512638),(987,959367887847751827),(989,911158025127196119508502192169),(990,8053252101),(991,1121498018752151576),(993,1540300897656692758),(995,101167350997015),(997,77378373754333815150731415),(998,3449175),(999,16912924726),(1001,115459130960050401290231867),(1003,12987079838376689066064),(1006,1720444884026613847),(1010,4685909891719199383577),(1011,569483248557709473859642834972),(1012,968378385838825619),(1013,579387977797812130688010534940),(1014,8560329699376321839267),(1016,138550680387638),(1018,1008926171687845981),(1020,131957099831405),(1023,819747501359243321),(1024,1004420374849577106),(1026,54503459588680597092338193156606328902),(1027,1720444882952609847),(1029,14094177265709348806750),(1030,4746559272449313045757337442959398),(1032,115461271264297046370148446),(1033,1144052859521712237),(1035,7464521016093318549077749914148888),(1037,1144019870952112191),(1041,1135035761172521014),(1043,819747501359702073),(1045,12617996332615760011289),(1046,4169446102449645084745),(1047,959372835851509917),(1048,5192893613340730352217631873024152),(1049,1139547060199948383),(1051,1144037465285902431),(1053,981902375034560607),(1055,8043744285420178628660),(1057,1541621599501957116888347532460036),(1059,113262516822174),(1061,9150409311109021220904),(1065,4746653364357177872984575394488406),(1067,132506654728361),(1069,819738703186133049),(1073,36573843403010711197589529),(1075,38387859366772105294831689),(1079,8560329686730864517286),(1081,8855301945472603103291),(1082,855784546662473897),(1083,8560118005452406923303),(1084,579425458483194352749970784356),(1087,1080973868778971237),(1089,37782510923156367031590937),(1091,1080966173539803194),(1093,4685896380920317272089),(1137,8633886943155789275188),(1247,1736825),(1248,136355549855849),(1249,12483723322),(1250,8265006138417130242111),(1251,14094177263506634342494),(1252,12214804534),(1253,100063678832697),(1254,12885893184),(1255,15033376864),(1256,14462598659850004201478),(1257,1582191371073917402547305542893572),(1258,3383607),(1259,130305551278274),(1260,13208377722364784074790),(1261,11437445230550160171049),(1262,11437373172956122243097),(1263,3481959),(1264,93998668429974482205466665),(1265,1071984270166646959),(1268,13355951676603929239594),(1269,1121496924677259414),(1270,572019280922140745),(1271,210562785665094),(1272,1540287703517159503),(1273,572010484829044798),(1274,4685936918815998287934),(1275,1121528813937238197),(1276,127243279797535159152353305),(1277,3137879),(1278,3514697),(1279,1720444882952658999),(1280,2695465),(1281,1153058409375342775),(1282,1139547610493231287),(1283,3383679),(1284,3137913),(1285,562164749229097569010686127702842412154884),(1286,14093884482798926438455),(1287,227055460081734),(1288,139101912703165),(1290,139104396091548),(1291,869299193969549462),(1292,1720444883154198590),(1293,1153058409375342773),(1294,1148554809747972277),(1295,1040432681274646551),(1296,1148554807130644630),(1297,1153058409375244441),(1298,14093884482798926389303),(1299,130857387474983),(1300,127558852591655),(1301,227057674862686),(1302,1153058409375342761),(1303,1153058409308233897),(1304,3481897),(1305,1121500773102297238),(1306,1139543211641413805),(1307,1071984270166646953),(1308,76473450290568017609162921),(1309,2064505),(1310,1139516820946329748),(1311,1008926177660534879),(1312,77380144655278989221634208),(1313,77380587377136758183862432),(1315,932357836096700611),(1316,126457260343401),(1317,13909137799641668452384),(1318,3449209),(1319,10200981528),(1320,4685896368825085386790),(1321,1067481769648562348),(1322,1121496924677128231),(1323,4685981958111276752969),(1324,70126220762172394527023240),(1325,131954818482281),(1326,1720444883154165822),(1327,869297544769233046),(1328,1540287703718486089),(1329,13208440776058035019814),(1330,1144051203006185556),(1331,84627500849882925092773908),(1334,5679629346613442856212455095451668),(1335,136895909331030),(1336,1148524020133961878),(1337,77380587593332631518388400),(1338,4685941425714630352969),(1339,154489907298366),(1340,7822248249101095469202),(1341,70126220762173494508462216),(1342,57491281268285738268900803298793144324),(1343,767587509710524379051856429094),(1344,6490925728341436600904028160196656),(1347,94569275646117),(1349,122607896027295),(1350,76473450493255292561400001),(1351,120960574455877),(1352,117107921231941),(1353,8818593132952688189590),(1354,11437373174605591011353),(1355,99135754586078319932366856),(1356,77379554481075716529324191),(1357,1693419987324444697),(1358,77378373745326066475860128),(1359,13208440772759567261734),(1360,77380144655277889710039200),(1361,111225344855152483302449200),(1362,111225344864161882050404425),(1363,1121499673590669476),(1364,77380144848943669944123561),(1366,1720444884026662999),(1367,13208440772759567261766),(1368,886435798775245886820830740580),(1369,14093884482799194873915),(1370,105565196689472),(1371,1474681),(1372,106389641527148871533731865),(1373,1071983718196240547),(1374,210019539738718),(1375,3481969),(1376,314470926191660846905272549456),(1377,1720444884228071518),(1378,127558851878983),(1379,111225344864161882050142249),(1380,194070111248406),(1381,1540282755446136857),(1382,231453506592838),(1383,12986944728738600329241),(1384,732894659248564768110910160904),(1385,2810167),(1386,14093884489946221731895),(1387,3449191),(1388,3137895),(1389,3137847),(1390,12987016787982040137801),(1391,13208364209916567019561),(1392,7261696918847285783482872120541268),(1393,188574767890526),(1394,14130714927699797540944),(1395,2892119),(1396,77380439803184168507408544),(1397,3514721),(1398,9371999958213174616116),(1400,9445818463005818880111),(1401,1693419985244192809),(1403,4058752127208505663558),(1404,4058752127208505663561),(1405,314470926080962364765501112393),(1407,1148554810351853737),(1408,33249297426092078395891734),(1409,959370087072440467),(1410,1139515721300426910),(1411,3137817),(1412,8560329690579222208677),(1413,111225344855152482161532969),(1414,1121516168277606472),(1415,981901824808927304),(1416,1736884),(1417,14228553829),(1418,1153058409979224233),(1419,11437274092115052650534),(1420,11437445232199628939305),(1422,8456454202),(1424,139103322218668),(1425,111225787599529900138831945),(1426,12988048112296238112800),(1427,139103053717676),(1428,963877533245440151),(1429,15121510078609214046209153087049875460),(1431,1540278906014588953),(1432,314470926191660845254394208311),(1433,1720444882482872351),(1434,1153058409979633848),(1435,14094177265709348806766),(1436,11585127268431583174682),(1437,111225344864161881848815657),(1438,1040435979876753577),(1439,9335137999663073337517),(1440,72846562326919315621159088),(1441,1058459725174702275),(1442,14228553812),(1443,136905372475561),(1445,1720444883825385566),(1446,1396207697464320022),(1447,1724930340168327193),(1448,7896161310237211942935),(1449,14130714927699797540912),(1450,130857454854215),(1451,8634031051746795364436),(1452,1153058407294869673),(1453,1396146674501820463),(1454,77379554359468630784475293),(1456,314470926191660845255535288393),(1457,1121527164602491046),(1458,1540300897656692806),(1459,54504919585414888346536245429031469060),(1460,954825250456633417),(1461,1724931989905735712),(1462,11437373172956055117849),(1463,210019539738734),(1464,202868419051582),(1465,21103076649220553042591711637287256068),(1466,111225344850648882534015017),(1467,1008921229187940551),(1468,8560329699376322068646),(1469,228706942304350),(1470,11437553315291949621270),(1471,3137857),(1472,314466089639638481471992668185),(1473,12654975394655268208713),(1475,7140002462434670461387701423521886),(1476,108203546810446375008264233),(1477,12986944728738533318729),(1478,64474697443937685959584797351156514820),(1479,109962438058089),(1480,2629947),(1481,871582328814331690534245572632),(1482,8855473106448706035808),(1483,14093884491596361588791),(1485,99135754491495030840434713),(1486,13208332667674530603049),(1487,6198790603742216781847),(1488,96717644530287048760139807),(1489,4103490942438558622028691486305885560546312196),(1490,864793391560163391),(1491,8855491103255029473344),(1492,1080992561953103972),(1493,115461271246285942704291899),(1495,10920940896786378424337),(1497,9372026982012914884704),(1498,8634085102639039438944),(1499,1724948482781536278),(1500,9372026982009962094644),(1503,9150639029325103300719),(1504,1540282755445858323),(1505,136353267695774),(1508,96717644530288698296041497),(1511,99135754568063921825587208),(1512,111225861386504544165683241),(1513,1071983718196240559),(1514,12765583799854018551837),(1515,96717644530288698228908057),(1516,96718751479049958145302553),(1518,263406532488259866535643180935030725933675485287464964),(1519,1720444882952659003),(1520,2892123),(1521,12654934852911363571720),(1522,1540282755446284355),(1523,792320012116377257676477235225),(1524,111225344855152482161369129),(1525,1657386792662138897),(1526,128452537793670347789967433),(1527,1646745),(1528,12654718653737749102600),(1529,77380144857966262831554733),(1530,963840145957314651),(1531,1720444884026613839),(1532,1477290635920179217),(1533,18776927656597554358921924727409786884),(1534,6288116494234704843226664334442552),(1535,1540278906216013846),(1536,7527118359970660556956),(1537,767592345487454656394670039081),(1538,1544791853705510950),(1540,959370087072440473),(1541,963875333819523218),(1542,38387453524891684802379814),(1543,3468379733113595944985),(1544,127006881472551),(1546,1720444884228071486),(1547,1148554809680863401),(1549,2695489),(1550,111225344864161332294164521),(1551,623967723556233463333040611369),(1552,9187302806956243468435),(1554,106389641527147773230243913),(1555,138552693194853),(1556,13355951676603929157709),(1557,13355951676603929239626),(1558,1153058409375260841),(1559,99135754595091017147949064),(1560,1153058409979240617),(1561,869298094457921684),(1562,1860056470931497033),(1563,4169459613248527196233),(1565,111225344864161881983295561),(1566,14130642861308592529433),(1567,115461271264300344905031774),(1568,42207877511263988280740183489130135726),(1569,7822248249101095469207),(1570,1693419987324641305),(1571,14093884491596361637947),(1573,12618144960200965808201),(1574,1855536379099480096),(1575,14093884482799194873911),(1576,12618036870511374032969),(1577,38387564218865824484016169),(1578,145655974592827369775372087065332959723524),(1579,16644751446),(1580,14362320982),(1581,117659824791638),(1582,14362771542),(1583,16913186902),(1585,846777897163497635),(1586,96718234970215894479085593),(1587,8634040058946050105430),(1588,9335174024611331842232),(1589,1144053408607158367),(1590,864791194214801465),(1591,9408961000904961990831),(1593,995412076083191954),(1594,1040432131384615062),(1595,1040435979809628329),(1596,1896125405561036856),(1597,927847638929694901),(1598,139652204839013),(1599,9445818463005819003055),(1600,1071983719337189542),(1601,17046683769),(1602,968380035039019167),(1603,9371954865034578108441),(1604,1143983582705688649),(1605,1040449724778561682),(1606,1035894441795960905),(1607,15436062822),(1608,860287595661549730),(1609,6936804533563641110676),(1610,13208350699117684842537),(1613,2064632),(1614,16913170612),(1615,2064596),(1616,1008923972798808159),(1617,9372063005311704694879),(1618,139650057355365),(1619,17047126142),(1620,8855473100956046852167),(1621,38387342844427242545274950),(1622,5152326321277028183824545457438814),(1623,5152356033651507408396471498244220),(1624,115758816629146303980707865),(1625,9372026976514685665375),(1626,8486511197879192567903),(1627,1008923972799012959),(1628,9372081019710214209631),(1629,16912908412),(1630,16107151472),(1632,17047683198),(1633,1144042963648503908),(1634,2064564),(1635,959372836119945369),(1636,17047715966),(1637,1794260),(1638,869298094457921700),(1639,918840439138066596),(1640,131953475846229),(1641,5152326321277028228868244218740788),(1642,77380144848943670346997936),(1643,64382827035356422594650261),(1644,1794228),(1646,72846488535439421625344175),(1647,115461271246303540729077822),(1648,115759333183037807350177833),(1649,138553901613158),(1650,138554573144173),(1651,139654889193573),(1652,63640522714687407838606933910328909832),(1653,314474552489441271388800622617),(1654,2031835),(1655,864783495015989297),(1656,7121267470700773654676),(1657,13208377722364716572713),(1658,846776247090618516),(1659,9298212981914779746415),(1660,963883583378350277),(1661,1400689310483333182),(1662,314470018906905725240210792473),(1663,7768757160147872244516870396289132),(1664,14093884488297558556734),(1665,11584848046354197815322),(1666,886437612311621326649788203072),(1667,9372026982006338330733),(1668,918840439003709588),(1669,8855473085557985108026),(1670,136351522422885),(1671,16644472952),(1672,2031796),(1673,131953475952752),(1675,1144028117624897718),(1676,846777347407716521),(1677,873803341943267476),(1678,824258248618221716),(1679,7896044216645155479575),(1680,824258248953856148),(1681,57732997076640522871013512),(1682,115460680878417993920405614),(1683,113262516879511),(1684,1121502422705283220),(1685,1080992568865448047),(1686,39881586526911833659887368396125749296),(1687,767587508972672647001101500516),(1688,8633941019887630368831),(1689,945855711513664509613915856992),(1690,9297996782744386895935),(1691,864793391560335423),(1692,948300457066335172313766887449),(1693,7822257256847622438975),(1694,945856920439583206737387184234),(1695,103372455772009519513567326),(1696,111225787599531549674766384),(1698,12214837302),(1699,846777897163530409),(1700,1873567270283206711),(1701,614076294640320205283031974036),(1702,1148554809747972280),(1703,106663500767381),(1704,1144019870951612479),(1705,8855301946572114747451),(1707,193529079644177),(1708,103371643980144688172294198),(1710,103371791617131180762841143),(1711,103371644043195086847918174),(1712,886434589628002243432791408727),(1713,1080990367829262441),(1715,435612941787373075138020318680585960095766),(1716,115461049885357062149365854),(1718,7379562422875380580415),(1720,14228602938),(1721,12483272762),(1722,126455917625445),(1723,15436513382),(1725,15033409632),(1726,7464506157789425626704522838376548),(1727,17047388286),(1728,1053947874310463552),(1729,9372081028500267327595),(1730,15704948842),(1731,38387564223372725263777840),(1732,70729244816905070747426879),(1733,2089140),(1734,14094393464882962882654),(1736,628944270603931833339567120488),(1737,846777347407683732),(1738,9372062987717371166783),(1739,13422796872),(1740,1121502422705283236),(1741,16913268832),(1742,138554572701808),(1743,16913399920),(1744,123159530864736),(1745,111225344864161881983033385),(1746,7822239234750920949799),(1747,8265096218101628436561),(1748,9187347842952517140628),(1749,9298122893429356421191),(1750,990909029164687507),(1751,8634112156673470488634),(1752,756688308402659385),(1753,7600927854263769931926),(1754,9335137998564702781628),(1755,72846488485888830205403332),(1756,13208364209916567232591),(1757,1441187619047669777),(1758,77379554359467530467483801),(1759,72846082585455016682102953),(1760,115459500160689885913268276),(1761,193520556802065),(1762,139104327958586),(1763,1148545463831945391),(1764,101167217778845),(1765,15385093524711979917386),(1766,77379554490089513994952861),(1768,12618608891986084347977),(1771,9445602264932588757152),(1772,16913317990),(1773,9371999958214516793416),(1774,9371999949412451016790),(1775,1616862092395864158),(1779,7158165462447820128407),(1780,5050773132073072317546843935146087),(1781,616563659809334224336228516002),(1782,13208364209366677250121),(1783,115461787800107072766091351),(1784,126455917813862),(1785,1736891),(1787,15435874389),(1788,115759333137980367646924825),(1789,8486470648993630453907),(1792,1053941276435390516),(1793,16107602032),(1794,117661972725846),(1795,16912678936),(1796,9445818460807668277424),(1797,1135035763588440154),(1798,1153058409375260853),(1799,12655038445049581363255),(1800,9187406390848056967318),(1801,636371305011517603738155253896),(1802,633898146602654643219580125360),(1803,17046683733),(1804,1153058409375498423),(1809,1080994218401947820),(1810,767587509710569431545368182843),(1811,53175285961234361156121588086444720160),(1812,14093884488297558581335),(1813,13208364209916566954019),(1814,1441187618913452049),(1815,8634031051746929598548),(1817,103372529342778942411227223),(1818,16912957498),(1819,12654858281820885524505),(1820,13208377724013984276553),(1821,3468379734763064713241),(1822,55011733053075680775381051),(1823,12885925952),(1824,1544804497485160503),(1825,12986944728737795022879),(1826,14363033686),(1827,138550948175930),(1828,38387342839920344382963744),(1829,1080992565644075062),(1830,8265123229804727623734),(1831,100067638550582),(1832,39881586512052320767615124269418922049),(1833,14228570166),(1834,61148544748591334155704804709449080890),(1835,172882219708871498864044395258267230584836),(1836,1139547611097129129),(1837,10201571352),(1838,16913006656),(1839,38386973864503722820223001),(1840,633898146602654634422681567400),(1841,11474739607242592477278),(1842,30226023524740091458338844),(1843,2974039),(1846,15033860192),(1847,8855491114250145751124),(1848,945858734197292558247181410376),(1849,1139547610426122409),(1850,1044962120163410066),(1851,1144046262451822692),(1852,8855491107653075984456),(1853,8855446078258770772049),(1855,1121528813937238199),(1856,116562058395806),(1857,41875225622210118322929122830229217374),(1858,39881586512052321653130922690618368094),(1859,8855337977571915407418),(1860,102266662002746),(1861,1121523866067722409),(1862,569517102982186729793553367104),(1863,18481945347266432365484630946979297899501803696973760279134212),(1865,77380440014875342367293608),(1866,1544788004810915872),(1867,13423247432),(1868,1148554810352263352),(1870,13614206093635862962250),(1872,684602125451796513),(1874,16644571200),(1875,1135043461243666541),(1876,8523382158137434161310),(1878,1153058409308135593),(1879,12886376512),(1880,108206756962795046262595642),(1881,108207125960685133325140041),(1882,450660954792535819094413762600),(1883,126457259958377),(1885,7084306412612870471737),(1886,9150269673678358126647),(1887,16107118704),(1888,136904701305001),(1889,1153058409308160169),(1890,1008926177526317149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2223197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a019c5431ce9 0xcc393801507ee 0x3401080290e7a 0x1c9c2d080090016) (w 0x8400a87450066 0x1cf40058009001a 0x2c004806f0052 0x11747404015801a)) (q (w 0x341fd8712802f 0x2b8a004c00b0012 0x1a72005c7c3098a 0xbdc26380b103d2) (w 0x1dca006c0e5026a 0x2d0200ac015002e 0x2f0a00bc2330a96 0x16646d14015802a))) (q (q (w 0xa601d83a88043 0x251a019cb5712ad 0x13a201cc9430ad2 0x2ae44a2406f8282) (w 0x45645189a31312 0x23cc5a885a10015 0x22820c4c95312ba 0x9220f4cc5318ca)) (q (w 0x38f448a436b8522 0x25721d4c969125a 0x18244bc43f79c5e 0x241c3ee88f487f7) (w 0x12962628caa8937 0x23d4252838511e1 0x2be225cc45508ce 0x147425c44d7898a)))) (q (q (q (w 0x186458a88ff1162 0x23f430d88fb11ee 0x290225cc65b120e 0x80c32344e98556) (w 0xe5400a42038c86 0x24a2190c3210646 0x1ed21cac9390c42 0x1f0a2b2c4c513de)) (q (w 0x14a2c1c7b513f6 0xa3c06045b58146 0xa4415183a88183 0x261c29688be8bcb) (w 0x17d632b8a028be3 0x24bc47e8a951145 0x16e400a4613922e 0xf9421a45bb8b76))) (q (q (w 0xa7c124831b008e 0x13145a78806808f 0x2604481891d12e2 0x5234dc9bb1152) (w 0x3002032c06700ca 0x19e14f882f05c6 0xa7c02e872b08dd 0x23ec70789148d3b)) (q (w 0x34d4354c601027a 0x10ec3e687a90c8e 0x244c720882a8dcb 0x317c372889f11f2) (w 0x189c31288371992 0x187c64d845d1d16 0x65c00a869d0b1e 0xf41bc839b1916))))) (q (q (q (q (w 0xf941ee839306c2 0x92404f8c0900ce 0x1a7614f824702da 0x326a031c06300c9) (w 0x5b4031869d0a8a 0xa7c1248247013e 0x1a7663d8c7680cb 0xa7c2a28e131435)) (q (w 0x284122803d1936 0xf740318393008e 0x11e032806707ca 0x1962a082330385) (w 0x163c2b18b631935 0x64c0b6815f00ca 0xf9c6d6829f008e 0x25e2023c06707ca))) (q (q (w 0x1a6c2b280658bf6 0x158e2cd89b28387 0xbc466081c318ad 0x187430d8663068e) (w 0x30242a281bd08de 0xde414f82e5048e 0x51c54c83488387 0x197450d46e58cc6)) (q (w 0x5437286dd0e17 0x322c34e81c3032e 0xe4c1b0803d0736 0x91c604816d00c6) (w 0x36b4023861705ca 0xf941ee83e307ce 0x1c2a023c29f00ce 0x11c08081c38a8a)))) (q (q (q (w 0x143420185c88727 0x25c4005898087bb 0x7c3f143e39376 0x261c25a897887cf) (w 0x12d44a745c9933e 0x12d44aa46dd9282 0x2274005889a8dcb 0x7d40b9470d915a)) (q (w 0x22b42cd88a48e27 0x1c9e3358dcc8e33 0x37aa395cdc9029d 0xa4404a8069025a) (w 0x1be20a806e8e5f 0x253239bc77b09c1 0x12d44b1473d9b2e 0x1cfe32d865312aa))) (q (q (w 0x267c4cc86e31285 0xec428846e39bee 0x5c41928699042a 0x31dc0cc8c43025a) (w 0x174235854d18ea 0x385c23089628763 0x1d0e5c18c508a23 0x1d16035806d0649)) (q (w 0x523a8c7bb1271 0x36e42ea47738262 0x26a2d1c5170b46 0x26e06a80d70106) (w 0x327a3bec9f90e95 0x1e8c25647838c32 0x2b9425647858f76 0xec422b8e248f0f)))))) (q (q (q (q (q (w 0x226463288b9054e 0x249448682f908d6 0x12c471d478992c6 0x29fc569840c8f23) (w 0x9cc479889912a2 0xb523d0cda511e6 0x29f23edc4bb014e 0x1b6c3b389e903ba)) (q (w 0x1ea43d3821d084a 0x20346c382f90f0e 0x258c4928bab12aa 0x194c32e865b0e7e) (w 0x256c3ea88611032 0x18744868ccb12a6 0x1e0c01983f7193e 0x25644ab895d0a2e))) (q (q (w 0x8763d18ac283bb 0x255473d84b51581 0x256c26b895108aa 0xfdc4ae8ccb12a6) (w 0x109649d878312b2 0x257428b87830066 0x7745ac895912ae 0x7765888c9f1cb2)) (q (w 0x1bc0a0847309cd 0x77430b89628e7f 0x6244a841dd993e 0x258c212845708d6) (w 0x257401985170c2e 0x327c4ac8ccb0f06 0x1c220c4c1dd12ae 0x2c440c485490cb2)))) (q (q (q (w 0x1e8445c4189993e 0x151c4aa8e191132 0x2564233846b08ae 0x7760c48ccb12a6) (w 0x258c212c617193d 0x149c1c284a50f0f 0x22e44ac81dd1276 0x332c4a989510312)) (q (w 0x258a3d0c78312b6 0xbcc35e890d0c46 0x7f40ef81190452 0x6c40d789db04ae) (w 0x27f436b86ef185e 0x173440c87610ec6 0xec22a89550a4e 0x25646d281dd1276))) (q (q (w 0x116444c88f304e6 0x4660c488b90f42 0x23cc08c8b890f0d 0x24ec293878312b6) (w 0x62445c895903ba 0x258c5a5895a8233 0x179c1a741df8f06 0x3214639863f0e56)) (q (w 0x2c446fd840105ca 0x7f664f8a03052e 0x187446b8ba11219 0x29c04189eb02fa) (w 0xa040a080d501ae 0x1acc34381fd124a 0x5dc0ef87a90f5e 0x2abc54f838306fe))))) (q (q (q (q (w 0x1e0c4ad87d510c2 0x226401d89590a4e 0x22e40ee893b08b2 0x185c4b184b50312) (w 0x332c4a98119193e 0x377c3d0845512aa 0x327c30b8963096a 0x256c3d0845512aa)) (q (w 0x332c4a989590f06 0x20c32c8c9e8107 0x46630e890c8107 0x776233845515c1) (w 0x392407b8e5718c9 0x24ea0efc4b50282 0x77c3dd889908d6 0x15bc55f8aeb0d0e))) (q (q (w 0x361c3d587ad0f5e 0x7744aa84b51586 0x1f5440c8ad7192a 0xfdc665895312b6) (w 0x8944ac85230f06 0x24944b181891172 0x25820efc08312ba 0x1ea46a084ad0232)) (q (w 0x256c4b181df0ef2 0x2564291878307ee 0x20c4ae8925044a 0xca08cc1891172) (w 0x77e041895d0f06 0x843bc8ad703b9 0x148c3c1895b03be 0x62445c808312ba)))) (q (q (q (w 0xcc01041dd92b2 0x462010c95d12b6 0x27620efc95f0c2e 0x243456b831f02ee) (w 0x15ac6a085910ef2 0x32744b0848d0522 0x256c08c81dd03be 0x148c3c183f71996)) (q (w 0x2574492822512b2 0x257c0c488b90106 0x249401089588233 0x23cc6798ad70ef2) (w 0x25643c1895b0232 0x20c4ae81891172 0x20b449d402192be 0x25744ac878312b6))) (q (q (w 0x11544a884c50106 0x10944b18ccb12a6 0x2ac000411988ce 0x6bc12b8b6702ca) (w 0x27f436b86ef1852 0x1d6c3b087630ece 0xec1678cf306fe 0x2c4c46b88f31b4a)) (q (w 0xabc15182971132 0x256c3ea881904ce 0x24ec45c85230f06 0x34c09b80928003) (w 0x3a4a049c27d01aa 0x8408c8da70002 0x20c4ae878307ee 0x256466589530312))))))) (q (q (q (q (q (q (w 0x281c6c6400192be 0x258c59184b50eea 0x256c32e865712c2 0x24ec000895d12b2) (w 0x20c66589530f06 0x257c010811912aa 0x133c05685a48003 0x11ac44c800b01ee)) (q (w 0x1f343ea88611032 0x1d9c61487ad15d6 0x2b5c2d983890f4e 0x256c25a8ac30f52) (w 0x2afc60e89510f06 0x254c25a8ac30f56 0x4644aa85231996 0x256c0c488b912ba))) (q (q (w 0x1e0c4ac808307ee 0x257c000878708ae 0x281c5b783d08003 0x1fc598877511e6) (w 0x22e449d8da714b6 0x70c22b890d12aa 0xcc30e845508b2 0x166c0008c9f1622)) (q (w 0x256c2e6842512c6 0x1fa010c95f0f06 0x34ea03fc3970f46 0x274a041c2f107a2) (w 0x27a405681d303a2 0x2a5c266843f099e 0x1e9c38e87cd0ece 0xec041864d0f52)))) (q (q (q (w 0x11a44a98899098a 0x24ec03f89550c36 0x243463488b90a2a 0x187415181c31436) (w 0x255c58880330cba 0x1f544308819193e 0x10944b1859b0002 0x25444af878312b6)) (q (w 0x37cc48640218042 0x1e0c4ad859b095a 0x23ca041c021124a 0x288c70688990b8e) (w 0x4e45b484108157 0x369c4f680f909ce 0x255425d87891276 0x206430e80ab0cb6))) (q (q (w 0x190400087d510c2 0x257c3c1895b0b36 0x1ea43748021124a 0x1eb457587ab157e) (w 0x327c04187af0d0e 0x1eea055cb1112a2 0x14ac2ea41198a72 0x18743c4893b1b4e)) (q (w 0x25544ab8b110066 0x190400080ab08aa 0x257c3c1895b0b36 0x2afc3d486e90042) (w 0x20c3d786870f56 0x2cec45c40ab993e 0x2ac2a289570066 0x166c04187ab157e))))) (q (q (q (q (w 0x44af878312b6 0x863c38021124a 0xe9a019c47500dd 0x4010895d0c2e) (w 0x664f8b1112be 0x862ae856f0b49 0x398431f84210005 0x82041c65f1642)) (q (w 0x39407383ed0776 0x13f423d847914fa 0xb5c15d40219852 0x2dcc34b86f903a2) (w 0x1572055c6730d26 0x2aa0b2c56f039e 0x1be416b82bd01ca 0x2ae33b83090d26))) (q (q (w 0x29ba0c4c9bf0001 0x119c4a18a4909ae 0x186458a899f1986 0x137c01289950c2e) (w 0x266c30d89790cb2 0x181c64f8b110bfa 0x26421641dd8312 0x1a5c0be86a706aa)) (q (w 0x39407383ef0302 0x11ec23c8bd50a02 0x1cd439686db13be 0x374457c83850e62) (w 0x288c02e8515132a 0x11b451f80cd0552 0x20a43f1860b1c8a 0x187448a897910e2)))) (q (q (q (w 0x261c4a1861b1d8a 0x2c4458a88c103ba 0x17f44cd8c9f0cb2 0x397a04cc1890c0e) (w 0x9220c0c92d174a 0xb9450a85e7020a 0x3c0288172820b 0x91c0868c730956)) (q (w 0xb94082863f0492 0x22840c089f70546 0x185c22c899f0b92 0x187432c8b150132) (w 0x186c0ee8ec5130e 0x2c4464f85fd1336 0x2b5204cc1890c0e 0x1743d4899f1986))) (q (q (w 0x17943e68d4d0c32 0x25e4066840d0752 0x23ec30e89150c36 0x17f44cd86591c1a) (w 0x11ac450410d8c0e 0x115c7228a3f021a 0x7744c380990a8e 0x266c64f8b110c36)) (q (w 0x2660c486070bfa 0x4364998c3d17bd 0x35a0c0c2a318d1 0x77e3d481dd8d66) (w 0x62430380991331 0x46e1c2811a8133 0x22d445e84b11d69 0x1a4449141fd9166)))))) (q (q (q (q (q (w 0x29612280a48453 0x12d46b486c308f1 0x14e43c24257890a 0x139c07c8112859f) (w 0x2afc575843f16ea 0x1ea43d587ad0f9a 0x44e20a8539072e 0x2df218fcbb7072d)) (q (w 0x2cc1398acb15a6 0x12ec31088ea86ab 0x1b8a1bfc8d9107e 0x137c66585c91d8a) (w 0x12d4242835c8707 0x186c4bc435d9566 0x245420a835d074f 0x267c4968c9f0c3a))) (q (q (w 0x2640c48607084a 0x624303843714de 0xe0c1b283a686bb 0xd7422a865d130e) (w 0x17340c48607084a 0xe945888c9f0132 0xd9630c899686bb 0x261c23680cd0226)) (q (w 0x39144f683a51052 0x230464f83290132 0x18fa089c1890c0e 0x8d4389834f09de) (w 0x27ac12383130336 0x2c47d80a707a2 0x18644508ba906aa 0x70c460811308d2)))) (q (q (q (w 0x25e42628211132a 0xa8c172865d1996 0x187448a80990b9a 0x39143038b11193e) (w 0x812089c18906ba 0x38c5958e6502f2 0x120c23d8a7d01ca 0x5946c385670c7e)) (q (w 0x18644cb8ba91852 0x20a43f180990b9a 0x181c30e891510e2 0x70e64f865b0312) (w 0xcac14084691141 0x296c67781c30586 0x173432d8ead1182 0x18745d2892d0132))) (q (q (w 0x6243038b11193e 0x3b1461241c38d0e 0x2bac5f281c3130e 0x1ebc3e686db0ece) (w 0x26543d487a70f5a 0x11c426282110f6a 0xd7472289ed074a 0x18740898ba50132)) (q (w 0x44e0c48607193e 0x1b0433c81cb0cf9 0xaec04280e90d7e 0x332c4bc4085857a) (w 0x3a60c486070226 0x181c0748425133d 0x29c6f440e98312 0x261c722831f10f2))))) (q (q (q (q (w 0x1c2c28a846708ae 0x187404c899716b2 0x250c0c089950cba 0x181c5888c9f01d2) (w 0x1864212899f0312 0x44e0c48607193e 0x8120c0ca3f0751 0x2cac34b85cf030e)) (q (w 0xee4010855d01ca 0x29f423d86730776 0x3b14614825717aa 0x265466589790b92) (w 0x2e9443888290fc6 0x1b6c3d48ad70f5e 0x12b43d3876702ca 0x265c089892d133e))) (q (q (w 0x39dc64f861d122a 0x261c04c85cd084a 0xea2010c1890c0e 0x115c70681879942) (w 0x1874010854308d6 0x3a44a18b11193e 0x181c212899f0226 0x3a44a184670312)) (q (w 0x61a0e1c1890c0e 0x230415384570762 0x261c010846b03d2 0x1ebc34381c30cb6) (w 0x267c73b8ba5095a 0x2642e68997084a 0x2c4464f861d122a 0x44c49680e91286)))) (q (q (q (w 0x327c30c81890c0e 0x266331863e8043 0x8408040e985ca 0x13941b784e08043) (w 0x30943bd81188203 0x61e342806e8227 0xbe45598b7f07b5 0x70e24f8db48313)) (q (w 0x62455981a703bd 0x35b460a41a78282 0x27aa0e5c949128e 0x2520efc3f11816) (w 0xb9c55041e98402 0x180446042019642 0x23142b888c084af 0x290c091872a85cf))) (q (q (w 0x1a4418431f84be 0xdbe2628e3a86bb 0xe0e45786091181 0x25ea1d8cbf512f1) (w 0x34021f6c96b098a 0x30c01a43ef860a 0x234c54a888e806b 0x30e697860911b2)) (q (w 0x821fbc4610041 0x23c031442588ba 0x1efc5ec892c811f 0x25a2216c987122a) (w 0x172a233c98714ba 0x229223ac06b00d2 0x23fc48c88c506aa 0x135e18289dc891b)))))))) (q (q (q (q (q (q (q (w 0x1a3227ec6171949 0x2f3c2678bd51716 0x1c743e686db15d6 0x1e9c3d68219043e) (w 0x62401d85330f52 0x234c44788d51b82 0x236c46c88dd11a2 0x22bc42688090f82)) (q (w 0x119a2e7c8370c12 0x237c5d2842d16fe 0x10b615982510b9e 0x185c21684fd133d) (w 0x113c30a861d0c36 0x84232845d08c2 0x185c653442d8cb2 0x23441aa888e88cf))) (q (q (w 0x13f645788d9119e 0x25a447d83551141 0x13f430488c1122a 0x1874216829708ce) (w 0x117441b84650c2a 0x185c32c8021089e 0x5144bb442d8c36 0x2e2c0024145906e)) (q (w 0x9540bd84cd17ca 0x1ba43e68aeb0d0e 0x1ea43d687af0da2 0x225c44a8533189e) (w 0xd543dc8803108a 0x313c4fd840c800b 0x1600289091126 0x23f457580f109c9)))) (q (q (q (w 0x5043e989f50f5a 0x23bc44888f111da 0x24e2002c81b000a 0x5ee49088ad071a) (w 0x160bd800503f9 0x160028429113d 0x3c43d68aeb0e29 0x249c47a885313fe)) (q (w 0xea40a2800512ea 0x183c21682910546 0x185413386190c3a 0x117441b846508c2) (w 0x185c32c8021089e 0x30c68f40058c36 0x1ebc37486871ace 0x393c41b880b0f52))) (q (q (w 0x30c458a83a908ce 0x119441b8005145a 0x99c010844f08ba 0x185c30d861d0c2a) (w 0x182446a40058cb2 0x3c61fd88da8187 0xeb20a2c609115d 0x18646ee417b8862)) (q (w 0x1bac4ef8adf0c2e 0x22ec4b5890f1632 0x25b20fec92711ea 0x29e212ac96b0d02) (w 0x2962008105014a 0x14402684ab1469 0xe363728952809b 0x8021d6c4a31421))))) (q (q (q (q (w 0x3c0d0420189de 0x10a612f825d1002 0x25a2216c42b0041 0x23ec450844f00be) (w 0x23044a1899512ae 0x142a3853d0a92 0x12ae3048467885a 0x12ac447805f11b1)) (q (w 0x151c23380c3089e 0x119c2a48145000a 0x842338e4f000a 0x119c002853d1aea) (w 0x51622780208187 0xa8c172817b1479 0x224a0bdc0050a8e 0xe143af888d0286))) (q (q (w 0x51474681fd0ffe 0x14f42a385490a2a 0x18740bd881b000a 0x50e06180210c2e) (w 0x22dc4a789e1128d 0x152428a814301d6 0x185c30c861d0a8e 0x840bd80050a7a)) (q (w 0x113c0fe40eb8186 0x23fc72685ab15f2 0x3ac47884b9120e 0x8430b861902f6) (w 0x151c29e85490a2a 0x30c30e861b000a 0x10b4227895881d7 0x50e07580050a7a)))) (q (q (q (w 0x50c4b583ed1115 0x5ec30b892f1352 0x3ac47e89591146 0x186c002853d0186) (w 0x119401040c3885a 0x1a02061c0c301d7 0x20dc4a7894702ee 0x117430b861903be)) (q (w 0x119474b82910f6e 0x152428a89451276 0x186c00285470a7a 0x29820a1c0c3085a) (w 0x1c0a0fec385180a 0xa045f3814103ba 0x24bc4c489a90076 0x25d20eec8c31146))) (q (q (w 0x2440ee81fd04aa 0x564553824b0586 0x77c41b817703d2 0x1edc22e86170c32) (w 0x14f42a485150522 0x30c232861b000a 0x330c3048aec82b3 0x329c262861915f2)) (q (w 0x50c0ac8c5d0a2a 0x35dc30b80050a7a 0x50c0ac80050a7a 0x50c30d815901e2) (w 0x36bc57c41598042 0x185c30c88371242 0x243c30d851508ba 0x2434002853d122e)))))) (q (q (q (q (q (w 0x18740a18159085a 0x10b42278b448287 0x33a432341598286 0xbe401d82810282) (w 0x22644aa838d02c2 0x24ec45c8925121a 0x113c22a8a6514f2 0x56430e82911bf6)) (q (w 0x50c21b861708b2 0x151c29e85490a2a 0x30c216861b000a 0x308406c80a48287) (w 0x8040268a8713d6 0xb94082863f154e 0x142a4840102f6 0x50c14b86590c36))) (q (q (w 0x2bb457c404d8186 0x330c57c40a591b2 0x1454052860912d2 0x1342a38e970a7a) (w 0x185c41b80050c32 0x186c010844f08ba 0x1429e804d1aee 0x259c1e688ba800b)) (q (w 0x3152026c96f1136 0x1bc4a640a58772 0x26d449b88ab1322 0x139c5738aca8187) (w 0x4161588ec281b3 0x42c0f9824505dd 0x50e60a8d3c8217 0xd3c1a381250211)))) (q (q (q (w 0x29ec0f6817482b3 0xe8447a417b8dfa 0xa6c0bd41dd91f2 0x1fb4117417b8a8a) (w 0x29ec19f8c7683bf 0xf740da824683d3 0xf12100c6210686 0x10cc029818b084e)) (q (w 0x18c12484970146 0x1aa20c5cb0302e2 0x18044c389691942 0x10542958b30845f) (w 0x2534482891f0b36 0x26bc4ce89b51322 0x62c16c8cc9045e 0x65c0f482010392))) (q (q (w 0x2964672858f0cda 0x33641df8709054e 0x113c230845d007a 0x186c310854508ca) (w 0x16cc0fb418b8042 0x1d5c56b876709f2 0xe941cb87a90f4e 0x366c6728caf18be)) (q (w 0x269c28b89af137a 0x11c422789b5133a 0x62c31080210856 0x21dc6c341978c36) (w 0x32bc65c854d0d02 0x58466282a7089e 0x26d44d38517032e 0x844de89af133a))))) (q (q (q (q (w 0x186c310818b19ca 0x7262308942832f 0x26644cf8995063a 0x842278c5f0c02) (w 0x186c310818b1b36 0x65e010845d032e 0x330a0fbc44f18bd 0x8be67b82018c02)) (q (w 0x9164c48bb51325 0x25fa12ac0a11a39 0xdcc1b042ef8c42 0xd0e1058234867f) (w 0x137c25882ef1965 0x86c5a942ef886e 0xbec4a6438d860e 0xbee2d0899112e6))) (q (q (w 0xe863f4804900c5 0xd0e1a783430691 0x25cc46583551155 0xf164de891f120a) (w 0xf7644f84b51139 0x24bc4c482250311 0x245c4bd88c31146 0x38ec4b343ed9346)) (q (w 0x244c47c892b113e 0x22d413988ee884f 0x225a233c7ff112a 0x356421f8a610166) (w 0x122424844ab9abe 0x24fc44b88f11246 0x20545d144b99282 0x2b1c49144ef954a)))) (q (q (q (w 0x50445544fd954a 0x2e4a28bc991126e 0xf7644b889f07ba 0x342a2a6c0eb114d) (w 0x145a2c7c6431756 0x105461284e70912 0x168461d45ab8962 0x25fc4bd8977127e)) (q (w 0x12c44b945b3930a 0x32a2e7c9831322 0x3c07640cb801e 0x4600880ec801f) (w 0x18a040c08100c5 0x27c03140c7818e 0x27e25d82d480c7 0x26f2076c4370955))) (q (q (w 0x119c0a842d585f6 0xbe01785a482a3 0xbee4c884151369 0x2474255c61d1935) (w 0x87610e8aa48b4b 0x1a2f2c2990d95 0x2ac45480b1026a 0xaf407e8463014a)) (q (w 0xedc1dc84770c12 0x30ac0e781d114fa 0x1fcc41c888113d2 0x18ac31683050b36) (w 0x190415b855508e2 0x1b6c36c87af1336 0x2ae56187a70ece 0x2ac2f3cced1301))))))) (q (q (q (q (q (q (w 0x3432055c9b30b4a 0x270429b86cb051a 0x240c28a89b31336 0x13142f340ab8156) (w 0x2ae22689710156 0x2ac292c5251359 0x326a055c0210a5e 0x2ac2fec9bb0c2e)) (q (w 0x18f418080f28157 0x266a079c6790cea 0xbfc599430193d2 0xd2c10a80088cb3) (w 0x1c9c0a48405024e 0x16042c68a1514a6 0x108c2a580170bee 0x1c9449040098466))) (q (q (w 0x49e0028e46802f 0x35c422784611d61 0x168432187a915ae 0x248425a89171236) (w 0x1a36230890a8d0b 0x244c348c45d1ae1 0x186c48846858d0a 0x35cc48f86850d53)) (q (w 0x3142093c915024e 0x391a342c4b10d12 0x49e09389150c2e 0x3142344c6551861) (w 0x122434246bf95ce 0x110c3e385028d83 0x2d2c3d487cd15ae 0x16a434b83ea8a07)))) (q (q (q (w 0x10545fd85d10bbe 0x130472145d18a56 0x50461a8c4c8983 0x11942278893121e) (w 0x12fe48984bf082a 0x177e21684651219 0x12ec361c44f121d 0x177c449814109ce)) (q (w 0x244c20a877f15d6 0x12a371c42d121a 0x1e6c0f2823d0c62 0x1b5c34380d70df6) (w 0xec11281410d72 0x4845b341e58502 0x1c8c26083ab0ba2 0xec2d481e50ea6))) (q (q (w 0x22cc7438e551616 0x17343e48855101e 0x2462090c415074a 0x281c11c83970b7e) (w 0x139c47687470536 0x113c48784bb0fca 0xf40a081210a8a 0xca42e681271126)) (q (w 0x12fc4898415074a 0x177c371842d121a 0x7965aa843a8243 0x10b448681210d19) (w 0x12ec3998aac8243 0x13063128918847b 0x23b468f823d0b36 0x1194227890f1226))))) (q (q (q (q (w 0x7a40cc81de847b 0x247c2448911047a 0x113c2308701007a 0xab42a28a2f08ca) (w 0x244c216890d024e 0x1fa090c1211212 0x113c48784c10ad6 0x244409088b31216)) (q (w 0x10b448689130912 0x10b4230890c83bf 0x28ac38d41df83be 0x8f62cd8911096a) (w 0x15bc3d68aeb07a9 0x243c03f83970ad2 0x2e6c1d58353089e 0x3a1c20a803b047a))) (q (q (w 0x17343e488551216 0x186448c81211166 0x244c30d8911096a 0x77c48f84651126) (w 0x2434230842d121a 0x14e45854121885a 0x122430b891e83bf 0x8f648986211222)) (q (w 0x122c1a9c6a9123d 0x121c1a943d5892a 0x24841ea81210926 0x3a22090c913047a) (w 0x1448f8127006e 0x48634881211236 0x27ac11ec12d0195 0x221c319435384ba)))) (q (q (q (w 0x12c427087490f3e 0x125c5938911123e 0x92412582c303e6 0x113c48781210862) (w 0x246c22e8913082a 0xa44230890b00ba 0x66c1a943d5824e 0x4b459443538522)) (q (w 0x124e148825d13d6 0x242403f83171241 0x245448c83cd0ad2 0x24441b084b10792) (w 0x246c7088ea90736 0x1256093829100ba 0x242452e86b100dd 0x125419183151242))) (q (q (w 0x246c09082f104b6 0x22cc0ce829100ba 0xc3a24ac1270332 0x34c52e82030502) (w 0x1d1c3598a07186a 0xec25d8add0e96 0x12c45648adc861f 0x2ca4088830f163a)) (q (w 0x22cc24a8a33014e 0x24403184930332 0x243c1ea8353086a 0x224c22e844f1226) (w 0x9440908855101e 0x1184485805d1236 0xc3e23281270522 0x31dc53d81e90d31)))))) (q (q (q (q (q (w 0xd4c3d285451d5a 0x92412581f3089e 0x1184232803d00ba 0xc3c21981270522) (w 0x12fc04e8702861f 0x242440d87e518ca 0x49c27d87c9101e 0x9cc29c8913082a)) (q (w 0x38d204ec92111da 0x17448d809d0cba 0xc3c09384611216 0x894443818687ab) (w 0x194c32b891f1212 0x224c090853907aa 0x244c485805d1236 0xf56093846108ba))) (q (q (w 0x305c48884911211 0x125609081270c42 0x281c4158ac51559 0x12ec3a587470f9a) (w 0x243c24a89210fae 0xf544598545089e 0x224c18788ed0242 0x246c22e8913082a)) (q (w 0x49c230890b00ba 0x1864503881087ab 0x1f5c25d8e350e8e 0x244c20a81211242) (w 0x93a24ac90b1236 0x4cc04882e50686 0x180406a80d3123e 0x244420687390d72)))) (q (q (q (w 0x244c02e84950c42 0x9cc227890f122a 0x22cc01d830f11da 0x49c230890b1d86) (w 0x274248872481a7 0x243c68f80d31212 0xf54761844f1166 0x246c485845d1226)) (q (w 0x484093805d08c2 0x276449830f11da 0x1b0c3f28491002d 0x23b444989130242) (w 0x2741518909061e 0x24646298914802f 0x185c30c89211036 0x242415388b3061e))) (q (q (w 0x9448d809d0546 0x119471a8127002e 0x13a200bc0211386 0x191a04ec14b0cd6) (w 0x972069c4cb05fe 0x4a4008412190de 0x4a40074011811a 0x75c33f400f8022)) (q (w 0x3c160820f02ba 0xa2c1888a5f04ba 0x2282007c2d9040e 0x222008c8a50ae2) (w 0x5bc395809508ba 0xb841188ccf153a 0x226333805d00a2 0x32c2278ccb0c55))))) (q (q (q (q (w 0x2360b98a8713d6 0x10c42198cd507d1 0x333c0ad83370836 0x2240468aa7066a) (w 0xc4418b8667166a 0x2261898315002a 0x52046c8e311bd 0x250a093c313062a)) (q (w 0x255a094c9470ae2 0x25a20adc95b0ae2 0x262a0aec96d0ae2 0x8da0ebc9870ae2) (w 0x182c046420787c2 0x93e0758ea6841f 0x1fe429e89f7021d 0xb6656d8a248583))) (q (q (w 0x940eb88831b01 0x33400288230566 0xb86148805c8567 0x268217fc0051989) (w 0x572187c9950ae2 0x8ec0874311889e 0x17bc1fc85ca866b 0xe641b98a46866f)) (q (w 0x12406480c7002a 0x19c2228293142e 0xf8628c8c8c87ab 0x3a9c17086050119) (w 0x106e31687f90bf2 0x125626884d30029 0x1174012820f02b5 0x1fe431685f91d4e)))) (q (q (q (w 0x125e0a2815c841f 0x2344fb83bf0566 0x3a9c29e841b066a 0x443fc862d0bf2) (w 0xcd40468e991446 0x14f432a8623002e 0x1fe431685f91d4e 0x444418c5e8567)) (q (w 0x27dc511844f1b02 0x208c19a808d193e 0x17e4753853d0836 0x75a19ac62d0ff2) (w 0x56a19ac335041e 0x1f34305840d0622 0x106c41184f70e96 0x12fe31685f91d4e))) (q (q (w 0x18b425f86291c15 0x317a25fc01103ae 0x27dc2278d810fca 0x4425f808d193e) (w 0x3a9c29e841b1046 0x204c0eb87f90bf2 0x288c08744bf8c5a 0x18b42fc8ea70a7a)) (q (w 0x5c10784bf0ff2 0x159c2f68409066a 0x1fe42fc8ea70a7a 0x93a107c62d0566) (w 0xc42127c62d0bf2 0x208c12780110fca 0x360415988130836 0x83c33281d70cce))))))))) (q (q (q (q (q (q (q (q (w 0x18b42fc8ea70042 0x2f24008420f8ff2 0x99c15481d70c5e 0x1ebc343805d004a) (w 0x106c41182fd0c8a 0x16dc40985f91d4e 0x83c2cb862d0ff2 0xb046c04025821e)) (q (w 0x18b42fc8ea7004a 0x2aa2107c30f004b 0x93e33582330846 0x18b42fc84251d4d) (w 0x75c25883108567 0x188470580210566 0xace31685f91d4e 0xacc40984bb0621))) (q (q (w 0xace31685f91d4e 0x3a9c159842503ad 0xace010862d0bf2 0x5741598a61041d) (w 0x17e47538021089e 0x2241f842c18c5a 0xb9c0bb81831046 0x159c28a85490a02)) (q (w 0x113c0ae83850546 0x3a9c0108465041e 0x2263fc862d0bf2 0x3534409822f0c85) (w 0x1f344ef87a90112 0xacc01282c10e6a 0x18b42fc8ea70546 0x22423081288113)))) (q (q (q (w 0x8431685f91d4e 0x12c40cf4089821e 0x18044cb415d8976 0x18844098503033f) (w 0x234148820f070a 0x10940eb815d0c0a 0x11940ad422f8c5a 0x504159c6030022)) (q (w 0x75c1178e0b0d82 0x2246c0862d084a 0x2bfc409422f841e 0x1ea45ce89ff05ce) (w 0x1cd43e6808d13be 0x1fe40ae80230c0a 0x83c1c280891b02 0x236316822f1046))) (q (q (w 0x5760448d890f69 0x5744098aff021d 0x4459787cd0f52 0x83c1c287f908d2) (w 0x75c316822f1046 0x17c1594011811a 0x208c107801105ce 0xaca008c62d045e)) (q (w 0x204c21281d70fca 0x208c0088e0b0c42 0x2246c0862d045e 0xa3c6044011892e) (w 0x18b40088c9a811b 0x131c058843e8023 0x180c230815a82bb 0x4a431685f91d4e))))) (q (q (q (q (w 0x178c3e540118022 0x10a40d086510196 0xd7418b8a2104ba 0x4a629e8667052e) (w 0x145429e844f1b22 0x117473f8461168e 0x1f720adcd4508ca 0x151451b41a18f46)) (q (w 0x83e2a78e0c83af 0x22aa117c601135d 0x85469342b39c76 0xb0620a80d8842b) (w 0xb9e20a877d0b55 0xe52187c61b1cb9 0x2fda188c4b10976 0xcd60698697061a))) (q (q (w 0xd0e1728343048d 0x13da1aec59b1855 0x2ecc1e34395882a 0x26ba1e3c8f91326) (w 0x106e4d389b50b32 0x150c20d8599191d 0x367c2a1841b033e 0x10a62cc819e8847)) (q (w 0x106c2148c8f0835 0xb744d444299b3e 0x396c0c38d9685bb 0xe1c71f822501d6) (w 0x121c08e8804830f 0x30c63281690916 0x1a1c74188ab0df6 0x1194368871d15d6)))) (q (q (q (w 0x25843bc877f0f02 0x24dc303841503be 0x22144c1899d129a 0x47667281870fee) (w 0x4740c3c2571195 0x14542cf8d9b023b 0x367c21484230a8a 0x67e0cf89ae84af)) (q (w 0x8bc73b425784ae 0xe1e3008e76845f 0x379a12bc42504ad 0xd4c328812f1652) (w 0x29c224bc31714e2 0x1f343d9813d014e 0x25a451f8add0e96 0x43c4c38489089e))) (q (q (w 0x33421280210c02 0xa8c32b8496897f 0x367c25f84da892f 0x180407588a0897f) (w 0x365c12b8387097e 0x103448243878846 0x23a42278973092e 0x26444ce87cd0c12)) (q (w 0x125e23288ab084a 0x12fe25880f917b9 0x12fc260c44f12e5 0x221441e87f706d2) (w 0x264423288ab1196 0x125c3a58779084a 0x109417d860712c2 0x25346c1859d0b3e)))))) (q (q (q (q (q (w 0xe1c4c1899d136a 0x151421185150b2e 0x67e0cf82570852 0x8be0cf8621045d) (w 0x39dc11786011b05 0x12fa0cfc19f0c42 0x1f3455f874b06d2 0x11944568e330e6a)) (q (w 0x258c227883712ea 0x14545d984150c0e 0x261444487fb1082 0x167c2ce819f0c36) (w 0x150c4a78545119a 0x26c44db82dd1cee 0x95e22e8c7c845f 0x1caa117ce77045e))) (q (q (w 0xc7e18f8343062a 0x24e432e8297194a 0x26dc46680cd079a 0x22b453283698962) (w 0x2ecc303896308ca 0x15140cf861b130a 0xb7473b8543129e 0x39dc12b822f136e)) (q (w 0x265c2cc8998845f 0x2c40034257932a 0x8bc30b819e870f 0x103456989dc845f) (w 0x108e46d888f119e 0x10a64808e370819 0x25fc4c6896f11ca 0x2afc0ef44c78a9a)))) (q (q (q (w 0x2634214896e83bf 0x3a12214c54d12fe 0x25f2265c97d096a 0x2e32268c97f0b36) (w 0x12d410f833501ee 0x134e3048bb8866b 0x39dc26f84650995 0x67c30d85430c82)) (q (w 0x34ac2a283290042 0x11744c544cb845e 0x1f0a265c0210996 0x1ea419a44e997e2) (w 0x29545dc43358e96 0xf640b38609035e 0x13ec28a8153066a 0x12d432087ef1cee))) (q (q (w 0x1b3405680a704a2 0x50427480b100b6 0x150c73c803b0502 0x13446958545118e) (w 0x21f42a6819f0c36 0x16c42cd88350b5e 0x19ca02dc22f0996 0x2e2c3cd809b059a)) (q (w 0x2bac382833501ee 0x1b5451886d10d6e 0x2c434b86a700b6 0x10ac0a2896f09d2) (w 0x20d42d785b10042 0xa0401d887d0fde 0x134425a8545118e 0x150c73c819f0c36))))) (q (q (q (q (w 0x19045d981411a56 0x8bc265859b0a9a 0x1f94227804c80b7 0x2ecc25a805b1202) (w 0x67c30d84d11cee 0x39e432080eb0042 0x132c2cd854d0a86 0x11741178d2b0a8a)) (q (w 0xd546e2404d8042 0x11745d984b51202 0x13440108545118e 0x34ac320819f0c36) (w 0x134a02dc96f045e 0x16c14b809b863e 0x117473b865d08ca 0x840268ba70a8a))) (q (q (w 0x8bc6958641033e 0x123202dc021089e 0x25b423281538c3a 0xa5c22e809a859b) (w 0x5144b684c5059a 0x39dc2a2805b0b36 0x119430d84d10c82 0x67c0268ba70cba)) (q (w 0x1361178d2b0042 0x119402687190a99 0x13611786410042 0x113c41b815312d9) (w 0xabc517861b08ba 0x280c3208d2b0e02 0x39ba02dc04d0cba 0x2ee402d809b8c16)))) (q (q (q (w 0x166c320804d0e16 0x1f94227896c80b7 0x39445d4415391fe 0x39da0cfc59b174e) (w 0xb365dc822f8c12 0x134425a8461033d 0x11743208bb301d6 0x75c30d805b0042)) (q (w 0x2ecc075871902a6 0x16c5d3802108ba 0x166c69586410b2e 0x26bc3008ba880b7) (w 0x133a02dc59b00b6 0x32f20a9c65913f6 0x26c5dc419f80b6 0x12d4086409b8c82))) (q (q (w 0x5c32d8bb3090a 0x39bc04d861d1c1a 0x186c26886410a9a 0x16c0cf89b5140a) (w 0x58c0ab409b809a 0x19cc4638177039a 0x274463a89eb0cea 0x29c0568be50d2e)) (q (w 0x121c2c187cd02a6 0x39e43d487af0916 0xbe4559810d12de 0x187400b844f08c2) (w 0x153443e87ef106a 0x2e9c4d585af0b62 0x11745d984b5140a 0x1904695804d0136))))))) (q (q (q (q (q (q (w 0x67c4da861b09a2 0x37e4559409b80b6 0x190404d82cc82c7 0x4343858cd08137) (w 0x121425a8dc50a9a 0x186c268844f1cde 0x26d402684551766 0x736320805b033e)) (q (w 0x1f94668870b174d 0x153404d8901009a 0x7344b7819f136a 0x2df46e242cd80b6) (w 0x196c30a83d984ce 0x1bbc02682cd131a 0x2404059843f0e72 0x1344262854d0136))) (q (q (w 0x25bc0cf89b50c36 0x1c02166c05b039a 0x2ecc3f28ba707b2 0x1bbc1668e6f08ba) (w 0x2cc262843f0e72 0x26c48081cd12de 0x67c4da861b09a2 0x134320805b0a9a)) (q (w 0x29c070808e80b7 0x26dc30b8d9e8137 0x180412b419f80b6 0x73430b841a839b) (w 0x7360cf805b05ba 0xb361d58a0115a1 0x8be02d822f11d5 0x8ec3048d8b133d)))) (q (q (q (w 0x287446f42dd80b6 0x28746c543d9933e 0x23ac3858ce68837 0x13416e83d90836) (w 0x16c6bf42dd80b6 0x25d441b80d88837 0x75c483819708ab 0x165c23288ad0282)) (q (w 0x105416e8939039a 0x253c5d98145033e 0x2a8a246c41b00b6 0x1ad44de8abf1a0e) (w 0x2cc22a80d50c36 0x25d420a81410076 0x8945d9814500b6 0x1156136819f0a72))) (q (q (w 0x241c22a84651159 0x233420d82dd1272 0x115602d894f091a 0xb361bc81770599) (w 0x186c4c28369133d 0x22b41178e0d0cda 0x106c246845508ca 0x1344a78bb312ea)) (q (w 0x16e16e814500b6 0x14e428582cd0a19 0xb360488a90845f 0x2bac06b8b9b00de) (w 0x50420a86b713fa 0x1be140803b0a72 0x165c01d8281045d 0x67c20a81cd009a))))) (q (q (q (q (w 0x22f425881e4845f 0x139c3a587cd0c42 0x8bc45d88bd0962 0x75c31081450282) (w 0x10542cb804d039a 0x188408e404d833e 0x14e4498859f00b6 0x4760cf82dd116a)) (q (w 0x16ac2b581df0e99 0x223444d889d1156 0x105408e804d114a 0x75c3108145033e) (w 0x73402d861708ca 0x185c6cd82dd0b2e 0x45c052404d80b6 0x11e41ed82d305a2))) (q (q (w 0x1b6c343863308f6 0x13943a487530f3e 0xa04258856b0912 0x25342cf8141044a) (w 0x225c49e88b7127e 0x248c40a87d110ba 0x185c0268941128e 0x67c2cb846503ae)) (q (w 0x188416e8145039a 0x249a026c02100b6 0x45e49e889b1572 0x12c42d581d50e95) (w 0x185c31084b91af6 0x67c16e805b009a 0x47602d862109b6 0x173c45585170581)))) (q (q (q (w 0x7364c8894d120a 0x1340a28617023a 0x67c16e805b0c42 0x16c30b8c5f01d6) (w 0x2cf2026c3f7028a 0x13202dc3210536 0x1c2c653411d884a 0x1be037877e833f)) (q (w 0x75649c85390ea2 0x22b40ea8461129d 0x264c4db88cd08ca 0x29ec106823883ab) (w 0x241c14d81df83ae 0x22b420a814101b2 0x253c01e8975106e 0x754288844f08ca))) (q (q (w 0x67c49c8993136e 0x25d20cfc61b023a 0x7441dc844f097e 0x30ac00b88ad039e) (w 0x2bac30e846513d2 0x1d443bb877f0ece 0x1fec42089b1023a 0x145430d89851112)) (q (w 0x10544cf8545119a 0x26dc0cf8543129e 0x103448341d59326 0x23ac151831f14ca) (w 0x22b44c987cd0c12 0x7964b1865d08ca 0xd3c092833d029d 0x197415182e5068e)))))) (q (q (q (q (q (w 0x2c405689d2841b 0x85c1068ca4845f 0x11940f287790bb2 0x267c20a856903aa) (w 0x14542a28543129e 0x26c44db811d033e 0x186c4c2899312c6 0x25d441b8c36833f)) (q (w 0x186c288844f129e 0x67c4d4811d136e 0x67e2168cc912c6 0x67c216845d12c5) (w 0x6860d085dc833f 0x67c30086191379 0x33220cfc99f0b9a 0x67e0cf89b7000a))) (q (q (w 0x3560a0828101a9 0x24cc4808a9512dd 0x49c1e841d5914e 0x1cac034823483cb) (w 0xb061728343048e 0xbe07b80ad005d 0x3ab2168c60110e1 0x196c30a42d38cda)) (q (w 0xd0e0cf8cc08643 0xd3e4c18b6512e5 0xda64bf8b6512dd 0x39921e8c5fb1101) (w 0x15c02c803f0bf6 0xf6e020804300aa 0x218220dc6011109 0x182442644558c0e)))) (q (q (q (w 0x16401f8e65091b 0x104021805500ae 0x132e55388508973 0x16401f841b1cc9) (w 0x104021805500ae 0x132e17984ca899f 0x2172269c6051099 0x14cc440884508d6)) (q (w 0x6a40d6827f04fa 0x5ae0b5807500e2 0x6a614084691089 0x216213fc619099d) (w 0x11a616182e51c5a 0x284430860710e1 0x176c2b4887089d3 0x173408e807500ee))) (q (q (w 0x15c01f80550fd6 0x140e02080590086 0x132a285c2e51b31 0x1e043438dbb08d2) (w 0x215442c85030502 0x1430e850b10fa 0x133c1ed888104fe 0x132e2748469908a)) (q (w 0x132c12582a908d1 0x21c2234c3db1102 0x11a425c44cb8c12 0x6a4334885888d3) (w 0x2214002887c8353 0x1c743bc86010bba 0x216225cc07500ee 0xa04426885103ca))))) (q (q (q (q (w 0x11ac422827d04e6 0x12e41d5885d08c2 0x143420183790b2e 0x68c03880770a1e) (w 0x15c02c803f1cca 0x5dc020804300aa 0x58403a8071035a 0x17442641ad88d2)) (q (w 0x14b40d2887d02d6 0x16401f8e65035a 0x104021805500ae 0x12d4444416b84ce) (w 0x221430d865310d2 0x1b545758d570c02 0x18540d4886d02d6 0x15c02c803f1cca))) (q (q (w 0x99c020804300aa 0x21b425a8d8682d7 0x1d4329865b1112 0x216418f8850834b) (w 0x117442281b304e6 0x186c43481a508ca 0x1804303888510c2 0x176442687790da2)) (q (w 0x47442e85690996 0x145429e854310fa 0x1d403b826702d6 0x399423481610346) (w 0xfc02a827f0fd6 0x10402c804300ae 0x4742b485d882d7 0x1804442800510fa)))) (q (q (q (w 0x1dc5d786d10ef2 0xfc02a87eb00ea 0x10402c804300ae 0x21f4002841a834b) (w 0x5840b581a50a5a 0x16401f8e6508d2 0x104021805500ae 0xfc73283d104fe)) (q (w 0x10c02a805700b2 0x199c59a416b8082 0x12345b783f0834b 0x298c56f817710a2) (w 0x1dd4503877915ae 0x21f42d0852317d6 0x1f9c1688885000a 0x16401f804302d6))) (q (q (w 0x21c402a80570082 0x5ac30b888882d7 0x21c41e882d1110a 0x6a61728ccc82d7) (w 0x6b625884bb0779 0x79643684b11aad 0x93c004858b1421 0x5ac60b88488013)) (q (w 0x93e44483db1102 0x176c3bf8aeb1b85 0x165c2de87eb0ad6 0x10c01f80770082) (w 0x1d402c805700aa 0xf6c440842510da 0x12440eb885084fb 0x1194227884510ca)))))))) (q (q (q (q (q (w 0x21b41de816b1092 0x21641ed8881084a 0x122413e8021049e 0x2204444842510da) (w 0x93e43e83bd07b6 0x5ac42482a709a5 0x93a13ec3db1102 0xf6c440827d1d32)) (q (w 0x6b406c424f9112 0x84428844f10ca 0x41430a88450536 0x21b412788850ca6) (w 0x1cc03b8889084a 0x21241ed88810a8a 0x25c430410582d6 0x1ba42e38865089e))) (q (q (w 0xbf419887030d66 0x2134422885910a2 0xa9c15882ad0536 0x1d4038807304ce) (w 0x5ac42483db1102 0x77c4284071820a 0x2114432803d0fca 0x1514232844f08c2)) (q (w 0x5ac42483db1102 0x25e42c886d020a 0x1dc0d68b6b14b9 0x306c198407780e6) (w 0xdb4295826f17f2 0x399442e8851108a 0x219422b8ec108b2 0x187442a82f900ee)))) (q (q (q (w 0x21b442c809710c2 0x21f403883210e02 0x1cc01f8041000a 0x16402b80550086) (w 0xf6c440854500ea 0x133c082816b1092 0x113c22a8e6480e3 0x154021803f0082)) (q (w 0xf6c440805900ae 0x217435f81e480e7 0x2204212886d08c2 0x10c03887e707b6) (w 0x15c0208059007e 0x84039886500aa 0xfc30d8868807f 0x144c0403f899e))) (q (q (w 0xdfc46e404192fe 0x31dc146886e8087 0x17ec41440558332 0x20f4300882880af) (w 0x15e02b883880b3 0x1c625884251049 0x16641a800500b1 0x20a422786071031)) (q (w 0xac295882880e7 0x10f439a871f0057 0x1094410882500e2 0x207401680310c42) (w 0x1c602c83a500e6 0x1c7c02c83a50055 0x207401684430e6a 0x2092015c03100e6))))) (q (q (q (w 0x84015802d88ba 0xac25d802c8057 0x21040108073103a 0x118440a402b80e2) (w 0xae02b80210056 0x2a92016c2df0119 0x12d426840318a6a 0x115c2a740579022)) (q (w 0xc8c06540598c2a 0x2632038c9eb07e2 0x1ce2a6896f0f22 0x1d624e85b50941) (w 0x1de130823d04b9 0x249a04bcad91bd9 0x223a082c92b0622 0x2cc580416b8fca))) (q (w 0x25cc4a68cf71156 0xfc53e41ad934e 0xfc0be41e58056 0x8f601f867282fb) (w 0x1a3a127c03f0ced 0xfc022427d807e 0x8b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14228062292),(1,139101912670389),(2,16980582641),(3,1072084487135500449676905406486),(4,77380587593328782959190185),(5,572017631923200022),(6,27506272422468054115672089),(7,8634058117330259861685),(8,15704498285),(10,13825851550),(11,16711630906),(12,153941828894725),(13,136903492550680),(14,2048711556803578913924463196241926),(15,1603340847951945733),(16,212),(17,1540284404982276166),(18,128658363621485),(19,11806208974138999431207),(20,29962032548588044495339994350610839550421675147270),(21,7),(22,9335011870834282635417),(23,1206602423431172960960229930922540693199038389625271024800806801113092),(24,111225640025578960065405001),(25,7139687984254222902068024583610393),(26,873798943896756375),(27,1121528813870030941),(28,1053952271551668296),(30,13423018121),(31,17),(32,1139530560546144346),(33,1008923976355536948),(34,1842014031989407748),(35,8744797139563191902377),(36,855785096552456355),(37,2515206976177037316018260806860804),(38,1121528264315895919),(41,13691617436),(42,1044962119425368233),(43,7748474750543999150121340428476513),(44,77380440014875343373926568),(45,77078208523943437877567657),(46,1121528813870055605),(47,3800421132487614603289),(48,959366237774971033),(49,959373385405841557),(50,14630723674),(51,959378883769442473),(55,913664128461906171837857210393),(56,631424683563845672661119426712),(57,5050914270235864527430789028601911),(58,8301994212053134778540),(59,7896035226495579611288),(60,12987079838375816536096),(61,864779649745617045),(62,96718677764131257345040425),(63,314470926117869361512107810857),(64,13020446739),(65,5132046388157991830479959915593896),(66,2096688871187092144118453718871925122102100912309092270084),(67,118779765975004035110010884),(68,128655813484653),(69,767590531287221683572158758999),(70,959370087005331609),(71,873787398487720084),(73,25577427273711045072709568293679262016402840682500),(74,8486331036854419472534),(75,14130701413052154830921),(76,9335115474518916210876),(77,873787398084059159),(78,8892344059559786389657),(79,4685909891719534985238),(82,17780270328602092265278209970992627716),(85,136355548954729),(87,11437553313642614874137),(93,10256632915856673923090),(94,10256777044239291965461),(95,873798943896707223),(96,968378385771700377),(97,7140032174809002039936242764709980),(98,968380583385489559),(99,968380584794800279),(101,963859941059395735),(105,1720444882751332383),(106,84628386334130859327799304),(108,29319919505397766619922457),(116,9335115474518916210869),(117,2039961),(118,103371643980144692064665687),(120,14631207002),(121,28683162828666156985474082927229408600369316020228),(123,12986944728738532925465),(124,12987016787982039982109),(125,12986944728736788094997),(127,123156108107928),(128,479136349937748310581725045918251253547012),(129,628949710548714122194229330044),(130,1008923977160843328),(131,1008911882332151963),(132,1008927823371681944),(133,864795044787560597),(134,4868253712239013768110735884771353),(135,1474685),(137,2292184661341127278006236992774185),(138,7140002461225744641751078660718657),(139,7139938079275577347052124758589526),(140,111225344864155832655814697),(141,1616848896913907734),(142,136905305702511),(143,1085498367583641769),(144,1044962119492493478),(147,113262651236535),(148,42374193282393029844395479020101501080),(149,7158196977199247179924),(158,12618392685120787824727),(161,7748459892241065629592675813302334),(162,2040023),(166,864788446912544936),(167,1008894837821505688),(168,41875225666782610009982489779093307516),(169,572004985794191385),(171,1950081730946039843),(172,633893008114343298656281952408),(173,75264524655613617875427382),(174,1540281106178498585),(177,38386973850978080128409625),(178,13355951676603928895533),(181,445704358009792146591522938932),(185,94569275629730),(186,98967590576290),(189,75264155491030419136331912),(190,255039224581425708654999519236),(192,554663031953090617387768807524),(195,16912810024),(196,314466089787212432411596234777),(197,1121524965579645097),(198,31240734967997189591252155164250556077986669445124),(199,38387564160299237716172841),(203,1121528264315855017),(207,17047691390),(208,314470926191642823709529079856),(210,1121528813870129336),(211,21103624326281795989844930436823982100),(212,1139516820879220900),(214,343043510440666787588961743868455994245175),(217,732891938021772498227228344345),(225,9335137998564702724284),(228,136903492665416),(229,945858734197184459760557088840),(230,343041848662283141201776556261534403010647),(234,767595367802183902929842208827),(235,1121527164602605737),(236,1053946229137195179),(238,1008923976489754678),(239,5050914272654343716297658902847624),(242,856686849419560108615469981700),(243,128452316392185424108691497),(244,5213153742139295070122232398553224),(245,42540184515161372647941853069813596328),(248,1445795135006425150),(251,138555176951894),(254,3837386689776091471910),(256,1144042963648618607),(257,210015244501039),(258,130870278536229392593797158),(259,1008927826593300680),(262,76473745578086434208088216),(263,633900564601858804672802234536),(264,4685981958111075426377),(265,42540184500305789576100482492153725096),(266,131405465510039),(270,2576145827362085657847992926584905),(273,111225344864161332294328365),(275,11216124826914795126824),(276,7379562404181669642273),(277,61662338058802992224895112),(279,14456936645532034035208933836733857796),(282,1080961229026295973),(283,1008921229322191048),(284,4868352778877179779426981237825672),(286,1747438439814627332),(287,1677910021),(290,9371999958216127406176),(295,1769956437951479812),(298,959367338091905177),(299,1080992568865316964),(300,11437553315291882373142),(309,810731500172943415),(312,819747499278868537),(314,864791195288543289),(316,1080967826297438376),(317,96717644530288698296016921),(318,1783467236833591300),(330,5192851514010108884824865518108828),(334,1153058409375260825),(345,623967723556192930935857438775),(352,42540427909025957629692010069914615960),(358,117104230047765),(359,314470926191611288615056269353),(361,5152356036371811867961869806772393),(362,628949710548714126588383207527),(364,11474446824332170059831),(366,1121528264315641967),(368,1121528813870047413),(369,112163139592373),(371,23021148732786071810870347517803806950508277866521),(375,1080925489730412631),(378,96717644530287048156061721),(381,9298240000213807407177),(383,16712081588),(384,109416936800678585322790954),(385,1148554810352263366),(387,1720444884227678255),(388,118479416146543790858043398),(389,14093884491595489140783),(390,117572721930475793989894150),(391,14698414144),(396,9408974497960619925628),(397,918840439003750548),(398,4685981958111478079561),(399,42540427909025957629692011169694679192),(409,2292184664666115886695801392857120),(410,314292913954105590373636519273154674874235634921291780),(411,5192925804921273150664215358734510),(414,9334921801040624099485),(415,959379434129375427),(417,2080894),(423,103372455717966319086174278),(425,75264155630643657657573528),(426,38386863152495940558200857),(428,1896056129751384131),(430,13356014728647979868234),(431,13872771290928862003265),(434,16979411044),(436,103372012996108550056837190),(437,1121499673590669460),(439,38386752472034797104324633),(440,11953940565911115702338),(443,112163609419939),(449,12080971816),(451,8782516118614831367528893548584985),(452,13208364209916567281731),(454,314470926191660845252984823849),(455,12027736546106405347394),(456,38387564200851428122222665),(457,9335119981415266427049),(458,106390158162094171938840649),(459,14093884491596361900119),(463,1085495069049020623),(464,7932973754488771240105),(465,1035945575865450695),(467,16979361882),(468,64684615736876561765007454),(470,1139534415615500477),(472,981902375034585183),(479,1121528813870031017),(481,8781650092016235233475),(482,5152356025791718477266733144965214),(483,945862965659067179826431131707),(485,138553095659610),(486,279804977834532940315026071577),(490,64987621986560912378994857),(491,1585320401457225760),(492,9187523489932235276340),(494,7140002459412134551400252061745176),(495,38386973832963681618944025),(496,1035937873579024457),(497,76775940112491887096348694),(499,195720318353413),(501,117269973957727574904930308),(502,39881505382419347212718566325372313702),(503,115457101728133599696740407),(504,1121500773102297254),(505,7859200291192307990687),(506,210015244378174),(507,2040009),(508,9445818463007429746864),(509,14630469685),(510,122609439637699),(512,1139516820879220884),(515,4868367632043137927903439725592774),(518,12618009845614806229017),(519,12987070831177568460873),(520,275380615581339697792283261488201052227716684684771332),(521,111225344864159682825822285),(523,12396716465226540220488),(524,4685968450062046019646),(529,4422015958177634160594281398992948),(530,2040033),(531,554661822215587239716572627038),(532,5050914270236012560800571630010421),(534,85),(540,7464521016093097188125774514569320),(546,106115154436265),(548,122060219670551),(563,864791195288797241),(570,1144045712696983711),(583,12986944728738130665545),(584,29319845736439719253172249),(585,75263528355776758612803736),(586,123710025162926),(587,573077880149009802865166336182075677179995),(589,115461787683056913834795062),(594,38387342844427242343948358),(597,2031803),(598,1720444884026400827),(606,1540284404713578527),(607,263407994023348316399472392850736427752582140523495428),(608,1135044009590227030),(611,5050914270236012560800576193822782),(614,1540300897388191817),(618,1144037465621479638),(619,93696436884974090198638617),(620,14093884491596361850967),(621,14630756442),(630,14630469717),(631,4103609361200748181758165386184803817783263236),(632,633893310345870262656795377840),(635,12987079853770187432016),(638,7464421968192137669240746486276137),(645,1139547607875887268),(651,9298167925029462835233),(652,109959283810407),(658,16643981418),(660,136352864542825),(663,136355549610089),(664,136355549347945),(667,136350717059177),(678,136905304703000),(689,9150665994297548857451),(690,572007186294161470),(702,111225787599531549472956457),(705,572007186294095894),(706,77380144799411771899748512),(707,139104127639708),(708,34156213174254881401921609),(711,115461271246285946663985246),(712,2535581008154782303482700324364329),(714,14462751801482010001480),(721,111234383782268798545731663),(722,16643981370),(729,7464555680227807377270070825549914),(733,132507192058014),(738,1144046262788374758),(739,11437553330685716389913),(740,1144037465284968543),(743,9298167939327274745951),(752,5192893616968946841758949233229992),(754,1044962119425269913),(755,16643981402),(760,1008898683091886176),(762,1148554809747972279),(766,16644030584),(774,14757953771298844475444),(777,767592344675951105515920867415),(798,14610172612439680614406),(804,14093884489946221781051),(824,14351864145614343290884),(828,14647012050793696116740),(829,14794586003383372529668),(830,14794631044877875544068),(832,4685954937063872380966),(833,32154284995056160291867726638441184718714346455044),(834,31133418937808200237916192),(835,3547457),(836,1148554810351870121),(837,11806208973589176557600),(841,14942204997467551956996),(842,1932058535269662739),(843,14351918195407746891782),(845,628948501401533575382005121144),(846,8523323609692205654185),(847,15053101676478197301300),(848,77380144655277889508679840),(849,14499699354266910752820),(850,3514711),(853,3186967),(854,3252503),(857,3449113),(859,3514649),(860,3547417),(861,14351972229807048187922),(862,11437553318590484504614),(864,37782732329135543350272032),(866,3137851),(867,99135754459968184181399577),(868,3383643),(869,1044962119492493481),(872,3449129),(873,13208364209916567281737),(876,3416379),(877,3416411),(878,9371954905718522077256),(884,3449143),(887,3547447),(889,3219787),(890,3285317),(900,1153058409375244457),(901,1139547610493231285),(902,76774833289798980481515542),(903,14631469146),(904,15704465514),(905,130303403532450),(910,3449161),(911,3481929),(912,12987016787982039982112),(915,72846082666534654589804701),(917,8264970106869923430552),(919,75264118597542821405933727),(921,210562785665046),(923,1661881595122647120),(925,117658147291287),(926,16913072200),(927,7139687984254075278576939054931993),(929,279805582297442758076719095881),(930,1144028117692047546),(935,11437553315291949621286),(938,196271349153854),(939,3449189),(940,3383639),(942,1148524020133961894),(946,279807698323514006692013097033),(947,3416427),(949,3481963),(953,122609372487854),(957,3023201),(967,194071923327032),(972,4686017992406457630776),(977,3137905),(984,828761848514101396),(985,1540284404982276118),(986,1720444882751512638),(990,8053252101),(993,1540300897656692758),(998,3449175),(999,16912924726),(1005,5571488720745113632830),(1006,1720444884026613847),(1010,4685909891719199383577),(1014,8560329699376321839267),(1016,138550680387638),(1018,1008926171687845981),(1027,1720444882952609847),(1029,14094177265709348806750),(1032,115461271264297046370148446),(1035,7464521016093318549077749914148888),(1037,1144019870952112191),(1043,819747501359702073),(1046,4169446102449645084745),(1047,959372835851509917),(1049,1139547060199948383),(1051,1144037465285902431),(1053,981902375034560607),(1057,1541621599501957116888347532460036),(1059,113262516822174),(1061,9150409311109021220904),(1067,132506654728361),(1069,819738703186133049),(1073,36573843403010711197589529),(1075,38387859366772105294831689),(1081,8855301945472603103291),(1082,855784546662473897),(1087,1080973868778971237),(1093,4685896380920317272089),(1247,1736825),(1248,136355549855849),(1250,8265006138417130242111),(1251,14094177263506634342494),(1252,12214804534),(1253,100063678832697),(1254,12885893184),(1255,15033376864),(1256,14462598659850004201478),(1258,3383607),(1259,130305551278274),(1263,3481959),(1265,1071984270166646959),(1268,13355951676603929239594),(1269,1121496924677259414),(1270,572019280922140745),(1272,1540287703517159503),(1273,572010484829044798),(1274,4685936918815998287934),(1275,1121528813937238197),(1279,1720444882952658999),(1282,1139547610493231287),(1283,3383679),(1284,3137913),(1285,562164749229097569010686127702842412154884),(1286,14093884482798926438455),(1287,227055460081734),(1288,139101912703165),(1290,139104396091548),(1291,869299193969549462),(1292,1720444883154198590),(1294,1148554809747972277),(1295,1040432681274646551),(1298,14093884482798926389303),(1299,130857387474983),(1300,127558852591655),(1302,1153058409375342761),(1303,1153058409308233897),(1304,3481897),(1305,1121500773102297238),(1306,1139543211641413805),(1308,76473450290568017609162921),(1309,2064505),(1310,1139516820946329748),(1311,1008926177660534879),(1313,77380587377136758183862432),(1315,932357836096700611),(1316,126457260343401),(1317,13909137799641668452384),(1318,3449209),(1319,10200981528),(1320,4685896368825085386790),(1323,4685981958111276752969),(1325,131954818482281),(1326,1720444883154165822),(1328,1540287703718486089),(1329,13208440776058035019814),(1331,84627500849882925092773908),(1334,5679629346613442856212455095451668),(1336,1148524020133961878),(1337,77380587593332631518388400),(1338,4685941425714630352969),(1339,154489907298366),(1341,70126220762173494508462216),(1344,6490925728341436600904028160196656),(1347,94569275646117),(1349,122607896027295),(1350,76473450493255292561400001),(1351,120960574455877),(1353,8818593132952688189590),(1355,99135754586078319932366856),(1357,1693419987324444697),(1358,77378373745326066475860128),(1362,111225344864161882050404425),(1363,1121499673590669476),(1366,1720444884026662999),(1368,886435798775245886820830740580),(1369,14093884482799194873915),(1370,105565196689472),(1371,1474681),(1373,1071983718196240547),(1374,210019539738718),(1375,3481969),(1377,1720444884228071518),(1379,111225344864161882050142249),(1381,1540282755446136857),(1382,231453506592838),(1383,12986944728738600329241),(1387,3449191),(1389,3137847),(1390,12987016787982040137801),(1396,77380439803184168507408544),(1397,3514721),(1400,9445818463005818880111),(1401,1693419985244192809),(1403,4058752127208505663558),(1404,4058752127208505663561),(1405,314470926080962364765501112393),(1407,1148554810351853737),(1410,1139515721300426910),(1411,3137817),(1412,8560329690579222208677),(1414,1121516168277606472),(1415,981901824808927304),(1418,1153058409979224233),(1419,11437274092115052650534),(1424,139103322218668),(1426,12988048112296238112800),(1427,139103053717676),(1428,963877533245440151),(1429,15121510078609214046209153087049875460),(1432,314470926191660845254394208311),(1435,14094177265709348806766),(1436,11585127268431583174682),(1437,111225344864161881848815657),(1439,9335137999663073337517),(1441,1058459725174702275),(1442,14228553812),(1443,136905372475561),(1446,1396207697464320022),(1453,1396146674501820463),(1454,77379554359468630784475293),(1456,314470926191660845255535288393),(1458,1540300897656692806),(1461,1724931989905735712),(1462,11437373172956055117849),(1464,202868419051582),(1465,21103076649220553042591711637287256068),(1467,1008921229187940551),(1468,8560329699376322068646),(1469,228706942304350),(1470,11437553315291949621270),(1472,314466089639638481471992668185),(1475,7140002462434670461387701423521886),(1479,109962438058089),(1480,2629947),(1482,8855473106448706035808),(1483,14093884491596361588791),(1487,6198790603742216781847),(1490,864793391560163391),(1493,115461271246285942704291899),(1497,9372026982012914884704),(1503,9150639029325103300719),(1504,1540282755445858323),(1511,99135754568063921825587208),(1512,111225861386504544165683241),(1513,1071983718196240559),(1514,12765583799854018551837),(1515,96717644530288698228908057),(1519,1720444882952659003),(1520,2892123),(1521,12654934852911363571720),(1522,1540282755446284355),(1523,792320012116377257676477235225),(1524,111225344855152482161369129),(1526,128452537793670347789967433),(1527,1646745),(1529,77380144857966262831554733),(1530,963840145957314651),(1533,18776927656597554358921924727409786884),(1534,6288116494234704843226664334442552),(1535,1540278906216013846),(1537,767592345487454656394670039081),(1540,959370087072440473),(1542,38387453524891684802379814),(1543,3468379733113595944985),(1544,127006881472551),(1546,1720444884228071486),(1547,1148554809680863401),(1551,623967723556233463333040611369),(1554,106389641527147773230243913),(1555,138552693194853),(1557,13355951676603929239626),(1558,1153058409375260841),(1561,869298094457921684),(1567,115461271264300344905031774),(1568,42207877511263988280740183489130135726),(1570,1693419987324641305),(1571,14093884491596361637947),(1573,12618144960200965808201),(1576,12618036870511374032969),(1577,38387564218865824484016169),(1579,16644751446),(1580,14362320982),(1581,117659824791638),(1582,14362771542),(1583,16913186902),(1585,846777897163497635),(1587,8634040058946050105430),(1589,1144053408607158367),(1590,864791194214801465),(1591,9408961000904961990831),(1594,1040432131384615062),(1595,1040435979809628329),(1596,1896125405561036856),(1597,927847638929694901),(1599,9445818463005819003055),(1600,1071983719337189542),(1601,17046683769),(1603,9371954865034578108441),(1604,1143983582705688649),(1607,15436062822),(1608,860287595661549730),(1609,6936804533563641110676),(1613,2064632),(1616,1008923972798808159),(1617,9372063005311704694879),(1620,8855473100956046852167),(1622,5152326321277028183824545457438814),(1624,115758816629146303980707865),(1626,8486511197879192567903),(1627,1008923972799012959),(1628,9372081019710214209631),(1629,16912908412),(1632,17047683198),(1633,1144042963648503908),(1634,2064564),(1635,959372836119945369),(1637,1794260),(1638,869298094457921700),(1641,5152326321277028228868244218740788),(1643,64382827035356422594650261),(1644,1794228),(1646,72846488535439421625344175),(1647,115461271246303540729077822),(1648,115759333183037807350177833),(1649,138553901613158),(1650,138554573144173),(1653,314474552489441271388800622617),(1654,2031835),(1655,864783495015989297),(1656,7121267470700773654676),(1658,846776247090618516),(1660,963883583378350277),(1661,1400689310483333182),(1662,314470018906905725240210792473),(1663,7768757160147872244516870396289132),(1665,11584848046354197815322),(1666,886437612311621326649788203072),(1668,918840439003709588),(1671,16644472952),(1672,2031796),(1673,131953475952752),(1675,1144028117624897718),(1676,846777347407716521),(1677,873803341943267476),(1679,7896044216645155479575),(1680,824258248953856148),(1681,57732997076640522871013512),(1682,115460680878417993920405614),(1684,1121502422705283220),(1686,39881586526911833659887368396125749296),(1688,8633941019887630368831),(1689,945855711513664509613915856992),(1690,9297996782744386895935),(1691,864793391560335423),(1692,948300457066335172313766887449),(1695,103372455772009519513567326),(1698,12214837302),(1699,846777897163530409),(1700,1873567270283206711),(1701,614076294640320205283031974036),(1703,106663500767381),(1704,1144019870951612479),(1705,8855301946572114747451),(1710,103371791617131180762841143),(1712,886434589628002243432791408727),(1713,1080990367829262441),(1716,115461049885357062149365854),(1718,7379562422875380580415),(1725,15033409632),(1726,7464506157789425626704522838376548),(1730,15704948842),(1731,38387564223372725263777840),(1733,2089140),(1734,14094393464882962882654),(1736,628944270603931833339567120488),(1737,846777347407683732),(1738,9372062987717371166783),(1741,16913268832),(1742,138554572701808),(1743,16913399920),(1744,123159530864736),(1748,9187347842952517140628),(1749,9298122893429356421191),(1752,756688308402659385),(1753,7600927854263769931926),(1755,72846488485888830205403332),(1758,77379554359467530467483801),(1759,72846082585455016682102953),(1760,115459500160689885913268276),(1763,1148545463831945391),(1765,15385093524711979917386),(1771,9445602264932588757152),(1772,16913317990),(1773,9371999958214516793416),(1774,9371999949412451016790),(1779,7158165462447820128407),(1782,13208364209366677250121),(1783,115461787800107072766091351),(1784,126455917813862),(1792,1053941276435390516),(1793,16107602032),(1794,117661972725846),(1795,16912678936),(1796,9445818460807668277424),(1798,1153058409375260853),(1802,633898146602654643219580125360),(1809,1080994218401947820),(1811,53175285961234361156121588086444720160),(1812,14093884488297558581335),(1813,13208364209916566954019),(1820,13208377724013984276553),(1821,3468379734763064713241),(1823,12885925952),(1826,14363033686),(1829,1080992565644075062),(1832,39881586512052320767615124269418922049),(1833,14228570166),(1838,16913006656),(1841,11474739607242592477278),(1842,30226023524740091458338844),(1843,2974039),(1846,15033860192),(1848,945858734197292558247181410376),(1849,1139547610426122409),(1851,1144046262451822692),(1855,1121528813937238199),(1857,41875225622210118322929122830229217374),(1858,39881586512052321653130922690618368094),(1863,18481945347266432365484630946979297899501803696973760279134212),(1866,1544788004810915872),(1867,13423247432),(1870,13614206093635862962250),(1872,684602125451796513),(1874,16644571200),(1875,1135043461243666541),(1878,1153058409308135593),(1879,12886376512),(1881,108207125960685133325140041),(1883,126457259958377),(1885,7084306412612870471737),(1886,9150269673678358126647),(1887,16107118704),(1888,136904701305001),(1889,1153058409308160169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2223197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19f213fc03f0d25 0xac34b42d1807e 0xfc31e4311807e 0xfc4e843218056) (w 0xac33843238056 0xdfe015867886db 0x2dca1d5c02b0cf5 0xc221dec03f0056)) (q (w 0x72184c02b007e 0x282a00ec02b007e 0x12a1e8c02b007e 0xfc186404b807e) (w 0xfc595430d8056 0xac34143db8056 0xac01f8bfa8807 0xac01f84108837))) (q (q (w 0xfc0158e8e8823 0xac01f8028887b 0xac01f818c8053 0xac01f8084831b) (w 0x4060158100810b 0x24a1f5c03f07d5 0xfc0434093807e 0xfc01580a4810f)) (q (w 0xac01f80f2814b 0xac01f84be81e7 0xfc015833488ab 0xac01f822e866b) (w 0x8be01f88428057 0x2a017c03f005d 0x25ac4bd88a30166 0x25cc60f894c807f)))) (q (q (q (w 0x11a602f894288b3 0x8f222cc4591195 0x144ce448d8622 0x17c447449d9332) (w 0x3032250c8d911aa 0x18244ca44b985e2 0x132e309896a897f 0x133e49687e5130d)) (q (w 0x4fc09c86bb0479 0x4ae062812a89a3 0xafa269c44d0041 0xef432587a70db2) (w 0x1d9c18044e987b6 0x8be208822e8603 0x328c25886211301 0x23a208c98f12e2))) (q (q (w 0x5dc25c40c5818a 0x26b225cc26104be 0xdc2281c11d0ac6 0x112c4b4437187a6) (w 0x17ec1d343d38b92 0x1b145ef43a79476 0x24544968ba5057a 0xa1452586108a23)) (q (w 0x1e3c39045238282 0xa1422689430a5e 0x183c22888a10282 0x14da2a1c999130e) (w 0x184405389c118ea 0x183c3e68a4d0f66 0x89c29d84168a9f 0xafc36f872903a2))))) (q (q (q (q (w 0x11dc16380870ba6 0x1394273832d0662 0x1b6457586870c22 0x1e9c3d687af149a) (w 0xa140a08ab30f52 0x24543f1892d174a 0xe9c1db83b90bf6 0xaec23b81e4882f)) (q (w 0xb5c2b1c2bd0a77 0x59416883bd0dee 0x1b6436d876717aa 0x266473b8ac30f4e) (w 0xca4172863f0cc2 0x17e44c385c9082e 0x24543f184710bfe 0x185c4cf8ab70c3a))) (q (q (w 0x18644cb83b70772 0xb5e2fd88a1074e 0x1f8c1d3853b0a21 0x1e9c36d86d9174a) (w 0x17ec48a892d17be 0x114422582d68653 0x147c1c745118042 0x26645b28c450a6a)) (q (w 0x70c38b87cd149a 0x2f7c16180870f52 0x117c49683291142 0x24543f1802101d2) (w 0xee41dd8ab70c3a 0x25a430c8997076e 0x185c4cf85110762 0xe3e1d384710bf6)))) (q (q (q (w 0x74c18880b506d9 0x8f41de82bf03a2 0x28f41618328816b 0x18644cb8ab70492) (w 0x147e2fd8617133e 0x202c4e68a0906bd 0xa9414782a1171e 0xb5c05084630a3e)) (q (w 0x267c28883b1071e 0x17ec010861d0c2e 0xa8655b83a708e2 0xb5e0fa801302e5) (w 0x93467a838f93ae 0x840508463086a 0x1c4c2a08b088a23 0x219c009835b132a))) (q (q (w 0x230229ac94313ae 0x100418d88fb06aa 0x14d422d8987082e 0x9341f281f50b26) (w 0x245401084350a3e 0x14444508619132e 0x17ec55b82a10c72 0x14d60e9802a8a3f)) (q (w 0x1d9c2ae853b83a2 0x39dc561800b0f4e 0x147c0518a151332 0xeec1dc85111142) (w 0x8430c8639132e 0x159c3f18ab7074e 0x17ec48a89690542 0x185c660451f8c82)))))) (q (q (q (q (q (w 0x147e307851f0ae3 0x164e30883930a6d 0x15c228fc61d0a3d 0x17ec307851f0762) (w 0xf4a28fc3a708e2 0x147c21b84710c2e 0x16761d385fb0042 0xf4e010843707a5)) (q (w 0x17ec010844b0a85 0x105a2a1c5fb125a 0x112c4cb89870c3a 0x185c4cf85430b02) (w 0x147c22888a10542 0x105e2ce85fb0042 0x2452025c1e10095 0x185c4cf83050c3a))) (q (q (w 0x29342c945438bf6 0x191c3cc87a9132a 0x228430782770a86 0x267c4cc802108a2) (w 0x9de2fd8ab70c2e 0x250c3d58abf0061 0x265c73b844d1586 0x23ec20080a30b0e)) (q (w 0x159c010898704ee 0x2adc30b899f1332 0xf4c010844b0bf6 0xe3a018c5fb0c2e) (w 0x342418d8435089a 0xc42c58a150146 0x84150851f082e 0xc655b83a708e2)))) (q (q (q (w 0x2bcc5ea817f0805 0x293436d8aeb0e9e 0x1ea43d387ad0dd2 0xa1c14588fb100e) (w 0xedc46088a102b2 0x19c66389150772 0x198430c861d132e 0x129c00187e30462)) (q (w 0x17242e68b2703b6 0x185c4cf83a708e2 0xc424f8987156e 0x15720bfc5fb0042) (w 0x7942bf80e5061a 0x1b6c3b3877108f6 0xb243d3823d008a 0x24541db832917be))) (q (q (w 0x17e430c861d132e 0x2c9c0ed84830fc6 0xe9c23885c90b9a 0xc424f8617133e) (w 0x17ec0bf892d0042 0x261c56788a084ef 0x1eb457584510543 0xd9218dc5fb0042)) (q (w 0xca62fd89991586 0x24b4307831b0ae2 0x185c2e4431b8bf6 0xe9c238831b06cb) (w 0x84018849f0906 0xd9218dc5fb04ee 0x3dc0804365893e 0x1e545038aeb0406))))) (q (q (q (q (w 0x14dc54d41018f16 0x40608080671182 0x2adc30780211142 0x17ec4c389990fc6) (w 0xd9430b899f08a2 0xe9c23882770636 0x2c9c0ed84a70906 0x17ec0108031093e)) (q (w 0x129c0018cc68407 0xc6e0108031156e 0x228430b8101133d 0x183c0bf89990636) (w 0x2adc25384830fc6 0x28fc4c38b2703b6 0x17ec10183a708e2 0x4060108031093e))) (q (q (w 0x23ec13b854f1331 0xa8414284910e96 0x25a455b84831142 0x80c1d38471147e) (w 0x127c4c38101125a 0x4062fd80210062 0x2bac56e84631285 0x120c4cf83290f5a)) (q (w 0x9dc4cc8101130e 0x84018849f147e 0x17ec10183a708e2 0x11dc05a40318c2e) (w 0xedc0b281e50203 0x233455988b282ff 0x12d402b864283cb 0xc44ce405788e2)))) (q (q (q (w 0x1fb2018c5f90bf6 0x10dc0e641938326 0x232c1df8d9e839b 0x11844a685330a56) (w 0x26e40108cc5133a 0x11844a642038062 0x269c010899d0a36 0x80e01889b90406)) (q (w 0x250445f85391319 0x2e94314897884ef 0x267c0a089f50d82 0x2d1c57f8995125a) (w 0xa863008987077e 0x14844ca81e903bd 0x383414882a11332 0x119401e88a108ba))) (q (q (w 0x8428a84611286 0xb8452d431b8c02 0x118462f831b1492 0x326c6628021089e) (w 0x292402e8a5a8637 0x25e2194c02108c2 0x133c248819f0c42 0x25a21b2c987125a)) (q (w 0xdc22e8365089e 0x228415188fb0042 0x292201bc6010552 0xc6c010803708c2) (w 0xe3e6628c9b0652 0x271c00b86290761 0x1ba438187a900fa 0x23ec64d899f0b8e))))))) (q (q (q (q (q (q (w 0x317c3008999125a 0x10943fa8364874f 0x115c62f83a70c42 0xaa4450838f14b6) (w 0x331446083290546 0x180418d88fb1936 0x19b431087f48553 0x1bcc191432986ca)) (q (w 0x13dc1cb830b0782 0x4dc3a587a9081e 0x27b456580d90f9a 0x105419483d90976) (w 0x261c64d86051332 0x133c4cf430b8c02 0x22841858b4715fe 0x11944a1845d18be))) (q (q (w 0xaa42308709089e 0x326c662831b11f6 0x145401082030c02 0x12ec5b58bde8407) (w 0x1c240a08653133e 0x250c52d88a1082a 0x5c002846108ca 0x261c316849d0c3a)) (q (w 0x1c2c496802108ba 0x133c47d42a98a2a 0xaa615489688617 0xc6e44b852b0a99) (w 0x25143f281df11e1 0xca64a08923127a 0x268c3f281df1201 0x14ac4c6893312de)))) (q (q (q (w 0x194c0cf831b0652 0x296c01e82a70e12 0xaa4230846510fe 0x1c2c010845d000a) (w 0x77e010844f0a2a 0x840ef844d0a51 0xc8c043804a8553 0xcc419681fb01fa)) (q (w 0x94c272807907ae 0x1ba45758687015e 0x27fc3d487ad0f5e 0x1544818d9504de) (w 0x263c41989350282 0x18b428a865f0cc2 0x252c30b87f30476 0x8422880311152))) (q (q (w 0x21c191404b8406 0x1a1c198832d16b6 0x2acc3d487af0dd2 0x3f613782f90282) (w 0x240c07e844b131d 0x33043f9893500aa 0x260422888a90c2e 0x44430e891d0c36)) (q (w 0x841cf8857002a 0x19c704863e81fb 0x3f417283930466 0x26044d683b9076e) (w 0x2694025861b0c32 0x252c299851b1192 0x26cc30b8cc109a6 0x266c28a80210552))))) (q (q (q (q (w 0x12e018820303be 0x19c02384a70c7d 0x146c46489a5008f 0x14bc4a586610a66) (w 0x11a07ec2e51336 0x494395404785ca 0x27043508a390012 0xb940ef8021008e)) (q (w 0x240a137c29f17de 0x140c02a83e30166 0x22a413786611382 0x19044b8851517de) (w 0x9be01081df01fa 0x18fc593823102b1 0xa2c05182a9942a 0x25c41aa89030802))) (q (q (w 0x187448e866105ca 0x116c194c8a90042 0x232429b89b3198e 0x25c423884c504de) (w 0x840ef80fd05ca 0x12c30d89810c32 0x3f610181df0062 0x2aa137c0a119e9)) (q (w 0x36dc02940ab83be 0x2c9c0518433142a 0x240c1468d470492 0x8422d898f0fca) (w 0x26021c7c031076a 0x240c44584c50c36 0x252c28d89a500aa 0x80c28a88a9071e)))) (q (q (q (w 0x2ac137803112e2 0x24d4025899b0042 0xc410181df01fa 0x10fc04d82bc8157) (w 0x1843e686d902da 0xdcc52e87a90f4e 0x117c21a898f0822 0x24d417c84a712e2)) (q (w 0x212030c0210142 0x13941ab847701ea 0x1b64575843b057a 0x1ea43d387ad0f9a) (w 0x10440a08a5d02a6 0xbe44b887f3131e 0x21601888a9126a 0x2694481819916f1))) (q (q (w 0x131428d83731116 0x10844c0894b07d2 0xed42c5861b08b6 0x8425389710a2a) (w 0x26e01888a90406 0x21404d845b0a5d 0xc48e83cf00c2 0x8405582c305be)) (q (w 0x3f449a804b1336 0x186018820303be 0x129c2c583751b6d 0x24414081a6810b) (w 0x247423184351152 0x70c30e8981131e 0x10d204dc0210c36 0x8404d8a150146)))))) (q (q (q (q (q (w 0x14cc4a585371366 0x26e0ef899b1192 0x93454383af0a1d 0x842c68a150146) (w 0x2f5417a80a48157 0x54c36d81e70d0e 0x1e9c3d587af1152 0x24745598463135a)) (q (w 0x26044c784110c32 0x2ac30d81c30c3a 0x25c43f985150136 0x269407e89350096) (w 0x252c04280030a3a 0x26cc4cd88c90a66 0xc40ef80610a6e 0x2161018021076a))) (q (q (w 0x2bac56784631151 0x187448e8bdf0f5a 0x120c24f898f0822 0x2324299894b010a) (w 0x8407e893500c2 0x77c018804b1336 0x185c4dd404b8406 0x80c01881df0096)) (q (w 0x14ac23088d48097 0x84002860911ca 0x3643108a3e80c3 0x24b42678141033e) (w 0x5ec47d8e73130e 0x11940c988a1007a 0x250c2908415132a 0x12742278c5d07ee)))) (q (q (q (w 0x117403089870c5a 0x296a030c0210a2a 0x343c002806108c2 0x80c01880210096) (w 0x23946a984288097 0x233c0b588d880c3 0x26e05488a8810b 0x752042c08511a5)) (q (w 0x1eac3748abf154a 0x1cdc55240ab8f52 0xbbc4b740d9882a 0x2394304849c81eb) (w 0x5ae300818081fb 0x11843108a1d039a 0x113c62f846508ba 0xd9447d41818042))) (q (q (w 0x73430087f51142 0x317c232845d08c2 0xd520d3c021089e 0x228446088fb1942) (w 0x180465c83c4839b 0x67c62f8017039a 0x77e1528c92839b 0x1cfa0f3c16d1a41)) (q (w 0x16b47154203882a 0x3941ed80e3014a 0xbbe1db83bb0096 0xba1abcd6112cd) (w 0x2f0434a402f82ba 0x74c1b680e502fe 0x157411e841b127a 0xeec1dc8bd50446))))) (q (q (q (q (w 0x10e41f385d7154a 0x1f343ab87ad0b66 0x1e9c3b386db0db2 0xd5c3d58abf0826) (w 0x36343d48ad71562 0x250a0aec04b106e 0x26544b48a3f15f2 0xd963bd8aa48447)) (q (w 0x24f4552877b0405 0x259c4b2801b124e 0x12c44a0438f88c2 0x32d408a439f927e) (w 0x1eb4575844f08c2 0xbe455a43a7800a 0x32a21d7c017174a 0xf06002844f08c2))) (q (q (w 0x3764450846918bd 0xf4e0108461028a 0xf66031872f1651 0x24f46ed800b161d) (w 0x173c0fe43e38042 0xf9e4d3894d12e6 0x25344b985cf15f1 0x10546bd4403934e)) (q (w 0x61a207cd9f05f6 0xa8c5a3805d07a6 0x25e431282dc87a7 0x1d2c3d484f7155a) (w 0x250c20a813d0f9a 0x367c62f8d9b1942 0x51466283d30c02 0x133c703413d8c02)))) (q (q (q (w 0x316209ec13d0c02 0x2f5402242dd828a 0x15a42b786db0d3e 0xedc5618b310f4e) (w 0x20dc4b28017082a 0x18744b7896d023a 0x25cc00286190c36 0x84215823b05ba)) (q (w 0x137c320804b0062 0x51449e88f50fb2 0x139a16ec14518ba 0x10540b280f9045e) (w 0x1ee42a6889d076e 0x2b2c26684bd1aba 0x1f343b38abf15d6 0x1ea43d387ab0f5a))) (q (q (w 0x47400b83050c9a 0x1430c861b0c3a 0x472117c4bb0096 0x5c31381ad00ba) (w 0x1f343d48a250c86 0x22ac0818acb0546 0x12c1178cc5027a 0x12ec26f8641028a)) (q (w 0x4f44a641ad85ba 0x8be0d682dd09be 0x8bc00286191ce1 0x225c56587cd0f52) (w 0x12ec26f8145035a 0x40456e41ad85ba 0x1d9c5758bd502ca 0x1e9c3d686d90db6)))))))) (q (q (q (q (q (q (q (w 0xedc1dd83970016 0x47447b801713da 0x186c30e890111fe 0x1f1425d80050c32) (w 0xb740d688f10f9e 0x8422e88f88203 0x24aa117c101035b 0x12b216ec02108ba)) (q (w 0xb021e9c5c715b6 0xa8c285870b037a 0xb7422e865d041a 0x33f216ec0050042) (w 0x117432088dd106e 0x47430d802105ba 0x5c18280050c32 0x186408e83d30c3a))) (q (q (w 0xb7630e8017000a 0x8416e845d113d 0x40409e899085bb 0xb74010845d045e) (w 0x4f60808145045e 0x51409e842512cd 0x2282080c0eb0202 0x1ef4575821b08aa)) (q (w 0x1eb40d0856903c6 0x105403f83b90016 0x31746c280f10c86 0x12c0188e6d01fa) (w 0x5143208837023a 0x1094002862d01d6 0xe0c66286190c36 0x4f60808ec11d2e)))) (q (q (q (w 0x12c66986090445 0x47430d8641028a 0x4f466280050c32 0x6f418f413d884a) (w 0xa440d4865d041a 0x298408b41bd800a 0x5dc4f580a707c6 0x341465683a709fe)) (q (w 0x1f3456b8aeb06ae 0x6f45d587a90f5a 0x4f402580310042 0x1430c811d0202) (w 0x186c41b861d002e 0x8423281450c82 0xfc20f1c02108ba 0x7f43d48177157a))) (q (q (w 0x12ec39e8a610f9a 0x88e62f8d9b1bb2 0x51402581e3084a 0x20da0f1c101027a) (w 0x88a117c4af0902 0x8422e81450096 0x572111c101027a 0x2ac46828b870ad2)) (q (w 0x1ea43d68ad715d6 0x20dc00b8bab195a 0x186c30e870b023a 0x117411180050c32) (w 0x12c01081e308ca 0x57609e8641028a 0xda421d811712cd 0xd843e68aeb06f2))))) (q (q (q (q (w 0x10cc03187a90f5a 0x47441b82490c86 0x186430d870b0c6a 0xb841488641076a) (w 0x5140ae846506a6 0x4f4706802108ba 0x48c1a241e38202 0x36cc63d8015046a)) (q (w 0xd84249839b033a 0x34a4666843300c6 0xb8414883b50042 0x2f8a0cec3531d82) (w 0xde421f840f0076 0x317c39e8e07030e 0x10cc031822f06c2 0x12c1da80210862))) (q (q (w 0x97c053873b1b52 0x78c336819d0676 0x1194706835308ba 0xa4432081450042) (w 0x574760813d05c2 0x10cc1b041e38202 0x1ec403184930a12 0xa441da802106a6)) (q (w 0x88e01084651d82 0x1ec092812304bd 0x4f40a2822280f7 0x4060ae81e30202) (w 0x18840a2816b02a1 0x67c3118617084a 0x4f601084650202 0x185c0aec14518bd)))) (q (q (q (w 0x78e080819f02d7 0x12c4111c56b01b1 0x26244bd89a10912 0x46e08d86d2845f) (w 0x362117c22f1345 0xb763008a3f0fea 0x173c5658bed0e69 0x4746cf8ce505ba)) (q (w 0x381c02f8dd9034a 0x5140258d9b030e 0x187c30b84250c42 0x842328101033e) (w 0x1f3c0f1813d0546 0x1cf4080819f0c2e 0x4f6080819f0c2e 0x3dc2be813709dd))) (q (q (w 0xf443a3877509ca 0x2c3c4a484890ad6 0xe7c4a688b7128e 0x843e888971282) (w 0xb7209bc04b0062 0x18840a2804b19ca 0x187c08e8617084a 0x18044cc8101033e)) (q (w 0x8423281371b36 0x109430b8623002e 0x67c30f811d0c42 0x1bd41b841878202) (w 0x10ac74182e70c1a 0x264402580310042 0xb8c19f8de683c7 0x29c43ae819d0a12)))))) (q (q (q (q (q (w 0x4040cf83b5143a 0x119409e83530522 0x78c0cec1450042 0x26d44c189af0776) (w 0x2be411d8187134e 0x5c0108465026e 0x188421286170c46 0x4040cf861f023a)) (q (w 0x122411141878096 0x22fc45e88c503c7 0x1532111c8cb118e 0x227444f88a503c6) (w 0x12c11181871156 0x84232811d026e 0x185c30f8623002e 0x4040cf8621084a))) (q (q (w 0x2274258889e830f 0x29c08d822e83c7 0x4f40258a71033a 0x84232811d026e) (w 0x173c30f8623002e 0x5143108425030e 0x46e080819f0c2e 0x26342b584730b21)) (q (w 0x4de4c58977117e 0x894140856b0665 0x3d40a088bd12fa 0x41416581370962) (w 0x61c2e781e30236 0x18840a2804b023a 0x5c30f8617084a 0x1194080819f0c46)))) (q (q (q (w 0x504342411b8042 0x18043fa892d12f2 0x1c41ec87b0826f 0x4dc1f3817713d6) (w 0x366c39e8e071bb2 0x17432a8e0d0252 0x18840a2804b0236 0x4040cf8617084a)) (q (w 0x4f4148802108ca 0x67c30b814518be 0x15140c040718202 0x47416e84031d82) (w 0x366c39e8d9f19ca 0x514025807115fe 0x187c30b84250c42 0x3314080819f0c46))) (q (q (w 0x1184080819f0c2e 0x74c1b640718042 0x39400382bf0152 0xbd410f80a5047a) (w 0xeec3f981890282 0x1ebc34386d9076e 0x2acc3d386db17aa 0x1c4018898f096a)) (q (w 0x2d422889708153 0x29409c80e5000e 0x1fcc0108219043e 0xeec1dc803100e2) (w 0x2f5436c87af076e 0x12d455987a70db6 0xb0c60488e6816b 0xcc41978d0304ce))))) (q (q (q (q (w 0x263c010813901ca 0x13a2080c0710062 0xc340e8820502f2 0xaea08dc23d0622) (w 0x40408d81cf058e 0x2f5405488a9016a 0x1ebc36c86db0d0e 0xedc25a8ab30f4e)) (q (w 0x263c3f983b90776 0xc42f380710062 0x1c467640a980e2 0x1c43f98562816b) (w 0x13d40ab411b8062 0x7ec0e884e90aba 0x1b7c34f822703fe 0xb1c1628087008a))) (q (q (w 0x1b6c3b38bd50236 0x18b43d387af0db2 0xeec1db84b51566 0x10ac4c0862b0772) (w 0xadc2aa87f30042 0x1c4054898f0c82 0x154481413d8062 0x269410281850a82)) (q (w 0xbbc1ed80a5061a 0x8f41dd82bf01ca 0xc403887f3076e 0x1c080809a82af) (w 0x74c052837f0272 0x9f4473815703a2 0x2f5408d82c7058a 0x2b5c36c86db0d0e)))) (q (q (q (w 0x2acc3d487a70f5e 0x4f41dd83b7096a 0x2a446480b51302 0x1c44d987f3131e) (w 0x364c48140078062 0x934262888b02e6 0x28c4b888a90026 0x2854225851100ea)) (q (w 0x70c473858d0b16 0x1c401882c3058a 0x292009c021093e 0x39404dc1d1039e) (w 0x1fcc15e82bb01c6 0x25c2052c03100e2 0x1e9c5ef84c50896 0x18ac00980a50db2))) (q (q (w 0x26cc2aa80211302 0x190415b803100e2 0x17f40388ced000e 0x35a003c03100e2) (w 0x50414080d5017a 0x1c17c85fc8027 0x1c42d2803100e2 0x1c425540078062)) (q (w 0x335c0b981a8814b 0x240c51a858b1866 0xca41aa849f0386 0x185c4dd89711192) (w 0x326c1728cc71152 0xc40388d0f0042 0x129c2c5863e8153 0x26ec26280a900ce))))))) (q (q (q (q (q (q (w 0x185c330804105ca 0x8464d8d0f0c36 0x1c401889711366 0x2d61c284a48153) (w 0x24d405280a91239 0x2960188071000e 0xfba054c0711935 0x154470a40bd99c2)) (q (w 0x2c9c31b80670462 0x240a080c661094e 0x28c4648401017a 0x18fc2c58a1500ce) (w 0x12c01089a50202 0x187448e89b30cc2 0x343c17286171376 0x2a44198007126a))) (q (q (w 0x5ca080c03100e2 0x28c684843506ee 0x28d431f858b142a 0x46e17286610042) (w 0x31209cc42f0041 0x144a062c10901fe 0x375c0958c910b76 0x2cfa062c361018a)) (q (w 0x31207fcb770a0a 0x3fc2188d0902de 0x38540ac828b0272 0x129c59386370462) (w 0xed408080470236 0x331c4d98661014a 0x343c01080a905ca 0xc40388007126a)))) (q (q (q (w 0x113405280210896 0x262003c021014a 0x20cc10e40999422 0x185c4dd859b131e) (w 0x326c4cd85690896 0x252c003804b0042 0x296018807109a6 0x5941de817f0b05)) (q (w 0x1b6c3b3830117aa 0x166c26c87a70db2 0x26ec1dc83bb076e 0x187430b8981123a) (w 0x10444b887f30c36 0x1c4018898f014a 0x2f8407b40c5800e 0x31464d40f797aa))) (q (q (w 0x33ec26b40c580e2 0xe3429a4101860a 0x1fcc025856913d2 0xee430e891d1152) (w 0x1d9c2cd800b0776 0x2944b884d90f4e 0x186c4c086171376 0x1c01880710152)) (q (w 0x74c07182be8213 0x1a8c1d582d10612 0x1d9c0b281090c1a 0x2c3d380ad0db2) (w 0x84215823b09b2 0xeec1dc862d0fe6 0x2604003859b076e 0x25c430e891d0c36))))) (q (q (q (q (w 0x185c4dd88a9014a 0x343c01880710152 0x312084c0710062 0x31d208dc02108b6) (w 0x25c434d800b014e 0x166c30e89bb1302 0x269408488c9000e 0x26ec08d894b016a)) (q (w 0x2a430d89810c2e 0x1c402580a512e2 0x1c40188d0f0062 0x149401080c508be) (w 0x2982003c03100e2 0x2b5c71c40319d2a 0x2f443d183068097 0x29622e897680e3))) (q (q (w 0x2944bc83911619 0x67c1ef89288153 0x1874329865d002e 0x113c4b284db1306) (w 0x67a062c8f7014a 0x183c02086530152 0x25ec22789650796 0x82c11c410992f2)) (q (w 0x151463b81e914f6 0xf40628109077e 0xfec46d82a708c2 0x3ab407840c5819a) (w 0x187c08e4109818a 0x4ae30b89828237 0x25fa09cc9790aee 0x18641e5413d8b12)))) (q (q (q (w 0x67c09c813d023a 0x113c4bf89650152 0x4244bd80f1162a 0x2940628461127e) (w 0x119444e40a592f2 0x2592052c70f014a 0x15a42278b0f00fe 0x25e4307861912fa)) (q (w 0x254c0cf80a5117a 0x2964bc83cb09da 0x183c05280410795 0x10944bb404192f2) (w 0x136c09540418082 0x7b40e340a58082 0x1ab419040a9838a 0xa6405f8260818b))) (q (q (w 0x4261cc8b4281e3 0x4ae4a08eb31311 0x4e627e8aa5116d 0x188405284b118b1) (w 0x314009413d9af6 0x67a009c03b05ea 0x292062c13d196e 0x12ec258819f0c42)) (q (w 0x55e0038418827b 0x98a01bc03700b9 0xf406d81d70c9e 0x371c0cc805b0472) (w 0x16e2a286550536 0x11ea06dc0f51319 0xeec1ed844f0b9e 0x30ac0e981cf076e)))))) (q (q (q (q (q (w 0x125c00b876913d2 0x188405287f70c46 0x269c60b899d084a 0x59613c834881eb) (w 0x4cc482829715d2 0x173c4b984e3081a 0x17042e18319089e 0x30c32b8c1701ea)) (q (w 0x29439a87410e9a 0x22ac17d89b50c42 0x10944c8894d01d6 0x187c08e89af0042) (w 0x4746728bed134e 0x14ac21289910c3e 0x30e4da894d133a 0x3d60888bcf0919))) (q (q (w 0x544b9822103f2 0x17042e1844f0bb2 0x1d9c38e84970eee 0x1fdc0038c2b0ed2) (w 0x294243848b0a56 0xec21289910c42 0x15a44558c171196 0x86c07a4179933a)) (q (w 0x176400a89730442 0x1ddc2e085c3089e 0x1da43b3871d092e 0x15a408e817913d2) (w 0x14ac17d87f70aaa 0x121c24589b5133a 0x10944c88621014a 0x22ac60b88cb0076)))) (q (q (q (w 0x3d430f89ae81eb 0x2bac1018c2a81eb 0x17543bb877f0ece 0x187c4d7811d19ca) (w 0x188405280f5126e 0x10944c888ab05f6 0x2534075899d0a56 0x30c4d38021136a)) (q (w 0x25cc08d8af88187 0x14ac21286210b9e 0x267406189b5129a 0x30c2278c268187) (w 0xec06a40c3933a 0xabc22c890481ab 0x19544d386151cfe 0xaca07ac1450186))) (q (q (w 0x185449b89050562 0x19542a48a2d0d12 0x25cc21285cf0186 0x188c00b8621028a) (w 0x14343778b4c8237 0x2cc07a87390b6e 0x2944558151081a 0x46c21289910c42)) (q (w 0x30c32a861504ce 0x3ac0a28973120a 0x7ac1cd821281eb 0x10942db830313c6) (w 0x11e20a8c5f50caa 0x1c36380d7059a 0x1ce436d871f0d72 0x36ac29387310e6a))))) (q (q (q (q (w 0xec0a889a71a7e 0x17d4455846d0a2e 0x185413380f5053a 0x2942e780c30caa) (w 0x10944a681450c42 0x309a07ac11b1196 0x29c06a88ab08ca 0x23a43ae89eb126e)) (q (w 0x60c35c8609120a 0x34fc0fe873902ee 0x145429e899d134e 0x25cc08d88cb01ea) (w 0x253406181450b9e 0xfdc21289910c42 0x113c16a89b48187 0xe944d380c309be))) (q (q (w 0x3d422e8d9a81eb 0x3d4230873c81eb 0x86c575845481eb 0x6844f687ad0442) (w 0x339208dc0410fba 0x1eac55f8aa50c4a 0x26d44ce852d1322 0x253417d811b0c86)) (q (w 0x30c4de87f708c2 0x14b423288ab1322 0x10208dc9b5133a 0x189c1e241518016) (w 0x68c2328cb904a2 0x15ec5f441798186 0x1f3455f874b08aa 0x101a0bfc52d0e6a)))) (q (q (q (w 0x18c0c0c3c90786 0x2aec6628cf11b66 0xd3c3d98379014e 0x11844a682fb02fe) (w 0x13540bc8905052e 0x26444ce87f70082 0x165c0d184651156 0x140c4da85a70b52)) (q (w 0x26f44b98cb90236 0x10607a860f0186 0x1020bcc2d916f9 0x183c08d85030c4a) (w 0x30c65c8973137a 0x1042308e828083 0x26d4232899d0346 0x40a020c0c31972))) (q (q (w 0x1194061866d185a 0x15140f4817a8237 0x28a412c417b855a 0x27c3d483790dd2) (w 0x26f400b8d35144a 0x27e48285450186 0x189c314811d02a1 0x2414059809f02a3)) (q (w 0x118401e819302f6 0x232c2a2811b145e 0x119445589910082 0x30c4de897301ea) (w 0x40a020c44f08ba 0x117423280c3089e 0x27c4fb8cba813f 0x27e020853d04a2))))))))) (q (q (q (q (q (q (q (q (w 0x27c48282e11989 0xc3411e409f8082 0x5f400e81ae81eb 0x2a5c05680b101f6) (w 0x1c6c1eb80d501ae 0x283c3a386cf0d5e 0x146c25d82810076 0x12ec0fe401d8282)) (q (w 0x253428d80c3137a 0x27c4d3899d08c2 0xfc417887da815b 0x2a40e2817513d6) (w 0x2a614d843700ee 0x152405481770159 0x22ac3fb801d1196 0x36ac232803d0082))) (q (q (w 0x26f425d8a75086e 0x11844a6851b0186 0x7604f89a7133a 0x5dc04983f111d1) (w 0x110c39a89df0a02 0x2974178825f014e 0x1c6c54b8acd0f52 0x232c01d8a0f0d5e)) (q (w 0x7449b8b47052e 0x25346d5851b14ea 0x1fdc21b84bb08c2 0x10423288ab137a) (w 0x267404f89a70186 0x11744c8401d8982 0x1174081401d803a 0x10423280c3168e)))) (q (q (q (w 0x17c4654041803a 0x119445589730082 0x74482809f134e 0x84230894d089e) (w 0x106003835c803b 0x23fc478882d11f9 0x27e5ef892a8127 0x2652054c0510bc1)) (q (w 0x8cc6de405f80be 0x30e59f8b20815b 0x156a06ac4b109c9 0x211c11540fb800e) (w 0xb8c35081250292 0x1074210866b1b7e 0x46e6d88eba8207 0x11e20a4c3990785))) (q (q (w 0x1e743648175800e 0x1864230809282fb 0x113c47a80051202 0x113c26f81dd1ca6) (w 0x24e0d687cf1ca6 0x2a920bfc44f1ca5 0x2afc2e6811d1c96 0x23bc0a084e70e9a)) (q (w 0x24c6a289051ce6 0x3ac44888f9082a 0x14ac212817f03ba 0x3514482861911f6) (w 0x5fc1fb88f082ff 0x141df87f082ff 0x24e049817f1202 0x186447f8e4b00fd))))) (q (q (q (q (w 0x23d404988b111e2 0x113c23085cd11f2 0x241421280051202 0x241a049c0211a8a) (w 0x24e3e780930c2e 0x19605280651301 0xd1a007c627001d 0x2852052c233053e)) (q (w 0x19ac061863f0e4e 0x2642f584f082ff 0x60e210866b151a 0x60c50a85e916b9) (w 0x17ca0bfc66b02fe 0x10842c584f30682 0x19ac0bf8a110946 0x19ac2c2809882ff))) (q (q (w 0x61651382528307 0x1caa0c3c28b04b9 0x30450b83450192 0x5541b640c18516) (w 0x4fc26883eb057e 0x8209fc5790af6 0xf5c11e4193811a 0x68620d85d6833b)) (q (w 0x6b60f0824f0b29 0x26ea0e2c1e51169 0x2e4468141c7833e 0x24720eec2f30d16) (w 0x189c00841e1802e 0x24f41e6896e83c7 0x259c49389691176 0x7a6032870d0016)))) (q (q (q (w 0x28cc1788cff0c95 0x189c02681e9014e 0x11942278ead018a 0xb84230800f0cda) (w 0x1094316819f0042 0x5d2007c10f03c6 0x7a636d804d8912 0x7a43d382010c85)) (q (w 0x35ec25a8065033e 0x67c00780650c4e 0x187400e400f884a 0x1cf2007c00f03d7) (w 0x381c62f8dd9026e 0x188c00741379b36 0x317c150873c801f 0x720f6c01d1c0e))) (q (q (w 0x18a400741f9821e 0x15a42958364801f 0x25bc4b4893d022e 0x18740fc41ff92da) (w 0x139420a82288403 0x39cc0fc420389c2 0x227c0598150840b 0x190c3d381e912ce)) (q (w 0x119400780930c82 0x113c06283bf023a 0x19430e801d08ba 0x189c01082010316) (w 0x54431181c682a3 0x2b2c4b341518c1e 0x103445d418b818a 0x7a43d34201911a)))))) (q (q (q (q (q (w 0x67c31384b5187e 0x188c00e800f006e 0x2dc456342138c3a 0x22fc13b856b05fa) (w 0x86e4c5898d1256 0x84c10ec62900c9 0xdc08e84610436 0x189c0498623033e)) (q (w 0x7400781510042 0x7a45bd41518c3a 0x35ec00e4213896a 0x47431480650426) (w 0x188c151819f034a 0x187400e862702a2 0x2b2c4504151884a 0x33120d2c3b112d2))) (q (q (w 0x5d20a8c1510c3a 0x87e3d3821b8db6 0x366a110c6050039 0x47400e819f0426) (w 0x876311821d0c4e 0x14111c6010039 0x265c6618156844f 0xbf432081510c4e)) (q (w 0x7ac0f1800f0126 0x26642c481c883c7 0x4744b48011130e 0x185c00e81450c4e) (w 0x183c0f181c7084a 0x1cc462840118042 0x261c4a181c983d2 0x118400e80c512d2)))) (q (q (q (w 0x1940a28011000a 0x78c0e384250c42 0x5444ca80210c1e 0x78e30b81c68023) (w 0x187411141eb803a 0x37439540118022 0x87630e821c81bb 0x180c00884611249)) (q (w 0x248a114c005003a 0x31403282290392 0x249c10e8005003a 0x24ac0a8892f028a) (w 0x46008830f0022 0x27dc28a85471b21 0x5140a886270c46 0x12820e4c005003a))) (q (q (w 0x235c457846108ca 0x445a381c911c2 0x54400781450126 0x874002801d0c06) (w 0x20b4491400f884a 0x414498892f1266 0x18741104011924e 0x87c326400f801e)) (q (w 0x5462278c58820b 0x5440e4c6170039 0x113c06281c882a3 0x153414088c6843b) (w 0x1cf46258c8e8453 0x1ed43d487cd0c5a 0x2e7c5fe422b85f2 0x5c0498c0316fa))))) (q (q (q (q (w 0xe142b2422f801e 0x22842e48cea8473 0x180449689871182 0x96630081c884a7) (w 0x166148865300b1 0x98e21280eb113d 0x160a13bc4251cd9 0x1ba4045829b143e)) (q (w 0x186c0a180650f52 0x334002898d0c32 0x5c49582f904c6 0x10944b3819f001e) (w 0x237417082d284f3 0x1ea437486050116 0x9e400e80c5013e 0x3340078017033e))) (q (q (w 0x27e212896704c6 0x16e14d805b1d85 0x98c066800f084e 0x109400e80c5013e) (w 0x25045ff80f284f3 0xaf423081d301ce 0x1b6435289550576 0xb14006860b0986)) (q (w 0x109c05986e70dda 0x24c4e2808b11ba 0x9e4329805b1d5a 0x1884032861f1316) (w 0x1f7c0078017013e 0x259c13180cd1256 0x62c0e4400d884a 0x22c37686a50126)))) (q (q (q (w 0x334007842512ce 0x337c0cf405b84c6 0x22c37487a900b6 0x98c066800f138a) (w 0x16e006842512ce 0x27ac0bb8a63130d 0x11846d08583014e 0x26244b382111282)) (q (w 0x1ea456b805b131a 0x109449582f919be 0x340078017033e 0x332c230812a80b7) (w 0x2b5c5ca805b00ca 0x24ac17c8cdf0f52 0x3c00b819f084a 0x35ec0e4400d801a))) (q (q (w 0x366a006c425001a 0x1094006805b800a 0x314c4c3400d828a 0x39e0038dca813f) (w 0x2563d883d90129 0x3ce21286171b35 0x27ac24980771a9d 0x2a9c0b081ab02ee)) (q (w 0xcac46e82c306d6 0x1ba434386090116 0x3343d487af0da2 0x259c17c82630502) (w 0x67c1128987028a 0x22fc007801701e6 0x3421285f11256 0x314635801c8257))))))) (q (q (q (q (q (q (w 0x24ac17c812b0c8e 0x3cc0cf800f002e 0x2632095c145084a 0x4ae212812b00b6) (w 0x1400e8291006d 0x16e212805a806f 0x1094301844f12a9 0x186404f898a8357)) (q (w 0x263400688bf1256 0x109400789c500b6 0x4ac14881ab003a 0x27c07981c6813f) (w 0x50a04fc2770c1e 0x1ea44e2819f0c32 0x1ba4381807d003a 0x33404f89670116))) (q (q (w 0x24ac00688bf04c6 0x16c4c6800f002e 0x9dc1488093084a 0x1f400e86170256) (w 0x24c04586e90e06 0x27c4b382770522 0x22fc095805b131a 0x24ac13180cd001a)) (q (w 0x36212800f002e 0x71a02dc0071855 0x2ac0d380570ca6 0x1cc44b831b0ad2) (w 0x3ab41df8461023a 0x19400684250c1e 0x225400780170126 0x39c3bb4057914a)))) (q (q (q (w 0x17342b4811d1676 0xde01b805c80e7 0x15ac244817d0c65 0x1224101407d8596) (w 0x190c0e38617003a 0x1bbc3a587a903aa 0x5c30787390f9a 0x3409e8437001e)) (q (w 0x1cc2a6408b80ca 0x2b2c6ae8201112a 0x4f421b811d0116 0xdc0498065001a) (w 0x3409e84370752 0x39c4994073801e 0x103471d87311262 0x1ce23080728117))) (q (q (w 0xefc02b811d0115 0x5c04983a900e6 0x3409e8437001e 0x1fc0f5405780ca) (w 0x24cc49185691c7e 0x3430788b51262 0x2c9429d89e880e7 0x1d9c575801f0f66)) (q (w 0x1ddc3bf87570f9a 0x5042b481390ef2 0x59c10c802a803f 0x6bc0d88bcf0f66) (w 0x1abc518871f0eb2 0x252401d80d70d6a 0x7c11488c70fde 0x5c0398e510282))))) (q (q (q (q (w 0x3409e8425001e 0x46200fca5b023a 0x23044cc894300de 0x474006801f125a) (w 0x71c24481c8803f 0x223444b82cf0226 0x5dc00f88950a9a 0x24403183510926)) (q (w 0xd4c23087b1023a 0x15c760829105c2 0x3400780170c1e 0x7e2328065086e) (w 0x18640cf82530039 0x109400b8ec10c3e 0xae00f800f08ca 0x18643368ead0399))) (q (q (w 0x119421b84250c3e 0xdc015801f001e 0x2afc09c8d9e803f 0x349423087ab14b6) (w 0x65c30d8ce5023a 0x18840cf800d001e 0x7c21b8625084a 0x57400fc021006e)) (q (w 0x24c2cb81d68057 0x1d1c50388070c92 0x25bc0078017022e 0x20ea01bc927001a) (w 0x119423080370c36 0x67c002801f001a 0x840158ead0ca6 0x15e30d8064806f)))) (q (q (q (w 0x3c00b82250312 0x249c006800512de 0x1bc075889a80df 0x7c01580371176) (w 0x157404d855a803f 0x183c00f81e2806f 0x3a1200fc44f0056 0x10542ee8cef0ad2)) (q (w 0xae52d81390072 0xae015877b0405 0x249449d82cf1171 0x7e00f802080df) (w 0x432037c06f12b9 0x1bc24283dd0406 0x5c32187ad15d6 0x19425a8425001e))) (q (q (w 0x398c117406f801a 0x67c007881b08ce 0x8ac312806480e7 0x7c0cf8e5d18be) (w 0x74227800f002e 0x24cc0a0854c80ff 0x3424487430d82 0x1fe30f807e8117)) (q (w 0x1eb40258aeb022d 0x26e2d0858f0f52 0x1fe230861900fd 0x8204fcea11259) (w 0x32c04a407f80fe 0x27ac1f8812d089e 0x1ea456b84ff02ee 0x3c0cf84b50b1e)))))) (q (q (q (q (q (w 0x474148801f001a 0x1bc0cf40ab80fe 0x7c212846d00b2 0x1408e861b07ee) (w 0x14107405980fe 0x2aa065c3f7003e 0xfdc00f80051ac6 0x194065865300b2)) (q (w 0x194c0cf83ed0c36 0x7c212800f0196 0x1ca02cc61b000a 0x67c25a806f089e) (w 0x7c002811d001a 0x1fc30d806507ee 0x364202cc61700b2 0x16400e8145084a))) (q (q (w 0x292400f807f07ee 0x4da037c01f07ee 0xfdc3108425028a 0x16400e806f003e) (w 0x1ddc1eb81a080b3 0x1dbc3b38aeb070e 0x3dc0038c2b0eda 0x1f444a389430282)) (q (w 0x2bdc1e08385112e 0x1be0078017027a 0xe3c039ce9d1549 0x24f44b4896d12de) (w 0x2ae08e800d084a 0x1d243bb8acf102d 0x74062848903d2 0x19457f80110c2e)))) (q (q (q (w 0x7c00684250c42 0x4602c83f700fe 0x20ec065c61b0039 0x39e0068425018a) (w 0x4360ff8c4b0229 0xe443f85a300dd 0x25244a1893d0e7a 0x194010810d128a)) (q (w 0x109408e8d05032e 0x2b5c3e683f7001a 0x2bac3d58abf0f52 0x1640738d690f5a) (w 0x7c008800f033e 0x140f6401180fe 0x1641fb84250022 0x460108465028a))) (q (q (w 0x7e002801d021e 0x235446c82f913e9 0x113c30288d311c2 0x7400b800d08c2) (w 0xe60cf8011001e 0x367406284890055 0x440068425003a 0x7c08e862100ca)) (q (w 0x1184232861f0c2e 0x191c658888e8057 0xebc07e8eaf031e 0x44006813d0706) (w 0x3c00b819f003e 0x44662862d18ba 0xae015805981d6 0x882037c0111d5d))))) (q (q (q (q (w 0x3b0425f407f8ca6 0x3b0400888e10056 0x58c49140e78056 0x3425a809b112e) (w 0x3c00b819f003e 0x3b04230803900ae 0x2aa01cc0e70056 0x4f451f861f18ce)) (q (w 0x118400f800d084a 0xa6c30a85150c42 0x182404f402b8056 0x317474b84150062) (w 0x3401c807f0056 0x119407384610022 0xe617c8b808057 0x1884032808b01f9))) (q (q (w 0x25bc06d8039038e 0x24cc2a688731292 0x3c00b860f0056 0x7c008800d084a) (w 0x223a015c0e708c2 0x234c018814108ca 0x105446c84250086 0x34008801f11ca)) (q (w 0x1184073802b11aa 0x2d12015c0210022 0x113c01540318022 0x362a015c42d0062) (w 0xc60a280590022 0x27cc247813f0879 0x139c23288d7090a 0x2b742958be501f2)))) (q (q (q (w 0x1b6455f8aeb082a 0x1eb405b88d50f9a 0x11ac3d487a70f56 0x2146e08a5102f2) (w 0x3c00b82f3001a 0x10c00f88e50f82 0x440a288d9084a 0x235a01cc02b0126)) (q (w 0x108c021c60708ca 0x183c01c81c70c42 0x3c00b82f3001a 0x51446c802b0126) (w 0x4402140398022 0xac049801104d6 0x4401c88de8087 0xe402188de8073))) (q (q (w 0x168402540398022 0x5542358943031a 0x1b6434382bb004e 0x1ebc05c80b70f9a) (w 0x294445087a90f4e 0x1f8c2678a2502f2 0x10944b489991942 0xbcc01881a3028a)) (q (w 0x9a40078017058a 0x24c006801f0072 0x9e01c86090056 0xc60a284651c89) (w 0x1c0c5eb80eb149d 0x5c015809305e6 0x10e007800d0072 0x184452807d0391)))))))) (q (q (q (w 0x7c0088145084a 0x1945b6800d027a 0xe402186e90c42 0x5c015809305e6) (w 0x9c0e3861f001e 0x45a021c0eb0c1e 0x2bac230893d0066 0x9ec0a0870703ba)) (q (w 0x24c179889b1c0a 0x1840328039058a 0x183c01381c70c42 0x3c00b802b084a) (w 0x3400f8011028a 0x1bc02180310086 0x118412c8942801b 0x44512819e8023))) (q (q (w 0x5c3d987cd0f52 0x1ccc3234011801e 0x194310819f060a 0x118444b80b30022) (w 0x24c0078017027a 0x6f474b401188ca 0x137c39e8465140a 0x46230800d0022)) (q (w 0x4423084251281 0x44227893c8023 0x2ac2008c02108c2 0x36343d48ad70c12) (w 0x18646698065096a 0x137c3208005089e 0x145400883a504ee 0x7e0068cc5140a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14228062292),(1,139101912670389),(2,16980582641),(3,75),(4,77380587593328782959190185),(5,572017631923200022),(6,2040000),(7,2039995),(8,2039880),(9,3568500364134485082983524328868943007387467801),(10,13825851550),(11,16711630906),(12,153941828894725),(13,136903492550680),(14,16913473660),(15,75264118755186401556725887),(16,212),(17,1540284404982276166),(18,128658363621485),(20,446469076701820559730231677749914520240153),(22,9335011870834282635417),(23,147290336295273255710075341449124884120923364106155369408156065796),(26,873798943896756375),(27,7342504655975492619816148031209476),(30,13423018121),(31,569518312424335004261038211127),(32,1630372891680661605),(34,1842014031989407748),(35,77380587548286189078749353),(36,855785096552456355),(38,1558314197057257563),(41,13691617436),(42,1044962119425368233),(43,2072666),(45,1630365194897940581),(46,1121528813870055605),(47,69516924368509222902898713),(49,959373385405841557),(50,1785946),(51,959378883769442473),(56,38387564205343480327036969),(57,2292184664666226742823171857662025),(58,8301994212053134778540),(59,7896035226495579611288),(60,12987079838375816536096),(61,7084378487252023705749),(64,13020446739),(65,5132046388157991830479959915593896),(67,14499483151245609754628),(68,128655813484653),(70,959370087005331609),(71,873787398487720084),(73,16711598134),(74,41376886852917065331591816653401505944),(75,14130701413052154830921),(76,9335115474518916300993),(78,8892344059559786389657),(79,864774698050527265),(82,77380144655278989490167977),(84,633898146602654643769402982568),(86,77380144799395826833367193),(87,11437553313642614874137),(90,38387342844427242343948361),(93,10256632915856673923090),(94,314469112581547970929013219369),(95,873798943896707223),(96,554662124483953649220410843312),(97,76473450493249244509110465),(98,1121519466879885407),(99,968380584794800279),(101,16711901308),(105,1720444882751332383),(106,12986944727639021772832),(108,279807698323500492044639109193),(110,8264970106869923430549),(116,9335115474518916210869),(118,103371643980144692064665687),(120,7158160952250988773529),(121,17114800224),(122,314470321617926425320769159172),(123,3579091738696364564505),(125,199018987487339),(127,42041724004362326571285211817138725037),(128,314470018906905723591010476057),(129,72846082607973014214877320),(130,4685968442364458131518),(131,1008911882332151963),(132,1058464123825193155),(133,864795044787560597),(141,864783497633407033),(142,136905305702511),(143,1085498367583641769),(144,1044962119492493478),(147,113262651236535),(148,42374193282393029844395479020101501080),(158,136895707996247),(162,2040023),(164,8781650096414416019651),(166,864788446912544936),(167,1008894837821505688),(168,140204444393558),(169,572004985794191385),(171,572017633064214590),(172,633893008114343298656281952408),(173,75264524655613617875427382),(178,5192891128091365998975965111582880),(181,17114800214),(185,94569275629730),(186,190221820592219),(189,636376444348221529362827329672),(191,76473450493249244576096446),(192,4868367635367757786375608338006211),(193,626470506366910835274355843232),(194,93700532710753216521240631),(195,869299193969549478),(197,846826250768576302765182476313),(201,103366375415961),(203,1121528264315855017),(206,960747859536672893545123905540),(207,17047691390),(210,103371201321320823466524727),(212,1139516820879220900),(214,2271830445472209030963810124660740),(217,732891938021772498227228344345),(222,626472924107865080545418846360),(225,9335137998564702724284),(226,945862963887963545176170520616),(227,17046683768),(229,945858734197184459760557088840),(230,5152356036371221495569426043699352),(236,1053946229137195179),(239,6936791018366443921556),(240,12483231802),(241,16979574904),(242,945862963666521512465297580072),(243,824258248953847956),(248,1445795135006425150),(251,138555176951894),(252,16913473716),(254,3837386689776091471910),(258,1121523313761747113),(259,1008927826593300680),(262,76473745578086434208088216),(264,4685981958111075426377),(265,572025879535558747),(266,131405465510039),(269,229254483378267),(270,1148554809211265119),(271,210562785706075),(273,16913473637),(275,16712081509),(282,1080961229026295973),(283,1008921229322191048),(284,4685936915517463404606),(286,1747438439814627332),(287,1677910021),(290,9371999958216127406176),(295,1769956437951479812),(298,959367338091905177),(299,1080992568865316964),(311,959370086871015577),(312,819747499278868537),(314,864791195288543289),(315,16711581792),(319,1823999633479925764),(330,5192851514010108884824865518108828),(340,42540427911501838446173069813501624472),(352,42540427909025957629692010069914615960),(363,130305215496357),(383,16712081588),(389,67706930267868496132759577),(390,1751970081485447198),(398,4685981958111478079561),(401,215509513912350),(410,4683329372914218759143896688120881838712627204),(411,5192925804921273150664215358734510),(414,9334921801040624099485),(417,2080894),(425,75264155630643657657573528),(426,38386863152495940558200857),(428,1896056129751384131),(430,13356014728647979868234),(431,13872771290928862003265),(439,38386752472034797104324633),(449,12080971816),(452,13208364209916567281731),(457,9335119981415266427049),(458,106390158162094171938840649),(459,14093884491596361900119),(464,7932973754488771240105),(465,1035945575865450695),(468,64684615736876561765007454),(470,1139534415615500477),(483,945862965659067179826431131707),(490,64987621986560912378994857),(491,1585320401457225760),(493,225328059175747842285173432324),(496,1035937873579024457),(503,115457101728133599696740407),(504,1121500773102297254),(505,7859200291192307990687),(506,210015244378174),(508,9445818463007429746864),(510,122609439637699),(512,1139516820879220884),(518,12618009845614806229017),(520,1117015867252473951),(525,279798025736176287515788148740),(534,85),(546,106115154436265),(548,122060219670551),(570,1144045712696983711),(582,23576857594774246886965252),(586,123710025162926),(589,115461787683056913834795062),(592,529898789746635959422899617833),(598,1720444884026400827),(604,455617248347862550193281753182),(606,1540284404713578527),(611,5050914270236012560800576193822782),(613,767592345487634868557942292582),(618,1144037465621479638),(620,14093884491596361850967),(641,1080992561953177711),(652,109959283810407),(657,36573843402994766265679897),(663,136355549610089),(664,136355549347945),(669,2170433252734053109969206095568900),(678,136905304703000),(690,572007186294161470),(705,572007186294095894),(733,132507192058014),(738,1144046262788374758),(754,1044962119425269913),(762,1148554809747972279),(832,4685954937063872380966),(835,3547457),(836,1148554810351870121),(846,8523323609692205654185),(848,77380144655277889508679840),(853,3186967),(857,3449113),(859,3514649),(862,11437553318590484504614),(869,1044962119492493481),(876,3416379),(877,3416411),(878,9371954905718522077256),(884,3449143),(901,1139547610493231285),(904,15704465514),(905,130303403532450),(911,3481929),(929,279805582297442758076719095881),(930,1144028117692047546),(938,196271349153854),(939,3449189),(940,3383639),(946,279807698323514006692013097033),(947,3416427),(949,3481963),(953,122609372487854),(984,828761848514101396),(985,1540284404982276118),(986,1720444882751512638),(993,1540300897656692758),(998,3449175),(1010,4685909891719199383577),(1027,1720444882952609847),(1029,14094177265709348806750),(1032,115461271264297046370148446),(1037,1144019870952112191),(1043,819747501359702073),(1047,959372835851509917),(1049,1139547060199948383),(1051,1144037465285902431),(1061,9150409311109021220904),(1069,819738703186133049),(1073,36573843403010711197589529),(1082,855784546662473897),(1247,1736825),(1248,136355549855849),(1252,12214804534),(1253,100063678832697),(1254,12885893184),(1255,15033376864),(1258,3383607),(1270,572019280922140745),(1272,1540287703517159503),(1274,4685936918815998287934),(1275,1121528813937238197),(1279,1720444882952658999),(1283,3383679),(1286,14093884482798926438455),(1288,139101912703165),(1290,139104396091548),(1292,1720444883154198590),(1303,1153058409308233897),(1304,3481897),(1306,1139543211641413805),(1313,77380587377136758183862432),(1315,932357836096700611),(1318,3449209),(1323,4685981958111276752969),(1325,131954818482281),(1326,1720444883154165822),(1328,1540287703718486089),(1331,84627500849882925092773908),(1334,5679629346613442856212455095451668),(1336,1148524020133961878),(1337,77380587593332631518388400),(1339,154489907298366),(1344,6490925728341436600904028160196656),(1347,94569275646117),(1349,122607896027295),(1351,120960574455877),(1353,8818593132952688189590),(1358,77378373745326066475860128),(1369,14093884482799194873915),(1375,3481969),(1377,1720444884228071518),(1381,1540282755446136857),(1387,3449191),(1390,12987016787982040137801),(1397,3514721),(1400,9445818463005818880111),(1404,4058752127208505663561),(1405,314470926080962364765501112393),(1410,1139515721300426910),(1411,3137817),(1418,1153058409979224233),(1419,11437274092115052650534),(1424,139103322218668),(1426,12988048112296238112800),(1427,139103053717676),(1428,963877533245440151),(1432,314470926191660845254394208311),(1435,14094177265709348806766),(1436,11585127268431583174682),(1443,136905372475561),(1456,314470926191660845255535288393),(1458,1540300897656692806),(1479,109962438058089),(1483,14093884491596361588791),(1490,864793391560163391),(1497,9372026982012914884704),(1503,9150639029325103300719),(1513,1071983718196240559),(1514,12765583799854018551837),(1519,1720444882952659003),(1520,2892123),(1523,792320012116377257676477235225),(1527,1646745),(1529,77380144857966262831554733),(1530,963840145957314651),(1540,959370087072440473),(1543,3468379733113595944985),(1544,127006881472551),(1546,1720444884228071486),(1554,106389641527147773230243913),(1567,115461271264300344905031774),(1568,42207877511263988280740183489130135726),(1571,14093884491596361637947),(1573,12618144960200965808201),(1579,16644751446),(1581,117659824791638),(1582,14362771542),(1583,16913186902),(1585,846777897163497635),(1590,864791194214801465),(1591,9408961000904961990831),(1594,1040432131384615062),(1595,1040435979809628329),(1596,1896125405561036856),(1599,9445818463005819003055),(1600,1071983719337189542),(1601,17046683769),(1603,9371954865034578108441),(1604,1143983582705688649),(1607,15436062822),(1613,2064632),(1616,1008923972798808159),(1635,959372836119945369),(1644,1794228),(1646,72846488535439421625344175),(1649,138553901613158),(1650,138554573144173),(1656,7121267470700773654676),(1660,963883583378350277),(1672,2031796),(1673,131953475952752),(1675,1144028117624897718),(1676,846777347407716521),(1677,873803341943267476),(1679,7896044216645155479575),(1681,57732997076640522871013512),(1686,39881586526911833659887368396125749296),(1688,8633941019887630368831),(1689,945855711513664509613915856992),(1691,864793391560335423),(1692,948300457066335172313766887449),(1699,846777897163530409),(1700,1873567270283206711),(1701,614076294640320205283031974036),(1703,106663500767381),(1704,1144019870951612479),(1716,115461049885357062149365854),(1718,7379562422875380580415),(1726,7464506157789425626704522838376548),(1730,15704948842),(1731,38387564223372725263777840),(1737,846777347407683732),(1741,16913268832),(1743,16913399920),(1753,7600927854263769931926),(1772,16913317990),(1774,9371999949412451016790),(1782,13208364209366677250121),(1783,115461787800107072766091351),(1784,126455917813862),(1792,1053941276435390516),(1793,16107602032),(1809,1080994218401947820),(1811,53175285961234361156121588086444720160),(1812,14093884488297558581335),(1842,30226023524740091458338844),(1843,2974039),(1846,15033860192),(1851,1144046262451822692),(1874,16644571200),(1875,1135043461243666541),(1878,1153058409308135593),(1883,126457259958377),(1886,9150269673678358126647),(1887,16107118704),(1888,136904701305001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2223197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x25b459885690349 0x1ea410885210f9a 0x47420a8643007e 0x1430c8465098e) (w 0x9dc25a84df0022 0x24c182844f00ca 0x9e0078017003e 0x181446c89f511c1)) (q (w 0x24c1828027003a 0x440078017003e 0x22ba00fc44f04ee 0x30942508d13168e) (w 0x1f34302874b19c6 0x119400883a501da 0x122426f80c5001a 0x24c0328277003a))) (q (q (w 0x7c0e38151089e 0x1a2409440278c1e 0x316a015c00d0bea 0xac6f88d130e86) (w 0x7c0e38465004e 0x137c06280110c1e 0x9dc00e8489089e 0x7c0e3861700ca)) (q (w 0x7e66c80210c1e 0x1ca013c1590c7d 0xae00888df1c02 0x3992018c7650021) (w 0x2c4f680710162 0x15bc2b68617033e 0x182445080f70062 0x361420a813d0056)))) (q (q (q (w 0x4740038e6d18ba 0x5c30d861900ca 0xe9452d844f001e 0xe0c232845d0022) (w 0x5941a6402b83f2 0xbfc0158e028063 0x7e00f800d040a 0x82015c18b113d)) (q (w 0x17c460401f803e 0x24c0b582271142 0x27dc227845d0252 0x442328667162a) (w 0x7c151805d0042 0x201c00b4033801a 0x1400e80c5001e 0x84227819f08ba))) (q (q (w 0x1dc0bb81fc8073 0x1ea401c8093012a 0x199c58a8c4b0f9a 0xa8c02e801108ca) (w 0x1400e844f018a 0x27dc28a802108ba 0x67c032800d003e 0x113c0028c5f0066)) (q (w 0x1740028dd90042 0xce006801f0546 0x34010862502b5 0xe60198005003a) (w 0x117422782510399 0x84232800f000a 0x7c0068667162a 0x1601c80330c42))))) (q (q (q (q (w 0x32a019c9f50021 0x84452b8065018a 0x8422e8033131a 0xce0088437000a) (w 0x19436d804d01e5 0x31453087310c42 0x117421b8617003a 0x37ba01cc0110042)) (q (w 0x6f4385403f800a 0x3400f802108ba 0xfc28d81fc8087 0x67c0088a57131a) (w 0x314002802108ba 0x1f343d48043003a 0x97c0bb80a70882 0xbc4182809307e2))) (q (q (w 0xe1401c819f0066 0x440078017086e 0x7c010845d0546 0x312019c0cd001a) (w 0x8422e801d089e 0x186c22788368073 0x34b201cc45d0072 0x25bc4b38305082a)) (q (w 0x113c28a82170126 0x1864385820d0086 0x441d2800f002e 0x3400f802108ba) (w 0x840cf81f7000a 0x54401980cd09f6 0x1d0a019c0210066 0x6c00e80c50912)))) (q (q (q (w 0x119430b844f113e 0x8422e862100ca 0xfe00880050a9a 0x44232831d113d) (w 0x142a6802108ba 0x6c019803f033e 0xe200dc0210066 0x71a019c0210c82)) (q (w 0x11743078033043a 0x6c64740338042 0x24c2b48b308073 0x10c08e89a1033e) (w 0x7430c84650c2e 0x5c4ca852b0072 0x144d18415001e 0x8422e801b1312))) (q (q (w 0x186c111401b8022 0x65c0128d7c8073 0x441d2819f0036 0x14010845d0c42) (w 0x1894012c61b003a 0x24c40387ab157e 0x18840cf8033002e 0x2d8201fc039001e)) (q (w 0x224760896914b6 0xe401f8625023a 0x67c00d8145000a 0x743108011074a) (w 0x367a01cc00d0c36 0xe601c80050c36 0x1eac55f86010049 0x2634312811d0c86)))))) (q (q (q (q (q (w 0x186c0cf801d0072 0xcc002845d0c42 0x48c01840258042 0x29c418b8c6f1652) (w 0x33c431580630cae 0x3415183530086 0x6c2328145000a 0x9400f8021001e)) (q (w 0x16c7338aca8063 0x5ec51740398066 0xe404983530062 0x441d2803d130e) (w 0x227c002898d023a 0x5144b3801b08ca 0x7c010845d1316 0x84c0cf4031801a))) (q (q (w 0x197432b801d0073 0x4740128065001a 0x83201fc031000a 0x3422e82a30582) (w 0x7c0108465000a 0x122406c8d9e8087 0x296c021801d19ca 0x47401280650066)) (q (w 0x441d28031000a 0x7c01f8ead007e 0x187c01c40318036 0x1940188619003a) (w 0x117430c8d9b004a 0x366a01cc0210062 0xc4010845d0c32 0x29c0c08db2807f)))) (q (q (q (w 0x145b287c306f2 0x187c26a819f00ca 0x11743d88063004a 0x3415180311d82) (w 0xe9401c859706a6 0x6c23281450022 0x1cc2006c01f0042 0x1224019800d0436)) (q (w 0xc430c801d007e 0x51462f802500ca 0x25ba006c0310c32 0x5140088967072a) (w 0x2bac00e802500ca 0x5c18286470f5a 0x186422e8033001e 0x24c00280210062))) (q (q (w 0x2b742a6401b801a 0x1940088489081a 0x1ea43e6801d004a 0xc1432387ad15d6) (w 0x1864019800f002e 0x3404980050062 0x1ea43e6802b0036 0x117400b83050c8e)) (q (w 0x3c23281450066 0x840188619003a 0x71a002c00d0126 0x183c01880050c3e) (w 0x326a006cea5000b 0x3af449a400f800a 0x460028c6d1206 0x154200bc0051381))))) (q (q (q (q (w 0x142a9401b800a 0x7e002899a803b 0x22a2012c0051349 0x14473402b800a) (w 0xce00289708063 0x252a01cc00508dd 0x144d9403f800a 0x12e00289028087)) (q (w 0x19ba026c0051359 0x1449a4059800a 0x17600287f280b7 0x232202fc005131d) (w 0x1415a4061800a 0x1c6002883280df 0x315a039c0051095 0x14753407d800a))) (q (q (w 0x21600281f080ff 0x352a044c0050a5d 0x14208408b800a 0x25600285308127) (w 0x2efa04dc0051a21 0xe941f04005800a 0x2633180088157 0x14ea058c28714cd)) (q (w 0x14407f40b3847e 0x2de10c833480a3 0x3ba032c49900c9 0x11c426e40b988e2) (w 0x14629f8050818b 0x182065c19b0241 0x366138804b04da 0x36e17b80e50579)))) (q (q (q (w 0x1340218569003d 0x15b41c5802e81cf 0x265445083890ade 0x12c400b8257132e) (w 0x1fa011c0230f66 0xdec1ac402f8c2e 0x3941ed832306ce 0xaf42ac81d103a6)) (q (w 0x15cc2ba824f0576 0x3b63d38ab281d7 0x11f407280e30919 0x38e2d785b10aae) (w 0x2f9c0a082811c4d 0x3ac01f84630056 0x11fc13f82b90dc2 0x158423c81d10916))) (q (q (w 0x1ea43d78687000e 0x15cc2b4805d0c96 0x17c25a804d0aea 0xbc0e3805b05f2) (w 0x3ae3b386db0db2 0x93c19180e508fd 0x16c42ab80e30916 0x38e36d84b50b5e)) (q (w 0x1342b9857501d6 0xbc0e3805f00ba 0xbc0e3805b01da 0x18740f040eb80be) (w 0x1fc00080eb01db 0x1404b8e2881d7 0x15a04bc04d004a 0xa52075c07f01d6))))))) (q (q (q (q (q (q (w 0x87c1f740ef824e 0x15c03880ef0096 0x120c012861d03c2 0x18fc59382310952) (w 0xaac0a740ef8cc2 0x2f41a5834700c2 0x784038804b160a 0x331c04d40bd8c3a)) (q (w 0x53c54e809a81e7 0xfe428a80bd01e6 0x12a401280ef00da 0x198431f8b270462) (w 0x2fcc1d98236817b 0x1ac0348475066e 0x2c9c2538231017a 0x71c330804d0c7e))) (q (q (w 0x2f6172809a80d7 0x3ac017856700d6 0x1ae03f80e70002 0x17bc37380510309) (w 0x19842b3859701c6 0xc1408283050462 0x9c133828b0096 0x1743048031198e)) (q (w 0x71c2ba857300be 0x18740f0805700e2 0x18fc59382310906 0x134017806b017a) (w 0x403f86610ace 0xbe21680e701d6 0xc602287710afd 0x2d2017c02f003d)))) (q (q (q (w 0x992022c0330a2a 0x2f842724035806a 0xdbc015405188f2 0x1ae225845f0066) (w 0x185c0e3804b00b6 0x2f430e81e100ae 0x159c03f80e70386 0xd2a05ec021005e)) (q (w 0x26a071c4eb0c76 0x107420280c301d2 0x51c521809a8187 0x19ac0618127018a) (w 0x6a061c61700ae 0x10842fb8cdd08a6 0x8b422280e30132 0x19ac06184950626))) (q (q (w 0xbc05e856700fe 0x30e24f807e8037 0x1fa071c607003d 0x6c01785670306) (w 0x94225804481d7 0x10841a085bb0bee 0x18fc0bf81c700ae 0x159c03f86170132)) (q (w 0x6c22d803f009a 0x51c335842d0002 0x1fa00dc02f01d6 0x3ac00d83390386) (w 0x10b4000802f0ace 0xbc21680010186 0x116061802e8037 0x8204cc39d06c1))))) (q (q (q (q (w 0x15040a64045808a 0x16e42f985ed03de 0x2036c06d083a 0x30e01780e308be) (w 0x5ca041c6cb0105 0x20c2a08a8700ee 0x312041c2eb0482 0x92c03d84f31516)) (q (w 0x57c1f9803480f7 0x7640a685f30a0e 0x2f4a01ac54100d2 0x2a2034c0150b76) (w 0x33e4034828d006a 0x1ec121843506e6 0xbac22d84210106 0x112c061809b0006))) (q (q (w 0x38c000861d00ae 0x185c32f863f00da 0x11400d802f0ace 0xfa000c07f017a) (w 0xcc262845b15f2 0x15c0008005004a 0xbc03f8617038e 0x116c28d803e8037)) (q (w 0x4012844b0036 0x39c010802f003e 0x31fc3b981828003 0x28541d684211a2e) (w 0x19ac50882e905b6 0x18fc1038c7e8037 0x198419c8d17064e 0x6e00d809c805f)))) (q (q (q (w 0x15a01acc6300c5 0x4ec20d40459432 0x36413a805a80d3 0x27616f8c0880ff) (w 0xdcc125816d011d 0x2ce425380e1086a 0x924054c2c30006 0x27fc3d386d903c2)) (q (w 0x344e5804b0126 0x1fc22f84510142 0x1fe1338011013a 0x77a05ec9cb0019) (w 0x1fc0f140c385d6 0x160c02b407f814e 0x1fc1798617038e 0x16c025803303c2))) (q (q (w 0x44228809d017a 0xbe4076401184ce 0x16c03fc0570b06 0x2e4047409d838e) (w 0x79c1d080c707e6 0xac1b9828100c2 0xbb45938451086a 0x9240f982df0006)) (q (w 0xc9205ec2670496 0x9840e0812d0416 0xc9206cc1910092 0x132070c25b1a46) (w 0x5428d86810212 0x97443a817700e6 0x1840e380c901c2 0x1a0430c804c81c3)))))) (q (q (q (q (q (w 0x98401281770a36 0x36403180e118ea 0x10cc225805f096a 0x1840e382670216) (w 0x2f4050802b0502 0x1a0206cc05b0022 0x940bb80e18a36 0x1ca071cc7504c2)) (q (w 0x55a039c17701c2 0x1d1410a8c81000a 0x12d4071807304ba 0x134000844b00be) (w 0x99c06c8619006a 0x284015828100c2 0x78417c8011017a 0x3462002c05b038e))) (q (q (w 0x187400240d985d6 0x16c05e80a1007a 0xcc02b8011007e 0x27600f809d000b) (w 0x27205ec19100ed 0xdd4001409d8c2e 0xca070c249086a 0x185c0e3844d00fe)) (q (w 0x15a03fc05b013a 0x18463a80250472 0x16c03f80a70502 0x140e3803f0022) (w 0x16c00f81c705f2 0x27c4059855e800b 0x15c1a8804d0002 0xac05e80630c32)))) (q (q (q (w 0xcc0538c75004a 0x139c20483e9076a 0x1eb43e6876715d6 0x24c52e87a90f4e) (w 0x1134019845b00be 0x185c0e3800505f2 0x1fc06c8b27019e 0x16c015828100c2)) (q (w 0xb7c0f082670022 0x2f617c8156813b 0x27631c84330139 0x1630b800503c1) (w 0x71a067c61d0056 0x185c02185990972 0x1340128a15002e 0x3102071c04f0c32))) (q (q (w 0x6540dd81b5083e 0x97c13080590e8a 0x38c30e863f0c2e 0x33c226845b0126) (w 0x31d404e82470c32 0x364593807f014e 0x16c015828100c2 0x1202cc2670022)) (q (w 0x16412480e105be 0xa0403080d9164e 0x99c008805b0056 0x14c0518248800b) (w 0x18406c80050006 0x44133802b0502 0x2e402b400580b6 0x20404780bb0222))))) (q (q (q (q (w 0x10d437883730d56 0x8ec0d1816d0512 0x33403f80a704a2 0x2c9c1768003005a) (w 0x44046825503e6 0x98202cc0050142 0x7cc02c8081950e 0x29c0028255011a)) (q (w 0x16008826700fe 0x28c02981710235 0xc0468249048e 0x14e002801104ce) (w 0xa1402cc5fb1141 0x164002407f939a 0x27414289cc813b 0x230204ec45f000a))) (q (q (w 0x1400682830bf6 0x37c0dc80f08177 0xdcc05f808f020e 0x23405d816d086a) (w 0x4413382550142 0x4602984a7013a 0x1fa029c2f90b05 0x2e2002c0050022)) (q (w 0x31c1d0808f1a36 0x13c0f3843506e6 0x145436580aa8023 0x10cc2238a46809f) (w 0x32400a804900c6 0x67200ac25f10ea 0xb1c1648037061a 0x2bac34380af065a)))) (q (q (q (w 0x1eb43d786e90ece 0x78440587a90f4e 0x50430e805700e2 0x17400284510056) (w 0x12c02d82fd0002 0x25a024c05f009a 0x2f5401b83791822 0x12f421d803f0d7a)) (q (w 0x187402b846303c2 0x1ba43e686db0ece 0x283401587a90f4e 0x12401980930fca) (w 0x12c02d805d000a 0x17c0268001003e 0x15c03581e0806f 0x12c02d80370c3a))) (q (q (w 0x13e201bc61903c6 0xd8c0b085330eaa 0x364c21a824d00c2 0x12601f81c70002) (w 0x32040688b071ad1 0xd43a28215014e 0xa34039825d04c2 0x2440e3804d0346)) (q (w 0xec53b80d680c7 0x124048806300c2 0x18740f0807105f2 0x16c0158141000a) (w 0xdc01f81c700be 0xee01c801f0c2e 0x1bfc5038ab300ad 0xb0c16f81e117ce)))))))) (q (q (q (q (q (q (q (w 0x16c01580050076 0xee30b81c700be 0x139c5f381ad0661 0x2bac34383d7164a) (w 0x1eb43d780f70f9a 0x11340198a5d0f52 0x78402b807105f2 0x50402e80050c3a)) (q (w 0x173402f805b0056 0xec1d28617038e 0x12625a80568077 0x18e30e80bd03c1) (w 0x13402d81c70a06 0xee01d86170002 0x14c0538c750101 0x185c0e3809700ae))) (q (q (w 0x78402f803700b6 0xcc231803f003e 0xa3c046845103e6 0xdc01d8255005a) (w 0x9346c982d6805b 0x28542c580a300ea 0x2bc201dc1c30b1a 0x2cc195855d042e)) (q (w 0xe041be87670d0e 0x14c2b287a70f5e 0x112c01f80330f6a 0xc31c842108b6) (w 0x78417c803b0586 0x197c30e8057038e 0xdc02d80050c2e 0xac0168001009a)))) (q (q (q (w 0x4031804c80a7 0x14c30b81c70a06 0xb6016845f00b6 0x17c272821b0e91) (w 0x50430b81c7096a 0x23402f805b0056 0x127c0328b2705d6 0xb601b802d0906)) (q (w 0xde17c8d3914b9 0x1842016c6190059 0x7ec19140539d6e 0x2bc1968331010e) (w 0x24542438079162e 0x22844a188fb013e 0x2bac00c85fb02ea 0x21435986e90db6))) (q (q (w 0x12d43d487a70f5a 0x16e4e7881b1432 0x1430e80570686 0x112c0168451001a) (w 0x28643da896680c7 0x1e2c5038c8300d7 0xe41378b8f0c22 0x1430e80571036)) (q (w 0x3052039c063005a 0x25b447a896f05fa 0x1e42628c3e80f3 0x224308878b140e) (w 0x1ed46ee84ca80f3 0x1e2c50389d5166e 0x6dc0df850f00a6 0x10d4126835b00de))))) (q (q (q (q (w 0x163405180750492 0x1e40e18a150b16 0x15c006802d000a 0x1cc22f861d1036) (w 0x246a031c34300c6 0x1ed45ef8d3109b2 0x311c487406f898a 0x1be037896d12de)) (q (w 0x24c449384d91265 0x281c1a1806f80de 0xec04486110f16 0x15c30e802d000a) (w 0x504058407380c6 0xbe448988b31126 0x1fe69b806a80f3 0x14c28a8055171d))) (q (q (w 0x1ea452680818c22 0x140398c8300fe 0x15c30e8063005a 0x12b203fc44b00e7) (w 0x246a042c9131766 0x2acc5d28d3115f6 0x340428045096a 0x18443c58a070396)) (q (w 0x11601680050112 0x22fc53684490051 0x165c12285b1023e 0x262c44f8913095a) (w 0x12bc25a86dd0992 0x1adc3c9871f0b9a 0x1e2c50380d30f2a 0x35b463b80788053)))) (q (q (q (w 0xa46b4864705e2 0x1e5435b878b140e 0x242c05b81b28053 0x2acc0e289191126) (w 0x364c1268161139e 0x293404680290122 0x1e2c50387931462 0x15402789448053)) (q (w 0x14545c78519051a 0x64014800c809f 0x13c04687950d6e 0x35a2014c04f0c22) (w 0xa40224079896a 0x15c30e802d000a 0xd0c031807f00e6 0x25d2014c6190c2e))) (q (q (w 0x22a022c4b1096a 0x16c495406382e2 0x18c12640739326 0x1fe218802880c7) (w 0x1fc126816f00c5 0x27a031c029164e 0x12d40ba407f8bf6 0x4a042c78d0db6)) (q (w 0x248443184b70966 0x2144a78939115a 0x281c5c789cf038a 0x1a1c3ca86b70f16) (w 0x273a042c61d0f2e 0x354042407f80fe 0x1e5457589cf00fe 0x94468c8b8f0c22)))))) (q (q (q (q (q (w 0x120c016800500c6 0xa45938065093e 0x281c50c834280c7 0x3203fc81b0f16) (w 0x18744e7807f06be 0x28404680c3171e 0x19424f802d00c6 0xa630b8029164e)) (q (w 0x1e2c503806b0685 0x13142fd83a880c7 0xa2032cc8300fa 0xc2c4b4407d88b6) (w 0x1fe2fd83431142 0x5a042c07d005a 0x184428a809500aa 0x15c03787a9149a))) (q (q (w 0xc342ad40558686 0x121c3b3823d0062 0x297416380510f4e 0x54c01b814101ee) (w 0x32844b48915174a 0x1f8c4508987132e 0x1c2fd800d0686 0x18b402a85cd00ae)) (q (w 0x1874042802d000a 0xc6014844d00fa 0x14603c8d331315 0x185c01484630061) (w 0x112c03240298c32 0xa416f802d00ae 0x156226807e8063 0x24e2032cc89129d)))) (q (q (q (w 0x1e2c5038a190a46 0x3202cc61100b2 0x1cc02c806500b6 0xb0c016800500ae) (w 0xc401482df1036 0xc6016803100aa 0xc202aca19139d 0x1ed44b740318c2e)) (q (w 0x4d40344059936e 0x226c3da88ac80b7 0x281c1fa834280cb 0xcb2034c6110f16) (w 0x249a02dc32b00b6 0x16c037c9390f6a 0x15c02c806500d2 0x281c35b86870032))) (q (q (w 0x18443c587950f2e 0xf3c161802d000a 0x354401480030112 0xa416f802d0896) (w 0x4c40978a9280b3 0x13cc20280c508ea 0x85c09985f70be6 0x1ea02dc32b065a)) (q (w 0x20c0368b8f051a 0x15c32f80530c22 0x19600184210b16 0x1a1c6a8805b00dd) (w 0x1943c58797140e 0x15c2c584210896 0x1402c86190cbe 0x129c16f82c3005a))))) (q (q (q (q (w 0x116c01880290006 0x22b201cc03900b3 0x1a1c1968055190e 0x1563c58797140e) (w 0x224c54080b70389 0x34c417c8c771226 0x14617880511ada 0x16e20584b309cd)) (q (w 0x79414680150021 0x50406d805b0026 0x22b4490894f1326 0xb0c02a82f100a2) (w 0x293421b825105be 0x1e2c503878d0db2 0x643cb868715d6 0x129c04087950d6e))) (q (q (w 0x1402c802d0006 0xc401c80570c32 0x2452001c00d0052 0x22844c38969006e) (w 0x1400685fb0686 0x113416f82c3005a 0x185c02c80290006 0x2a2008c45f0007)) (q (w 0x23ec48a87b3014e 0x17ec152898712d2 0x293436c8611171e 0x1ac3d487a70f9a) (w 0x28400280570686 0x118c01684510022 0xa416f881b0006 0x14542f28b8e8027)))) (q (q (q (w 0x244a00ac0530c22 0x97a00cc99305f2 0x243a018c7b3014e 0x114018897517be) (w 0x15c03182f10032 0x1d64503828f05be 0x4400980150f16 0xa4001846308a2)) (q (w 0x185c0068005005a 0x5c459040038136 0x39407a4005848e 0xe0018020801b) (w 0x243c68f859b0015 0x2e490891911da 0x281c008cb970935 0xd0c308859b0f16))) (q (q (w 0x2e75f800b0e22 0x11c6638095104e 0x1864331861d05ca 0x4e04d80570006) (w 0xd0c2fd8bf51b0d 0xd1c10b85fb132e 0xf941b083a31a2e 0x19c01a845b1c46)) (q (w 0x99c4138d470492 0x331c2b38ebf0016 0x127c30e82e501d2 0x4c00b80570cc6) (w 0x112c04d80030c32 0x7406581728017 0xc14581a9008e 0x252405a89a28027))))))) (q (q (q (q (q (q (w 0x564db89ab12de 0x25a44a182111329 0x4c00a8c830bf6 0x6a40fa845b009e) (w 0x1864331849f01d2 0x26c00580570006 0x166c008400b8896 0x2e00580208023)) (q (w 0x13144b68011121d 0xf1c48940119022 0x281c30e88110092 0x1842009c00b0f16) (w 0x22400985fb10b6 0x1f3456540138c32 0x328447d88a112d2 0x3afc00885fb0f52))) (q (q (w 0x4c005844d0c32 0x464df80570c3a 0x26c1728cc7137d 0x522008c0110006) (w 0xf541b9812707fa 0x4e1458067006a 0xffc04c84330041 0x353c1cd85131652)) (q (w 0x31d434e8199062a 0x4c010401598ee 0x4e00182e50802 0x2bac2ad802300ad) (w 0x1c3e68ad70ece 0x2b0c3d487a70f5a 0x17140098ca112d2 0x261c73b8997002a)))) (q (q (q (w 0x2c0b685fb0fc6 0xc04d81a90802 0x8d2009c6190022 0x30412e80158412) (w 0x2b0c60a8ca105e2 0xa1c308878b140e 0x17ec45089971182 0xb940058013012a)) (q (w 0xc04d828b0352 0x440c986190022 0x3afc001809b05ca 0x3a2005c6170686) (w 0xa7c1728393000a 0x112c01040058006 0xfc0448afa8023 0x1c4226801f0086))) (q (q (w 0x4402f8617038e 0x840058619009a 0x5c459080dc8023 0x2854124863f048e) (w 0x294350833d024a 0xc33082e5053e 0x26a008c0110136 0x1d9c0204005800a)) (q (w 0x10c1cb80138f4e 0x13402f80110066 0x2c00f80050c32 0x17a002c00b03c6) (w 0x37b41cb803f08b6 0x1da43b58ad70f56 0x1864026800706ba 0xcc02185a10042))))) (q (q (q (q (w 0x14012801f0022 0x1600581e30016 0x331c033858b004d 0xc119866105ca) (w 0x6c05640118136 0xa4c00840178296 0xea008c003000a 0x4404d800305ca)) (q (w 0x9a008c021000a 0x152c5398bef1422 0xbc00182330cc2 0xcf430e8125142a) (w 0xb9414f86a1014a 0x1404d80030cc2 0x5a00cc0110c82 0x2c1200bc0030cc2))) (q (q (w 0x40c0a38a1518fe 0xb9435080a5067a 0xf404d80030cc2 0x4400c8009002e) (w 0x1600280030c82 0x1600286170685 0xbc40608015030d 0x4c1cb86450066)) (q (w 0x6a430c8503009a 0xc0e3809b05ca 0x7c002805f0086 0xaa2004c6170016) (w 0xb943308cc7105e 0xa2c01080118006 0x2600180090136 0x1ea44b4844d18f1)))) (q (q (q (w 0x2454450880706aa 0x12d44e485fb1182 0x331c1338343139e 0x2c30b861d0022) (w 0x26c1728009000a 0xfa00ac0210006 0x3200bc533089a 0x2f5423f80fb090e)) (q (w 0x12d436d876702ea 0x2a3c27c400d800e 0x1da450a87570146 0x73c593855f0c7e) (w 0xb9433081db02d2 0x346a440198006 0x303c01980170032 0xc1402f84b500ba))) (q (q (w 0x4413380070056 0x18430e81e1198e 0x84004804b000a 0x1e001809b05ca) (w 0x1c02180131585 0x402f81c7096a 0x15c00a804d003e 0x932000c6190c2e)) (q (w 0x162c051807505ae 0x127c0e18a35142a 0x1e00182e5000a 0x263898a8700ed) (w 0x2c003c0070041 0x26a005c0010136 0x22003c001000e 0x112c0d4828b03ea)))))) (q (q (w 0x127c0748cc7000a 0x402004c00305ca 0x9cc2258033098a 0xac0f080090096) (w 0x140c0108cc70c3a 0x1840038617038e 0xb9430c80570016 0xc00080050136)) (w 0x1e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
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
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h58 h64 h108 h114 h123 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3942,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1127 7),(R u71 Z2002 71),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z368,Z4009,Z368,Z368⟩,Z1392,(R Z2324 u105 105),Z3333⟩,⟨⟨(R u70 Z664 70),Z4073,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1545,(R (R Z2618 u49 49) u59 59),Z3615⟩,⟨⟨Z905,Z4137,Z905,Z905⟩,Z1751,Z2781,Z3832⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3961,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1176,Z2051,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z463,(R Z4025 u114 114),Z463,Z463⟩,Z1413,Z2368,Z3390⟩,⟨⟨(R u71 Z714 71),Z4089,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1578,Z2653,Z3658⟩,⟨⟨Z947,Z4153,Z947,Z947⟩,Z1794,Z2811,Z3875⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3977,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1306,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3211⟩,⟨⟨Z510,(R Z4041 u114 114),Z510,Z510⟩,(R Z1475 u89 89),Z2392,Z3446⟩,⟨⟨Z758,Z4105,Z758,Z758⟩,Z1627,Z2680,Z3738⟩,⟨Z998,(R Z1876 u5 5),Z2849,Z3907⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3993,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1372 u89 89) u123 123),(R u108 Z2263 108),Z3305⟩,⟨⟨Z580,Z4057,Z580,Z580⟩,Z1518,(R (R Z2456 u44 44) u64 64),Z3550⟩,⟨⟨Z845,Z4121,Z845,Z845⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2726 u49 49) u61 61),Z3791⟩,⟨(R u6 Z1071 6),(R u70 Z1946 70),Z2888,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3947,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1142 71),Z2011,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u65 Z396 65),Z4013,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1399,Z2332,Z3341⟩,⟨⟨(R u70 Z674 70),Z4077,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1550,Z2630,Z3619⟩,⟨⟨Z913,Z4141,Z913,Z913⟩,Z1760,Z2788,Z3854⟩⟩,⟨⟨⟨Z88,(R Z3965 u114 114),Z88,Z88⟩,Z1187,Z2063,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z475,Z4029,Z475,Z475⟩,Z1417,Z2374,Z3415⟩,⟨⟨(R u71 Z723 71),Z4093,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1587,Z2658,Z3690⟩,⟨⟨Z972,Z4157,Z972,Z972⟩,(R Z1823 u44 44),Z2815,Z3883⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3981,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2222 u105 105) u123 123),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z519,Z4045,Z519,Z519⟩,Z1484,Z2396,Z3486⟩,⟨⟨Z781,Z4109,Z781,Z781⟩,Z1636,Z2691,Z3759⟩,⟨Z1003,Z1890,Z2856,Z3911⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3997,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1376,(R u108 Z2268 108),Z3309⟩,⟨⟨(R Z602 u5 5),Z4061,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1523,(R (R Z2461 u44 44) u64 64),Z3575⟩,⟨⟨Z858,(R Z4125 u114 114),Z858,Z858⟩,Z1704,Z2754,Z3805⟩,⟨(R u70 Z1089 70),Z1952,Z2901,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1153 71),Z2023,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z421,Z4017,Z421,Z421⟩,Z1405,Z2341,Z3376⟩,⟨⟨Z686,Z4081,Z686,Z686⟩,Z1561,(R Z2645 u123 123),Z3635⟩,⟨⟨Z926,Z4145,Z926,Z926⟩,Z1772,(R Z2801 u114 114),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3969,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1204,(R u108 Z2156 108),Z3178⟩,⟨⟨Z481,Z4033,Z481,Z481⟩,Z1421,Z2383,Z3433⟩,⟨⟨(R u71 Z732 71),Z4097,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1612 u64 64),Z2662,Z3718⟩,⟨⟨Z976,Z4161,Z976,Z976⟩,(R u108 Z1834 108),Z2821,Z3896⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3985,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1322,(R u108 Z2253 108),(R Z3262 u123 123)⟩,⟨⟨(R Z550 u44 44),Z4049,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1496,Z2413,Z3510⟩,⟨⟨Z789,Z4113,Z789,Z789⟩,Z1640,(R Z2697 u114 114),Z3763⟩,⟨Z1019,(R u6 Z1909 6),Z2875,Z3915⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4001 u114 114),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1382,Z2276,Z3317⟩,⟨⟨Z633,Z4065,Z633,Z633⟩,Z1534,Z2476,Z3581⟩,⟨⟨Z882,Z4129,Z882,Z882⟩,Z1718,Z2758,Z3817⟩,⟨(R u70 Z1099 70),(R u7 Z1976 7),Z2908,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3957,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1168,Z2035,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z442,Z4021,Z442,Z442⟩,Z1409,Z2361,Z3384⟩,⟨⟨(R u7 Z703 7),Z4085,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1569,Z2649,Z3651⟩,⟨⟨Z933,(R Z4149 u114 114),Z933,Z933⟩,Z1783,Z2807,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3973,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1213,Z2188,(R u125 Z3193 125)⟩,⟨⟨Z493,Z4037,Z493,Z493⟩,Z1436,Z2387,Z3439⟩,⟨⟨Z749,Z4101,Z749,Z749⟩,Z1616,Z2666,Z3724⟩,⟨⟨Z980,Z4165,Z980,Z980⟩,Z1866,Z2838,Z3903⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3989,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1348 u25 25) u59 59),(R u108 Z2259 108),Z3301⟩,⟨⟨(R u108 Z557 108),Z4053,(R u108 Z557 108),(R u108 Z557 108)⟩,Z1508,Z2431,Z3531⟩,⟨⟨(R u65 Z821 65),Z4117,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1661 u41 41) u49 49),Z2710,Z3784⟩,⟨(R Z1054 u69 69),(R u6 Z1923 6),Z2882,Z3919⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4005,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1386,(R (R Z2297 u41 41) u61 61),Z3321⟩,⟨⟨(R u6 Z648 6),Z4069,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1538,(R Z2564 u49 49),Z3603⟩,⟨⟨Z899,(R Z4133 u114 114),Z899,Z899⟩,Z1746,Z2765,Z3828⟩,⟨(R u7 Z1113 7),(R u71 Z1994 71),(R u58 (R u57 Z2947 57) 58),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1130 7),(R u71 Z2003 71),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u1 Z370 1),Z4010,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1393,Z2329,Z3335⟩,⟨⟨(R u70 Z667 70),Z4074,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1546,(R (R Z2620 u49 49) u59 59),Z3616⟩,⟨⟨Z907,Z4138,Z907,Z907⟩,Z1752,Z2782,Z3843⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3962,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1178,Z2054,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z466,Z4026,Z466,Z466⟩,Z1414,Z2369,Z3405⟩,⟨⟨(R u71 Z717 71),Z4090,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1579,Z2654,Z3660⟩,⟨⟨Z951,Z4154,Z951,Z951⟩,Z1797,Z2812,Z3880⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3978,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1307,(R (R Z2195 u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,Z1481,Z2393,Z3462⟩,⟨⟨Z760,(R Z4106 u114 114),Z760,Z760⟩,Z1628,Z2681,Z3739⟩,⟨Z999,Z1879,Z2850,Z3908⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3994,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1373 u123 123),(R u108 Z2264 108),Z3306⟩,⟨⟨Z590,Z4058,Z590,Z590⟩,Z1519,(R Z2457 u44 44),Z3564⟩,⟨⟨Z846,Z4122,Z846,Z846⟩,Z1693,Z2730,Z3792⟩,⟨(R u6 Z1073 6),(R u70 Z1947 70),Z2892,(R Z3925 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3948,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1144 71),Z2016,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u65 Z399 65),Z4014,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1402,Z2333,Z3372⟩,⟨⟨(R u70 Z676 70),Z4078,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1552,(R (R Z2641 u113 113) u123 123),Z3620⟩,⟨⟨Z916,Z4142,Z916,Z916⟩,Z1763,Z2793,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3966 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1194,Z2117,(R u125 Z3155 125)⟩,⟨⟨Z477,Z4030,Z477,Z477⟩,Z1418,Z2377,Z3422⟩,⟨⟨(R u71 Z726 71),Z4094,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1609 u64 64),Z2659,Z3696⟩,⟨⟨Z973,Z4158,Z973,Z973⟩,(R Z1824 u44 44),Z2817,Z3884⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3982,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1319 u89 89) u122 122),(R u108 Z2250 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z522,Z4046,Z522,Z522⟩,Z1485,Z2398,Z3500⟩,⟨⟨Z784,Z4110,Z784,Z784⟩,Z1637,Z2692,Z3760⟩,⟨Z1009,(R Z1901 u69 69),Z2858,Z3912⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3998,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1378,(R u108 Z2269 108),Z3310⟩,⟨⟨(R Z627 u69 69),Z4062,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1525,Z2465,Z3577⟩,⟨⟨Z860,Z4126,Z860,Z860⟩,Z1705,Z2755,Z3806⟩,⟨(R u70 Z1091 70),(R u7 Z1965 7),Z2904,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3954,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1155 71),Z2025,(R u108 Z3097 108)⟩,⟨⟨Z424,Z4018,Z424,Z424⟩,Z1406,Z2343,Z3378⟩,⟨⟨(R u7 Z691 7),Z4082,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1565,(R (R Z2646 u113 113) u123 123),Z3637⟩,⟨⟨Z928,Z4146,Z928,Z928⟩,Z1775,(R Z2802 u114 114),Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3970,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1207,(R u108 Z2158 108),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z484,Z4034,Z484,Z484⟩,Z1422,Z2384,Z3434⟩,⟨⟨Z739,Z4098,Z739,Z739⟩,(R Z1613 u64 64),Z2663,Z3719⟩,⟨⟨Z977,Z4162,Z977,Z977⟩,(R u108 Z1842 108),Z2823,Z3897⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3986,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1344 u25 25) u59 59),(R u108 Z2254 108),Z3291⟩,⟨⟨(R Z551 u44 44),Z4050,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1497,Z2415,Z3512⟩,⟨⟨(R u1 Z795 1),Z4114,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1644 1),(R Z2699 u114 114),Z3764⟩,⟨Z1022,(R u6 Z1912 6),Z2878,Z3916⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4002 u114 114),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1383,Z2278,Z3318⟩,⟨⟨(R u6 Z635 6),Z4066,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1535,Z2485,Z3591⟩,⟨⟨(R Z894 u114 114),Z4130,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1724,Z2759,Z3823⟩,⟨(R u70 Z1100 70),(R u7 Z1977 7),Z2909,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3958,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1170,Z2040,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z446,Z4022,Z446,Z446⟩,Z1410,Z2362,Z3385⟩,⟨⟨(R u7 Z704 7),Z4086,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1570,Z2650,Z3652⟩,⟨⟨Z939,(R Z4150 u114 114),Z939,Z939⟩,Z1784,Z2808,Z3868⟩⟩,⟨⟨⟨Z161,Z3974,Z161,Z161⟩,Z1269,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u125 Z3194 125)⟩,⟨⟨Z495,Z4038,Z495,Z495⟩,(R (R Z1450 u25 25) u61 61),Z2388,Z3441⟩,⟨⟨Z751,Z4102,Z751,Z751⟩,Z1617,Z2667,Z3733⟩,⟨⟨Z981,Z4166,Z981,Z981⟩,Z1869,Z2839,Z3904⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3990,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1365,(R u108 Z2260 108),Z3302⟩,⟨⟨(R u108 Z562 108),Z4054,(R u108 Z562 108),(R u108 Z562 108)⟩,Z1511,Z2433,Z3543⟩,⟨⟨(R u65 Z824 65),Z4118,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1670 65),(R (R Z2721 u49 49) u61 61),Z3786⟩,⟨Z1057,(R u70 Z1938 70),(R Z2883 u64 64),Z3920⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4006,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1387,(R (R Z2299 u41 41) u61 61),Z3323⟩,⟨⟨(R u6 Z651 6),(R Z4070 u114 114),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1539,Z2594,Z3610⟩,⟨⟨Z900,Z4134,Z900,Z900⟩,Z1747,Z2766,Z3829⟩,⟨(R u7 Z1116 7),(R u71 Z1997 71),(R u58 (R u57 Z2948 57) 58),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3944,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1132,(R u71 Z2004 71),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u1 Z379 1),Z4011,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1394,Z2330,Z3337⟩,⟨⟨(R u70 Z670 70),Z4075,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1547,Z2626,Z3617⟩,⟨⟨Z909,Z4139,Z909,Z909⟩,Z1754,Z2783,Z3847⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3963,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1181,Z2059,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z469,Z4027,Z469,Z469⟩,Z1415,Z2371,Z3408⟩,⟨⟨(R u71 Z720 71),Z4091,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1584,Z2655,Z3661⟩,⟨⟨Z960,Z4155,Z960,Z960⟩,Z1799,Z2813,Z3881⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3979,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1312,(R u108 Z2201 108),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z513,Z4043,Z513,Z513⟩,Z1482,Z2394,Z3467⟩,⟨⟨Z769,Z4107,Z769,Z769⟩,Z1634,Z2682,Z3756⟩,⟨Z1001,Z1883,Z2853,Z3909⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3995,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1374 u89 89) u123 123),(R u108 Z2265 108),Z3307⟩,⟨⟨Z596,Z4059,Z596,Z596⟩,Z1520,(R (R Z2458 u44 44) u64 64),Z3572⟩,⟨⟨Z847,Z4123,Z847,Z847⟩,Z1695,(R Z2749 u113 113),Z3801⟩,⟨(R u6 Z1077 6),(R u70 Z1950 70),Z2894,(R Z3926 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3950,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1146 71),Z2019,(R u58 Z2972 58)⟩,⟨⟨(R u65 Z405 65),Z4015,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1403,Z2335,Z3373⟩,⟨⟨(R u70 Z677 70),Z4079,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1553,(R (R Z2642 u113 113) u123 123),Z3625⟩,⟨⟨Z921,Z4143,Z921,Z921⟩,Z1768,Z2794,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3967,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1198,(R (R Z2139 u41 41) u44 44),Z3158⟩,⟨⟨Z478,Z4031,Z478,Z478⟩,Z1419,Z2379,Z3425⟩,⟨⟨(R u71 Z729 71),(R Z4095 u114 114),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1610 u64 64),Z2660,Z3708⟩,⟨⟨Z974,Z4159,Z974,Z974⟩,(R Z1825 u44 44),Z2819,Z3885⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3983,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1320 u89 89) u122 122),(R u108 Z2251 108),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z527,Z4047,Z527,Z527⟩,Z1492,Z2399,Z3505⟩,⟨⟨Z786,Z4111,Z786,Z786⟩,Z1638,Z2693,Z3761⟩,⟨Z1011,(R Z1902 u69 69),Z2859,Z3913⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3999,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1380,(R u108 Z2271 108),Z3314⟩,⟨⟨(R Z628 u69 69),Z4063,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1526,(R u108 Z2466 108),Z3578⟩,⟨⟨Z873,Z4127,Z873,Z873⟩,Z1707,Z2756,Z3808⟩,⟨(R u70 Z1095 70),(R u7 Z1971 7),Z2906,Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1156 71),Z2028,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z434,Z4019,Z434,Z434⟩,Z1407,Z2345,Z3380⟩,⟨⟨(R u7 Z694 7),(R Z4083 u114 114),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1566,Z2647,Z3641⟩,⟨⟨Z929,(R Z4147 u114 114),Z929,Z929⟩,Z1778,(R Z2804 u114 114),Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3971,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1210,(R (R Z2168 u105 105) u122 122),(R u125 Z3188 125)⟩,⟨⟨Z487,Z4035,Z487,Z487⟩,Z1426,Z2385,Z3436⟩,⟨⟨Z745,Z4099,Z745,Z745⟩,Z1614,Z2664,Z3721⟩,⟨⟨Z978,Z4163,Z978,Z978⟩,Z1852,Z2833,Z3901⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3987,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1345 u25 25) u59 59),(R u108 Z2255 108),Z3295⟩,⟨⟨(R Z552 u44 44),Z4051,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1506,Z2429,Z3514⟩,⟨⟨(R u1 Z804 1),Z4115,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1647 1),Z2700,Z3775⟩,⟨(R Z1051 u69 69),(R u6 Z1918 6),(R Z2880 u64 64),Z3917⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4003,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1384,Z2280,Z3319⟩,⟨⟨(R u6 Z642 6),Z4067,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1536,(R u58 Z2559 58),Z3596⟩,⟨⟨(R Z896 u114 114),Z4131,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1730,Z2760,Z3826⟩,⟨(R u70 Z1102 70),(R u7 Z1978 7),Z2910,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3959,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1172,Z2045,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z447,Z4023,Z447,Z447⟩,Z1411,Z2366,Z3386⟩,⟨⟨(R u7 Z706 7),Z4087,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1572,Z2651,Z3654⟩,⟨⟨Z942,(R Z4151 u114 114),Z942,Z942⟩,Z1786,Z2809,Z3873⟩⟩,⟨⟨⟨Z189,Z3975,Z189,Z189⟩,Z1286,(R (R Z2192 u41 41) u44 44),Z3198⟩,⟨⟨Z500,Z4039,Z500,Z500⟩,(R (R Z1451 u25 25) u61 61),Z2389,Z3443⟩,⟨⟨Z752,Z4103,Z752,Z752⟩,Z1619,Z2678,Z3735⟩,⟨⟨Z990,Z4167,Z990,Z990⟩,(R Z1874 u5 5),Z2843,Z3905⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3991,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1370 u89 89) u123 123),(R u108 Z2261 108),Z3303⟩,⟨⟨(R u108 Z566 108),Z4055,(R u108 Z566 108),(R u108 Z566 108)⟩,Z1513,Z2434,Z3545⟩,⟨⟨(R u65 Z830 65),Z4119,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1673 65),(R (R Z2722 u49 49) u61 61),Z3787⟩,⟨(R u6 Z1060 6),(R u70 Z1941 70),(R Z2884 u64 64),Z3922⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4007,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1389,(R Z2300 u61 61),Z3327⟩,⟨⟨(R u6 Z653 6),Z4071,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1541,(R (R Z2615 u49 49) u59 59),Z3613⟩,⟨⟨Z902,Z4135,Z902,Z902⟩,Z1748,Z2768,Z3830⟩,⟨(R u7 Z1118 7),(R u71 Z1999 71),(R u58 (R u57 Z2949 57) 58),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3946,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1139 71),Z2005,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4012,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1395,Z2331,Z3339⟩,⟨⟨(R u70 Z673 70),Z4076,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1549,Z2627,Z3618⟩,⟨⟨Z911,(R Z4140 u114 114),Z911,Z911⟩,Z1757,Z2787,Z3849⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3964,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1186,Z2062,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z474,Z4028,Z474,Z474⟩,Z1416,Z2372,Z3412⟩,⟨⟨(R u71 Z721 71),Z4092,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1586,Z2657,Z3663⟩,⟨⟨Z970,Z4156,Z970,Z970⟩,Z1822,Z2814,Z3882⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3980,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1317 u89 89) u122 122),(R u108 Z2205 108),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z516,Z4044,Z516,Z516⟩,Z1483,Z2395,Z3472⟩,⟨⟨Z775,Z4108,Z775,Z775⟩,Z1635,Z2690,Z3758⟩,⟨Z1002,Z1889,Z2854,Z3910⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3996,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1375,(R u108 Z2266 108),Z3308⟩,⟨⟨Z599,Z4060,Z599,Z599⟩,Z1522,(R (R Z2460 u44 44) u64 64),Z3574⟩,⟨⟨Z849,Z4124,Z849,Z849⟩,Z1696,Z2753,Z3803⟩,⟨Z1079,(R u70 Z1951 70),Z2898,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1148 71),Z2022,Z3052⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4016,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1404,Z2340,Z3375⟩,⟨⟨(R u70 Z679 70),Z4080,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1555,(R (R Z2644 u113 113) u123 123),Z3632⟩,⟨⟨Z924,Z4144,Z924,Z924⟩,Z1769,(R Z2800 u114 114),Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3968,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1200,(R u108 Z2154 108),(R u58 Z3176 58)⟩,⟨⟨Z480,Z4032,Z480,Z480⟩,Z1420,Z2382,Z3432⟩,⟨⟨(R u71 Z730 71),Z4096,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1611 u64 64),Z2661,Z3716⟩,⟨⟨Z975,Z4160,Z975,Z975⟩,(R u108 Z1827 108),Z2820,Z3886⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3984,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1321 u122 122),(R u108 Z2252 108),Z3246⟩,⟨⟨Z533,Z4048,Z533,Z533⟩,Z1494,Z2401,Z3508⟩,⟨⟨Z787,Z4112,Z787,Z787⟩,Z1639,(R Z2696 u114 114),Z3762⟩,⟨Z1013,Z1905,Z2872,Z3914⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4000,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1381,(R u108 Z2274 108),Z3315⟩,⟨⟨(R Z630 u69 69),Z4064,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1528,(R u108 Z2474 108),Z3579⟩,⟨⟨Z876,Z4128,Z876,Z876⟩,Z1715,Z2757,Z3809⟩,⟨(R u70 Z1097 70),(R u7 Z1974 7),Z2907,Z3931⟩⟩⟩,⟨⟨⟨⟨Z35,Z3956,Z35,Z35⟩,Z1163,Z2034,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z437,Z4020,Z437,Z437⟩,Z1408,Z2360,Z3382⟩,⟨⟨(R u7 Z700 7),Z4084,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1567,Z2648,Z3644⟩,⟨⟨Z931,(R Z4148 u114 114),Z931,Z931⟩,Z1780,Z2806,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3972,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1212,Z2170,(R u125 Z3192 125)⟩,⟨⟨Z490,Z4036,Z490,Z490⟩,Z1428,Z2386,Z3437⟩,⟨⟨Z746,Z4100,Z746,Z746⟩,Z1615,Z2665,Z3722⟩,⟨⟨Z979,Z4164,Z979,Z979⟩,Z1860,Z2837,Z3902⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3988,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1346 u25 25) u59 59),(R u108 Z2257 108),Z3297⟩,⟨⟨(R Z553 u44 44),Z4052,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1507,Z2430,Z3515⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4116 u114 114),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u1 Z1653 1),Z2703,Z3778⟩,⟨(R Z1053 u69 69),(R u6 Z1920 6),(R Z2881 u64 64),Z3918⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4004,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1385,Z2285,Z3320⟩,⟨⟨(R u6 Z647 6),Z4068,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1537,Z2560,Z3602⟩,⟨⟨Z898,Z4132,Z898,Z898⟩,(R Z1742 u114 114),Z2764,Z3827⟩,⟨(R u70 Z1103 70),(R u71 Z1991 71),Z2911,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3960,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1174,Z2049,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z457,Z4024,Z457,Z457⟩,Z1412,Z2367,Z3388⟩,⟨⟨Z709,Z4088,Z709,Z709⟩,Z1573,Z2652,Z3656⟩,⟨⟨Z945,(R Z4152 u114 114),Z945,Z945⟩,Z1789,Z2810,Z3874⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3976,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1290 u25 25),(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨Z503,Z4040,Z503,Z503⟩,(R (R Z1454 u25 25) u61 61),Z2390,Z3445⟩,⟨⟨Z755,Z4104,Z755,Z755⟩,Z1622,Z2679,Z3737⟩,⟨Z992,(R Z1875 u5 5),Z2845,Z3906⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3992,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1371 u89 89) u123 123),(R u108 Z2262 108),Z3304⟩,⟨⟨Z574,(R Z4056 u114 114),Z574,Z574⟩,Z1514,Z2435,Z3546⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4120,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u65 Z1679 65),(R (R Z2725 u49 49) u61 61),Z3789⟩,⟨(R u6 Z1069 6),(R u70 Z1944 70),(R Z2885 u64 64),Z3923⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4008,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1390,(R (R Z2302 u41 41) u61 61),Z3328⟩,⟨⟨(R u70 Z661 70),Z4072,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1544,(R (R Z2616 u49 49) u59 59),Z3614⟩,⟨⟨Z903,Z4136,Z903,Z903⟩,Z1749,Z2779,Z3831⟩,⟨(R u7 Z1120 7),(R u71 Z2000 71),(R u58 (R u57 Z2950 57) 58),Z3941⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
