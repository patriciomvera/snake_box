import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s1835613 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (lf 11879702699) (lf 13826056386) (lf 1076488969238724782)) (node (node (lf 48929945346069) (lf 116560715481146) (lf 48929945346069) (lf 48929945346069)) (lf 105015777091751) (lf 121510599237781) (lf 8523849851)) (node (lf 4362346525) (lf 68723839311931) (lf 1859683) (lf 3293443)) (node (lf 100617059360931) (lf 9371810785588751483038) (lf 57731273498665) (lf 3408193))) (node (node (node (lf 148439304618014) (lf 3383707) (lf 148439304618014) (lf 148439304618014)) (lf 4362477609) (lf 128656552321218) (lf 974931)) (node (node (lf 3959676955) (lf 128657088397396) (lf 3959676955) (lf 3959676955)) (lf 35737953542169) (lf 6376104011) (lf 1144052860663447738)) (node (lf 15235063971) (lf 139100906021045) (lf 15504007331) (lf 3260687)) (node (lf 128104447402149) (lf 141300197728441) (lf 13355938164155175485482) (lf 3162443))) (node (node (node (lf 7748434236364146507923) (lf 138548666662936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170915) (lf 7449731147) (lf 1728691)) (node (node (lf 10537361557) (lf 139653681234026) (lf 10537361557) (lf 10537361557)) (lf 12416622745) (lf 761885) (lf 1153060609606910140)) (node (lf 10773348927599102173218) (lf 1564735) (lf 125909316706469) (lf 3162407)) (node (lf 102815948431523) (lf 97322144410151951708749891) (lf 130307900350669) (lf 3440993))) (node (node (node (lf 117110136316053) (lf 1474612) (lf 117110136316053) (lf 117110136316053)) (lf 101716973740197) (lf 680003) (lf 17114783927)) (node (lf 86441664369572614550798358) (lf 103916399648923) (lf 778319) (lf 140204578824415)) (node (lf 30239321546787) (lf 106115691405487) (lf 108202919607636519910162470) (lf 3522869)) (node (lf 12684992683) (lf 5704884293) (lf 7449927727) (lf 3539303)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 11745452199) (lf 1477237858288320580) (lf 202317522337840)) (node (node (lf 119307817394325) (lf 138550948364346) (lf 119307817394325) (lf 119307817394325)) (lf 9076653869361651925142) (lf 990910679573217428) (lf 8523833451)) (node (lf 106113677910169) (lf 35738221977645) (lf 6778806307) (lf 3449251)) (node (lf 819750800968704162) (lf 11806208975238779568176) (lf 860261) (lf 3522881))) (node (node (node (lf 13825851550) (lf 3506559) (lf 13825851550) (lf 13825851550)) (lf 105564995961004) (lf 13758980293) (lf 811091)) (node (node (lf 102815008792731) (lf 1884262) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974313) (lf 6376022091) (lf 14020088513050675216444)) (node (lf 12013887651) (lf 106115557138589) (lf 1876069) (lf 3162391)) (node (lf 6789194545579406164104) (lf 9445602264933595545776) (lf 130307900334251) (lf 3391829))) (node (node (node (lf 46732801122323) (lf 105564391079976) (lf 46732801122323) (lf 46732801122323)) (lf 12282388627) (lf 14027448519) (lf 8389566517)) (node (lf 12684894365) (lf 12416524441) (lf 6241820701) (lf 2089087)) (node (lf 125905692565667) (lf 69823350956091) (lf 130307497435301) (lf 3424553)) (node (lf 129204361715875) (lf 15235326147) (lf 139104127590605) (lf 3539297))) (node (node (node (lf 1237015) (lf 138550545711156) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 116562394103954) (lf 17249001657)) (node (lf 14966595743) (lf 105015911211163) (lf 8523603999) (lf 9408965512754617893054)) (node (lf 56628540153895) (lf 106115691372703) (lf 128108608643239) (lf 3473719)) (node (lf 15906250925) (lf 11953940565911115702338) (lf 61030076833871) (lf 3457387)))) (node (node (node (node (lf 1245321) (lf 3375485) (lf 1245321) (lf 1245321)) (lf 16040452263) (lf 7181279307) (lf 24696913968)) (node (node (lf 6789122479188201341064) (lf 125357211287616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 1777753) (lf 8255266875)) (node (lf 105563922088088) (lf 68723570810909) (lf 7181459523) (lf 3383707)) (node (lf 1384489) (lf 11806208974138999439392) (lf 15638257893) (lf 3342661))) (node (node (node (lf 1812127763) (lf 100065759117336) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 14832771277) (lf 2023651)) (node (node (lf 102265051635858) (lf 126459138850916) (lf 102265051635858) (lf 102265051635858)) (lf 12953526455) (lf 12765696389844770111562) (lf 141304224768221)) (node (lf 29139809902627) (lf 139100905971885) (lf 13134550210374361710628) (lf 3490073)) (node (lf 8560118009301034123400) (lf 9445602263833815416992) (lf 129207851638955) (lf 3539285))) (node (node (node (lf 10182981046451145187346) (lf 126455112319016) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1482805) (lf 14966972615) (lf 2023543)) (node (lf 14832607389) (lf 34638710399003) (lf 139103053717709) (lf 14093884496544902398014)) (node (lf 125906229469349) (lf 69823216705591) (lf 1062975421309026468) (lf 3309867)) (node (lf 1053937981860438178) (lf 14161633475) (lf 1135037413527748780) (lf 3457381))) (node (node (node (lf 100615582834835) (lf 116560447045686) (lf 100615582834835) (lf 100615582834835)) (lf 846776247694688404) (lf 102762974726248130400632852) (lf 17248755897)) (node (lf 12819095703) (lf 9224227824150620029082) (lf 17047478430) (lf 17249050817)) (node (lf 10846928735012546469922) (lf 105015911309487) (lf 9076870068535266394278) (lf 3440955)) (node (lf 8707709976289488486564) (lf 125908377247941) (lf 131407411994831) (lf 3408241)))) (node (node (node (node (lf 1417373) (lf 3473789) (lf 1417373) (lf 1417373)) (lf 4362477615) (lf 129206509478091) (lf 958547)) (node (node (lf 7969822190145161576584) (lf 139650862661696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558569) (lf 729113) (lf 16980598971)) (node (lf 3422855203) (lf 106115557187741) (lf 15369789635) (lf 3293453)) (node (lf 89464347826477860678582308) (lf 141300197744825) (lf 128108541542568) (lf 3424585))) (node (node (node (lf 10403111059) (lf 1245208) (lf 10403111059) (lf 10403111059)) (lf 3691405347) (lf 8707854109071898132676) (lf 2056403)) (node (node (lf 1946378261) (lf 128658296356966) (lf 1946378261) (lf 1946378261)) (lf 106115288703129) (lf 1810525) (lf 141304224653501)) (node (lf 55528894308389) (lf 9298023808194401697948) (lf 128108474425541) (lf 3277089)) (node (lf 58827831894059) (lf 5570601027) (lf 9224444023324234301610) (lf 3490139))) (node (node (node (lf 117108525670547) (lf 100067638165556) (lf 117108525670547) (lf 117108525670547)) (lf 93091568025198314593337364) (lf 1712334) (lf 2089207)) (node (lf 4228128799) (lf 105016045559987) (lf 138553297895580) (lf 141304358985919)) (node (lf 1026919682362613922) (lf 69823216672799) (lf 65428391780423) (lf 3391797)) (node (lf 4094009381) (lf 5704818755) (lf 7449960527) (lf 3408231))) (node (node (node (lf 100066162573463) (lf 128655075131446) (lf 100066162573463) (lf 100066162573463)) (lf 93696104730989123407855654) (lf 121510330785989) (lf 140753998905528)) (node (lf 1318945) (lf 1548349) (lf 1585318752055656480) (lf 3195139)) (node (lf 127004935774371) (lf 140200551866527) (lf 9076870067985174806694) (lf 3277119)) (node (lf 3154468903) (lf 6912794691) (lf 140203773452495) (lf 3506545))))) (node (node (node (node (node (lf 141841429446674) (lf 3473779) (lf 141841429446674) (lf 141841429446674)) (lf 11879702695) (lf 15436669122) (lf 1144045712696787118)) (node (node (lf 84628054252200188107194376) (lf 1523770) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015642742935) (lf 119311307415701) (lf 8389615723)) (node (lf 4362346521) (lf 33539064504365) (lf 6913040483) (lf 3326211)) (node (lf 127005338427555) (lf 9371810785588483047582) (lf 860263) (lf 3440961))) (node (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (lf 11215908654132681343016) (lf 1679437) (lf 974899)) (node (node (lf 3959644179) (lf 138552693194836) (lf 3959644179) (lf 3959644179)) (lf 31339638497305) (lf 6376103963) (lf 2072701)) (node (lf 11476983971) (lf 139100906021037) (lf 15772442819) (lf 3293455)) (node (lf 128104984289447) (lf 141300197728433) (lf 13355992209000575352874) (lf 3408207))) (node (node (node (lf 1220629) (lf 139648178307096) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 6375989319) (lf 1126035161941164210)) (node (node (lf 12684861595) (lf 139654889193596) (lf 12684861595) (lf 12684861595)) (lf 106115288604825) (lf 8389369941) (lf 1153060609606779068)) (node (lf 10773348927599370608674) (lf 35738356244535) (lf 130307766132933) (lf 3227943)) (node (lf 129204227498147) (lf 13356277955) (lf 130307900350637) (lf 3473761))) (node (node (node (lf 117110136348821) (lf 125356405981236) (lf 117110136348821) (lf 117110136348821)) (lf 101716973740181) (lf 679955) (lf 16577781943)) (node (lf 10805829787) (lf 103916399583387) (lf 1040479) (lf 9445881521099734106334)) (node (lf 56627600613411) (lf 106115691405471) (lf 108203214755541699262988326) (lf 3359031)) (node (lf 15906218155) (lf 6778626117) (lf 8523735119) (lf 3359083)))) (node (node (node (node (lf 13020446866) (lf 3449251) (lf 13020446866) (lf 13020446866)) (lf 12819226795) (lf 1477237858288320520) (lf 202317522337840)) (node (node (lf 119307280490633) (lf 139650460008506) (lf 119307280490633) (lf 119307280490633)) (lf 9076626847213796245654) (lf 972894631594852500) (lf 1040507)) (node (lf 106113677893785) (lf 35738221977629) (lf 7181492323) (lf 3482023)) (node (lf 1035923583082487970) (lf 11806208975238779568160) (lf 7047258153) (lf 3547567))) (node (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (lf 105564995961000) (lf 14832738507) (lf 811059)) (node (node (lf 102814874558611) (lf 1917034) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974297) (lf 6376022043) (lf 1711436586065559612)) (node (lf 15235113123) (lf 139101174472885) (lf 55531981545509) (lf 3211543)) (node (lf 8560118009301034123428) (lf 9445602264933595545760) (lf 130307900137643) (lf 3424597))) (node (node (node (lf 29139004497941) (lf 116559507521576) (lf 29139004497941) (lf 29139004497941)) (lf 12550824099) (lf 13893198023) (lf 7852564565)) (node (lf 14832378013) (lf 7084382990303170461848) (lf 8389369933) (lf 69826438225983)) (node (lf 125906229436579) (lf 35738356211759) (lf 1062977070778040516) (lf 3506473)) (node (lf 129205167055019) (lf 13624729795) (lf 139104127590573) (lf 3375461))) (node (node (node (lf 30238247673875) (lf 139650057355316) (lf 30238247673875) (lf 30238247673875)) (lf 846777897163571364) (lf 1744981) (lf 16577667257)) (node (lf 10671579287) (lf 102816351084699) (lf 8523603999) (lf 17249067261)) (node (lf 56628003266595) (lf 140200686117047) (lf 131407277777063) (lf 3522871)) (node (lf 12684992677) (lf 117111747289283) (lf 61030076833839) (lf 3285391)))) (node (node (node (node (lf 1376393) (lf 3391869) (lf 1376393) (lf 1376393)) (lf 16040583343) (lf 7181295691) (lf 974965)) (node (node (lf 7969714099905612644488) (lf 126456722931776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558581) (lf 729173) (lf 1007675)) (node (lf 105563922071704) (lf 95509714830349899516968988) (lf 7181459491) (lf 3178765)) (node (lf 26940786663461) (lf 106115691421881) (lf 128108608659625) (lf 3162439))) (node (node (node (lf 10134659219) (lf 102264782405656) (lf 10134659219) (lf 10134659219)) (lf 3557187619) (lf 14832738501) (lf 2023635)) (node (node (lf 102265185853586) (lf 128658162139236) (lf 102265185853586) (lf 102265185853586)) (lf 12416639145) (lf 12765696389844770111514) (lf 141304224768189)) (node (lf 55528894275619) (lf 139100905971869) (lf 107598678058756990325784612) (lf 3244315)) (node (lf 8560118009301034107016) (lf 1597507) (lf 9224444023324234498250) (lf 3359067))) (node (node (node (lf 99516071190675) (lf 128654135607336) (lf 99516071190675) (lf 99516071190675)) (lf 64325524299813) (lf 16040714439) (lf 8523800679)) (node (lf 8117414157133615939732) (lf 94905178124558541550665770) (lf 139103053717661) (lf 14093884496544365527102)) (node (lf 125906229502117) (lf 69823216705583) (lf 1062977070777794724) (lf 3457325)) (node (lf 1417261) (lf 15235375299) (lf 1957999) (lf 3506533))) (node (node (node (lf 100615985504407) (lf 1490998) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163456660) (lf 102762974708232082422267924) (lf 15638143161)) (node (lf 14966579351) (lf 9224227824150619963546) (lf 6376104025) (lf 141304291885248)) (node (lf 10847144907794660253730) (lf 105015911309471) (lf 8781695141208057757862) (lf 3506491)) (node (lf 3288719399) (lf 116561924366530) (lf 131407411994799) (lf 3441009)))) (node (node (node (node (lf 1679517) (lf 3506557) (lf 1679517) (lf 1679517)) (lf 35737416605737) (lf 129206375243971) (lf 958515)) (node (node (lf 7969822190145161560200) (lf 1736788) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558553) (lf 14564368537) (lf 17114816747)) (node (lf 6644097059) (lf 139101174472891) (lf 15369789603) (lf 3162383)) (node (lf 89464347826474012186542088) (lf 141300197744817) (lf 1925227) (lf 3457353))) (node (node (node (lf 12013723795) (lf 125354526933016) (lf 12013723795) (lf 12013723795)) (lf 3959840803) (lf 1695823) (lf 2056371)) (node (node (lf 2214830101) (lf 138553901154406) (lf 2214830101) (lf 2214830101)) (lf 12953526453) (lf 761941) (lf 141304224522429)) (node (lf 55528894341157) (lf 9298023808194401632412) (lf 128108474425509) (lf 3178789)) (node (lf 58827831861283) (lf 6644342851) (lf 9224435015574619766954) (lf 3318163))) (node (node (node (lf 117110136283283) (lf 102266661453876) (lf 117110136283283) (lf 117110136283283)) (lf 93091568007182266614972436) (lf 1712332) (lf 2023655)) (node (lf 2080595991) (lf 105016045559979) (lf 138553297830044) (lf 141304358887647)) (node (lf 1026919682631049378) (lf 96114251527134608856825886) (lf 61029808136231) (lf 3424565)) (node (lf 11068316686594672508964) (lf 6778560579) (lf 7449960495) (lf 3424615))) (node (node (node (lf 100066162565266) (lf 138550679928886) (lf 100066162565266) (lf 100066162565266)) (lf 93696104730989123407855638) (lf 121510330785941) (lf 135255501242552)) (node (lf 2214846489) (lf 35738222026805) (lf 193520355475488) (lf 3219847)) (node (lf 100617059377319) (lf 140200551833775) (lf 1908841) (lf 3309887)) (node (lf 4228243495) (lf 6912860231) (lf 140203773452463) (lf 3539313))))) (node (node (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 15436726471) (lf 1144045712428351662)) (node (node (lf 119307280507029) (lf 126456320278586) (lf 119307280507029) (lf 119307280507029)) (lf 7010591510958326464662) (lf 121510330671253) (lf 1024123)) (node (lf 10625612834976808796184) (lf 33539064504349) (lf 7181475939) (lf 3350935)) (node (lf 127005875298467) (lf 1581121) (lf 7047274537) (lf 3473729))) (node (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (lf 106114751766697) (lf 5167996997) (lf 1007715)) (node (node (lf 10404224882845128286226) (lf 139652204838996) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953443865) (lf 6241804315) (lf 1711436586065756252)) (node (lf 12013854883) (lf 139100906021021) (lf 15772442787) (lf 3326223)) (node (lf 128104984289445) (lf 141300197728417) (lf 131407546245323) (lf 3457359))) (node (node (node (lf 29138736029715) (lf 98967321215016) (lf 29138736029715) (lf 29138736029715)) (lf 12550856883) (lf 7449862223) (lf 8389566565)) (node (lf 14832345243) (lf 12953526441) (lf 6241820749) (lf 1139548160517701820)) (node (lf 99517145063587) (lf 35738356244527) (lf 130307766132901) (lf 3309863)) (node (lf 129205167038635) (lf 13624713411) (lf 139104127639757) (lf 3490145))) (node (node (node (lf 810733705035423890) (lf 126455917625396) (lf 810733705035423890) (lf 810733705035423890)) (lf 103915996995733) (lf 14295916739) (lf 17249001705)) (node (lf 10805829783) (lf 105015911276715) (lf 778271) (lf 9445881521099734106302)) (node (lf 30239724216359) (lf 140200686117051) (lf 108203214782563847118569510) (lf 3408183)) (node (lf 11879686309) (lf 6778691653) (lf 8523735087) (lf 3391851)))) (node (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 1477237858288304136) (lf 24696963120)) (node (node (lf 119309428007061) (lf 116561118134336) (lf 119309428007061) (lf 119309428007061)) (lf 9076653869361651826838) (lf 990909030104334484) (lf 8523833403)) (node (lf 88521290514584) (lf 68723839311925) (lf 6913024067) (lf 3514795)) (node (lf 1035927981531660455) (lf 11806208975238779502624) (lf 7047258153) (lf 3490115))) (node (node (node (lf 1812111379) (lf 92369177608216) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 15906480331) (lf 111830139851395718072385586)) (node (node (lf 102815008776339) (lf 2064508) (lf 102815008776339) (lf 102815008776339)) (lf 12416639157) (lf 6375956507) (lf 14020088513050675216444)) (node (lf 8338730055520019054755) (lf 139101174472877) (lf 13134604255219359170628) (lf 3227927)) (node (lf 8560081976655523119240) (lf 9445602264933595480224) (lf 131407411962027) (lf 3473749))) (node (node (node (lf 46732801155093) (lf 1376296) (lf 46732801155093) (lf 46732801155093)) (lf 12550824083) (lf 14966972619) (lf 7852564533)) (node (lf 12684861589) (lf 1531963) (lf 8389369885) (lf 14093884496544902529118)) (node (lf 99517413531813) (lf 35738356211743) (lf 1062977070778040484) (lf 3522857)) (node (lf 129205167022243) (lf 14161600707) (lf 1067481769849749676) (lf 3391845))) (node (node (node (lf 30238650343447) (lf 102266795671606) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163571348) (lf 51132995510293) (lf 17248887001)) (node (lf 12819095707) (lf 7010609527555859234970) (lf 17047478478) (lf 141304359002305)) (node (lf 56628540137507) (lf 140200686117039) (lf 128108608413863) (lf 3359035)) (node (lf 15906218149) (lf 125907840311491) (lf 110621361574202983892762670) (lf 3342703)))) (node (node (node (node (lf 368669) (lf 3416479) (lf 368669) (lf 368669)) (lf 1450033) (lf 7181262915) (lf 1007733)) (node (node (lf 7969822190145161576596) (lf 128655746220096) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772813353) (lf 5973385241) (lf 17114833147)) (node (lf 2617548835) (lf 106115557187765) (lf 15504023779) (lf 3195149)) (node (lf 26940786663433) (lf 141300197744829) (lf 15638257833) (lf 3227975))) (node (node (node (lf 10403094675) (lf 105563317338136) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 15906480325) (lf 2023603)) (node (node (lf 1286173) (lf 138553766936676) (lf 1286173) (lf 1286173)) (lf 12416639129) (lf 12765696389844770045978) (lf 139105067180253)) (node (lf 29140078370853) (lf 7084401006900703232156) (lf 13134604255219358924836) (lf 3359007)) (node (lf 1400875) (lf 4765294659) (lf 9224444023324234498218) (lf 3391835))) (node (node (node (lf 117108257235091) (lf 138549740404776) (lf 117108257235091) (lf 117108257235091)) (lf 93089501971846011145191444) (lf 16040845519) (lf 8523800631)) (node (lf 1302559) (lf 94905178124558541550665754) (lf 138553297895628) (lf 14093884494345342271550)) (node (lf 810742502202319010) (lf 69823216705567) (lf 1892455) (lf 3211569)) (node (lf 3020251173) (lf 8338874188302428700867) (lf 7449960551) (lf 3539301))) (node (node (node (lf 86871620378770) (lf 125356540198966) (lf 86871620378770) (lf 86871620378770)) (lf 1499191) (lf 119311307530437) (lf 140753999036632)) (node (lf 14966841503) (lf 9224218816401005428890) (lf 6376071201) (lf 3162371)) (node (lf 96218610196643) (lf 140200551866551) (lf 9076843046387410583718) (lf 3522875)) (node (lf 4228259887) (lf 125358017388738) (lf 140203773485263) (lf 3457393)))) (node (node (node (node (lf 1679533) (lf 3539325) (lf 1679533) (lf 1679533)) (lf 3288703017) (lf 129206509461699) (lf 1007735)) (node (node (lf 1269787) (lf 125358553464916) (lf 1269787) (lf 1269787)) (lf 31339772715033) (lf 14564360344) (lf 17114816699)) (node (lf 11208532131) (lf 103916399665325) (lf 15772475619) (lf 3211535)) (node (lf 89464347826477860678582280) (lf 141300197744801) (lf 13355992209000575549514) (lf 3490121))) (node (node (node (lf 14161207443) (lf 126454038577176) (lf 14161207443) (lf 14161207443)) (lf 12282405043) (lf 5302214727) (lf 1859795)) (node (node (lf 6241624093) (lf 139653412798566) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 761933) (lf 139104127525053)) (node (lf 10773132750418941878306) (lf 9298010295745849426076) (lf 130307497681093) (lf 3195173)) (node (lf 10994736874783114616866) (lf 5033746499) (lf 9224444022773874507946) (lf 3375457))) (node (node (node (lf 99516339658901) (lf 105565196386356) (lf 99516339658901) (lf 99516339658901)) (lf 93091568025196665124454420) (lf 1728595) (lf 2023607)) (node (lf 4228112407) (lf 105016045559963) (lf 1135028616360984732) (lf 141304358887615)) (node (lf 1026919682631073957) (lf 96114251527134608588390430) (lf 108203214782563847118798918) (lf 3473717)) (node (lf 11879686315) (lf 55530505150531) (lf 8523735143) (lf 3457383))) (node (node (node (lf 1253401) (lf 139650191573046) (lf 1253401) (lf 1253401)) (lf 93696104703966975552176150) (lf 117112149942421) (lf 140753059381432)) (node (lf 4362346527) (lf 35738222026797) (lf 193520355442720) (lf 3227907)) (node (lf 127005338443943) (lf 140200551833759) (lf 7047274597) (lf 3350935)) (node (lf 7449468967) (lf 1468229558850871362) (lf 1144045712696983758) (lf 3359091))))) (node (node (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 5973270537) (lf 24696963176)) (node (node (lf 119307280507017) (lf 128655343566906) (lf 119307280507017) (lf 119307280507017)) (lf 9076653869361651925158) (lf 990910679573217476) (lf 8389615675)) (node (lf 106113677910173) (lf 68723570860085) (lf 6778806339) (lf 3416479)) (node (lf 127005875364007) (lf 35738356260921) (lf 7047274537) (lf 3506497))) (node (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (lf 97318457409704) (lf 6241755205) (lf 1007667)) (node (node (lf 87421711769747) (lf 1867876) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719541) (lf 6241738779) (lf 1711436586065756220)) (node (lf 15235080355) (lf 106115557138605) (lf 8634112179769926238370) (lf 3178773)) (node (lf 128104447385737) (lf 7121298999747529801888) (lf 131407546245291) (lf 3375445))) (node (node (node (lf 46730922074131) (lf 100066832859176) (lf 46730922074131) (lf 46730922074131)) (lf 12282388643) (lf 12322920488879339946054) (lf 8389566549)) (node (lf 10805813397) (lf 12953526425) (lf 8389369941) (lf 1153060608667254972)) (node (lf 125905424130211) (lf 35738356244511) (lf 128108474179749) (lf 3375401)) (node (lf 102816082649251) (lf 14161584323) (lf 139104127639725) (lf 3514795))) (node (node (node (lf 954848893111279762) (lf 128654940913716) (lf 954848893111279762) (lf 954848893111279762)) (lf 99517816152213) (lf 14295916691) (lf 17249001689)) (node (lf 12819112095) (lf 105015911276699) (lf 8523604047) (lf 9445881521099733975230)) (node (lf 56628003282983) (lf 106115691372719) (lf 108203214782563297027211302) (lf 3424567)) (node (lf 12685025453) (lf 55531042086981) (lf 69826438324327) (lf 3441003)))) (node (node (node (node (lf 2751668233) (lf 3219847) (lf 2751668233) (lf 2751668233)) (lf 12819226791) (lf 1663051) (lf 202317522337840)) (node (node (lf 119307817394313) (lf 1572928) (lf 119307817394313) (lf 119307817394313)) (lf 9076653868811560468630) (lf 990910679573102740) (lf 1007723)) (node (lf 105563922088092) (lf 68723839311917) (lf 6913024035) (lf 3547567)) (node (lf 1035927981531652258) (lf 11806208975238511067168) (lf 860201) (lf 3178821))) (node (node (node (lf 3422724115) (lf 98966247473176) (lf 3422724115) (lf 3422724115)) (lf 3691421747) (lf 14027432133) (lf 2056439)) (node (node (lf 86871888846994) (lf 2080894) (lf 86871888846994) (lf 86871888846994)) (lf 106115288719529) (lf 5570650139) (lf 1711436585662906428)) (node (lf 1351717) (lf 139101174472861) (lf 13134604255219359170596) (lf 3277079)) (node (lf 8560118005452542083208) (lf 9445602264933327044768) (lf 131407411765419) (lf 3490133))) (node (node (node (lf 46732801187861) (lf 125355600674856) (lf 46732801187861) (lf 46732801187861)) (lf 6863008549520194945170) (lf 16040714443) (lf 7852433461)) (node (lf 14832345237) (lf 34638710399019) (lf 68725718556749) (lf 14093884496544902529086)) (node (lf 125905692598437) (lf 69823350956087) (lf 1044961022799544484) (lf 3195179)) (node (lf 837765199746654370) (lf 15235342531) (lf 1135037413930401964) (lf 3424613))) (node (node (node (lf 1252017190694215698) (lf 105565330604086) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 828761849185206420) (lf 102762974726248130400632900) (lf 17248886969)) (node (lf 14966579355) (lf 9224227824150620029098) (lf 14966964382) (lf 17249067201)) (node (lf 56628540203047) (lf 140200686117023) (lf 9076870068535266394310) (lf 3391803)) (node (lf 15906349229) (lf 125908377182403) (lf 140203773485287) (lf 3375473)))) (node (node (node (node (lf 147339658756124) (lf 3441021) (lf 147339658756124) (lf 147339658756124)) (lf 3288719401) (lf 12175328513094859710530) (lf 958563)) (node (node (lf 7969822186296669536392) (lf 138551351017536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772813337) (lf 5973385241) (lf 16980599019)) (node (lf 2885984291) (lf 106115557187757) (lf 15772459235) (lf 3244301)) (node (lf 57727649128485) (lf 106115691389089) (lf 15638241449) (lf 3408201))) (node (node (node (lf 14161191059) (lf 116558433779736) (lf 14161191059) (lf 14161191059)) (lf 3959873587) (lf 15906611405) (lf 2056419)) (node (node (lf 2214830107) (lf 139653278580836) (lf 2214830107) (lf 2214830107)) (lf 106115288703145) (lf 12765696389844098957338) (lf 141304224653533)) (node (lf 55528357437477) (lf 9298023808194401697964) (lf 130307766132963) (lf 3178785)) (node (lf 58827831877675) (lf 5033730115) (lf 8781713157805590528170) (lf 3440987))) (node (node (node (lf 99516339626131) (lf 139649252048936) (lf 99516339626131) (lf 99516339626131)) (lf 93091568025198314593337380) (lf 8781650092566125297862) (lf 7986798647)) (node (lf 2214846487) (lf 94905178115550791936065562) (lf 121510263619740) (lf 115457101795695841518534718)) (node (lf 1026915284316102818) (lf 69823216672815) (lf 56631493189671) (lf 3375413)) (node (lf 3288703013) (lf 1613893) (lf 8523735147) (lf 3359079))) (node (node (node (lf 100065759912082) (lf 126456051843126) (lf 100065759912082) (lf 100065759912082)) (lf 93694038668630720082395158) (lf 119311307530389) (lf 140753999036600)) (node (lf 8191210140627843104918) (lf 9224227823600260169882) (lf 193520355475544) (lf 3187075)) (node (lf 100616656707747) (lf 140200551866543) (lf 9076870068535266164902) (lf 3309885)) (node (lf 7449485359) (lf 1630279) (lf 140203773485231) (lf 3482023)))) (node (node (node (node (lf 13691617436) (lf 3359103) (lf 13691617436) (lf 13691617436)) (lf 4362477613) (lf 113263389532354) (lf 974947)) (node (node (lf 3959660571) (lf 126458065109076) (lf 3959660571) (lf 3959660571)) (lf 35737953542185) (lf 6376104019) (lf 16846250171)) (node (lf 11476967587) (lf 103916399665309) (lf 15504007363) (lf 3244303)) (node (lf 89464347826477860678565896) (lf 106115557171361) (lf 13355992209000575549482) (lf 3539273))) (node (node (node (lf 14161240211) (lf 128653061865496) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 6375989323) (lf 1859763)) (node (node (lf 10805813403) (lf 138554169589866) (lf 10805813403) (lf 10805813403)) (lf 12416622761) (lf 1024093) (lf 1153060609606910172)) (node (lf 10773348923201055662114) (lf 9298023808193998979228) (lf 130307497681061) (lf 3227941)) (node (lf 102816082665643) (lf 6644392003) (lf 139104127639781) (lf 3408225))) (node (node (node (lf 117108525703317) (lf 116560312827956) (lf 117108525703317) (lf 117108525703317)) (lf 93091568025198314593222676) (lf 696403) (lf 17114783975)) (node (lf 6375858207) (lf 103916399648939) (lf 1826911) (lf 141304358756543)) (node (lf 1368103) (lf 106115691405495) (lf 108203214782563847118798886) (lf 3506485)) (node (lf 11611234469) (lf 55531042021443) (lf 7449927759) (lf 3506535))) (node (node (node (lf 18143619768341) (lf 105565599039546) (lf 18143619768341) (lf 18143619768341)) (lf 93696104730988573316399126) (lf 121510599237829) (lf 2056315)) (node (lf 2214830105) (lf 35738222026781) (lf 193520221224992) (lf 3260675)) (node (lf 127005875314855) (lf 7084410014100092207262) (lf 7047274597) (lf 3375425)) (node (lf 7449600047) (lf 127007486173379) (lf 1144045712696983726) (lf 3391859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x122a462c14504dd 0x5fc2ba48c787de 0xf241e285b29193 0x233638488169197) (w 0x1c72467c71d0041 0x234601086f9101e 0x1b3a469c30d0d4d 0xbc246ac65506a2)) (q (w 0x7a46bc23f062a 0x1d8a46cc5c70b8a 0x203438948db9042 0x237600180170dea) (w 0x157a46fc6f50005 0x1bec38a48e18baa 0x1c7438ac0170df7 0x7bc216801e8e3b))) (q (q (w 0x2a471c5b50b7a 0x239e12588e5849a 0x552474c32511b1 0x23ae2a8854b0b2e) (w 0x23b632f851d0c85 0x23be17886350dc9 0x1f42478c16904f1 0x34417848f38e16)) (q (w 0x2346468800291eb 0x1f7247bc16d02de 0x23e63b487dd8fee 0x190a47dc2790abe) (w 0x10b435f48fd8a36 0x1f5c410874691ff 0x4e42af81991203 0x189430e822102d2)))) (q (q (q (w 0x234a481c2930afa 0x84c01449058c92 0x242641087e2920f 0x14142ce490b9022) (w 0x243e32d8642921b 0x24460bc85950ae9 0x16f2489c5050b3d 0x114c0144915839a)) (q (w 0x241e2298906922f 0x153c2a6843507e5 0x1e84406878e9233 0xe2c03f827a9237) (w 0x1d5c3bf876704b2 0x207c41287110e12 0x10ac47f491d845e 0x1a3c22f862c91ff))) (q (q (w 0xc9e193801e923f 0x136c21584370b75 0x140c297492181a2 0x192c1f285329247) (w 0x249e219801e924b 0x1d5c494c8210fad 0xa540b4825b0ac6 0xc1c12b492b845e)) (q (w 0xcac360492d8462 0x1974156828a925f 0x20243ca4931847a 0x1b02499c71f0f2b) (w 0x1e7249ac5bf0d2e 0x164433a479d8e1a 0x24e63ce874a926f 0x1afa49dc2b10cf1))))) (q (q (q (q (w 0x1c443b6493d8dda 0x95430d825e8edb 0x97e158867684ab 0x20243a1493f8de2) (w 0x250625f86a88e87 0x6aa4a1c821103d 0x23cc3ae494582a2 0x252615f867a928f)) (q (w 0x1d7a4a5c8150f51 0x1eb23afc7af0f8e 0x11cc3e8c7d10fee 0x253e3788678929b) (w 0x7a3d7c70d0f5d 0x1c3c3b0432d865a 0x8f415382888ec3 0x254e27186d092a3))) (q (q (w 0x235a383c7070fb1 0x19da4aac69d06ca 0x205440949578576 0x256608f81d09027) (w 0x16544adc2c50ced 0x257e2e5801e92bb 0xa224b0c3010d51 0x258e32e823d055a)) (q (w 0xa224b2c3f1003d 0xc841784967848a 0xcac15383aa92d3 0x1c2440b86a692d7) (w 0x207c36847098eb6 0x67a4b6c7570e22 0x1a74178496f8442 0x1d8c410877e92e3)))) (q (q (q (w 0x159e2f3856692e7 0x1f32398c7c70e61 0x20543ac47cd902a 0x25d615d86788eb3) (w 0x19e24bbc7590f01 0x12fc27c4979855a 0x25f6107802892f7 0x1b344bfc9430f79)) (q (w 0x260e2fc86e29303 0x25c6122837512e1 0x259a4c2c17f0ae1 0x185c29a496786be) (w 0x23343d545318a62 0x261e466875a8a6b 0x2626330836b12a1 0x1aa24c5c94d1249))) (q (q (w 0x202c3a4498d930e 0x1d36387874c8e93 0x19ea4c7c32b0d85 0x20543df4991855a) (w 0x18fc2da47a98f52 0x1c443de897a9327 0xc1c16a497b903e 0x843828724932b)) (q (w 0x8fc18a826a8e0b 0x265e28b86428e4b 0x1c8639087eb0ef1 0x1de632a834f0da1) (w 0x121a4ccc8210f95 0x20424cdc54b0d6e 0x267e352899d9286 0x19da4d0c51d0add)))))) (q (q (q (q (q (w 0xb0433c49a38582 0x269e0f5801e934b 0x1de23cdc7f70f35 0xcac13649a98d16) (w 0xdac34a86e69357 0x1674254862c935b 0x204438887e30ffa 0x163442847118d5a)) (q (w 0xcbc36147e38afe 0x26c628a854e935f 0x26ce453857d1151 0x26d62c78589109d) (w 0x107a4dbc43307e5 0xcbc19649b991fe 0x26ee0bf81b0865b 0xcde19c8019066d))) (q (q (w 0x1b4a19cc80d0f41 0x104446e47a18692 0x27c05189bd882a 0x6dc0dd84b30962) (w 0x14b43e8846e937f 0x237a4e1c3e51383 0xf9429646f78dee 0x2716026847091bf)) (q (w 0xe2a389c713002d 0x12c12c49c785f6 0x272e117827a9393 0x1be238ec71d0041) (w 0xbe413546f9901e 0x273e282852c939b 0x274625c83d70919 0x157a4e9c34304f5)))) (q (q (q (w 0x88430849d58bce 0xab411e826a93af 0x233646687ce93b3 0x1b924edc23704f5) (w 0x1a0c35349dd8d3a 0x1e224f0c64513bf 0xd244a9470f8e1e 0x278e08184fc8f13)) (q (w 0x1a924f2c1850af1 0xafc33b49e7897e 0x27ae159828a93d3 0x26ea4f6c5d70d99) (w 0xf9423749ef8566 0x27ce110860893e3 0x25e24fac03f015d 0x8840ce49798cba))) (q (q (w 0x27e609c825493ef 0x1c36308870d0ff1 0x1b5a4fdc51d0b65 0x1ebc23749fd86a2) (w 0x202c3ed49ff9052 0x1d9a500c8250fb7 0x280e41287679016 0xd3c3bc8a0584f2)) (q (w 0x157c38387fe940f 0x13da383c1690c5a 0x5a42af4a098926 0x283608184f89417) (w 0x24cc0104a0f892a 0x27b634489ec9267 0x1d8a508c5ad05ed 0x4e449147639332))))) (q (q (q (q (w 0x16c13849998c9a 0x1c3638687c49427 0x1c2e38587f50c21 0x95a50ac09d0965) (w 0x142c2ae4a17845e 0x204c3df4a198baa 0x28764ce86cc9437 0x26a50fc99d0d51)) (q (w 0x8fc1784a2180c2 0x289641087ee9447 0x289e303881f903e 0x28ae2ee8a298d9a) (w 0x2582516c5dd0d99 0xc1c35449618d0e 0xac41d74a2f8d0e 0x28ce34286a49463))) (q (q (w 0x1a9251ac90b0b3d 0x1f1c3e24a378d06 0x26b637689ac8f8b 0x8251cc97f09f1) (w 0x1414297471f8e3e 0x1400484689477 0x28f61a486ce88d3 0x14540a885930a9d)) (q (w 0x29063fb87f4947f 0x29164138a438c1e 0x1aa2523c6950dc5 0x15c2524c30d0c92) (w 0x1a7c3214a4b8b22 0xa1a527c517149b 0x28043664a518682 0x2956520878494a7)))) (q (q (q (w 0x190a52bc32106fd 0x296e28a8a59847a 0x1daa52ec6890d9d 0x1d9c13d476b8f16) (w 0x202c3cc4a5f902e 0x29241498a5e8f33 0x1bbc33c4a5f845e 0x1f3e40587ce94c3)) (q (w 0x162435288cd0a5d 0x17bc37148cd8c8a 0x1eae40587aa94c7 0x2996352853508dd) (w 0x14b2533c64707ca 0x1a043524a698afa 0x1bac32c8a4694d7 0x11bc3e8853294db))) (q (q (w 0x29be11882568fa3 0x1c6a538c94704ad 0x141445c471b901a 0x29c44cc4a738a06) (w 0x23cc4014a718272 0x247e1f2891f0a5a 0x29d6118822f10d9 0x29de249845f13e1)) (q (w 0x18b247dc50b11f5 0x124c4e047ff8ffe 0xd0c13c49c188be 0x29ee14c8a79846e) (w 0x270a52bc32b14ad 0x33403349c38a06 0x181a53ec26f04d6 0xcd253fc5d50b06))))))) (q (q (q (q (q (q (w 0xa1a540c01b003a 0x7a1cac3a1072a 0x7421d0c4d309a2 0xdcc4fa4a83841a) (w 0x91432182ef05ea 0x2a1651388d493eb 0xa124c2c6631309 0x1732142c28d0c6a)) (q (w 0xa3a146c01b0032 0x19544574a87830a 0xd244374a8990e6 0x2a3646a86cf1517) (w 0xa1a547c58b13e5 0x17742af4a9182fe 0x1e4a549c5030ca6 0x1a0c4894793901a))) (q (q (w 0x2a5e2df85b4952b 0xbdc17780c311c5 0x2a6e40987f09533 0x1f5a54ec6090d4e) (w 0x289630387d7944a 0x19da54fc6810d4d 0x2fc0864aa18b2e 0x7341774aa381c6)) (q (w 0x2a9e2f386cc954b 0x1784010872106b5 0x143c2af435b8bbe 0x1a9a390c65702da) (w 0x1a144f34aa9933a 0x2ab60e882ee9557 0x2abe092812305dd 0x1b02558c11f02b5)))) (q (q (q (w 0x264c1774ab38636 0x5c37d87549327 0x1be400142238446 0x1bee281889c8df3) (w 0x181a3aac0cb003d 0x1f0a55ac7f70fea 0x14b23fac7f50fee 0x1eec38c4ab78c52)) (q (w 0xc4412c4719802e 0x13a4368404b8096 0x7f413c431186b2 0xed41f441fd83fe) (w 0x7420ffc40b081a 0x1c6c01044e983c6 0x2ae60e282ee8e37 0xbc255dc0ef05e1))) (q (q (w 0x10a42a54abd818a 0x277255fc5c10b66 0x197c4ee4ac18cb2 0x257632d895c93bb) (w 0x1f92561c0bf0755 0x202c3ad47e5902a 0x2b16317895a8eb7 0x13f23f4c7f70fd1)) (q (w 0x1a645594ac792fe 0x2b2640f86ce9567 0xe2a565c01d067d 0x2a42566c1030542) (w 0x7741144acf848a 0x8e409e852e95a3 0x203439d42398c56 0x143c001813f0dea))))) (q (q (q (q (w 0x74237ac5030a1a 0x19ea569c145029a 0x19844d64ad58b2e 0x2ace3788ab2935b) (w 0x2412558c1df1561 0x1a6c4764ad78d02 0x2446290891091db 0x24b246ac68d11a9)) (q (w 0x16044cc492d8c92 0x296e3318a5a9333 0x28ba4b4c23f12d1 0x198c5484a2f8c92) (w 0x2b3e3318ace9523 0x256a543c247150d 0x15f4549495b8b2e 0x23be34e88ee9527))) (q (q (w 0x1e822b3c50b0acd 0x145c55f47a18d1a 0xc4632a8310957f 0x264a025c6490095) (w 0x191446949938d3e 0x15fe2bf89c291a7 0x29c23e8c64b0fa1 0x195450349c38c9a)) (q (w 0x29c634f8a98940f 0x24721adc5dd06b5 0x195c495491d852e 0x247e282891e9257) (w 0x8e2348c691137d 0x1a0c38842398c36 0x149434f89148e23 0x1bf637e8002922b)))) (q (q (q (w 0xa37fc6ff0005 0x1c0c00147018e02 0x5e38b80168007 0x382010c7230041) (w 0x1d4c0ed40e18e6a 0xf063c683c083b7 0x111a381c7a3088d 0x200c31644478f4a)) (q (w 0x1c8e3fe862c8e2f 0x18b239ac8010c59 0x201c3164753900a 0x76e3fb81da8c5b) (w 0x1ee2223c7f7088d 0x1f1c1e0478d8f8e 0x1dd63c587748783 0x3823c5c8210f65))) (q (q (w 0x208439140e19042 0x1dbe40a876e8e47 0x1ffa3d1c8150f69 0x202c39a47a5902a) (w 0x1ca640687288e6b 0x1cf23a0c80d0e81 0x203c3a7473d901e 0x1cb6404872c8e9f)) (q (w 0x1bf239fc8090e7d 0x1fac37f46fd9012 0x1c063dd87008dff 0xa010c7bb0041) (w 0x80456840038efa 0x1ece32d89108efb 0x2a1a3dac69912d1 0x194c2b347b98cc6)))))) (q (q (q (q (q (w 0x15fe325857e8acf 0x247a3ddc5811385 0x8bc11c47c78c96 0x1fae4b983888473) (w 0xd0c14c816904f2 0x77c0aa47f7846e 0x40c15283908ffb 0x1fde32b87f68fff)) (q (w 0x20062d981e30b79 0x200e1a182990711 0x8c414f813904ad 0x9b40f58156900b) (w 0x202602d880784de 0x1ff2405c1391259 0x20042e847fd823e 0x1c24405480d8b66))) (q (q (w 0x1a92384c3070d0e 0x90c404480f8d0e 0xfac4064809800a 0x119c3214815878a) (w 0x121a488c2431043 0x121a48fc48b019e 0x16f2496c91f09b6 0x25a60048129083e)) (q (w 0x25ce15282991061 0x25cc423829b1059 0x9cc1208156937f 0x147c2b749c384da) (w 0x2a66079807a950f 0x190a568c0f300e9 0x222a56cc4650a46 0x13b256dc6870d02)))) (q (q (q (w 0x190a276c4f1004a 0x2b7629284f18482 0x1b4256fc00f0815 0x21b2570c65506a2) (w 0x1672571c87f0ef2 0x2b845454ae58baa 0xd444374a8b8da2 0x194c43b4ae78692)) (q (w 0x2ba65718a8b15c2 0x2756285865313a9 0x20f2575c10309f5 0x11341ea4aed94fe) (w 0x20040e74aef88a2 0x9c2268af18b7a 0x2bd61f8855095e7 0x9b257bc0e90219))) (q (q (w 0x167a57cc0630652 0x22ac45486830baa 0x2bf60e68a7095f7 0x2bfe1a183010711) (w 0x9e2545ca8b15c5 0x138c4574ae3846e 0x201617d88049603 0x12ca581c68b1515)) (q (w 0x25b440242d185a2 0x12ec27b496d8692 0x2c1e39b8104960b 0x2c2645585ef1151) (w 0x11ba585c5030a0a 0x27c21f3c4c507ce 0x1efc5824b0d9296 0x2c0422f84bb161a))))) (q (q (q (q (w 0x2c463d28822961f 0x22a4439850315c2 0xb1c33c865b0cba 0x25b424a888f1072) (w 0x2c045878491115e 0x62a587c45f0462 0x127433c4b13848e 0x229c587884c962b)) (q (w 0x1b0c19788d8961f 0x226a58bc6970d7e 0x2c3e3498861161e 0x249258cc2b50ced) (w 0x223c15886770af6 0x1ec44798761100a 0x4e425d89f10f5a 0x188430f8651109a))) (q (q (w 0x226c43084931512 0x18864418b0f114e 0x1e2c48486910b3d 0x1b9c34a88ac8f63) (w 0x19e2310c6210cb2 0x20e432d8b0f858e 0x140c24884951152 0x208c4478735161a)) (q (w 0x117c11884bb104a 0x213443086d112da 0x1a4c58088a7115e 0x1c8a586c8831136) (w 0x12ec4f887a71616 0x2184536845f0462 0x2c2e453889b115a 0x226a3fbc2210fed)))) (q (q (q (w 0x1a4c5858b1b8926 0x1c8c3d389f09617 0x2c345858882963b 0x1b02310c6210682) (w 0x134c26888d9065a 0x14ba585c697162e 0x197415886770af6 0x2c3e24d8b0e961b)) (q (w 0x237258bc2210711 0xad433c4b1f8146 0x20d2590c65d0936 0x197433c82b1056a) (w 0x223c09c8b0c9647 0x20427c4b0d8a0a 0x1c9c25e805100fe 0xc0c37e86f7002e))) (q (q (w 0x29bc12d8161060a 0xd4414a827904f6 0x118c2308b0d10e6 0x1d6c3b387350f8a) (w 0x27b441288290f9e 0x223c58588ab0a0a 0x21844b681390462 0x1a4c45788ad109a)) (q (w 0x1c72028c46b1602 0x188203fc35506a6 0x14627682cd00a2 0x229a040c2170c1d) (w 0x14542a5405180a2 0x11941f783d48c43 0x2c2c4f688aa8e4f 0x25b63688349111e)))))))) (q (q (q (q (q (q (q (w 0x14542c8865b0add 0x2c962298400961b 0x179c3d288230d99 0xd4413d4b278a16) (w 0xfdc20984469653 0x15c42ba871f0ba6 0x57c0b2c1650dfa 0x9ec13c806d00d6)) (q (w 0xac441c887306a2 0x196c33b8b0f0522 0x140428885130b22 0x1d9c59387351152) (w 0x12f40ca81fe888f 0xc27b860f0f22 0x14a42bd89d502c6 0x197412f40038bce))) (q (q (w 0xd4414a88f0832b 0x8c4001819510e6 0x57c0b081648007 0xd4413d827900da) (w 0x2c3c43982911072 0x164432d81950cee 0x118400188a90a2a 0x2c2c455844708c6)) (q (w 0x1e643b3823108d6 0x2c5a001ca410fb6 0x59614f816185f6 0x97e44781ff8692) (w 0x20ac3e2870f0006 0x25b441288271052 0xe5808693109a 0x111e110829f0711)))) (q (q (q (w 0x5a43c8cb2310e5 0x164445489d50932 0x23c258bc4910af6 0x196c43988a906a2) (w 0x19f433a81950522 0xe1458588ab162e 0x1f6c387825f0922 0x25b4412882b0ece)) (q (w 0x2c043498003109a 0x280c57140038462 0x22bc001886092db 0xa540b4896c8007) (w 0x20aa4b6cae106a2 0xc4564b178e1e 0x12ec238400380a2 0x2408e89189657))) (q (q (w 0x1cba597c189165b 0x34426b472f8dfe 0x1b042a584331663 0x145c34b85bf0d7e) (w 0x2cd64c08a089667 0x16444548b378bba 0xc0c10d81da9673 0x1ce4389812f020a)) (q (w 0x1bdc20880a11362 0x13402483d70dfe 0x12c425984f9009e 0x11bc28885130d22) (w 0x1cd43d187c508e2 0x208c41388290f56 0x19d424889ed104a 0x22ac59388a90cb6))))) (q (q (q (q (w 0x8c425d8b391666 0x226c426886108be 0xb4a0edcb010d26 0x86e3b887b70d22) (w 0x2cc20edc1db115d 0x1a4635f86c111fe 0x11ba37fc7c509ed 0x76c45647398f52)) (q (w 0x26e2001c0510006 0x16d42dd83ef089e 0x1b040f581e10aa2 0x1462e585170d2e) (w 0x1afa0edc16913a9 0x16fc02887b78742 0x8843ff40518d2e 0x152c0f681549373))) (q (q (w 0x175c3034b398a9e 0x2cf61da83fc9677 0x271259fc4630df9 0x126427b49c5892a) (w 0x22442c888929683 0x2d0c4b6886e9687 0x16444b6883c9687 0x2d0c163883b1062)) (q (w 0x25b633a86791646 0x1b02262c4c509ed 0x4e42984b4391b2 0x2d1e007840c968b) (w 0x9625a4c0e90759 0x2d2e1188305009e 0x2d3617d80fd0715 0x134566897704b1)))) (q (q (q (w 0x181c0cb860c969f 0xc0c09a8a6e832f 0xb1c15888308607 0x2d4e28288aa96a3) (w 0x15425aac5dd1125 0xeec3d24b5787ae 0x22641a1887c8777 0x2d3e17d8b4e96b3)) (q (w 0x15325adc123039d 0xf5c2a74b5d8a2e 0x2c6632e8b1896bf 0x13da5b0c5dd10c9) (w 0x2c8c41844e789ce 0x2d963ee871696c7 0x23725b3c3ef090d 0x126c41c4b698262))) (q (q (w 0x132e26584f696d7 0x1cda5b6c76f05a9 0x13ec082c1050e36 0x117c36684b10882) (w 0x2d2c12c804d09c6 0x1d6c3c589430f8a 0x28bc40b88111036 0xd541188307098e)) (q (w 0x227a39bc34906a6 0x22740ca85910bba 0x1d6c4a1880b0d9a 0x138c51788171022) (w 0x1cdc438888d097e 0x254a39bc3510692 0x12fc51788111286 0x26a39bc73712a7)))))) (q (q (q (q (q (w 0x10cc26d80130196 0x13da5a5c4890916 0x2ec5834b6f89c6 0x139c27c8b078e36) (w 0x18cc5a88b4a89cf 0x2d8c591896d1606 0x1a8c16684e70922 0x20444a180431016)) (q (w 0x139e517881b0f8a 0x1f14273849916dd 0x12fc2718a2f1036 0xd54118830704b2) (w 0x1cdc1a4835306a2 0x1d8440e8aaa89cf 0xc56d895309ce 0x1e42273c84d059a))) (q (q (w 0x1f1427184f70922 0x1cde25f8a2f1036 0x28bc3c8c6ff1035 0xa5439b80029017) (w 0x213427382a3053e 0x40c1c54003915e 0x2aaa39bc30109cf 0x2b6e411896d9026)) (q (w 0x233a591c2371651 0x202594c35506a6 0xc43040818bca 0x2d2e1188b4e8007) (w 0xc1611883051391 0x10324e4c5bf0d89 0x2cf6007840b167a 0x12325a7c76f0f01)))) (q (q (q (w 0xd40324b518182 0x1e8c25b4b638182 0x2dc604f84b296df 0x91c5b9c5250c85) (w 0x2dde17d8acc96eb 0x13045b84b798692 0x87610e860896e3 0x15445bdc7fd0b75)) (q (w 0x3ee07d871c96fb 0x223a5bfc3490da1 0x1e240018b818de2 0x140c39a47898d1a) (w 0x1c3c0ff8b809707 0x22b400187891056 0x20a43e28a088f13 0x2e1e2ee8606970b))) (q (q (w 0x43a3c4c7891099 0x2e2604b8099018e 0x1f145c5c4bb1411 0xa845a54b8d9052) (w 0xb5c09881bc9697 0x8c405d80b704ba 0x1f145a04015802a 0x12fc51780b79036)) (q (w 0x97625f8a2e8263 0x97216bc4bf1015 0xd444a94b8f9026 0x13ec00a81049723) (w 0x1f1425f8b290e9e 0x204440d875b0eda 0xe141838aab102e 0xd544f687890262))))) (q (q (q (q (w 0x1b342f186d106a6 0x138c3c48adb0d1a 0x1e2435180030de6 0x564c382588007) (w 0x2132098c3f30aa1 0x2aa436840038006 0x1d3e34b89c886ab 0x11ba3c4c02b00dd)) (q (w 0x4bc5ab498788be 0x2aa638787c89393 0xf5c4d84b578722 0x2e562c786109727) (w 0x13fa5cbc003115d 0xd242734a1b9436 0xf1421483f489cf 0x143c0b1855e9733))) (q (q (w 0x2e6e0b48ae282c7 0x2e761528103071d 0x21825cac2211729 0x133407d4b97972e) (w 0x12645a084cb09fa 0x132e24c8b3c81f7 0xd240b08b170da1 0x142c3d244cd8d1a)) (q (w 0x2d0e34b8b42967b 0x257a5cfc7f10c0d 0x1794367495f8b92 0x1c5a1a9c68d06a6) (w 0x197449d471791e6 0x2e863af84729277 0x133251dc1391475 0x196c49b44cd853e)))) (q (q (q (w 0x28ee2c58a3a926f 0x58219ac1ef0669 0x1ebc3a941618692 0x2e963ba881c9747) (w 0x6f25d3c1e7044d 0x12ca0dec11703aa 0x18fc5784ba988be 0x142c4704af18c76)) (q (w 0x2eae57c832691c3 0x122424580d112c9 0x95c315852e975b 0x11411a8258975f) (w 0x5fc15981ae9763 0x9ec0fd827c9767 0x110c06f88ce976b 0x9643af84708887))) (q (q (w 0x2a4c3eb86088ebf 0x17742be81fb03ea 0x110e38a844283eb 0x7641f180bd03ea) (w 0x14b435286a70d9e 0x1f3c40989431246 0x19143f987f10fde 0x194c2be85030d02)) (q (w 0x17742be86070bba 0x194c2be86811452 0xab414341f58bba 0x7d4512855c976f) (w 0x140c2be86530bba 0x1c5e38b852c83eb 0x2ee632583e508be 0x2eee34e837505dd))))))) (q (q (q (q (q (q (w 0x2ebe3e7875b175d 0x9ec5da834d0e35 0x2ef63e687f0976b 0x175c2968bbf951e) (w 0x15325e0c58b0a0a 0x82c2744bc382a2 0x1fda5e2ca2305ea 0x3741ad4bc78602)) (q (w 0x78417b40dd84f2 0x1dac316435b85e2 0x153406889a68c5b 0x249a5e4c6c10d7e) (w 0x1b0435f83310666 0xcc4199801e924f 0x2f36030826c9797 0x170400f4bcf8582))) (q (q (w 0x2aa41c54bd18b86 0x1abe18686ae97a7 0x2f561b286ef0dcd 0x1b945ebc45509dd) (w 0xf9409c87d097b3 0x2f6e3d484f88fa3 0x25c5eec0e5021d 0x8844014bdf8136)) (q (w 0x2f8e164867897c3 0x249412d86291741 0x8a25d0c3e50c9e 0x2f960d781b30406) (w 0x96a07fc0ff09fd 0x1a3451e446d88da 0x2f9e1a78278947b 0x73a5f4c1cb0b69)))) (q (q (q (w 0x174c36a4beb85be 0xd1e1a38b4c97db 0x2d362ea850b0e0d 0x9ea5f7c6590dc9) (w 0xd6632a835900da 0x2fc632480150d4d 0x2e8609c858d1741 0x1b0a5f9c1391199)) (q (w 0x142c3a94bf58d32 0x165433d47538d1e 0x2fe6072807a97ef 0x271a5fdc5d714b9) (w 0x2da24e3c2930686 0x74417a4b69826a 0x2ffe109838297fb 0x2922600c2090b69))) (q (q (w 0xbda601c7811026 0x3c43734c058396 0xe22603c07b1532 0x3026184825703ae) (w 0x4d6184813504ad 0x302e22f84c308e1 0xe22606c32104e1 0x1e020f9c1fb03e6)) (q (w 0xc3454e41fb9026 0x62a607c6490442 0x8141144c11841e 0x2ece2ca8bb29827) (w 0x19da60ac6f10ced 0x8541c44c178dde 0x2e8431589249833 0x8446004ba18272))))) (q (q (q (q (w 0x25345d04c018316 0x2536326858d07ca 0x1b925d0c0eb00e9 0x17cc5f44c1b8bde) (w 0x25325f4c69f0a3a 0x8cc12d494d809a 0xd7c56742338266 0x1c2c3c242af855e)) (q (w 0x9c415f8156983b 0x197c2bc4c1f84da 0x3140574c218a3a 0x3096065810c9847) (w 0x1b0c613c63b04d9 0xcac1cb80cb018e 0x30a60ef81ce872f 0x2faa0f3c1e70451))) (q (q (w 0x10a420f4beb83c2 0x30b621a83f49857 0x30be06880c505e5 0x29f2618c21f0e39) (w 0x2e6a619c26f006e 0x2e6e45488830cae 0x216442e87f710b5 0x223a61ac84510ca)) (q (w 0x1d261bc88302ca 0x18cc143828b01e2 0x132427c4c398c82 0xa4c13c44c98202) (w 0xf45684c3b845e 0x16c03180ae987b 0x1ec634787b0987f 0x1b92620c6ef12b9)))) (q (q (q (w 0x1bb434a85fb06da 0x5f60be85709887 0x3116246854904e1 0x185c30a84110b39) (w 0x236419986c2988f 0xc8c3604c498d2e 0x1c2632287089897 0x2cfa626c23f1799)) (q (w 0x34400f4b3f88c2 0x191454e4c4f886e 0x314e3c6882898a3 0x1fb262ac5951291) (w 0x7bc00f47058e0a 0x153c06684350fdb 0x146c137826b0a9a 0xc7c00f4c578482))) (q (q (w 0x8fc1358c59863a 0x9ac06687ec98b7 0x7342dd47ed84de 0x2d3c1694c5d8d3e) (w 0x200e1a182371006 0x297262fc00700cd 0x30441444c618ca6 0x1c3c1c44c118516)) (q (w 0x197c34d8c1a98c7 0xc8411f82ee9837 0x319e153826c98cb 0x1a7c100895904d5) (w 0x31c46b82ed074e 0xa9c00c8c670182 0x18424448d786be 0x319e331864292b3)))))) (q (q (q (q (q (w 0x1ea2bbc6310aed 0x31a604d80990066 0x31ae01e803b0c85 0x30b2636caaf0311) (w 0xa543dd4c6f8792 0x31c61e483f48f77 0x23ce47988190d49 0x237a639ca010d9d)) (q (w 0x28da46fc607177a 0x29fc26387f11026 0x1a2c3664c758c8e 0x31e60fd838a98ef) (w 0x14b2532c64714c9 0xcc53e48f391e6 0xf1c3214c7b84de 0x31fe110839098fb))) (q (q (w 0x16f2464c5931191 0x11143034c81839e 0x1a1c18086a6888b 0x3216323899e9907) (w 0x163c00782a512dd 0x321e2c8867692df 0x3226330836b0dcd 0x2c4e1448b130509)) (q (w 0x30c2645c21f0c11 0x1a7c5114c318432 0x133c1f0846e991b 0xfbc40a44cf8c8e) (w 0x323e1178258902b 0x26a2648c649061a 0x4740ad49a989c6 0x2a3a649c1b30362)))) (q (q (q (w 0x1b3a564c5d71592 0x1dac4138be70c4e 0x5a42af87e10fba 0x19541a785030b02) (w 0x8f45db45818532 0x1f860ae812c8ed7 0x13f25dbc5030abd 0x163408182210e1a)) (q (w 0x325e50086d4992b 0xfd264cc00700c9 0x326e247848908ca 0x14ba2f6c7050bd9) (w 0x1002382c509022a 0x131c4794c9d8796 0x9f264fc64507ca 0x2adc2374ca1845e))) (q (q (w 0x328e08e8a7c956f 0x329634a86ed131d 0x19da651c0051945 0xd943724ca78b32) (w 0x32ae3228aaa9953 0xa1a4edc34313b5 0x1f3455b4cad82ee 0x7342da4ab79296)) (q (w 0x32c60218272995f 0x55a659c3210d89 0x29044eb4cb5823e 0x19643778b0e996f) (w 0x164432d867a9973 0x32f609281889977 0x1eca65fc34f1875 0x1a045c847b38802))))) (q (q (q (q (w 0xaf41374b918caa 0x2f82661c0611983 0xc1c5f84cc58602 0x163c59d4cc78d0e) (w 0x24f634a893c9993 0xa1a665c00500c9 0x3336330824506ea 0x1272667c3d1083d)) (q (w 0x67a668c6751346 0x13da0cfc00f054a 0x1afa669c4e3097e 0x1ce45044cd58de2) (w 0x92c321473988be 0xd3c0b48c3a99af 0x285e1498a1699b3 0x29f266dc649061a))) (q (q (w 0x2b8a66ec0050296 0xdac1434cdf86a2 0xc6c5fa4ce1854e 0x2e8601c8ba097eb) (w 0x2faa614c11f1851 0x14f46374beb8252 0x2d6e1048b5a8a7b 0x22ba393c5190e4d)) (q (w 0x9145dd4c6f8cb2 0x30862f78c209777 0x319262ec52518b9 0x19344024c658d32) (w 0x2b863468ae0900b 0x302a119c64d0465 0x179c6304c0b8c8e 0x338e3228a3698c3)))) (q (q (q (w 0x1312579c45515e5 0x1a4c5b844c58926 0x271632789c496e3 0x248a09ac29f0269) (w 0x19243574ce58c8a 0x2f9e32a8be68d5f 0x2a325bfc68d16fd 0x18fc4b44a8d8d1a)) (q (w 0x20561e4881492d3 0x2eba5a5c64f1695 0x192c55b4baf8c9a 0x2c9e3448b26956f) (w 0x254a001c6c90005 0x162464f49538d0e 0x23ce32288f2993f 0x2d32532c68314c9))) (q (q (w 0x162446f4b4d8cae 0x135400d84d891bf 0x17f401385fe89ab 0x15ce2bb857289b3) (w 0x28ea2bbc0c1003d 0x15f467245fd8c9a 0x25a631d89688bff 0xa51dc653164d)) (q (w 0x16145a6400384a2 0x237e32588de964f 0x241a5a6c2110051 0x84c3004ce581e2) (w 0x33a62fb86e499cf 0x3cc5a64ceb86f6 0xbdc091818a99db 0x33419f4cef8566))))))))) (q (q (q (q (q (q (q (q (w 0x5ee0bd828699e3 0x12540818bdb1389 0x2d965b28a1897b7 0x1022534c50314d1) (w 0x10262c483e50926 0x33ce14d83430e6d 0x30d267ac0f106fd 0x30d642e885b0602)) (q (w 0x21624e9c29313a5 0x160267bc85b046e 0x26745bf45818bce 0x1e9441186d699f3) (w 0x282455b87be99f7 0x2ade1f284930b12 0x1a04535899d0ef1 0x29ac32a8a1c99fb))) (q (q (w 0x87c1c44a1d8d02 0x5b409e4cff861e 0x1d0439d4d0182d2 0x340e2fd86e88e83) (w 0x107a682c00700e9 0x2982683c44b0796 0x196c5fb4a618cb2 0x312662486be97ef)) (q (w 0x2b72684c20b039d 0x8340e74d0b88d2 0x230a686c5bb0b66 0x2a4a687c68b0d0a) (w 0x2a4e32985dd192e 0x24c41568033100d 0x62264bc249000a 0x15d45438d118422)))) (q (q (q (w 0x102a689c6350c7e 0x3d455d4d1587f6 0xbbc10686e89577 0x181a68bc69d06ee) (w 0x33942b84d199536 0x3396331828b0aea 0x320a68dc8d90b69 0x7b41394d1d83f6)) (q (w 0x34419d4d1f83de 0x2eac691c1eb1a43 0xa5d5cbcd04de 0x10d43f64d258c92) (w 0x5445e1854f1a4f 0x10d421b848c9a53 0xe842e74d2b8c7a 0x1b945a6828e9a5b))) (q (q (w 0x34c632c86e69a5f 0x7b41384d3389be 0x2ec269acbcb0d82 0x7ac0ad4bb18542) (w 0x2eae0308baa9a6f 0x32c5e686410911 0x308a69cc0610192 0xbd41778c2381da)) (q (w 0x250634289409a77 0x34f6322864910c5 0x3b419181c105dd 0xa1a69fc0af003e) (w 0x11442bc4d4186be 0x18cc31e85f90dd2 0x28d44f04d438c72 0x257c57a49e18a0a))))) (q (q (q (q (w 0x1c7257ac63d003e 0x18f454b471d8822 0xc944af4a978c72 0x7a6a2c6c30d7e) (w 0x35261928d478646 0x15441f884790d8a 0x7a6a5c6390c7a 0x9c26a6c319062e)) (q (w 0x2ba6a7c64100c6 0x1b126a8c2f501da 0x9c46a7847b12be 0x2bd26a9c6410c72) (w 0x2bd66a983310666 0x1ba26a9c5fb0dc9 0x78c3604d5589de 0x35660e480289aaf))) (q (q (w 0x1a4c6adc4bf0d55 0x20e45e78d5d85f2 0x357e25f86411682 0x20446af895310c1) (w 0x2c0436889430f7a 0x22aa6afc6930d92 0x3054585857b1676 0x1fbc6af88ad0de2)) (q (w 0xa4458086d11286 0x2cee36486930c66 0x30546afc57b0c0d 0x2c942ba4c158c66) (w 0x57c2c88b258ae2 0x17f45718b9b114e 0xb144308873109a 0x175c60a82bb0562)))) (q (q (q (w 0x18f43788b0b1156 0x2cec16684650c66 0x290441287670f9e 0x1a4c27186d1104e) (w 0x229c3228a6a9677 0xaec6ae826b0296 0x22b425f895310c2 0x1b4441188131676)) (q (w 0x1194005864109c6 0x20e24a9c69308ce 0x584273884d0592 0x2c04368882b0e1e) (w 0xbec14886c90d26 0x2e720b0c953111e 0x30563878b3b8442 0x21346aec9a91056))) (q (q (w 0xab415f883910e6 0x223c0b088610582 0x514135416192a6 0x139c42682f91ac3) (w 0x2132273c29b1aba 0x21cc61c81771676 0x139e320807d09ce 0x52c1eb8531114d)) (q (w 0x1aec137848f025e 0x139c41c8bcf00c2 0x119c232800b0c82 0x18cc33c867b0af6) (w 0x22a43268b8289cf 0x21342cb8595114e 0x139c4308231186e 0x209441587cf0e1e)))))) (q (q (q (q (q (w 0x117433d8b010da2 0x1b2434982cd0c66 0x5860b08953111e 0x139e0818ac70da1) (w 0x5842488b6b1602 0x254c44786c90d26 0x208c40986aa82c3 0x1a4c58084bf0da2)) (q (w 0x48c2de45318d92 0x164458685711a0e 0xc042984b838b82 0x254c4478161115a) (w 0x1e8c16886aa82c3 0x177436688231026 0x2c2a168c693097e 0xb4445685318de2))) (q (q (w 0x22a43648b0108ba 0x223c1588287030a 0x18cc1a086410692 0x2c0b0835110e6) (w 0x1fa168c46708ca 0x167c21e8411036e 0x1f942b38b710b3a 0x209441187db0f46)) (q (w 0x22ac2f3850b0d9a 0x2c04349845d05a2 0x614454815f0d92 0xd2444782b1050e) (w 0x21cc31983410c82 0x1194005816106a2 0x294c4ea416188ce 0x10dc2e642d18bce)))) (q (q (q (w 0x9ac360898f03da 0x159e19586350c5e 0x2f2a4a9c6990c85 0x294e36086bf09a2) (w 0x257c2a180cd091d 0x1a7c1918ab89617 0x30de2cc89a29573 0x18f42de880116b5)) (q (w 0x1d0409f4d5d8c72 0xca4193474182e6 0x5fc331828a864f 0x358e02e826c8653) (w 0x1d526b2c36f0dc9 0xb141d483ab044a 0x30bc1008226844b 0x10dc35a81e9003e))) (q (q (w 0x78c55182f28eab 0xea406582c7003e 0x1ad43788755075a 0x80c11346b5886e) (w 0x90c120800a8eab 0x7e40ea87409acf 0x1a743744115822a 0x1fb42a8474186ea)) (q (w 0xdec1434d6982a6 0x52c1374d6b830e 0x340c31b85709adb 0x89a6b7c18706f6) (w 0x640ab4d7183ca 0x29f653e80671ae7 0x35d634d85f50dd1 0x6c40d781e50451))))) (q (q (q (q (w 0x1e0440989409aef 0xca239bc3010e6e 0x2a426bcc23d0552 0x5a6bdc23d0552) (w 0x17c40144d7d8e7e 0xd9c0144d7f8be6 0xd7c178436786d2 0x1e563ca80169b03)) (q (w 0x13a2464c5151191 0x1a54321412b8256 0x123404284869b07 0x122c48f80649b0b) (w 0xdec1be802880cb 0xcbe197895e9b0f 0x362e49e8d898d86 0x9746c6cba505a9))) (q (q (w 0x2b7c4204d8f860e 0x7840e84adf90aa 0x3bc12282f71576 0x2efe5df85fc9577) (w 0x2a6c8c1390a5d 0x36426c9c249048e 0x6226c8c61f0c26 0x27c58f4d95841e)) (q (w 0x14542c98570963f 0x366634d86e89b2f 0x1114010877b06b9 0x53413940df81be) (w 0x1dee0a3891886bb 0x36626cdc63f04dd 0xc9c6b14d998bde 0x8fc6064d9d803e)))) (q (q (q (w 0x2d962858b64981b 0x59e0b385eb0abd 0xade0a882b704e5 0x367e04d8ad50025) (w 0x16de2dc86370b6d 0xbda2dcc4c31175 0x260a6d0c0f101d6 0x195c45449838cbe)) (q (w 0x125441c4da390e6 0x1a0c46044959136 0x142c4584da58d02 0x22a26d3ca731166) (w 0x2bb441f4da98ca6 0x36ae290890e95db 0x35826d6c2bf04d5 0xae45e64d61857e))) (q (q (w 0x1a0434488be9b5f 0x36ce6d488ae9b63 0xc9c6dac2a704d5 0x2284285889e9b6f) (w 0x36e6285855e9143 0x197c2bc81250c85 0x265611889949b77 0x36f6329865510ed)) (q (w 0x16d26d8cdb11185 0x22a26dfc2130416 0x370e3678dc18bba 0x76a6d2cda51b61) (w 0x22cc43a8c611402 0xa20edc84f1162 0x36c61bb8c6186f2 0x83c0e3c1c70259))))))) (q (q (q (q (q (q (w 0x8844484dc58496 0x21f432b88bc9b8f 0xc344314dc99b7a 0x7419d4dcb9122) (w 0x8f44d54dcd8036 0x199633286429357 0x9b2470c16911c1 0xf0c2004dcf857a)) (q (w 0x22d432688689ba3 0x375615388069ba7 0x9ba6e9cd3d1ba5 0x9c1bf4dd7847a) (w 0x8c417d82d486ff 0x376e02b80409bb3 0x34964418d2510c1 0x2e6e4398b9b1099))) (q (q (w 0xfca6eec5dd1109 0x115a6efc429078a 0x8c46c74de188b6 0x284e1218a129b1f) (w 0x9c26f1cc711a19 0x10a42dd4de598b2 0xc8c19282db003e 0x1bc449d4de78e9e)) (q (w 0x22ec3fb88549bd3 0x37ae444887b112e 0x2172020c0410015 0x37aa6f6c3070602) (w 0x8f46ea4def85f6 0x36de11e8db69bab 0xada6f8c2130dc5 0xaa46eb42b7864e)))) (q (q (q (w 0x33c06882709be7 0x37de3308a589beb 0xa261acc3510d1 0x8fc6f24df981e2) (w 0x18fc29280409bcb 0x2d4e5a988a69bf7 0x2ff26fec1c50b75 0x7c25fec371048a)) (q (w 0x190a6ffc20b040a 0x380e1228e018cba 0x1b3a702c2bb04d9 0x175c45c4e07948a) (w 0x381e7038e098bba 0x221e44383491129 0x26c4048bf9012d 0x22241a8887a97f3))) (q (q (w 0x280650086d69c17 0x30f2706c35110e1 0x18cc14782870556 0x29d467b4c3d8c82) (w 0x14940e185ba94eb 0x21fc1a7886c99ef 0x38460a6826a9c1f 0x18126ccc65f1b31)) (q (w 0x2b8443b4e138046 0x16ea70ac5dd110a 0x223270bc5b3041a 0xcc0054e198686) (w 0x371e6e3884e9c37 0x38644384e1d8c12 0x35f66be813c9c33 0x19043198181051d))))) (q (q (q (q (w 0x223c1a18b9a9c3f 0x2b0a710c88310e6 0xc3443f4ac38186 0x8f4154826a9c47) (w 0x389e02f84889c4b 0x224a70ace150d99 0x222a714c8850692 0x1e743fc4b5996b2)) (q (w 0x38b601c800a9c57 0x1b4444385e71c51 0x2dfc5aa86cc8bcf 0x364c32148878d1a) (w 0x1cc0144e298cc6 0x37b4711885a9c5f 0x29ee0b48a7a9bdb 0x2582718c5dd1479))) (q (q (w 0xb040334cf999f2 0x225a719c27104d6 0x4844034def9bde 0x8f41568dd70c86) (w 0x22645e3887c9c6b 0x38de44588bd10ae 0x222c4358649172d 0x211450588589117)) (q (w 0x222e44588c29c73 0x177446a82951409 0x21a443d8e0b02d2 0x29d444488bb10aa) (w 0x38ee2af88a891ab 0x38f6423816510dd 0xa1a71fce1b1821 0x38dc4614e41830e)))) (q (q (q (w 0x390e70b86049c6f 0x21ca0e3c1c70051 0x213444788ab0b02 0x5d40e345819152) (w 0x23413541758052 0xc546d7408d84e2 0xd3c0ed41c7847e 0xbda0edc8751122)) (q (w 0x31fc4294daf839a 0x18f40ba4c7f912a 0xd3c43b41758c82 0x28d43534e459126) (w 0x11542bc4a358d06 0xd3c44a4e4788a2 0x38243664e4990f2 0x36be1258dae9c97))) (q (q (w 0x190a552c24b1549 0x1de443c4e4d8a72 0x39464f68e4f912a 0x351a729cc5905dd) (w 0x237a6a3c6c507d6 0x1b3272ac5050bae 0x197c6a945e78bce 0x395e6d98e4a9aa7)) (q (w 0x25623b5c65d0ed5 0x19bc1d34e598936 0x7842dd43ad875a 0x8fc0ef8e529cb7) (w 0x5a44384e539bca 0x5a46dc4e5d9096 0x213445488ab10e6 0x397e5738b589b73)))))) (q (q (q (q (q (w 0x2a730c2bb100d 0x742731c5190a36 0x399651182f50416 0x1b3a6cec2b91b39) (w 0xdc40144e67933e 0x9146c04e6986e6 0xc5c0f182ee9b03 0x1b342ee8e44862f)) (q (w 0x35346c04e6b8da2 0xc1c11882d29cdb 0x39c602e82729cdf 0x39ce2a285c10fd9) (w 0x18c428c851b1c7d 0x38fe11e855104de 0x209a73ac0710015 0xc447b4e778fd2))) (q (q (w 0x8dc6ec89d301b6 0x35a600e8d6893a7 0x291273cc3670511 0x32d2522ca3d0442) (w 0x71400f4cb583be 0x8f41af88d705de 0x2f2c3624e7b864e 0x14941258afc9cfb)) (q (w 0x32c60978cb095fb 0xc740a6823f04d5 0x32b61238cac863b 0x39fe441823110c1) (w 0x7146fe863f05e9 0x1a245534e818646 0x6fe0df82ee954f 0x2d22741c20b05e1)))) (q (q (q (w 0x92c17a4b4981ea 0x3a1e0fa88ac9d0b 0x3a2606380c904d9 0x38c644b8e311111) (w 0x2362745c1cd0259 0x373e3628dcf00ba 0x3a361048123031d 0xaf404d81a704e5)) (q (w 0x3a4631a826c9d1f 0x2a675c66119d5 0xeba749c37715fa 0xdec37242c38586) (w 0x1d0633087409d2b 0x30a42a84e978ba6 0x3a6628b8dbf0b6a 0x363a737c6871cdd))) (q (q (w 0xdbc0144d8f8d0e 0x39c07880989d37 0x2b962858ae48133 0x3a7601280230c01) (w 0x3a7e431850310c9 0x21c442c89c51061 0xdfe012837e9d43 0x22a2751c28d0d89)) (q (w 0x229c4868ea58baa 0x3aa60a88df29d4f 0x1542755c103107d 0x3142756c5cb0292) (w 0x3632628c2190bc2 0x1a1c1808c830686 0x24243f74d8d846e 0x27cc54d86aa9d5f))))) (q (q (q (q (w 0x38344404eb18602 0x30442918e1a9c1b 0x2b7411e8e350c86 0x4bc4c54eb3855a) (w 0xf94136826b0086 0x249465884729317 0x8b439187cb0f4e 0x2fe23d3c3e51316)) (q (w 0x1f2e03082c10936 0x249609780431bad 0x1a924c5cdbf0701 0x386c4034bf99a32) (w 0x33761208cdc9963 0x14de29d85371c7d 0x154229dc2bb14c1 0x38fe0a98d9b1a3e))) (q (q (w 0x1742278c51b09e1 0x947094eb5886e 0x3ade2ee88c29c27 0x274a6f7cdef1111) (w 0x1fac61d49d38686 0xa5415188308fd7 0x36e447c8b9a9d73 0x1f3c49148f99b46)) (q (w 0x2e8c2374ebb904a 0x3afe0f686c09d7b 0x223c4268bbf1155 0x20e2760c8a710c2) (w 0x220c44d888f1696 0x3b0e2c3884e9697 0x19a58ec5031639 0x212a762c0350182)))) (q (q (q (w 0x3b1e44e885f0e12 0x3b2614982971069 0x19da4a6c2a31299 0x20c2765c65d055a) (w 0x442766c8350686 0x32c07b4ecf81ce 0x3b4e28c854a9da3 0x3b5670b8c290b75)) (q (w 0x52c48c4ed79bbe 0x3b2414d882e9db3 0x21342c288f89db7 0x196460b48f99152) (w 0x315e0a58c56982f 0x54471283a30365 0x2d2e5a588609c4b 0x2d2a76ec0851821))) (q (q (w 0x3b5c2a64b4b8692 0x3b5e28b85bf0a96 0x13e20b5c16b0abd 0x16fc5ae44f981fa) (w 0x313e0f78c4e96bb 0x310a615c3c51855 0x1a646594c438cbe 0x35b61208d6c9967)) (q (w 0x1002464c6631191 0xa9c4d54edf88a2 0x36be34f8dae9357 0x3ab2552c69f1549) (w 0xe1476d4ead8a36 0x397e1668e5e9db7 0x235a1cbc39d072d 0x1954591439d847a)))))))) (q (q (q (q (q (q (q (w 0x2c8e34b8d1a91af 0x34b2681c65f1a05 0x19846b54d1b886e 0x279629089e49a5b) (w 0x26526b0c2411ac1 0x195c53d49958d0e 0x35ae34f8e7a94f7 0x37f2720c6631c81)) (q (w 0x17dc7494dfd8d3e 0x2a9e3298aa69cf7 0x331a599c0511665 0x246894cc78462) (w 0x278634189e09a27 0x35ba0b3c50b02cd 0x1af45854d6f8cc6 0x125e24b894c9617))) (q (q (w 0x23824a6c63d1bf5 0x7472948e18cae 0xf9e32583e69bf7 0x3a02505c6571415) (w 0x34f44074e538d2e 0x2f1611f8bc4901f 0x1ad269ac01d1a69 0x194c16846b58d7a)) (q (w 0x1af60118aba85a3 0x399255dc5211b75 0x1a646a34dbb847e 0x373e34b8dce9a8f) (w 0x314229bc5150a6d 0x1a345424c518afa 0x34be3308d2e950b 0x379a69fcd3f0161)))) (q (q (q (w 0x368c6dc4de78d3e 0x395e3648e569b73 0x1faa718c6531c61 0xa9c71247eb8526) (w 0x2b263448ac89c4b 0x370a5c1c5211705 0x36f446a4e659b66 0x36f66d48e0691ab)) (q (w 0x274a10dc68f0435 0xc7c1ce49d38cae 0x312634b8c48873b 0x2792675c69b19d5) (w 0x17ec6b749e58cc6 0x2536291894c9adf 0x394a470c58511c1 0x1ad45594e078b8e))) (q (q (w 0xb4634482d08d6b 0x14da35ec0f50d79 0x126464a45378a72 0x34fe0028d3e992b) (w 0x379a71ac65d1c69 0x196c5c14de78b7e 0x394e3648e649707 0x190a732c6871d61)) (q (w 0xa41238d871c3e 0x1c004824e9c3f 0x25de4bb8804849f 0x237a740c2c91541) (w 0xdb46744e938baa 0x22dc2df88c099d3 0x2a3c3eb8a0a9183 0x92403a4a8f8afa))))) (q (q (q (q (w 0x3b863758c489d63 0x6cc0d78203031d 0x3b960a88c571dc7 0x230a773c1f51121) (w 0x2f0a774c6870d1a 0x3a1c4534eeb8b2e 0xd042e98afc9d0f 0x62a776c6d10d9a)) (q (w 0x3bbe144828f0566 0x9141448cef051d 0x8643044cef8cba 0x181c2ea88529de3) (w 0x9144f54ef393ae 0x2a6c3574ef58cba 0x182452a83909def 0x1abe50d86ae94ab))) (q (q (w 0xa1a50dc22f0e69 0x26e277cc65d048a 0xd6c0e84efb861a 0x3bfe2c1860e9dfb) (w 0x9b40a9805d003d 0x3c0611f8c5918b6 0x3c0e2cb82bf1a51 0x3a2a782c2c11e01)) (q (w 0x3c1e28b823f0296 0x3c2600d80190b9d 0x3c2e36686811159 0x76a786ce090da9) (w 0x22c445b884f0b0a 0x32b61ba8cac83b7 0x31fe44a8eab18fd 0x36b2787c29b00dd)))) (q (q (q (w 0xb1c24e4dad82a2 0x1ad2789c6751e23 0x2e8c4e24f15844a 0x5600a86a89747) (w 0xcfa502ca050d9d 0x81c0d84f1783de 0x3c6e0f5815c9e33 0x39147868aa71c91)) (q (w 0x53c2a94e499e1a 0x272e14989ca9e1b 0x3c7614982991089 0x5ee122837102f5) (w 0x3c7e41f8c9510a5 0x2a82790ceab09f9 0x163c4284f238566 0x3c8444a4f258b06))) (q (q (w 0x165c15f8ee49e43 0x20dc14d88709e4f 0x29ec4274f29911a 0x2a4a795c89110ea) (w 0x3cb6706889d1cba 0x21ea5b9c24b16e5 0x21a444b885519b2 0x3a0c17a4cd99176)) (q (w 0x335e28d8cd69d07 0x225c42a8a7b10f5 0x1ad45fa4a7b9112 0x1f6c50546b58de2) (w 0x3cc610885bc9e5f 0x3cce00d80190ba1 0x21ac43481f510c5 0xd943734f3590ca)))))) (q (q (q (q (q (w 0x3ce61648ad49e6f 0x3cee11782930029 0x3cf62a781ed0a95 0x3b9a79fce090d9d) (w 0x20ea773ce45069e 0x22a27a0c83d03ea 0x1d5c50b4e879d0e 0x285e0048b388eaf)) (q (w 0xbda7a1c1ed02b5 0x267454f4f459742 0xd563408354933b 0x2a7e3f18ec31161) (w 0x3c5a761c5dd1409 0x8bc5884f479e12 0x7d60fa88929623 0x28127a4c585181d))) (q (q (w 0x5a43ee855f0c4a 0x3c7411787690b0a 0x21a466c88551d6e 0x22ec461889710f6) (w 0x8840b487ea99b3 0x21f44358857061a 0x27ca7a5c8bd1132 0x3d044204f4d8b0a)) (q (w 0x5ee159817a9e83 0xa20fac1f51b95 0x114c2ba4dcb82f6 0x112c2b74f4f8ae2) (w 0x2d342b74f51889e 0xacc5674f538aea 0x3d563788bf4959f 0x243a7abc6f112b9)))) (q (q (q (w 0x39dc52e4f59847e 0x180a52ec6890b3a 0x241c2b846038426 0xbd2483cf5312fa) (w 0x112c4f2497d8382 0x6c5654e77889e 0x82410685709597 0x81c10185709ea7)) (q (w 0x3bf677e82f6840f 0x3d6e22884550add 0x3d7644b834f10f5 0x287e3408a1f0d99) (w 0x3bf2788cf110ced 0x936011800b049a 0x340a7afc7671395 0x141446f4d0386ee))) (q (q (w 0x3d86744810e91bf 0x225c42a8c951081 0x3c7e78f88949ec7 0x2a4253eca7d100d) (w 0x3d960bf82b319ca 0x2ce40aa801d07e5 0x17cc0be41559232 0xfce121890e82fb)) (q (w 0x19641b582b11625 0x5632480148be7 0x2e7a589c36d1aa5 0x1f5c4f94d538f9a) (w 0xc7615f831c8faf 0x16f27b3c49b17c5 0x2e642db8b990a7a 0x3dae0088f269ed3))))) (q (q (q (q (w 0x122a7b6c645114d 0x2d3478c4f6f80aa 0x15f44794f198052 0x31c06584889ee3) (w 0x1f3c2ff4f73821e 0x3ce624d8f389eeb 0x23f279dc30d1e75 0xa7c4164f77848e)) (q (w 0x3dee1bd86e89ef3 0x35da7becba1051d 0x91c6d54f7f82fe 0x3e0e1258daa9f03) (w 0x181a7c2ceaf1219 0x4041c54f878b12 0x20144a385fc9f13 0x335c4728642900b))) (q (q (w 0x251e28a88e587de 0x181a2d0c6250b41 0xcd2757c59d1d5e 0xaf46944335851a) (w 0x3e3607e8c309f17 0x7c36281eb0a99 0x5242a64f8f92be 0x4c04841498a36)) (q (w 0x3e4e15582889f23 0x22d27bdc6611ef5 0x168a7cac8bf0a0a 0x242c35345a18b42) (w 0x6fa2d1c6830b3a 0x3b4374468386ee 0x1ffc448490b9d3a 0x371e41d884f1b8e)))) (q (q (q (w 0xdec0c08247051d 0x40c35741818cc2 0x3e5e0e88bba8d5f 0x197c6cc851d120d) (w 0x1afa7ccc023004e 0x13f219ac6c3066a 0x131477f83fb1f1a 0x8f469644c58992)) (q (w 0x2ef430844c9855a 0x3a563308e949a5b 0xc9c0f780c90679 0xcf61d483af1a9a) (w 0x5f628e859502f9 0x3e4a7cdc2fd0e29 0x7427c9c23d00e6 0x14844034f9d83be))) (q (q (w 0x1f763ee8a0a9f3f 0x21427d0c1230311 0x282a7d1c89313e6 0xa5c00a47d78fae) (w 0xd0c14982769f4b 0x3ea66fa8e329f4f 0x27a271ece3d10b1 0x3b1c4404fab8b2a)) (q (w 0xb0e08482c29d8f 0x17ee32f85fb0dc5 0x3eb633083750dcd 0x3dea7d7c5931785) (w 0x197c5314f7b8bee 0x3ec60a9854c94c7 0x35e06c80d704f5 0x52c686842b003d))))))) (q (q (q (q (q (q (w 0x145c5e8855102a6 0x9c0118d5481b3 0x16f40948af11a12 0x3da6aac6350d36) (w 0x216236dc6db0dba 0xe227d9c86d04ba 0x300e18682211806 0x25a42da842d0b79)) (q (w 0x25a6094863b0c7e 0x316c03181ed003d 0x1b0262dc23f04da 0x26a7dac32b0de2) (w 0x18c160849b1a72 0x3ede79c80131a73 0x2a7dcc2bb15f1 0x33927ddc46508ce))) (q (q (w 0x18ec31b8a9102fe 0x339674388ae9523 0x3ef6193835d003d 0x135a595c45f1655) (w 0x14c0054fbf886e 0x18fc32083d49f83 0x3f1607984ee9f87 0x11ca798cb5b1e61)) (q (w 0x2647b04925924a 0x1e9e32587a68133 0xca42ca80871aed 0x3d92194cbf702fe) (w 0x3f2628e8fc78b2a 0xa1c1ca80990135 0x330c33d81a1034e 0x2f3c59080610936)))) (q (q (q (w 0x26611e82b50cba 0x68632d85950ced 0x228a7e5cc4f14a5 0x22727e6c4bf0976) (w 0x64c6be4fcf8976 0x248c304870503ae 0xfe41fd88d08327 0x4e42c58bae87f3)) (q (w 0x956097825487f7 0x23462a5866d0d8d 0x7a491c11d1649 0x5a46504d7d82a6) (w 0x37443e88bd1b92 0x1a945fc88170ece 0x5a46e48295045e 0x22f42c2864910fa))) (q (q (w 0x123c0658bdc81bb 0x26e24d809b012e 0x21f624d84671edd 0x9625eecb1716ed) (w 0x92c4be4ca18c9a 0x1a2c27186cc92fb 0x3dbe6e48e09144e 0x20c44378b7910d9)) (q (w 0x175c3d04fd190b2 0x393c32a886f10da 0xd4443f486d9ca2 0x3f4432a8be704f2) (w 0x209441587670e1e 0x2092436ca7510da 0x21fe3bc834f1ebe 0xbc2727c2f90d55))))) (q (q (q (q (w 0x2fc2678c35b19e2 0x1b325f8ccc71c46 0x331e68788c31d6e 0x29e12180a71bb5) (w 0x3e426edc3010d55 0x223a711c2c11ec2 0x22d2506c839141a 0x11ce605847307ca)) (q (w 0x383a7afcae31105 0x226a5accb591cbe 0xbbc5ac4e0f88be 0x3b45ff4e5f8682) (w 0x226a7e8c2f505de 0x22b27e9c8a70c96 0xcc53e4fd5897e 0x12fc4614fd7900e))) (q (q (w 0x1a044bf87789fb3 0x223c43988ad141a 0x3aac44a4681915e 0x3e6e17f8f9a9d57) (w 0x27ea7edc01909b5 0x10cc26d49fb8d36 0x102c2ad8efe9fbb 0x1d243cc8a4113ee)) (q (w 0x40c27f87c10f86 0x156e1108583001e 0x3cda37fc6ff1051 0x204c5194eff8d3a) (w 0x123462785509e6f 0x16ea7efc46507de 0x7c26e81e10d2e 0x148c2a88433078a)))) (q (q (q (w 0x7a26ecc4f01a2 0x148c21983c51cb6 0x167272dcc4f01a2 0x2b522f4c4130bd2) (w 0x26427f0c65d0566 0x121426b49918cba 0x3f8e21982711bea 0x18d431980631889)) (q (w 0x3a0c2d4812a988b 0x31646f2857705ea 0x15d2095c63f0c6e 0x14545868d119a22) (w 0x347457f4fe58cb6 0x34761468fbe95ff 0x3f9e34a8ca51f6a 0xbb27f4c23d1a51))) (q (q (w 0x19e2176c2f30c76 0x27fc4d442f38de6 0xdac14249ff88be 0x3fb634d86e29fd7) (w 0x2814412862b1e5d 0x1b12797c1690d9e 0x7740d64fef91b2 0x16fc1928aac83bb)) (q (w 0x8a2556c95f0b96 0x14542ba4ff183d2 0x145c5be45938b26 0x1a3c59e4b7d8b7e) (w 0x3d362ea8f4c967b 0x2dfa7f9c3310d81 0x126427f4ff589c6 0x27245a34ff78206)))))) (q (q (q (q (q (w 0x7a4113419f833e 0xdbc1b68c250762 0x34c40658af686db 0x39c21b6c36d0756) (w 0x2bde4af89c98a8a 0xaec3758659186e 0xdb419586951f6a 0xaec7da832b194a)) (q (w 0x15d21b6c6eb0d2a 0x36ea7fccb25079a 0x172c0628df50296 0x1b04361893512be) (w 0x3fee11f83210d32 0x31927fec7a914ed 0x2bc01180ed03a2 0x16c03185c5178a))) (q (q (w 0x3584708826d18b6 0x8fc1908699057e 0x35466a88c649ac3 0x9b44048cb500c6) (w 0x8fc190869904d6 0x384658d84f69013 0x28227ffc8290f8a 0x28b44544ffd9ffa)) (q (w 0x1ea450450019b52 0x226c7e98b1b08e2 0x9b40218e0f09c6 0x1ea611f83210582) (w 0x1ea4801c4bb1135 0x1ea61608321189a 0x257c65984b91c21 0x17441487c50f52)))) (q (q (q (w 0x8fc13686eb1602 0x1ea61608321189a 0x2ff41a08bed0b65 0x304403980af1446) (w 0x10ac2a585911b52 0x2c659851907da 0x36b40a5815312be 0x17413586991e02)) (q (w 0xc84160826d00a6 0x2ba5f6c65d047e 0x1a6463282f506e6 0x2ba708c23f0642) (w 0x1b4a611cc231f26 0xd04369c6d50c3a 0x16cc2e98c231446 0x148c46c8dcf0836))) (q (q (w 0x2fb465a817b03a2 0x1bac58086990f52 0x7c32e811f0016 0x9ac0298e1103be) (w 0xc84160826d00ba 0x1b5637588af047e 0x35423d4c6eb115d 0x2fb611f83210d32)) (q (w 0x2bc74183831445 0x32ec65a4c23847e 0x2c047ff4d5197ee 0x74446c8cb30972) (w 0x1bac36a8c230046 0x47c0ef86990de2 0x31340298bed04d6 0xc84160826d00ba))))) (q (q (q (q (w 0x16cc2e98c77047e 0x74446c841b0a46 0x2c045448c230046 0x1bc437586d50f52) (w 0x2c0ef801f0d32 0x9ac02e8bed023e 0xc84160826d00a6 0x10dc36146d5847e)) (q (w 0x77c00f86d50d82 0x9b402e805317da 0xc8434c82c104d6 0x47c60f46d5847e) (w 0xe8400f8fa9019e 0x3fec11f8d3b03c6 0x1a6436086c3086e 0x33c60f47a98642))) (q (q (w 0xd469a4c238032 0x308c5a1801f178a 0x10dc7fd823f000a 0xc8434c86c10d86) (w 0x19bc76947a98f52 0x7c1368c1f0866 0x152a5e2c00b00ce 0x19bc3348c4d98fa)) (q (w 0x33c611826d0a32 0x47c0ef800b178a 0x2a7c7b74bc59f52 0x154c4a9851f115e) (w 0xab4337866908f6 0x9ac1388fe30016 0xc740e281df0382 0x1adc69d8bc50742)))) (q (q (q (w 0x1b5411f83210d32 0x2fb20e0c7a90dd6 0x704659801903c6 0x122421a857683bf) (w 0x30b4247431d890e 0x19c418e8465187e 0xc7611f82f501da 0x9b223dc9e31079)) (q (w 0xbd4076831d187e 0x8fc190869918ca 0x1ea40ef81c11966 0x74410481b0863b) (w 0x4408f8cb50b8a 0x19c4336826b18b6 0x1df436a823f0642 0x23620d8c7a90de2))) (q (q (w 0x48c2748c1f00c6 0x13a611f83210412 0x23642e280631935 0x22bc2c081da8efb) (w 0x20243378991164a 0x358431e863308ca 0x1df42e68435090e 0x1ea465986eb0de2)) (q (w 0x32cc18e81b109d2 0x123a0d8c1df0382 0x316c60686710a92 0x6c44af85c900c6) (w 0x70465987a90642 0x20943ed8db88363 0x3c944578e091c92 0xf345808a891fca)))))))))) (q (q (q (q (q (q (q (w 0x52c29f800b0c86 0x3034156866f0cd2 0x1bac378869904da 0x70465985bf0f52) (w 0x76e190823f1b5a 0x33740a5866f1231 0x3b146dd80090a36 0x6c43d486d50d32)) (q (w 0x32cc2e585bf0642 0x107a0edc1db0382 0xa341c185bd004e 0x2409080ed0036) (w 0x319417a8fd117da 0x1a640f68cb502ae 0x64a090c23f0642 0x192c54983e70bba))) (q (q (w 0x1eac52088a71136 0x125441288270f9e 0x55c3458e6a82af 0x26d44548b011b92) (w 0x190c2b8845d115e 0x169c0e681890682 0xbd47418a230256 0x6c05a8019051a)) (q (w 0x4841388e331d8a 0xafc156866f0cd2 0x8fc190869904a2 0x32cc37586f10daa) (w 0x1ea40ed81b10382 0x15f475d89a88243 0x21cc45788a71fa6 0x4bc6a8812b9152)))) (q (q (q (w 0xf34543812a82af 0x55c33686670c86 0x13b46f0412b825e 0x372c70183cd02af) (w 0x2c095865d06e6 0x169c0e685ab196a 0xa3417a8a230b52 0x9b40338ec50036)) (q (w 0x76c5c0812104d6 0x1a640e08cb30362 0x1bac36a823f0642 0x37ec60f40678f52) (w 0xc8434c87b5006a 0x4860338005047e 0x54c33883a10911 0x119c02d8a1304da))) (q (q (w 0x19c3d4823f0642 0x1f241a08c148257 0x12ec01f8a0d1446 0x213424a889b07e6) (w 0x1a646d6812b0a2a 0x2c04033823f0642 0x1ea4378888f0dd6 0x9b20c9c6d51072)) (q (w 0x10c54481b1855a 0x1eac4a184710da2 0x12ec50687c10f7a 0x1254707889b1fa6) (w 0x706457868b1602 0x22ac4268a891591 0x9b428e82bf055a 0xd040e0805b1222))))) (q (q (q (q (w 0x196c0c98121114e 0x1a6444788af1152 0x1bc436a823f0642 0x64e03387a90dd6) (w 0x740f184d71965 0x1a6417a8dbb0032 0x39220edc23f0642 0x293c457889b170a)) (q (w 0x32cc15686690972 0xd401f895f04da 0x8fc03386f10156 0x15546d98b010642) (w 0x4ac3d486eb0326 0x64e4db854a807f 0x1c01b826d0cde 0x77c332819283bf))) (q (q (w 0x76c3a785bf0a2e 0xc8434c812b007e 0x1c00287a9047e 0x8fc0e0403f80ce) (w 0x194c34586d08257 0x1b54190812a8327 0xd043d486eb0de2 0xe0a090c03f0242)) (q (w 0xfd4245412b804e 0x9b460f8671003a 0xfc090846700b6 0x1ea40338005000e) (w 0x253a01fc321047e 0x44406940678576 0x115437340b38166 0x1b92090c37f0dca)))) (q (q (q (w 0x10cc5e441c18d36 0x19641b6895683b7 0x78e25f8bf883bf 0xeaa18ec597182d) (w 0x16f215cc2b90656 0x17042e18d071a12 0x7468343e78d36 0xf9c2da85b31a12)) (q (w 0x2d6c2de43e78d36 0x135e003806487e7 0x13a6441823710e5 0x2fec29fcb8d1135) (w 0x26943588b0112b2 0x1a5c31786391156 0x7ec77d45818d2a 0x218442686851492))) (q (q (w 0x17364568fd51072 0x229a333c6ef0329 0x20e4426889b092e 0x19a63258b1c892f) (w 0x12ec22f84930afd 0x1df6031848c8dab 0x3eea3d4c4650015 0x16942b747b5828a)) (q (w 0x269637889569013 0xa24dbc1a50761 0x1fd4306436386c6 0x10b468388089427) (w 0x17c464048098a3a 0x3082543c51d004e 0xfce28e85ef07e6 0x391a58ec6411865)))))) (q (q (q (q (q (w 0x25925c0c0290312 0x25962a6854b02a6 0x3c625e2c0e501a5 0x3a125e4cd770046) (w 0x432611c69f039a 0x349c2a64c339d12 0x153a61fc5151362 0x386c63d8e6307de)) (q (w 0x30fc60880850066 0x30fe62b823d1bae 0x8c078818b0ed5 0x197411e82ad1822) (w 0x14d629a8c0a98b7 0x197411e80751821 0xab462b815118b6 0x319666988a49817))) (q (q (w 0x1eac58d8b2b1135 0x31f666388ba98f7 0x7d2640cda51c95 0xcc03241f5861a) (w 0x16602c800a80cb 0x7a5b3c48916ce 0xc5e1788317018a 0x3c5250ec4e31439)) (q (w 0x1b4264dcd4d0de2 0x22f4271868b170a 0x229c49a88aa9967 0x32d637885030a16) (w 0x1a2c34786d51181 0x2acc117864f0e6a 0x21cc65a886108be 0x22ba36acdc9007e)))) (q (q (q (w 0x2c0436a88250326 0xd941af8dc91966 0x10dc18d82250682 0x1354378895d1566) (w 0x2e7a0c9c89b0972 0x20fc32b8583167a 0x193c11789c5107a 0x1b5655a87c2844b)) (q (w 0x20bc42e85831fee 0x896750822510ca 0x23064178ff710b9 0x1d4e11786570ea5) (w 0x142c117868f1745 0x224c43788950cae 0x20fa4e2cff70c9e 0x1d4e418883d0ea6))) (q (q (w 0x1efc460864f138a 0x1f4112894b0f5e 0xb246af8676844b 0x1eb43d78a410ea6) (w 0x229a3a9c64f1c1e 0x383c7408b1b13e2 0x193c11287531072 0x17e42fa8e0f10c2)) (q (w 0x174c10983790052 0x19645238fad0dce 0xfc34c84b91602 0x226c26f819309aa) (w 0x1b41858c30844b 0x1eb63fa84f68ea7 0x1ebe22a8e9d09dd 0x68433a82c90939))))) (q (q (q (q (w 0x36aa4e2c65b0b2a 0x2e8e12589f188d2 0x20e44308bdb111d 0x135401f84b91c1e) (w 0x32d644d82250326 0x193c4578a3b1155 0x39146594a3b845e 0x19645998a3b117a)) (q (w 0x9d46d18aa10b2e 0x229c1f28738917b 0x2184164864f117a 0x271465a8b1b1c1e) (w 0x64c26a803f0972 0x229a39cc89b044a 0x1f0479187ab14ee 0x21cc504864f0cba))) (q (q (w 0x197479148bd90c2 0xfc25c88bc938b 0x1ce444d822509aa 0xefc08d872e844b) (w 0x281c01880db00de 0x21fc3d28ba90962 0x223c45782930d16 0x2c040c984b90f46)) (q (w 0x8943758a891c1e 0x1be117864f09aa 0x1cbe44789a9115d 0x1bac03e806f1046) (w 0x21cc0c9822509aa 0x25fc800406f9136 0x2c04457868b1412 0x1ce416483288e73)))) (q (q (q (w 0x1974122817b1136 0x1bac0c984b900de 0x392a037c4d5044a 0x2c04457868f170a) (w 0xe0a194cdb30b36 0x1ce617a82ef01da 0x2182397cb850e5d 0x1be26a803f00de)) (q (w 0x223c45ecbdb1071 0x1bc430889b1602 0x64c01f84b91c1e 0x1be26a82250dd6) (w 0x22c43258ffd1161 0x9401383808327 0xb040308096844b 0x3442444a3b8936))) (q (q (w 0xdc46024a7780be 0x10cc2454ba98d3e 0x2c46588877897b7 0x107a602c44b0b79) (w 0x32ce2da85bd085a 0x18f42da844f0b75 0x18b45714cb58c72 0x8fc17a462d846e)) (q (w 0x26643b188f0998f 0xf7438a4763845e 0xa543b143dd8df2 0x4ae012812a8ec7) (w 0x15f44ccc5df0c0d 0x164478889369a4f 0x2c946e88a169a77 0x2ce250bcf4f0aea))))))) (q (w 0x113c2da4d51928e 0x14845924d619856 0x1e343b94da58012 0x36b637986768ee7) (w 0x36ee00483d11a19 0x2e1a5e9cbd31fed 0xb878b06 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6198678030798056546357),(10,309521885453314471244692078612),(11,217708402933788),(16,222656339492894),(31,16980074677),(32,63475763668198435427893396),(37,93091900048575593386844185),(40,1153060608600219861),(44,959373384130732181),(50,534854480019694073211199348885),(51,1139545960152047797),(55,121510263480489),(63,38386272807148185243189276),(64,1657394488840413225),(70,8006733704237640089753),(76,959367338091946137),(77,64382531882948191491096712),(83,7748447749912277467283),(89,4462605538604829501632010700095634),(91,209463274078233),(107,93696104703966975552135199),(108,619041052484196685954822873244),(110,345765103788262841748071801468834699190313),(111,911161953914708387629545996334),(112,124825059142337090847719446),(125,106390084235487043775725593),(127,1585317652275109913),(130,23576414872910430543773720),(138,3763586174641670250533),(144,633902378359595169533687972022),(149,1144028117692047542),(152,71335072983978957992378532),(154,93091568047714663261380649),(164,1062977070777606307),(170,574473397570472576175874310306),(171,9372017959968911737030),(176,959382727630438459),(177,108203214782563847118331939),(178,11806208975238712434729),(179,108203214769053048236269609),(181,886400735498763035597200547875),(186,63778437885496107359035550),(189,1107988324952694953),(190,1108014716452987049),(192,1148518522038804630),(201,8486529150702836219989),(202,140753059193015),(203,202317521821733),(207,446499651623331017259177977375549884276761),(208,140752992010409),(216,846777347407757460),(222,1342130966160039973),(223,75564874335441879278411949),(224,9445881518900173955262),(227,959372836052836505),(237,5192923331761277665027732413325509),(238,70124080881306451792134280),(239,77380661434351021567942824),(241,563017031416135784),(243,105565801291950),(249,11806208974138999431207),(250,569521333927353402381327376437),(253,3121473),(254,93696104951665505149009967),(255,11806488200064876847145),(259,9076843046387410411695),(269,8518876981115259980619280447660082),(270,1657385142991560745),(273,22971951976621062603735068),(274,1144028117692047546),(281,11363649243757330849812),(284,881501563393400284791873830952),(294,619040748961330080599998980250),(295,878304194133917875),(298,11363937476332707291156),(302,208915598368821),(303,11806780968125516390441),(322,855785096552431766),(326,130307833233565),(343,1040437629345521833),(347,8449527626197978390676),(348,77380587377136758049472665),(353,77378373754329416634458265),(360,4685954937063872380966),(363,563001636373880885),(374,855787295844155546),(377,9372081031804976890040),(385,93091568020694714965925929),(386,93091568020694714965794841),(392,1720444884831625247),(395,5071189251292217550826644711104690),(398,1148543812014375081),(403,112163139592373),(404,1144040756370702421),(406,139101912703165),(407,1139541013222138045),(410,5192923331761203860032088981323956),(411,1135012671898730676),(412,3187019),(414,633901471185425953764293410992),(419,11806208973589243666463),(425,1720444884563222575),(426,38388006990271437697695804),(428,93696436745360302324047897),(429,9224227823600260194458),(430,6936804533563641110676),(433,927847638929727662),(435,113262651236535),(438,77078356102399076888649896),(447,932350688801276086),(458,77682560577622833787977894),(459,9334921801040624099485),(462,869297544702107805),(464,139103053717676),(470,8597052037542956105888),(477,1032478869355459459492535099442),(480,129660910084843282132140099),(494,118780688330212771570614290),(499,5172603779422717328185554061705378),(505,631424986570280011743347818668),(508,3800349060048760324114),(509,15532613406614914244649),(516,180326685646918),(545,28714792440736857998065692),(546,202317119610959),(547,11806208975238779543593),(564,14228807843),(566,6247269388124490262111353099927588),(569,841875397452932072121958023188),(573,106393958312964498530172993),(586,14228324441),(587,8412670153101736034357),(610,7464798277180732115794353118044225),(612,1148544910854889647),(613,99143944953966092527935513),(614,38387748627739974811689001),(615,12544348968460132958285),(618,16913244372),(619,65289853518029062678151320),(620,139654017663206),(622,71032841506557301957828772),(627,314473646569839824157507305497),(628,12483739699),(630,2080991),(632,9224480048271284674723),(636,12986931216839938154527),(664,139103993241793),(666,1715940183411171348),(667,70428378623756191166537896),(669,140202229637301),(670,15906660549),(671,25704431710),(685,31133234452338768901120025),(691,633901773785950866126254047413),(697,1071984270166769830),(699,112161730027669),(703,3800484193329973207122),(704,626473527943391912575913345086),(713,9076838541686392299686),(720,1630363545428901930),(721,37783212003037051785658428),(731,1071986469458493610),(732,1135033556780425301),(742,1135006073419399233),(755,7748459894053642675221342662344798),(756,13355992207351039672399),(758,38085258972482823352860702),(761,77077507372001861356028054),(765,9445881521098727342255),(766,1603340297994412073),(767,1603350193733672996),(769,1144045712696787135),(784,1062977070912282820),(790,20273120547284908781227149340919128102),(818,9482752481901825114290),(819,140203303379127),(820,2474746156628341653225581362954290),(832,628949709367978364292603543640),(833,77078245219249010892988589),(840,9445872513899808063691),(855,4612100397975980122137),(858,1139516821349032104),(862,75566497806546353012359327),(873,1720444884026638398),(874,23690330216),(877,77682892826165798889537686),(890,3800475159739217780754),(891,213859441066002),(892,216058464321554),(893,1026937270186041428),(894,218257487577106),(895,210562785706072),(896,222655534088210),(897,15348186516967706411078),(898,13134604255219358687267),(899,166077403523387689947360473076590839218217),(900,4612140914429103874089),(901,28522119216),(902,23690281008),(903,3547457),(904,20771581045707879933524273941736554546),(905,213310356422684),(906,216059135492124),(907,2474746160557461287975462441091122),(908,222656205258780),(909,213860246470686),(910,32341643704562092886704156),(911,217708537167902),(912,13208364209916567019555),(913,124826092412252981700476978),(914,869297544769216676),(915,1031441426213814467),(916,3186967),(918,3252503),(919,9371810732256128573495),(920,3514649),(922,127243944051482240049889330),(923,37783211800350326924967961),(924,5152351067382543137367164389277866),(926,3219749),(927,3252517),(928,1148548761762881719),(929,3252519),(932,3449129),(934,3547433),(935,1139539913710731452),(937,1582216135618096990111506773516311),(938,97318323159207),(939,124523639357698870430048292),(940,3416373),(941,3449141),(943,19275672138467955724214219629283131412),(944,3547445),(945,35667112162808395737767977),(947,3449143),(949,104465887043750),(950,3383611),(951,3416379),(953,2842939),(954,3547451),(956,14093884496543291547703),(957,70126147164364328146378915),(958,8117526774614708363421),(964,1252017190694215701),(965,3383643),(966,3514715),(968,209463274078296),(969,3187015),(970,179775251775516),(972,3449161),(973,3481929),(974,3514697),(976,14093884489946221781051),(977,3416411),(978,126035018231867610875183154),(979,255922915839867008887221528188940593045586),(980,117112149655698),(981,3449173),(982,202866204311640),(983,131407344877791),(984,1022571721857808145589528576059),(985,1040444776640749731),(986,959382731254735013),(987,9445872513899808071852),(988,1040435979809480854),(989,31133566367625808347283497),(994,3514721),(995,4353913543736966160434),(997,68916630850763912486527112),(998,3416421),(999,3449189),(1000,2109620692289786548737523050782761),(1003,33249297426094275942604841),(1005,3449191),(1006,128452427086181558586368041),(1008,4624948992938567546805386831249571),(1009,126455112343653),(1010,3416427),(1012,3481963),(1013,292173496603584993958035849254),(1014,8744675526429528965284),(1018,3023201),(1019,3800322046149255421993),(1022,98967523492005),(1023,11806208974138462511129),(1024,9224444022773874507949),(1025,302077016844076556262427672617),(1026,3948058131074296225833),(1027,68915560935102388437794964),(1028,9076865566584973615307),(1029,4612109407375801671733),(1030,623997346445266223230250221770),(1031,14020552415698735562811),(1033,3416445),(1034,76171551079744411008540867),(1039,3137905),(1040,9224480046622218535059),(1078,318536200682876090643449166080783554117670),(1086,117111142949011),(1087,314473646569839811512452423702),(1091,115460902140231947941298235),(1093,76776087542310600220590198),(1104,1053968770869780564),(1118,45942649547619666500263989),(1120,12987372617986227273780),(1122,6789217068525546659988),(1123,8449581680390569484436),(1124,1040457421293019305),(1125,9224444023324234260675),(1126,4612235513113841729572),(1127,215509513912350),(1128,626468994951386402455868178620),(1129,14020088513049668362293),(1130,623991299897468049246160674940),(1131,11437553315291949621270),(1132,139104127639708),(1133,3383607),(1134,2804202360970796040210),(1135,60480321003605),(1136,1612347497383387177),(1137,75566645434563579096678556),(1138,619044377030223153530649747643),(1139,13020651699),(1140,1139541013624758459),(1141,71335072983970160288563362),(1142,1148547113099608242),(1143,77380661366775036589334682),(1144,767558491468922935149192429609),(1145,37783433336941040001318980),(1146,75566018042581648525205658),(1147,31132717844420014532444178),(1148,579425458483194352748829589560),(1149,19608344267834515087767680674813067302),(1150,9224480048271284650147),(1151,1153060609606656203),(1152,2941225),(1153,304566498924727128411840356393),(1154,1711436586065338421),(1155,74357498236005668038893726),(1156,3383659),(1157,631424986976121907558613246107),(1158,13355992209000575574090),(1159,1126026915603955890),(1160,9224480046622218559635),(1161,13355992209000575574058),(1162,1071985917487964323),(1163,131404995608734),(1164,8560320698774942400676),(1165,2711877),(1166,7768455067109108246926667681275929),(1167,972894631594852509),(1168,76171551066228664860909738),(1169,74357498236005667233374371),(1170,56495922237366759057597537541958434853),(1171,9445872513899807940789),(1172,3383655),(1173,19275915564525329288990085370851131412),(1174,9298131907781208932548),(1175,9445872513899807908021),(1176,100617462005910),(1177,179775386009630),(1178,1153060608600219836),(1179,140752992379096),(1180,2695465),(1181,140751985451191),(1182,1148557009039884481),(1183,1139545961225789623),(1184,208915598835772),(1185,3383679),(1186,70126146975196100158628006),(1187,619044377104023640624370065595),(1188,1108013066178961577),(1189,3416405),(1190,1058470717337813140),(1191,1139545960152047800),(1192,9076667383459068944534),(1193,9335160511064274591922),(1194,1148524020402397338),(1195,1153056760107901109),(1196,8117540287063797440665),(1197,1153056759906574505),(1198,140752992084137),(1199,139104127590556),(1200,14020088509750529499195),(1201,104465887043734),(1202,71335183677961896317067420),(1203,9076667381809868628118),(1204,1071985917756334243),(1205,77380587377136758183862432),(1206,27985420404),(1207,1333101226581327897),(1208,1148521271623344282),(1209,819738699427684393),(1210,1153056759034159285),(1211,11843264594621984317481),(1212,140751985369269),(1213,1724947383068590112),(1214,9224218816400669827226),(1215,3137889),(1216,13023973340269748535390),(1217,9445881521098727342287),(1218,8781695141208057634985),(1219,12544308438262711230532),(1220,1148524020133961878),(1221,5152351080682461322716897906999454),(1222,11400650854583918886972),(1223,9445872513898734166197),(1224,127557845835957),(1225,71939794188723605458084010),(1226,11585118262331840045082),(1227,9224480051571094864050),(1228,202317119676495),(1229,5213205735924504865740070982402244),(1230,1724948484660822076),(1231,1724947384947867740),(1232,9076870070184600985798),(1233,1153056760107802777),(1234,1139545961225789621),(1235,112162870960284),(1236,210015244263479),(1237,1139516820879220884),(1238,1148557008100139191),(1239,9445872513898734166173),(1240,1044962122512498852),(1241,15436906601),(1242,15302197353),(1243,633895727164397243246023319712),(1244,1441187618913329177),(1245,70126220762173494508462216),(1246,3947941025937434574866),(1247,819747501359243321),(1248,35062686146509022262108228),(1249,68915708522567426532245652),(1250,140752857784489),(1251,11806208973589176557600),(1252,586854006999718366107749556377),(1253,93696104744503220824875030),(1254,828761849185206333),(1255,13134604256868827963460),(1256,959382179283705925),(1257,427446162912244386470158854985494244532263),(1258,13208440772759567261734),(1259,202317119365161),(1260,103366375415972),(1261,93696104744501571624558614),(1262,9445881514501657313467),(1263,1711436585663029308),(1264,4612181473217049231402),(1265,1585318751787032601),(1266,1071983718196240547),(1267,208915598884980),(1268,1153056760107802793),(1269,9076622340864785825942),(1270,1720444884563615838),(1271,8560329682332281020552),(1272,1126026914664169635),(1273,1657385142991724585),(1274,619044376919371538007089037468),(1275,89464347867014655371427848),(1276,93091014622876103306715156),(1277,9408911464061330055370),(1278,945824577910340333719836385335),(1279,314471832221852687134018248759),(1280,108505778332911723763974206),(1281,3137847),(1282,2576168112700718018210119968768038),(1283,314473645684265486637397852198),(1284,193520355475541),(1285,108202919607636519910039593),(1286,12987372602589172170840),(1287,12986931216839736827929),(1288,619042261631404247767808622746),(1289,23690330160),(1290,12765845024025770426450),(1291,609136625549371954367877677222),(1292,13208400240362920927302),(1293,1042382389669742510488693432373),(1294,4686036008454704562231),(1295,314474553264303626417764794428),(1296,65289853400927223680278664),(1297,9224227824150620053658),(1298,24092983400),(1299,25703596136),(1300,4686022498755334176862),(1301,4686022498754931515486),(1302,14093884496544902471774),(1303,1711436584052023349),(1304,9445602264933259935904),(1305,208915598835804),(1306,37783212003037051785543722),(1307,1711436585663029340),(1308,1724930340504141856),(1309,959366236701114504),(1310,14093884494345342033979),(1311,1040457421158785193),(1312,3481969),(1313,233653603729456),(1314,38387748699819009729060905),(1315,9445881522749001547998),(1316,14020088513049064382517),(1317,9076870067985376362662),(1318,9076856554436439793842),(1319,9076856556085707235506),(1320,9076626847213796245567),(1321,9445872513899808071861),(1322,33249297254936598777561120),(1323,76471605598141849628164254),(1324,9224480046622017249461),(1325,9224412494276874133685),(1326,38387748699820661211217982),(1327,2535603293492750608089669339357206),(1328,140202229637304),(1329,9445881521098995851486),(1330,37782879880568485488246852),(1331,37783433323425292645736530),(1332,1603345245931348036),(1333,1711437685778710620),(1334,140204713033950),(1335,93091568025199964062130212),(1336,71939757254703061325463722),(1337,128658296316003),(1338,102266796671027),(1339,7969952822024561991833),(1340,93696104744501571624558630),(1341,767598993767958985977455673447),(1342,4624914331826504083257258937614482),(1343,24696938599),(1344,923343489412317364),(1345,1076488965346123938),(1346,572017632795385911),(1347,619041052557920615153412702370),(1348,17047142519),(1349,945844225316380552602628046942),(1350,115459500142646349741801531),(1351,33249260523598929268760617),(1352,9261310487121687404713),(1353,4685936921015491215398),(1354,13356005719799457685546),(1355,9335124487216333217962),(1356,122607761547410),(1357,3121521),(1358,37783433390989183734480944),(1359,126459139391593),(1360,1153056759906500777),(1361,10805797016),(1362,1058450378654703779),(1363,1720444883825385566),(1364,2892097),(1365,25502392436),(1366,5132068671380819584135387197849762),(1367,9224227824150619938979),(1368,125356406562981),(1369,139104060186811),(1370,28522168424),(1371,55531646189653),(1372,9335110951675620638893),(1373,77078245444453183664996515),(1374,75566018042582198885171357),(1375,9224444022774277382349),(1376,1153061708312854715),(1377,9445602264933326889115),(1378,1153059508886970537),(1379,210562785673248),(1380,38387748686306561579532329),(1381,1135019818925662388),(1382,11806208975238779543577),(1383,1040435980078080169),(1384,122605748281490),(1385,8633891473697612832933),(1386,1108011416911544489),(1387,1711437685778292789),(1388,9224480051570020999346),(1389,25703719028),(1390,9224480051569819558051),(1391,812164834296635806058302603334),(1392,1720444882952609847),(1393,93696104730990772742447142),(1394,1630370142498906186),(1395,864791192536604731),(1396,945855710333045865099717197918),(1397,1585318752055468057),(1398,1657453321169076248),(1399,8338932739496235008195),(1400,71939757146614470708412578),(1401,75566534713565092133683362),(1402,9335083942723850772644),(1403,626469297330428751907319619737),(1404,7859182271295569412253),(1405,13356496678130746671146),(1406,1071985916682657955),(1407,37783211800348677456191536),(1408,2080863),(1409,115459500160690985425092702),(1410,193520355442773),(1411,23576414872910430543740949),(1412,140203772428390),(1413,76473302896780855383597245),(1414,130857387729094),(1415,1153056758832832665),(1416,21103969179246096722243449665251369013),(1417,9445881521098727104687),(1418,1153056758765650072),(1419,3137857),(1420,140753059111065),(1421,1736793),(1422,7822369847941442863256),(1423,2804202369217804386331),(1424,140751784042649),(1425,9335124487216131555484),(1426,9076843046387410550950),(1427,302092432382468758940584132649),(1428,1765480878152605755),(1429,1531287650886656020),(1430,8560320698774942179491),(1431,574473397570472569578401890471),(1432,121510263619773),(1433,1153060608600244453),(1434,38387896309803696905748565),(1435,38387896309799848615051349),(1436,70126147164355531113824418),(1437,1441187619047546905),(1438,126034870648902874477248562),(1439,26642898978),(1440,193520355475481),(1441,1153060608599883932),(1442,13134550210372348321833),(1443,12101532535097787752473),(1444,9445737374571684036767),(1445,524944611959342265681901527099),(1446,131405465313438),(1447,2629947),(1448,8117526774614708166811),(1449,15705342051),(1450,1035933475935215680),(1451,13023694083003829846048),(1452,1144019870952112191),(1453,102266125508775),(1454,1139539913912131748),(1455,1044961022799282245),(1456,1035926878865449012),(1457,98966449619093),(1458,2474746160557571981953452359598130),(1459,69219120713224584049213597),(1460,22972025781609006702493714),(1461,14564368408),(1462,126035017979635242799349786),(1463,15385134048310855286810),(1464,1558297153620107293),(1465,9224480051569819607203),(1466,9224480051569819574435),(1467,11806208975238712434713),(1468,11806488200064876847129),(1469,619041354937035039792900145317),(1470,626473226413129483444362313896),(1471,14093884494344268292155),(1472,4990044759108997645812251011334302),(1473,75566645443575728972800163),(1474,210562785706069),(1475,24697102439),(1476,65289078637663483025604744),(1477,23623090261),(1478,25703465045),(1479,229256563482677),(1480,572025876112662581),(1481,1044962122512236613),(1482,24696594473),(1483,9371756729744275439675),(1484,15302484165),(1485,93700237360177264957308984),(1486,11806208975237974138905),(1487,27918188648),(1488,10403119255),(1489,1126026914664243363),(1490,3121467),(1491,103915728519336),(1492,8670811988391068295322),(1493,5111714454000412088747987695976601),(1494,69218973125759544814043284),(1495,127243279892103603696345124),(1496,93091568047718511753240595),(1497,1040432130579267720),(1498,7890624894311046394157743347220502),(1499,108203214782563847118823462),(1500,36876591398277478443819058),(1501,1148521271623344298),(1502,3023205),(1503,4058765636905929711657),(1504,38387674899330266942677033),(1505,8707908163813707784361),(1506,66497856770734982150938772),(1507,4612149924927094841385),(1508,591805464076872770557117251720),(1509,139101912670389),(1510,7859159753297432559769),(1511,959370086871089305),(1512,130307900350620),(1513,27807692207122219264114713),(1514,9408965512753543913659),(1515,16040845470),(1516,77380661420849020792193182),(1517,8154433775211216740500),(1518,14130498728526115938329),(1519,65289078637662383513960584),(1520,11806208974139200823337),(1521,1153056759033962649),(1522,70124781916129697379680392),(1523,93696436785893249061896230),(1524,1062978720179380399),(1525,103915862737067),(1526,9334894773944563499154),(1527,1153061709118554302),(1528,475425194748433594189697400852),(1529,37783433323428591448793129),(1530,1153060607593291963),(1531,127008090030249),(1532,4612235521360984342620),(1533,1720444884563615806),(1534,5071181814584447868599470671544474),(1535,9372022455321329320094),(1536,619041354937053067384743846050),(1537,309521885453336992541565165609),(1538,75566645434563580304875690),(1539,77380661420849018040410258),(1540,6491133679293981454720253359964205),(1541,574473699912477332738399207570),(1542,1139513522209980564),(1543,37783433363964284818071593),(1544,609136019352261012152649007254),(1545,105565935509676),(1546,1950094376940412953),(1547,140203303379128),(1548,11806713380046446755896),(1549,1153061708111863998),(1550,21542797360),(1551,68915708509054978382643348),(1552,1148547113099509926),(1553,1058449279075770522),(1554,121506840690840),(1555,1130506872912519316),(1556,102266259726501),(1557,13826089157),(1558,130307430326466),(1559,9224367436838580076701),(1560,2878034384807786692636),(1561,6789217068525009748120),(1562,623991300118846993629502046260),(1563,77380329289373803049451673),(1564,7785354762053322211474),(1565,93696104744503220824875046),(1566,8228198220861722239142),(1567,4990047235895549229367036105523364),(1568,140203236270249),(1569,1148557008704118959),(1570,611614016711389717366371164317),(1571,1630367393921196109),(1572,1153060608600146101),(1573,9445872513899807858861),(1574,619044377288504600957514440882),(1575,15906611389),(1576,37783433332437438159093807),(1577,3137883),(1578,1108012516423147689),(1579,1044961019980849315),(1580,112162871140533),(1581,8486326532155280474271),(1582,1062978718233223331),(1583,954870333856481429),(1584,1148531167496462510),(1585,15975173135897138233392),(1586,12987651858753498316884),(1587,9224412492627606692018),(1588,65288783480752204265234568),(1589,1126035161940680851),(1590,619027450555939877247706792103),(1591,2023550),(1592,125359560949957),(1593,13245334269154263154750),(1594,68726658228309),(1595,1720444884563640414),(1596,14056711752231344865312),(1597,231461425676308),(1598,115461787854220088893685854),(1599,792352354387397244354023620664),(1600,945862966101789040890304446558),(1601,1711436585662685243),(1602,1724947384947671125),(1603,1153056760041087160),(1604,9445881521098123124919),(1605,1657385142991724589),(1606,8670825501939333505178),(1607,93091568025198314727579668),(1608,93091900089109639636361236),(1609,574473093789347045242760929416),(1610,454915243773337625),(1611,8412539555860442300563),(1612,878300893853974677),(1613,9335047908977821597883),(1614,13826089159),(1615,563017030409404501),(1616,93091014622876103306788884),(1617,64079857656643871671869592),(1618,1148557007965921461),(1619,9445840977706763092136),(1620,77380661420849021798850747),(1621,25502392421),(1622,77078097640791172657258659),(1623,75566645439072129009541283),(1624,564559297605601783394453438615),(1625,75566645434563580237725866),(1626,1062978718837366954),(1627,233653200756777),(1628,140202028310681),(1629,127008962707640),(1630,819753550150434983),(1631,93696437024588977114882086),(1632,6678523088336269287572),(1633,7859128224800700661913),(1634,11806479192865622122537),(1635,9224218816401206755482),(1636,202318663213097),(1637,810737553594581141),(1638,1148520721666203814),(1639,116012302827723),(1640,1153056760108056757),(1641,193522570338392),(1642,1139548160517701825),(1643,9224480048271284723875),(1644,42208100602901652411684720655710732350),(1645,11363757335096324431908),(1646,8449563650047194980504),(1647,93696437024585678647124006),(1648,77078097667812220531523750),(1649,1711436585059000412),(1650,139654890045668),(1651,1076488969238724799),(1652,77380661420849021597524143),(1653,1153061708111470767),(1654,1076482920313839767),(1655,619039539887923000384047759510),(1656,5111786248175313583494465213120661),(1657,11806479192865622122521),(1658,7084410014100092207255),(1659,9224435015573008916643),(1660,314474553264303617621537333307),(1661,21103969179246097164983328431000764466),(1662,38388006981252143680856119),(1663,11806479192865823457325),(1664,88255385108873683681992741),(1665,9408965504507206656175),(1666,107212988154007),(1667,13691871431),(1668,860289794953273506),(1669,9224480051569953775779),(1670,619041354937035039793302831266),(1671,17047715963),(1672,4990064567963310287395351195615394),(1673,70126220825230486764150952),(1674,12101532543345467449352),(1675,77078097798419358906990767),(1676,25569378408),(1677,1067481769380061356),(1678,1067481769849888980),(1679,1067454278904684692),(1680,9298154414233064259756),(1681,9298154414233064259749),(1682,6862999535720380473462),(1683,202317052551247),(1684,70126147164348934111248553),(1685,1067477920552427668),(1686,23958716464),(1687,5192928283520327812727933097984150),(1688,1153061709118423230),(1689,1153061709118160991),(1690,77380587633836988806045844),(1691,1026924630970245282),(1692,959366236969574536),(1693,9445840978256586244289),(1694,125356406186101),(1695,76473782381494341534449819),(1696,74356059191786443801772198),(1697,9408879925118163730598),(1698,9445872513899338367163),(1699,626468994619286449688080244892),(1700,139101912670395),(1701,76473265985269513026232484),(1702,112163139592379),(1703,7859263338287885222045),(1704,2787928026217675777565866755544321201949442210),(1705,23958765672),(1706,631421359792798649856881483948),(1707,9445872513896586518699),(1708,1058459173606678686),(1709,208915598884924),(1710,8781708641010212880551),(1711,24697970798),(1712,75566571647587285198217386),(1713,6936804533563976556697),(1714,77380661420849021798850719),(1715,13020602547),(1716,69219341984065531151794349),(1717,8670888555082895777973),(1718,1031425481885638804),(1719,9408884439713913954479),(1720,97318457376933),(1721,1026913085091496093),(1722,9408947492307720593598),(1723,70124781916130796891324552),(1724,1040432131384615062),(1725,1040435979809628329),(1726,1031436477001932956),(1727,131407411994782),(1728,9224241334949502181530),(1729,9408979023552694599858),(1730,8117526774614708134039),(1731,140201558532279),(1732,77380587633867778554560705),(1733,77380661434362019100459201),(1734,4612208471722250657818),(1735,562984042241630234),(1736,13134617766018240913449),(1737,13020618931),(1738,860287595661549730),(1739,9076870067985375895718),(1740,1148547113099706558),(1741,1022418282630906004),(1742,7527140876319328665753),(1743,74357387487964138539524244),(1744,9224214307853038772375),(1745,15436529783),(1746,1108013067185471651),(1747,128658297356387),(1748,15436079223),(1749,1126026914529951907),(1750,9372081031806050631864),(1751,1058450378587398298),(1752,140201558532283),(1753,17047535735),(1754,7121289989799294681252),(1755,918840439138066596),(1756,108207494967663788334891112),(1757,619041354937035044741709250732),(1758,70730646521753942979231792),(1759,9224435015574619676847),(1760,15436079215),(1761,14094348370055569260606),(1762,8338788611661627687075),(1763,96722478149251443165265980),(1764,139653413257335),(1766,1135019818925662394),(1768,13826056389),(1769,138553767395445),(1770,68915892985504563731906708),(1771,828762948898160788),(1772,94905178138070439944429594),(1773,14020088513049064382523),(1774,1035930177400332346),(1775,14228742341),(1776,8781650092016168157382),(1777,41543162098845817585492202763215798434),(1778,918837140468826260),(1779,626468692719931498797232283835),(1780,139102718009527),(1781,623991300118846993628696379452),(1782,864793395117137981),(1783,623991300118846993628696379445),(1784,77380661420849020725092527),(1785,824258248953856148),(1786,995395035397914781),(1787,9408965501757622247605),(1788,113262516879511),(1790,8707921672961711890605),(1791,8707723493685574607012),(1792,1126024165750923442),(1793,1126024165750956215),(1794,869298094323679380),(1795,9335110958272690364570),(1796,128658296529007),(1797,9297996782744386895935),(1798,7822257256847622438975),(1799,1736787),(1801,139654017630367),(1802,945855710111666891579787755614),(1803,9224435015574619766959),(1804,7822284278442500808763),(1805,106663500767381),(1806,111229587984626990443200612),(1807,5172633493308095410707149094109334),(1808,93700237387201062685179960),(1809,475423685546721169381105254548),(1810,636371306339701190894801985672),(1811,8117540287063797244057),(1812,9224412492627606782135),(1813,3023177),(1814,106663500800151),(1815,927842140230459543),(1816,115461713797003627358814311),(1818,75566276387068474184499348),(1819,628949710769975968588407046270),(1820,59486644655632043297550292272284450868),(1821,108207346889268453679317030),(1822,792339660297410461262166843446),(1823,8449491592453157134484),(1824,8523251547150365376687),(1825,5152351081589192621469306923368650),(1826,8486367065098930667583),(1829,115461049885321323726422110),(1830,75566940573463209871712434),(1831,1711471770639220828),(1832,945856919258847435093477081182),(1833,1720501510016548926),(1834,69826169839701),(1835,14094366441079263150174),(1836,990909030104211609),(1837,9224430504276464787645),(1838,7822239234750920949799),(1839,628949104905095595074092613695),(1840,68915892976495715209724052),(1841,15369789586),(1842,37782990615078320954892329),(1843,314474553411886589506304573502),(1844,113262516986039),(1845,945855710333027820464302375006),(1846,9224290877294182326426),(1847,11585118262331840045098),(1848,6936804533563037032601),(1849,71637525831346041698820274),(1850,873798943896707223),(1851,1040445327000658083),(1852,74356538834153958014337174),(1853,9408897930169482076306),(1854,9335178530961013440693),(1855,12483723315),(1856,1153056759906377881),(1857,9224218816401005469850),(1859,138553902006399),(1860,828761849185181853),(1861,71032730672951778725888163),(1862,126456052408487),(1863,576945347238037414245242708116),(1864,1112492474403037332),(1865,481941791756271701),(1866,9445881521099196784815),(1867,1148539963321016431),(1868,619041959436878882496033841338),(1869,1148531167630713006),(1870,131407344877727),(1871,1035953270701187124),(1873,76473782516629821971726493),(1874,15435948139),(1875,13356478662632524308554),(1876,1031424932129874068),(1877,1053947876122378273),(1878,1139536612960870563),(1879,4501501008774993559626),(1880,824257148703932567),(1881,5071211538445124444651609642148008),(1882,1135037413527888044),(1883,1144052852139614311),(1884,819738698890780713),(1886,20273120547284909150279138700817891378),(1887,9445872513896586518693),(1888,8634103152776307867758),(1889,2576168112700459763793088035045414),(1891,564564737845572516420505993272),(1892,864774695164502069),(1893,140753059111093),(1894,7084369463003761303576),(1895,105565935378584),(1896,67103537305263849730162838),(1898,75566571647587285131018405),(1899,76473782521135621226528954),(1900,70126147164364328146477219),(1901,810731500172943415),(1902,40878426361916597365856951300890239125),(1903,14966907074),(1904,1148557008972775605),(1905,574473698252265855907775398024),(1906,574473699912481836888856273032),(1907,569521333927362409580582133815),(1908,139654889168955),(1909,1062975421308903593),(1910,945857221305749329620755202142),(1911,609136019573621941037566279830),(1912,1657385142991724591),(1913,13577857572928991584321),(1914,842273746974982294),(1915,1661896988150997045),(1916,855786745887121574),(1918,619040748813742612264443461786),(1919,9445881518899099869371),(1920,8449527622899644932249),(1921,1031448571629945001),(1922,1031436477404717209),(1923,8671001141774642364579),(1924,138554371817629),(1925,14094447449247102910558),(1926,8707908163811694452905),(1927,84022742796681727227125778),(1929,9445840978805201051833),(1931,9298226471827102138524),(1932,72241877939066984071413896),(1933,1026924630970269861),(1934,810740296265965623),(1935,70729244753868418584453214),(1936,106394106067088561897455704),(1938,15436415081),(1939,8486533698288767803528),(1940,7822284278447064383545),(1941,767591740213023276102954287163),(1942,4624914332431003841494180722098260),(1943,21103969179244283554915478006930006057),(1944,619041052373430647621349114023),(1945,138554371768477),(1946,9372081023009689075764),(1947,229256563949660),(1948,1108011416710095001),(1949,309521886338902306918762979348),(1950,1044961022799544493),(1951,115461049885321323726422078),(1952,9298194966418436382744),(1953,1067478468093321378),(1954,75564874330933331311657111),(1955,9298226494917047722164),(1956,37783433363963735062257705),(1957,42207654295803906700856413770868506686),(1958,1657383493657174057),(1959,9076843046387410657446),(1960,9076843046387410657483),(1961,9076843046387410395307),(1962,139102986444987),(1963,139103724642473),(1964,9224412492627606724789),(1965,9076843046387410788559),(1966,9298023804342151118911),(1967,93698613740388025641656358),(1968,7084378486153653002398),(1969,76169410942134251078590558),(1970,8560329705972250853545),(1971,1153056758832636057),(1972,9224444022774008684714),(1973,8486533698288767803544),(1974,15301845109),(1976,37783433332437440373948484),(1977,7969952822024763351198),(1978,1896084169512755236),(1979,9224480048271284691107),(1980,6198790591647723200536),(1981,9408965506706229878959),(1982,74355948493304303359058072),(1983,574474000778877679640929181832),(1984,1126026914529992867),(1985,1126026914530025635),(1986,13614246626032509296714),(1987,24696963173),(1988,11806208975238779568157),(1989,70126147164347284642406553),(1990,2878034384807786717212),(1991,626473226302449032197855346844),(1992,6789158511833712345236),(1993,9076653868811761737881),(1994,1135035764259651683),(1995,631420149132809441467375648930),(1996,9408897951063156179119),(1997,1769956439361036347),(1998,1053937981793280162),(1999,571997215297214292179675316372),(2000,819750801170038951),(2001,111229661771603285281407078),(2002,2535603285633552143932917880659988),(2003,767542471578468035979192352790),(2005,1153056760040693929),(2006,9445881521098123075767),(2007,8707903660214080413865),(2008,8707908163813707784365),(2009,14020363265617588887606),(2010,1139548160517480629),(2011,9076829525689903587481),(2012,959372835650158749),(2013,14295916706),(2014,61662338072320388378099860),(2015,130306960687260),(2016,873797844385079445),(2017,909835989534924979),(2018,14966964375),(2019,1040455771018903721),(2020,1058472918307455145),(2021,77380587633858981387542709),(2022,16913170525),(2023,125358553464925),(2024,5152351081587569096297995543396522),(2025,15302557813),(2026,2064477),(2027,4624914331826504083257258937614487),(2028,139654889193565),(2029,138553297830061),(2030,138553297772700),(2031,69219342060632772667801748),(2032,125908578394281),(2034,70126220964843724479987874),(2035,77078356106901578279559349),(2036,70126147164348934245490857),(2037,9408708773487305867414),(2038,9445881518900173955294),(2039,9335178530411257495708),(2040,130305014243502),(2041,9445872513899807809709),(2042,1720444884563271739),(2043,193520221036569),(2044,9076843046387410690214),(2045,1153060608197222581),(2048,1720501510016548958),(2049,1736797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1835613,get4 s1835613 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1835613 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1afc47f843316f9 0x4c26e5c6970b8a 0x34400f81eb09ba 0x145c2df89350d7e) (w 0x81411341318d2e 0x373e1d584dd8762 0x37ee2cb80111dc9 0x2a6b1c2c11ac5)) (q (w 0x8fc1218d0d078a 0xaec7674e118c76 0x2ac1368a2301a6 0x3c0a719cd6300ae) (w 0x256a318c6310c6a 0x207c4f64e478de2 0x40c25084fc9c93 0x1ebc3724e859fee))) (q (q (w 0x1a5437587af9a62 0x3aee2c789f29d43 0x3742762c46919ad 0x2ce47f2815507fe) (w 0x128c7fb4ecf8a2a 0x3b4e2e58fb08947 0x362772c0570015 0x312449a892701a2)) (q (w 0x3667fd86970b7e 0xaae02982ab04d9 0x1b0c4af85451be9 0xc4c16949278d82) (w 0x1fc38d87770372 0x186c30a87130e32 0x18540db859e80ff 0x28403f47138c2e)))) (q (q (q (w 0x186c30a831305aa 0x1c5459487190eee 0x1afc59886c080ff 0x1c5634b8ed68627) (w 0x13c238cc59713d1 0x1ae4738477788d2 0x14540a88faf12be 0xb543898b1e926b)) (q (w 0x1f6c3b787e502c6 0x183c1d987f30fe2 0x1c411084230016 0x223c17c8bcb0682) (w 0x3a846088ea5093a 0x16441b689271152 0x8f476589790af6 0x186c3098615055a))) (q (q (w 0x1a543bb803f1106 0x1c6442680d91156 0x58e45786590dd6 0x223c1a0829911f1) (w 0x16441b68ea11d4a 0x1c6442688ab007e 0x334443986590dd6 0x196437580d902c6)) (q (w 0xafc4a24163915e 0x2cec1c7884d042a 0x2814415815f0e1e 0x184c30a85d717f6) (w 0x108e14d81030c36 0x183e76a8f511855 0x1a5c2df8b5d0a96 0x14542c884231156))))) (q (q (q (q (w 0xfc44183510cb6 0x25163e28a0c8847 0x394c58088290976 0x226c30a888f0846) (w 0xd4441c84950d92 0x108e01f888302c6 0x1c4c623841300fd 0x1e8c3f28b710962)) (q (w 0x27b42eb88230ede 0x36458088ab0976 0x21cc21183850de2 0x186430986151106) (w 0xfc44d86470c9e 0x3aea03fc1630d92 0x2904455884d0bae 0x184c30a8a8b104e))) (q (q (w 0x268c38a89351602 0x1b2401f865b0b22 0x108e03f82c102c6 0x2e32389cf251b71) (w 0x18542118e531602 0x1b2401f8b591136 0x257c7da442382c6 0x255c748862f00ba)) (q (w 0x2a2e160832b0de2 0x249a211c423111d 0xae2493c6350c5e 0x234044815309ba) (w 0x2bdc360863b184e 0x2a2c2cb8927129e 0x108c046c32b0de2 0x127203fc07f0582)))) (q (q (q (w 0x9ac2c8814b1dba 0x6544d5893b12b6 0xab432e832b0de2 0xd242c042b9847a) (w 0x108e3098883111e 0x36ec25c83291155 0x21421186430d8a 0x54c0a5800b1822)) (q (w 0x9ac13682ab15ee 0x1b2429b823d1136 0x57c2af8fa28557 0x2143ed8a411262) (w 0x38244bc8825104e 0x1ddc34b86b30bce 0x14c2a883ed0016 0x185c309861504d2))) (q (q (w 0x1b2458085370af6 0xaac199895f1796 0xab415c85910b2e 0xfc0b1807f0cba) (w 0x3e8c262855c810b 0x1f6c52087c5111e 0x382441288271052 0x367c33680d90bce)) (q (w 0x2146b68c5b1ec2 0x15ec2c885971602 0x226c30b86130c2a 0x8f4156865d007e) (w 0x58c36482b91636 0x3134005408580fe 0x388a038c0711cc6 0x1c44b1809101ce)))))) (q (q (q (q (q (w 0x9b400986b90d66 0x3b2c11e865d1d52 0x7a0b1c2ad18ae 0x1464769854b07da) (w 0x174029895f0016 0xab40428c5702c6 0x2642029c07f0572 0x21603f8053093a)) (q (w 0xcc33286b304d9 0x127403a8979007a 0x165c29b8c5b1822 0x14c66e80850b22) (w 0x1fc32e82ad047a 0x2428d8ed88067 0x1fe2c78a4480a7 0x2f92042c697132d))) (q (q (w 0x27245e8416382a2 0x191c01988ac8557 0x7a40b140339136 0xafc0a88faf0366) (w 0x4944f841638a2a 0x4c66e581308573 0xcc44d864f10c1 0xca637f8b7e8067)) (q (w 0x1b02019c0331fa5 0x2812211c6c31f7e 0x137614e84c582d2 0x15766fb8c3d1ef5) (w 0x38422c0c2bd1ce1 0xa6c5e945e78482 0x1c347fb464f8206 0x3fd458b8b9c8ccb)))) (q (q (q (w 0x34442b7470d8692 0x265e11e8db4924f 0x2cea4d5c6971fdd 0x1f94387859f059e) (w 0x3d3452a87f10ff6 0x40c30b86150baa 0x147463342cf8442 0xa1c31782ee9393)) (q (w 0x91411387550402 0x10dc62783168403 0x25ac0728c32862f 0x1b9a3aac23d0512) (w 0x2efc430496b9d36 0xd40608bec93e3 0xc8434c8c0d05ea 0x27c44568883047e))) (q (q (w 0x1fc43f28913036a 0x184c297812f0d12 0x1fcc3e785051592 0x233a190c58b13e6) (w 0xc840dc82d51f36 0x13ac25084ad19c6 0x10fc489876f1026 0x188c3f789430da6)) (q (w 0x1f944868bc1084a 0x2b2430986890fe2 0x32a2190c58b13e6 0x10fe34e86590dde) (w 0x95a0edc1db0d7d 0x21d442381390c9a 0x3e4424e44eb90b2 0x1b9407a8a46948b))))) (q (q (q (q (w 0x125e24b8860948f 0x27fa52ac45f10bd 0x2f743bc49ff8976 0x20e4430888f10e6) (w 0x27fa545cb591106 0x383445249ff8926 0x22a416888aa95ef 0x2c5e22f883685a3)) (q (w 0x2272594c45f1095 0xd0c3164b3188be 0x1b0454083128c5b 0x2b44002818a8627) (w 0x20ca540c289050e 0x11444f24ad18932 0x3d4277812115e6 0x147460d85ef14c6))) (q (q (w 0x2e7664a884c96e3 0x104c38e4bbf9072 0x2f0634c8d448e3b 0x2172553c4e3154d) (w 0x1dea5e9cedb1d92 0xfc5bd477b8a36 0x2d7434b8ed71bbe 0x2dee28b85bf0a96)) (q (w 0x1fcc3a48799033d 0xc4a0cfc2211d76 0xa25eec3351a3a 0x78a5f2c5f50bee) (w 0x3fdc42041e38d0a 0x347419a4bed912e 0x2ddc0b2882c97f7 0x21741528844981b)))) (q (q (q (w 0xa8c1508848987b 0x3de441742a3987a 0x210a151c2a3106a 0x18f47e34c3d9e82) (w 0xc844314c478c82 0x22ea190c86710ba 0x3c6c75f4c4d9c62 0x2922633c63902ba)) (q (w 0x1dea29ac4bf0a6a 0xfec40b477b8b2e 0xfee14f88d3061a 0x21ac5b0834f1e5d) (w 0x195c2aa885d108a 0x3346107818c9953 0x2c9e4228b2710cd 0xbdc1928039015d))) (q (q (w 0x1804697820d1776 0x3eb437284551d3a 0x2f0201cc24506ea 0x172c6254ce380de) (w 0x742625cbc10742 0x23c2688c2f51d06 0x1d1c37288db0682 0x4e448181990ba6)) (q (w 0xd9421b8c9a8e8f 0x240e3758bf51566 0x19fc313861d0e8d 0x8840b485850526) (w 0x189e34788aa8c3b 0x163c1108d2d0bf9 0x260c2fd8c608cff 0xb240d045fb9a62))))))) (q (q (q (q (q (q (w 0x1d1e32a887e8343 0x315243fc2bf1189 0x275c42b48c58cb6 0x39544554c559132) (w 0x39c6124c61914e 0x325a612c3b10752 0x3e0453e86430ad2 0x29f632d82ad047a)) (q (w 0x56a64bc2b317ed 0x56e5d989bb03ca 0x2fde24d82c917ed 0x326e42e834f10d5) (w 0x20c442c82a110dd 0xacc0ad4bd397a6 0xe6c6bd415b8b2a 0x7d41aa4d1d9376))) (q (q (w 0x3db445641f59dce 0x2f7e0308bde86ab 0x12ec1f2858d1381 0x241e07a89069383) (w 0x321a4c6c98d04ad 0x126c33c4c878cb6 0x3b3c5968a169a5b 0x145424d89a3165b)) (q (w 0x196c49b8e810b22 0x245258cc5911632 0xddc5c084ef089a 0x306c5318b71148e) (w 0x1a5432d851d0bde 0x4e439187569703 0x17c4d54757845e 0x1d9c41289a89a5f)))) (q (q (q (w 0xccc4e14d4597ce 0x2c463458b109387 0x2d0e36184d31685 0x2d0c19188e90f6d) (w 0x30b42d947b78d32 0x12fc50e4db9902a 0x36e65cc8db8943b 0x1ea6e5c69f1c05)) (q (w 0x126c51080e510fa 0x9ba6fbca3b0582 0x90c1f88bcd134e 0x3946fb807b0f96) (w 0x4c69c8a211476 0x269e03082c10936 0x33dc0e18cb5083d 0x18e426883a10b8e))) (q (q (w 0x8fc5264a3b88ca 0x133c2868b68949b 0x13c02487ab0e6a 0x292429a898d102e) (w 0x117c019830d045e 0xa6424986570986 0x14d61f583d48a1b 0x35c25b4c4d312bd)) (q (w 0x20041f94205840a 0xbe412a4df78a3a 0x3b0a12ac6c50aa6 0x21c444f8ee9046e) (w 0x229644088a515ee 0x380e62b8ee504d9 0x2e6a704c0cf0121 0x343c72988250ece))))) (q (q (q (q (w 0x2e6e2df8e3716b2 0x22ec53d8a031899 0xa4415d8b9a94f7 0x267a5cdc6310cba) (w 0x267e0198e531f9a 0x8161d882050755 0x267c70a8c8515ed 0x2bde7e68b011a1e)) (q (w 0x197432888ad115e 0x2e6c3f685490efa 0x18cc5e885c10b7e 0x3704733477d8c6a) (w 0x38dc48f8a7b0066 0x152415d866b16b2 0x313c0678df504da 0x1974318877d0972))) (q (q (w 0x2f4431986350ca2 0x2142318c5bf1a1e 0x17744428877198a 0x399c40e8b550e1e) (w 0x16e444f466b8d4a 0x372472e88a48b73 0x29ec33585b90986 0xab45ac8e371b92)) (q (w 0xcc68782910576 0x16e67818dad0987 0x21ec11b8eb709b9 0x22ec42a88411c16) (w 0x13766e488c31112 0x2bda335c5dd1415 0x13743bec8af1b92 0x367413680571816)))) (q (q (q (w 0x39cc3f685b9064e 0x170428b8f030986 0x16fc68785c317a2 0x138c70a44c38c62) (w 0x1df22dcc8111286 0x22b4261823d0b7e 0x88438644c38b7e 0x2214428883d1126)) (q (w 0x209c2ee8ab48efb 0x3c943be8e53110b 0x2d6437987191f6e 0x22264578d0f1b92) (w 0x8f41568e731b59 0x18c45e885bf1112 0x19ac42648898986 0x1a9430b88a910e6))) (q (q (w 0x209441187db1026 0x12e458084dd1c2a 0x3edc7928549091a 0x190411e82731b92) (w 0x3ee415d8327056e 0x130c03188af1112 0x343c5e885c10c62 0x1a9463e42b78b7e)) (q (w 0x2c0463d8817104a 0x9b46e480431f9a 0x3ee415d8d6b0066 0x31642df8d0f17a2) (w 0x130e15b823f0b82 0x52c5528dc50e71 0x8fc34f8517039a 0x18c64cf88ae89bb)))))) (q (q (q (q (q (w 0x2f4417a80c5188a 0x3164456823f1a1e 0x170415b85bf0d3e 0x10141ea466b8682) (w 0x18c2444c5170a92 0x2c4448de500c6 0x16ac1c180f1014e 0xd04095866b0396)) (q (w 0x13744568d0f17a2 0x130c2e085bf18b2 0x29e15b823f149e 0xe0e7e684950d01) (w 0x29c51180c5188a 0x2c0411f8bd1149e 0x3c142df869f18b2 0x29e26185c1056e))) (q (q (w 0xe0a318c7910d49 0x24443d443839602 0x16fc05386330706 0x316426184dd1e0a) (w 0x145c15b869f0b82 0xe0e2c289d6814f 0x130e439834f111d 0x39cc13680571815)) (q (w 0x3c1405382ad13b2 0x170415b823f18b2 0x17d42de405797a2 0x29e34d81cf0052) (w 0x29c1bd8f310ab9 0x302c0058f0507a2 0x315c62d8c11007a 0x17041568e730fda)))) (q (q (q (w 0x19643218f030b86 0x29e28b80570d36 0x1ba452085d30c0d 0x1a1435280f11032) (w 0xf46f5807b1532 0x291417c80331f9a 0x3a2433d8fb71e4a 0x36741608d631ce6)) (q (w 0x17042df8f0500ba 0x190c78185c317a2 0x145c02b869b0cb2 0x2b6400541cf814e) (w 0xdfc6ba42b79222 0x315c15b849c89bb 0x15c34d86590cf6 0x22322aec517039e))) (q (q (w 0x228c44088370e6e 0x52c096466b8066 0x22b43428bf88d03 0xadc0198fcd1e4a) (w 0x17dc2d3818d0d02 0x145c34d85bf0ba6 0x1ea63b38e20831b 0x1a143528889902e)) (q (w 0xadc0198fcd115a 0x1ea440b8d5a914b 0x353c17c8deb0d0a 0xaec452814b00a6) (w 0x2f442df855d0522 0x1a6c32c86431e06 0x14e053851700ae 0x1b8c2de80f51ab1))))) (q (q (q (q (w 0x16fc0c688a50dca 0x1a6c3218121199e 0xa4415d85c10a2e 0x19640298e730cde) (w 0x29c28b8f0300ae 0xa41bc82ee80a7 0x1a6c2fb85f50b4e 0x31ec40b8a32831b)) (q (w 0x22b417480d30086 0xcc26a8fcd0b7a 0x44401482b7089a 0x33441bc83771e0e) (w 0x3c0c5e88ac10dc6 0x29c28b869b0cb2 0x31640c6843f039e 0x15c02985bf0b82))) (q (q (w 0xf341e884568abb 0xadc26a8e330016 0xddc36f8f070052 0x2f442df8cd106f2) (w 0x1a6c32c86431e06 0x31640c680a70a2e 0x170402b805308b6 0x156c44740a78aba)) (q (w 0x22a424a8839109a 0xadc1368fcd0522 0x29c5118aa50aee 0x196478185c30b7e) (w 0x10fc0e785170d36 0x15c2e08c59031a 0x2f1c447405380a6 0x22b44548883109a)))) (q (q (q (w 0x127429d40a790e6 0x21ba0e7c0a7031b 0x26fc41a8849053a 0x13561a1873686ef) (w 0x8fc11e81cf00ad 0x301a0e7c5bf00a6 0x3246cf80910cda 0x17434d86590556)) (q (w 0x29a064c2c117a2 0x32460b823f047a 0x16fc0e782c10026 0x14c121823d00ae) (w 0xaec3778dce8193 0x123462780cb014e 0x16fc064806307de 0x190402b85c317a2))) (q (q (w 0x90c005823f047a 0xa2064c0530482 0x73e2fb85f50db6 0x153c0618ddf1aaa) (w 0x21c04582731e72 0x2b5438c8597011e 0xafc79381511bf6 0x170c5e885170192)) (q (w 0x8fc11e80570cb2 0x72467a405380a6 0x32c0968c230126 0x11940058c4f018a) (w 0x247c43e848f0c82 0x126c33a85450a86 0x2f4428b805f1972 0xb9441040578cb2)))))))) (q (q (q (q (q (q (q (w 0x24542de87270016 0x17d4371844d08a2 0x1a6c32c85171b62 0x202a047c5bf014e) (w 0x32644188611faa 0x1ab402184b9091d 0x1dd43ad881d04b2 0x192473783070ee2)) (q (w 0x19d4148854310c2 0x3242488ad114c2 0x22b453a86590d0a 0x137c22685bd036a) (w 0xdbc01485f50dc6 0x15c047836519d2 0x16fc28b834119a2 0x1964009869b00a6))) (q (q (w 0x23e32481e280af 0x174c45681c990c2 0x3c9402b82438dca 0x1a6c32c80530b7e) (w 0xaae2e6888e80af 0x1aaa2a2cc6b00ed 0xe0a2aec6851bda 0x21347ea888f1dee)) (q (w 0x16fc45688a910c2 0x15c377838380a6 0x15de33382aa80af 0x36ba355c0530b7e) (w 0x19bc54046ad8152 0x8c1be86e50dd2 0x1bbc49d437d8cb2 0x14c2df82aa8e6f)))) (q (q (q (w 0x26a3bac0570e6e 0x2f443ba805f056a 0x26e02b87370026 0x150c33d82b50555) (w 0x1cdc32c80530136 0x361a04dc5bf00ae 0x1a6c6aa86e5083a 0x169420287268557)) (q (w 0x2ce433682ab0bea 0x2dd4124800b07de 0x170c28b8dcb0c86 0x15c34d865900a6) (w 0x2a0469842498136 0x15dc32c866d0ce6 0x1a6c2fb85f51b0e 0x11341ba8d5c8557))) (q (q (w 0x1b9461c80751c3e 0x19b4339837d0dc6 0x119400582ab0d56 0x126c124864108ce) (w 0x14c2df85170136 0x15e02b869b0cb2 0x88404dca9b0c21 0x21344478aab0493)) (q (w 0xaae4568f250066 0xdf62df80570e6e 0x33a41b582270679 0x127415a82ab0dde) (w 0x19642e185c10b7e 0xcf61be80570d36 0x10fc6a68b4917ad 0xdf6377865917aa))))) (q (q (q (q (w 0x11342348d550c85 0x2d240148bd715e6 0x3a6a2a1c69b19d2 0x33a437186e70bea) (w 0x15de34d86ef0cb2 0xa403d800515e5 0xebc066836f148a 0xb1c2bb82271b9e)) (q (w 0x19643778ce90216 0x1ee053849d0d36 0xdf2286c6850a19 0xdf63778ce9044e) (w 0x16fc28b807b0556 0x19642e18bd10b82 0x1ee19e80570d36 0x3b140aa83c71671))) (q (q (w 0xa46d886ac82ab 0xaae00280091cf6 0xdf634d865906f9 0x218444d850d1099) (w 0x223c45688a910e6 0x17042df837d0a1b 0xcf402b80530b86 0x20645208b9486fb)) (q (w 0x150c1c982428b4b 0x33a45308577044e 0x145c2bd850d0dde 0x1a6c32c80530b86) (w 0x1ec19e85bf00ae 0x22242ae422786fa 0xa443778c351bde 0xdf4113867b0cea)))) (q (q (q (w 0x15c7e6833d00f6 0x15e02985bf0cb2 0x17741a78f49108d 0x89e64d885880f7) (w 0x3d2a121cf5d1185 0x250c6e1433d9b92 0x21921becad71022 0xe4e78e837d1952)) (q (w 0x211c43b85dd181d 0xcf46e4839310b2 0x8bc14a84c48727 0x2174424886f098b) (w 0xcf41c98b551126 0xcf66e48d0f19b2 0x177403d8a1d10dd 0x89c3248d0f1c8a))) (q (q (w 0x14c792833d0486 0x315203dc5bf00ae 0x226448288191482 0xcf4113824300f6) (w 0x15c68780531e4a 0x3f6406e407b8b7e 0x376687886b10ae 0x13ec1888b410209)) (q (w 0x1b2c4a187c510ee 0x206c2ee85e50bc6 0x12fc3528bf91022 0x28a2082cf250c92) (w 0x4145b0824389c6 0x3c946e48d0f01ba 0x3adc1214105859a 0x343c08288c31176)))))) (q (q (q (q (q (w 0x2d42df8f251b92 0x1ec1c2805700a6 0x192442d410597a2 0x16e47d98aab06a2) (w 0x14c082888b11aa 0x15c6e485bf1a1e 0x37606e88c2820b 0x3745808adb0da1)) (q (w 0x37246878053172e 0x16fc082807b070a 0x31cc71c407b80ae 0x1924435886516c2) (w 0x343c029807b0c2e 0x16fc79281051b92 0x3adc262407b80ae 0x21a445d887b10aa))) (q (q (w 0x343c029807b1186 0x41402b8dc90b7e 0x37602b88ae80f7 0x353405f8201074d) (w 0x1a7c158835f1cda 0x36cc69288ac817f 0x181c40f8c76820b 0x170c05f81048403)) (q (w 0x15c03d80dd00a6 0xe0c2df85c117a2 0x1b344438ddc80af 0x223c1a7837c80f7) (w 0x2fe6d1886110e6 0x16fc68788ad115e 0x2b541628fe100a6 0x2c0a3854f08ea)))) (q (q (q (w 0x18cc28b846708ca 0x3fda06ec0570b2e 0x30ec4188105897e 0x205c40d87670f8a) (w 0xd040af888f120a 0x7342fa8a71025a 0x33cc44742438556 0x21cc4418f5f1d9a)) (q (w 0x1d9c38781ad02be 0x8c40b881d0452 0xcdc6f680b31282 0x4432086490486) (w 0x22b443086851b46 0x2b5414882c501ba 0x11d423e84791fc2 0x3ce400581470a9e))) (q (q (w 0x145c319846708ca 0x14c2e18bd10b7e 0x193a059c0570b2e 0x223c44180dd8686) (w 0x37b44398fd51072 0x2fc63741ad915a 0x293c32c8d0f115a 0x247c1f781ad11ce)) (q (w 0x16fc02980b317a2 0x22bc56d8e14817f 0xe6c4568aa50c92 0x6cc6878b010746) (w 0x218418e867d1dc6 0x247c2a480bf058a 0x165c0298bd10b7e 0x368c02b80110166))))) (q (q (q (q (w 0x6b63248860817f 0x12fc121c7911556 0x2fc24880530557 0xb1418e88ad1602) (w 0x223a188c5bf00ae 0x21847ea88390d5e 0x1244188833d915a 0x2fe02985bf017e)) (q (w 0x124402985bf0679 0xc4602b80bf1fc2 0x199c4568b010555 0x2fc7f084910622) (w 0x15c2cb80530b7e 0x394c1a08316817f 0x29ac40889431c2a 0x22b425c88af0c92))) (q (q (w 0x343c58086f310c2 0x196432e84890cfa 0xb2431a862f0ca2 0x2fc79c849b00be) (w 0x165c0298bd10b7e 0x293a059c0b300ae 0x400445740bf91ce 0x22b435288111286)) (q (w 0xb1418e8d0f1602 0x1e42155cfcd0066 0x22b2188cfcd1636 0x3f3401983110d4a) (w 0xcf661886108623 0x13942708583099e 0x29044478b1b1152 0x1a9440b88190f56)))) (q (q (q (w 0x383c0198311115a 0xaae44d82ab1f9a 0xaac188c6851159 0x2f4405a80570166) (w 0x13bc7bd40578b7e 0xaae34d80270046 0x20ca1bec4bb09f1 0xe0e41a882d02ca)) (q (w 0x32d21c9c0571969 0xa942ad439b97a2 0x1d600280748747 0x1da002c005015d) (w 0x1c0574077800e 0x1e00380b0815f 0x2a01ec03d0015 0xdc0054035806a))) (q (q (w 0xee01d800a806f 0x2a02ac0550015 0x2ac00540ad815a 0x2e02d800a8157) (w 0x2ea202dc5ef13f5 0x90443f40b1848a 0x1316120868088cf 0x3e9a126c0ad0499)) (q (w 0x1a1c6ed44cf8462 0x143632b88f089f3 0x1d8a2a1c50b0bd1 0x243bd455b8cae) (w 0x16e62f78df68abb 0x32c22e0c03313cd 0x141474945c39ace 0x17963248f3a8bc7))))))) (q (q (q (q (q (q (w 0x300a2f4c0ef1215 0x192c4e04673853e 0x19f62818a8e8c97 0x3202340c6551409) (w 0x19244c646ab8d92 0x1abe32687568d5b 0x21b2365c6c91515 0x3eec321475797a6)) (q (w 0x15a62b481850ec7 0x1dd6375869517dd 0x78c30386131c91 0x39ba3bdc5d709c6) (w 0x134c35047a9974a 0x18dc4b280630912 0x2f444b2480b8c72 0x5ce3a281729043))) (q (q (w 0x1d1657a814b1f75 0x1f72419cd6704e1 0x143434087690c4a 0xa7c117834f02d2) (w 0x18ac2ab827c8c4b 0x126c33d45578cae 0x159e15d85668fbb 0x215e5a18fcb1891)) (q (w 0x216e40d87c51fed 0x315c435c5190015 0x1892436cfe91d52 0x282a312c5dd0b0a) (w 0x161443bc50d0c56 0x21f62c8871490f7 0x2a43fc49b1931 0x3c403a488995ba)))) (q (q (q (w 0x226614389311117 0x3e04321851f0015 0x3412452c23d0cb6 0x230e143893101e2) (w 0x8f432d81851131 0x8f44614899855a 0xe9408748c3855a 0x25c69c8a2100e6)) (q (w 0x2c840308bcf0026 0xab411e8bf70936 0x23565fb89a6812f 0x23c660d836b16e1) (w 0x2ba236c52b08d9 0x12295ce2d01d6 0x1c92075c52b01d6 0xbb410481231f3a))) (q (q (w 0xd7c4b3828701d6 0xc5411f839d054e 0x1c9611e8e788a57 0x242e75e83e5114d) (w 0x1ee2488cc790d51 0x39dc73480291b42 0x2fa47dd8c5d039a 0x14741228dcb0d3e)) (q (w 0x1ea63d48a2e9277 0x36424a0c5951309 0x205c42687cf0b16 0x229c430800304ba) (w 0xe6e98883115a 0x285a4c6c1690c59 0xf0c59c499f965e 0x20bc14e8858937f))))) (q (q (q (q (w 0x36409849c19d72 0xdc6b98c5e81b3 0x4c64878807163a 0x195c39a88171209) (w 0x27ee3228c82921f 0x23e2109c2131bf1 0x32a2502c8ab1d4a 0x217443288591e3a)) (q (w 0x288606682ec90b3 0x2162511c0c101d5 0x219442286c90b0a 0x28be34e82f690b3) (w 0x28ce4238ebb10dd 0x12142a88ead10d5 0xe840a984d312be 0x359c1f78550890b))) (q (q (w 0x54c24282710c7e 0x121626983a112be 0x2f2c61386710d8d 0x122424683f11cfa) (w 0x19bc1354a458e8a 0x18dc36381531da6 0x39f45e5801f1ace 0x291403183f107de)) (q (w 0x21ae28d886a94e3 0x21ac2a8826911a1 0x1d145228a71090e 0x15241f7883291a3) (w 0x257c0318333091a 0x1212468c74511a2 0x2344242c3a10662 0x18fc7ef8d6691a3)))) (q (q (q (w 0x8dc0b48680948b 0x6c611e81b094e3 0x18440eb81f70445 0x291413941f78c0e) (w 0xfbc6b34a4584de 0x54c5d6848b04da 0x1a746884a7b948a 0x2a2e5b18cf09503)) (q (w 0x2a3e195820504d5 0x243254cc641090d 0x105a344c6890bae 0x1644310491b9236) (w 0x2b4622685bc8c43 0x122a452c8a51c69 0x2b5e43585398a72 0x2b6e45485d51155))) (q (q (w 0x2f7a56ec4990745 0x2bce160849b1a72 0x4c57982490b81 0x20ec2d28caa95eb) (w 0x16961108af50cca 0x132c499c4e51265 0x1e643e288351682 0x223440b881b15e6)) (q (w 0x2244282864b1956 0x12fc00985550b4a 0x12f42218ade8b4b 0x2cec27981370982) (w 0x3d8c420896f17da 0x1d243cc87c50e1e 0x1fcc3fc87fb15e6 0x225c3258b951146)))))) (q (q (q (q (q (w 0x189c2d288b51f2a 0x3fdc41641378026 0x212c40d8af30f8a 0x12fc2828c9f1956) (w 0x4dc42a884f1092 0x17642ed80130c4e 0x2b6c2c885950af6 0x26e04d8a36826f)) (q (w 0x110e45a867f10d1 0x13066e982210136 0x225c42e850517e5 0x225a260c4c11122) (w 0x12fc22144f3897e 0x4dc42684c109e6 0x16442ca857b0c4e 0x924655413795b6))) (q (q (w 0x22fc4598853112a 0x16442ca857b026e 0x175c457413795b6 0xed449983fc8887) (w 0x1f142058b471682 0x28dc40b881b0f32 0x15ec260c00f097e 0x164424c8f6d0aaa)) (q (w 0x20ba279c5d90bb6 0x226c65c8b6b0a76 0x12fc32588cd0272 0x11cc2728b068b4b) (w 0x1eac3e284f709fe 0x2cc440b881b0926 0x32e401985c1113a 0xe1425f85a51076)))) (q (q (q (w 0x13cc2ec85db08e7 0x110c56d85910c4e 0x141445344f3826e 0x13ce56d859109e6) (w 0x20b40fb849901fd 0x29043e28cb907c6 0x206c42588cd11e6 0x32ac64f84bf1032)) (q (w 0x110c279884f0a0a 0x16442ca857b0c4e 0x3fe09b838515b6 0x4de18283e30f29) (w 0x2da07fc0ff1159 0x7de25f8a6b09c6 0x30ca07fc0ff1155 0x8f43aa8a8f06d2))) (q (q (w 0x12744bc8bdc86d3 0x1992221c6eb0d2a 0x201441784f38442 0x2aa460645a5911e) (w 0x212441688451fee 0xcd425c8f1f0b4a 0x27942218fbb114a 0xd0426f857b0b32)) (q (w 0x1dd41ba888306d6 0x291c74a802908a2 0x29b432c86eb0d2a 0x110e07f85d30a52) (w 0x110c56d8591114d 0x110c2ca8ada8887 0x229c325889a8887 0x16542c8884d16a6))))) (q (q (q (q (w 0x1bac2218b2115b6 0x223a221c8af01fe 0x1f2c65c88610cfe 0x4da2d2c8a7109a) (w 0x1d845a384cb0606 0x17f43e987d50f3a 0x309209bc4990c9a 0xaec1d0830383d2)) (q (w 0x21846528a5314ae 0x223c4818883026e 0x169441c8bbf053a 0x229c439864b1136) (w 0x1a54455884d16a6 0xc0a09bc0130dd6 0x4da181c3a1189e 0x164427780270876))) (q (q (w 0x137c22185550b2a 0x1bac34a8a4714da 0x22bc2e987750cb2 0x24a07fc57b01fe) (w 0x24e24d8f7300aa 0x32947da8f670605 0xdb415f87191fce 0xdb632c86eb0d2a)) (q (w 0x108a07fc0ff15b5 0x175c4554443851a 0x14ca07fc0ff0b4b 0x14ce3e6894b124a) (w 0x13e22ebc2bb182d 0x19d20fdccc503f6 0x24e44fb464b8dd6 0x3fdc41f46658816)))) (q (q (q (w 0x14144664755912a 0x189c45684bf1156 0x176409b47618272 0x1dd445584df1aca) (w 0x174c53686951886 0x26d456d865b0aaa 0x1d8445781378de2 0x24fc3b047958b4a)) (q (w 0x2b6c32d80ff0f2a 0x374c26088b48ec3 0x4dc24c85db0bb2 0x1d8445b88b30cce) (w 0x15542d280ff04a2 0x2182260c9b515b6 0x2c7cf47618bae 0x1e5631f85210a3e))) (q (q (w 0x3fc2608761115d 0x2102260c84d0b4a 0x176c2ec850508e6 0x20ec4168667026e) (w 0x189c2608843107e 0x1f7209bc5a501fe 0x305c4574473858e 0x29b2260c0ff0b4a)) (q (w 0x374445685d988a2 0x66c09789b104ba 0x1e5c3cf88130e9a 0x21842c7800f0816) (w 0x57c58683f7109a 0x220c32d85150ae2 0x24dc24885d3087e 0x66e15d82910dde))))))))) (q (q (q (q (q (q (q (q (w 0x176e2a7811d1671 0x196c239819b1071 0x169409b84c1115e 0x3fc56d865b08e6) (w 0x66e28a8bc2826f 0x169409b8c41115d 0x3c4c60b413795b6 0x4dc457865b0dde)) (q (w 0x4de56d85a501fe 0x18fc14381e51825 0x25040bf82b31376 0x1f720f2c65b1766) (w 0x57c33244c1856a 0x1694457466587ee 0x15bc33285708b4b 0x10c4e846658b1e))) (q (q (w 0x1f140418b471fee 0x40c24c87310f3a 0x20e152800f0b1e 0x18f404187f91729) (w 0x174c00782a50cca 0x126456d865b01fe 0x130400881e5109a 0x174c07f8adb0cb6)) (q (w 0xa042288572854b 0xdec07a86770052 0x196c53687750dd6 0x199609b888e86f7) (w 0x130433282a51071 0x4dc07f8adb0cb6 0x163c04d88ac854b 0x3f34019884d0442)))) (q (q (q (w 0x21c4f5409b9156 0x5fc0f2849d0c7e 0x199632d8c971282 0x199404dc09b111d) (w 0x3fc56d8137054a 0x3fc2e9837b0ba6 0x1d4a152c5a515b6 0x9dc3088acd07c6)) (q (w 0x1d9c520870f139e 0x1f043e187c90f9e 0x1624117810309fa 0x20e44398861111e) (w 0x9de24888ab114e 0x1cc6453864d10c1 0x278c447427784ee 0x1d4e3e2874d9072))) (q (q (w 0x57c0c481a104ed 0x15cc5868521007e 0x10ec2288f5b0242 0x19dc2778291004e) (w 0x1bac26f834101ea 0x29b434a864b0eea 0x2fdc41c40f58cb6 0x1f145ca8ff7109a)) (q (w 0x28dc40c881b1482 0x22ac4568fd5111e 0x3d430c8e0f04ef 0x3fc56d85a5054a) (w 0x229a21dc1370ba6 0x299453383d7147e 0x1f7458d809b1136 0x22ac32d86270582))))) (q (q (q (q (w 0x229a04dcfd5115a 0x226c5328a671726 0x1ab413b812f1636 0xc343248293045e) (w 0x3f5445688ab0c4e 0x58c4264277911e 0x29046558b95114e 0x3fdc3df87c31026)) (q (w 0x218404d80111072 0x22b47ea888f04ee 0xa9407a843b10e6 0x174c07f8adb0b4a) (w 0x299c453409b826e 0x1dd207ac8ad1136 0x3fe32d8a6d120e 0x9c01184ef1a05))) (q (q (w 0x20c3c342778d3a 0x3eec0c28b24854b 0x43221dc63d08ca 0xea41d880e7072e) (w 0xe5e37882bb0656 0xbba1d4c2bf15a9 0x83c2b845739cd2 0x83e1778fd10e72)) (q (w 0x107a2d2cacb0ae5 0x1d862da85bb089e 0xadc0e688e31845 0x3b40024797847e) (w 0x8f444c81308f3b 0x32d42d24131855a 0x2b647dd81cd0ec2 0x197434f8dcb048a)))) (q (q (q (w 0x1e7e02a84888b4b 0x2dea3e5c06114f5 0x23646a347d38b22 0x1194244848700be) (w 0x20161f780be8fab 0x190a417cf75102d 0x32aa41fc69f11ce 0xd4245482f905e)) (q (w 0x27d417a8cb50a4a 0x9140e28ad90ae6 0x1a5c26983a10646 0x215645e88609087) (w 0x1ff42a58d610b75 0x1ff628b8b5d0b7e 0x29c2434ce430b65 0x2124437889316aa))) (q (q (w 0x30cc0118d7090df 0x225e1958a8f04d6 0x3802261c4c30d9d 0x33400f48a39b26) (w 0x192445641eb83d6 0x14943b048b390c2 0x15424548b58012 0x39047178288916f)) (q (w 0x23a436148bd8cc6 0xfd245fc69f0d7e 0x2496244848b1cb6 0x215a1bec4e506f9) (w 0x359c32148578d2e 0x24e656c800a9267 0x20b21dcc3b90775 0x9444e08847052e)))))) (q (q (q (q (q (w 0x211e1628ad48777 0xb4a29cc63d0a71 0x26ee0da812314a2 0x1b942f985f51f89) (w 0xfbc23a88a28be7 0x241e7ad8906939f 0x21b24e8c503114d 0x29dc7ee49f58b2e)) (q (w 0x2f34528c9590916 0x344a52bc2c900c2 0x200454349bf937e 0x190c1e684010896) (w 0x14746bf85788897 0x1a5c01f860e8af3 0x14742df854b16ba 0x183e34b87fd0cb6))) (q (q (w 0x78a532cac301d5 0x1bac0ed4a678b1e 0xab461f899083b7 0x1bc44bc4a718cba) (w 0x4c24d8af3134e 0x198411e8ce0950f 0x8f41958db49587 0x2b7e1228d4095b7)) (q (w 0x1b023dac7b51985 0x18bc31a8bf5062e 0x2f2c41943178636 0x121424683f107de) (w 0x2bd631e8ff89067 0x2d6a57bc2451f91 0x202468385b5003a 0x15bc34d864315e2)))) (q (q (q (w 0x147432d85ef0ae2 0x15bc2ec80fe9013 0x32ac45340ff8cb6 0xafc11f8d290bb3) (w 0x292467988611106 0x1efc3e488130e1e 0x12fc7fb84bf0b2a 0x17bc28e80ff0622)) (q (w 0x310444788390b2a 0x17bc28e894110e6 0x14742f780ff115a 0x1a1407a43118b2a) (w 0x2c6c7078fcd115a 0x4bc5af898681eb 0xc3440b86ad0f56 0x1a145558293045e))) (q (q (w 0x223c439889b10c2 0x1a6c55f8f010066 0x3f341648b1b01ea 0x25041888bf701fe) (w 0x165428e85ef1882 0x153c1e1891881eb 0x3fc07a88ac8623 0x3d62ca85ef0a3a)) (q (w 0x5f422586411011 0x15c40bc856f0d36 0x165428e865b0bde 0x3d0c2da40f581ea) (w 0x15cc39c417d9562 0x3042225c023004a 0x18cc31e81311fae 0x4c615686410c72))))) (q (q (q (q (w 0x130248ccb2710c9 0x53c1d049418cba 0x240648089f6960f 0xc4437983f30b9d) (w 0x22c6ef84351a3e 0x54449a863b047e 0x3e2c0b18a3f0336 0x164432d89a30a2a)) (q (w 0x13da0cdc2c11976 0x7a46e743118f7e 0x18ec7f943b18762 0xcac5478dcf0762) (w 0xfce18a8c8c8763 0x21c444084e315c1 0x16f42268cb290e3 0x24d60778bd69103))) (q (q (w 0x222e145888b050d 0x1a7c62e842b1169 0x24ae09c892a93ef 0x22e2547c65d10e5) (w 0xfe258ec6070b06 0xd642ab835700d6 0x18ac41c829d0d02 0x1f6c2af87210aca)) (q (w 0x5a436688250ece 0x2eda2abc5dd06af 0x18944314a019402 0x18964588891109e) (w 0x155a43bc29910ed 0x28022abc1911e4a 0x27444544a018682 0x1afa593c65b13a3)))) (q (q (q (w 0x2822597c62f1b12 0x2c045938b2f0972 0x20a43e286f10cb2 0xcb42e586c0964f) (w 0x18bc598c4d10742 0x1bc444d8b2f965e 0x1bee37d889e9693 0x196c5a48da70a62)) (q (w 0x194467d86d7164e 0x2c9e32c8b01115e 0xd041a883171105 0x1bc45478659115e) (w 0x2ccc2cb80d8862f 0x196c6e08b269667 0x2c9e18b8659115e 0x1bc459785310acd))) (q (q (w 0x1bc40198b2f0e62 0x29044d986068acf 0x2cbc04d86d7104e 0x159c5938e0f0a62) (w 0x196c32886f1062e 0xc5e32c8b01115e 0x1bd22b3c30b1f11 0x2e1c45446f58a1a)) (q (w 0x196c73588271482 0x194432c8b01115e 0x20e218bc3170cba 0x12ec397465d9fee) (w 0xc5a397cb011136 0xc5e32c88af0d16 0x220c593c03f10c1 0x2a3c18b822f046e))))))) (q (q (q (q (q (q (w 0x1845ed8baa862f 0x18d43198959038e 0x256624d883c838f 0x26062ee89811681) (w 0x22a46878b010ca2 0xc5c41c8fd50cb6 0x28b2597c659115e 0x343c58086511046)) (q (w 0x1964457865b1152 0x160c0474651862e 0xb1c5b581c710c2 0x22a4597807d0bba) (w 0xc5c45788ad0cb6 0x194440985c10cb2 0x196418b8d0f115a 0x204c0198a6a811f))) (q (q (w 0x22bc54787791046 0x23c4478fd51602 0xc5c45686591a1e 0x2f3c0308a50838f) (w 0x18cc03e81c716d6 0x204c52488610c6a 0x22bc54787791046 0x23c4478fd51602)) (q (w 0xc5c45686591a1e 0x295c4d3408f965e 0xc5e2f08ef0838f 0xa2c144815f1401) (w 0xdcc77e45e18ca6 0x20ca31ac2450052 0xfa2328cd4f00c6 0x152424643e9884a)))) (q (q (q (w 0x112422c46518ca2 0x7c00584390e4e 0x21ac2a881530296 0x1d14242848d00c6) (w 0x39f41f884398066 0x17c06944498066 0x1d14031865088b3 0xcb2328c95f0066)) (q (w 0x24f4360865989a2 0x196e34a80330dda 0xcc24286510d8d 0x257c19986508d8f) (w 0x10e4199c033090a 0x3eec0a5854e8873 0x1232328c0330c7a 0x12b45b6486b989e))) (q (q (w 0x35f46db493d8eca 0xaa6154886c9403 0x291221ec43d0815 0x231415f8a3f0906) (w 0x5e46d2486d82a2 0x28b62c7884c82f3 0x16f251fc5871151 0x6457c8b5b0c76)) (q (w 0x26c2b88821149a 0x3eec28a808f0ba6 0x15c601982bb18ae 0x256c4368e251e4d) (w 0x20860478f390022 0x3daa528c7c119a5 0x22cc43682bf13ea 0xcc0478a2d1e72))))) (q (q (q (q (w 0x5e60bc8fba94d7 0x198c21d46338c66 0x29ae53583548877 0x2122547c589114d) (w 0x2de41c14b2f8b1e 0x223a1c1c8830692 0x22aa5a4c08f1c8e 0x1fac10f82190e3a)) (q (w 0x1fae30988610686 0x21ca509ca1309f9 0x129c3d847eb8fd6 0x1dfc3b788ab05aa) (w 0x186430b86150f02 0x87c38e42d58c36 0x271c1c481f31d56 0x7ce17d834305aa))) (q (q (w 0x104c2088c311425 0x7cc43c88310206 0x124443082fb0fd6 0xe8423f8f0c83e7) (w 0xb5601986bf043f 0x13bc0148df11a61 0x24f413c44a7811e 0x18540f988730686)) (q (w 0x218417d861b0c26 0x190c1278b2502be 0x291c30085150c66 0x129c05a802301aa) (w 0x220c09082d512be 0x2714625809b0522 0x1bac32580510cee 0xcc79c857b0d2a)))) (q (q (q (w 0x28b45a4808f1c8e 0x1b2a0f9ca6b151e 0x93e58088af0c2a 0x271412786991895) (w 0x28b472381f31e72 0xcc535808f151e 0x12444f18b6a85ab 0x152a300cb010066)) (q (w 0x145431985bf128e 0x184c30a8e6b1ca2 0x1a640478e470066 0x1f143008b488f63) (w 0x22bc58087b11052 0x29ac5478a2d03e6 0x3eec41f46018af6 0x16fc2a58c5d07de))) (q (q (w 0x152a418c0330a2e 0x6fa43cc03311ca 0x77439c41bf9bfe 0x1b141d081bf031e) (w 0x1a641f885411a92 0x154a0c7c5150c7e 0x21e40c78487160e 0x63e34c8cd70066)) (q (w 0x63c4af86b716cd 0x63e34c803319ae 0x167c0ba81b50895 0x1ae422d8b1d08ae) (w 0x13642a7854d07e2 0x119431981470806 0x63c31e86411f76 0x208c41387e51482)))))) (q (q (q (q (q (w 0x185c30a86010f62 0x391c4578f390022 0x1a6458084ed05aa 0x26c0f98033145a) (w 0x15ec547808f1062 0x2ff20baca6b081e 0x172c35c8aad0156 0x63e122869912be)) (q (w 0x10c12a82a116d5 0x1b146a483f1091a 0x1d8c28c818f043e 0x1d6c43081771f76) (w 0x9147f088251aee 0x5d4366817b0566 0x1a6458088310136 0x4420786130c2a))) (q (q (w 0x7cc4578b491e72 0x23c5478a2d1c8e 0xb540198a6b0af6 0x14544e7862082eb) (w 0x3f84248858308f6 0x1b2c019808f1e72 0x2c045bf88290f8a 0x2d2479c86130c2a)) (q (w 0x28b472381f3115e 0xcc535808f151e 0x11ea0c7c1751106 0x19c412785831522) (w 0x1643e284890922 0xfbc366801f1052 0x2c040a7814707e2 0x1ac42a6854b0136)))) (q (q (q (w 0x63c31b86390d2e 0x2d2479c86130c2a 0x28b472381f3115e 0x29ac2bd808f151e) (w 0x63e0ba82d50066 0x14544f782071efd 0x160c159847b03bb 0x1f145808011049e)) (q (w 0x16fc04d8a3d1052 0x3ce43098b49031e 0x220c5478a2d1c8e 0x23c0f988af02ea) (w 0x63e0198a6b0af6 0x63c2488fe10d95 0x7cc45781751602 0x391c0198f390c2a))) (q (q (w 0x29ac0478a8f145a 0x1b1c3388e0282eb 0x1a545e589651016 0xfbc31b863b0d2e) (w 0x10e401f844907e2 0xcc0ba84850666 0x2a3c535857b081e 0x1214199844882eb)) (q (w 0x9a4246418f8066 0xcc19383f10a9e 0xfbc7dd893283e7 0xcc2a6854b0296) (w 0x11944918fba840f 0x93e0af8b24843f 0x87a12ac43b1c51 0x2c04514421f8a2a))))) (q (q (q (q (w 0x7ac36186eb115e 0xe8404d821f091a 0x3cf42a785c90b7e 0x5d430986150a96) (w 0x7ae28a8033011e 0x87e4578b010ead 0x63c30a8d0d03b6 0xcc1f88f8f0032)) (q (w 0xb563f5888e83b7 0xcce53c8ab50ed1 0x129c17c80d505a9 0x87c37586c30242) (w 0x76c2df88830c2a 0x190c592815f024a 0x3e3c05a808f128e 0x7ac1f7825507e2))) (q (q (w 0x103c0c780330a2a 0x35437889ae81ab 0x7ac1f885151f1e 0x53c16540d58066) (w 0x19d433d854d0de2 0x134c1d0847f12be 0x103c0c7808f01aa 0x14540f583ef04aa)) (q (w 0x946e840d58066 0x52401d89270126 0xfbc28a83a10d6e 0x4c24d867508e6) (w 0x3e3a01dc0331e72 0x35424d803b1c4e 0x9541f8808f0c86 0xcc28a81eb07de)))) (q (q (q (w 0x1a0471e88828077 0x20ac72f87390e1e 0x153404d84c30d72 0x1ff445786f10522) (w 0x19d433d815f023a 0x18cc0c181230c96 0x19047dd847515ea 0x7ac1f782550076)) (q (w 0x184c30a8515031e 0x23c20780330c36 0xcc2328c2c8077 0x89c32688908127) (w 0x1854275868117ce 0x3d7c51940d58c36 0x290406a803f16b2 0x2094413875b0ece))) (q (q (w 0x48c2dd809b1ca2 0x1b1417c8af502be 0x103c30986150126 0x22bc7dd863d0076) (w 0x19d4378864b1602 0x11e4047867b0522 0x5e401940938066 0x123c17c8d2e81ab)) (q (w 0x219c3878a3b0712 0x1b4456482211056 0x193442e8227108a 0xcc7dd86130c2a) (w 0x93c6a24125915e 0xb2c09288751122 0x22bc232863d0c36 0x1bc4019864b1602)))))))) (q (q (q (q (q (q (w 0x35433d82910cea 0xfc0b08882824b 0x22bc06a8093024a 0xec04786130c96) (w 0xccc44740938066 0x21cc1bb81750c26 0x26c44180330936 0xfc137867110ae)) (q (w 0x4740af84770c82 0x18cc7dd808f15ea 0xec39880330126 0x24c4d287308127) (w 0xcc21d803b011e 0x25bc1298dc68127 0x213c041874b0f0e 0x24fc44884c11076))) (q (q (w 0x56a041c0330c9a 0x20c43040d58022 0x13040498f8101aa 0x20e019803b011e) (w 0x1bac112821303c9 0x27a46bd8d790022 0x24fc041803f114a 0xec04780330982)) (q (w 0x1d4c41440838126 0x184c5808b03024b 0xfc04188af0922 0x27a43758949134a) (w 0x30b435f4149811e 0xcc244848d0ce2 0x34d4338848a829f 0x53c26883a107ea)))) (q (q (q (w 0x148428f87950016 0x181a0a7c0330c7e 0x13cc42641798f5a 0x12e40ba888f1072) (w 0x76e0478149134a 0x26c4578a271519 0x99433b89ab0dd6 0x76c246806304c6)) (q (w 0x269401981750c26 0x249c1e1803f1106 0x190c6b380830482 0x23c01d8149029e) (w 0xb043ee40838126 0x1cc404780330106 0x1b34457403b8076 0x22ca041c6130c2a))) (q (q (w 0x17c42de40938076 0x359c13188c68293 0x22ba0a7c0330c86 0x173c6ae85ef02c2) (w 0x3794138888303de 0x194408e83f108fa 0x53c3208fbb15ea 0xec20786130cf6)) (q (w 0x24c0478515040e 0x11d4328414f8066 0x289c04141618066 0x1b243798b010ae2) (w 0x16f20edc175081e 0x22bc2f788091ea6 0x321c2468d1b03b6 0x3cf42a7826104ce))))) (q (q (q (q (w 0x3d642788d6707de 0x81c0a781610c86 0x23c20780330a2a 0xec1aa80930076) (w 0x24e2c883548077 0x213464a84a109e5 0x20e40ba88a7111e 0x5860ba8606829f)) (q (w 0x23c0338af3029d 0x3eea0edc0130066 0x76a0f5c8a51132 0xd5401d85950b22) (w 0x3eea0edc03b0b22 0x81e03087cb1ada 0x84e7dd800b0911 0x87e1ba8f7d12e1))) (q (q (w 0xca112c2bd06b9 0x53c113c1db0936 0x53e01d85910b2a 0xe82120c5ef15e1) (w 0x93e1cb898f03d2 0x19b40a7835514a6 0xcc0ed82270b22 0x196435f414f8076)) (q (w 0x1cc20edc0330d82 0xee01d8591029e 0x53e53f87f51fed 0x1f5a00ec01d1fb5) (w 0x3eec24642278c2e 0xe8435d822484a7 0x289c553422580c2 0x1c742f5816a84c3)))) (q (q (q (w 0x184c0508b1f013e 0x104420a81750c2e 0x257c26989ae82d7 0x1b0a131c0330cb6) (w 0xaf601986c116d2 0x3762131c6ed04c5 0x1f6c0b584b30ee6 0x186c30c86150436)) (q (w 0x339c523416b8686 0x23c75086eb094e 0x20e4167884c8437 0x22a44558175111e) (w 0x271459082a30076 0x23c01d821b0242 0x220c131840f031e 0x1bac01980511896))) (q (q (w 0x2c2c35c867484c7 0x289a167c08f0066 0xcce04d82d582ea 0x16ec5ae88311851) (w 0x39aa1aec5171c2e 0x2c0401d86130666 0x1bc430a8263115e 0x152a199c08f0cea)) (q (w 0x35241f884870c7a 0x1304387888f0706 0x2184199882b1fc2 0x1bc435d835d1cae) (w 0x23c01d86150cea 0xcc58088af031e 0xcce1678263081e 0x220c1c483411df1)))))) (q (q (q (q (w 0xa7c0ff82211466 0x157c426815f02d2 0x2904387888f1f46 0x2094413882b0fb6) (w 0x335435f866f1cae 0x22bc30b86130c2a 0x26c2cb82cf05f2 0x5ac7d143f590c2)) (q (w 0xe0c4558b211466 0x20ac520870f111e 0x74c441807b104e 0xe8435d832d1a92) (w 0x21841fa84b909a2 0x5d430986150136 0x2c04457818f0076 0xbe4131840f0066))) (q (q (w 0xb4a0b5c3330b2e 0x220c3b789bb16b2 0x1b346a487631046 0xfc42e981b517d6) (w 0x2df42d985bb0cde 0x145c02885311c2e 0xb3c199859702d6 0x23c30d86130c2a)) (q (w 0xcc58088af031e 0x5ae17c8263081e 0x1c3c12fc25f1099 0x184c30a807b1056) (w 0x76e19781da859f 0x312c4418861059e 0xcc45785970cda 0x76e37881da859f)))) (q (w 0xec30a81251cad 0x126c2488b01115e 0x16fc1ae432d8066 0x5ac16781db065a) (w 0x2c040c7808f0076 0xb5c263081e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9298185936131316842623),(2,89620802142363),(3,107214867234971),(5,959373385405841557),(10,309521885453314471244692078612),(11,217708402933788),(14,16913244333),(16,222656339492894),(25,1736821),(26,106663500800149),(27,116011497177237),(28,5192928284428645743147011588710583),(29,137454456578123),(30,116011497177239),(31,16980074677),(32,63475763668198435427893396),(37,93091900048575593386844185),(40,1153060608600219861),(41,1067482319739986101),(42,959373384130699413),(43,130307900358885),(44,959373384130732181),(45,1148547663124029642),(50,534854480019694073211199348885),(51,1139545960152047797),(55,121510263480489),(56,41543364925418944028838442260287922327),(58,89620802109591),(59,107214598766743),(61,945855710333045834862811856990),(63,4686004479955757916201),(64,1657394488840413225),(65,1720514703484895326),(66,9335160516013352173746),(70,9335083931726922555545),(71,247),(73,138554103357557),(75,1040448624193347737),(76,959367338091946137),(77,1917039),(83,9298194946629509234856),(85,873801142919995547),(86,873801142920011931),(87,107212988186779),(88,1058448729051619482),(89,1067482319739986133),(91,209463274078233),(95,9076856556085707292859),(100,9297996781644740804696),(106,69823878622300145592844440),(107,93696104703966975552135199),(108,9445872505653001093288),(110,3394493676527645286425),(111,911161953914708387629545996334),(112,124825059142337090847719446),(117,10470252695),(122,140203505017001),(125,106390084235487043775725593),(127,9408979019155050914018),(130,193522435629081),(138,3763586174641670250533),(144,633902378359595169533687972022),(146,1724984220600483928),(149,1144028117692047542),(152,564564738767923238054577586328),(154,93091568047714663261380649),(155,15705055343),(164,75566534736084739538108586),(167,481941791152021529),(170,41543364915514516909640847179770134696),(171,9372017959968911737030),(173,69823878622300145592844424),(176,202317992149067),(177,70126220964840425878003848),(178,11806208975238712434729),(179,108203214769053048236269609),(181,9335178527110641655883),(185,14905428604010761609250),(186,7852597323),(188,495453139924385880),(189,1107988324952694953),(190,619041959399953867500881748130),(192,1148518522038804630),(198,1148534466165514392),(199,9335178527111514595445),(201,8486529150702836219989),(202,140753059193015),(203,202317521821733),(205,69823915646399280080822425),(207,4787215711308154484562963695214617),(208,140752991887513),(214,12080619637),(216,103366375415956),(222,1342130966160039973),(223,619041353202865443284259807396),(224,9445881518900173955262),(227,623987069653349679914315825305),(228,98964436009064),(231,77682892826207030642688150),(238,4990047236500454897061466631118984),(239,77380661434351021567942824),(241,68727262265448),(242,71939646596757716448125064),(243,105565801291950),(245,619039843521447547234048868504),(249,4706086072897606564002683975802997),(250,2564896067254817300237933902432237593641279541),(251,69827377922073),(253,4612100385331193765929),(254,93696104951665505149009967),(255,11806488200064876847145),(256,572022031244918878),(258,77378373745326615359168672),(259,8449581680388824539289),(263,2832534963458777038849319417614613948122153130),(265,8117540287062723698850),(269,9408979025752254890190),(270,1657385142991560745),(271,631423775910268285355168153752),(273,22971951976621062603735068),(274,77682818958153849293316249),(275,35365138975855109919399977),(281,11363649243757330849812),(284,881501563393400284791873830952),(288,631420452950751891107704324258),(289,810716658712412248),(292,209463944945705),(294,75566497675943613354492063),(295,633901773896644833121056235672),(297,990909029164531860),(298,75566424055620297683386551),(302,208915598368821),(303,11806780990670068211765),(304,572017632997081191),(305,9408979025751918420043),(315,140203236221103),(322,855785096552431766),(326,130307833233565),(337,864790095777169465),(338,11843769077495245381657),(340,8560320691626170556585),(341,140203504623791),(343,1040437629345521833),(347,619044377251584082413218054306),(348,1126026914664079523),(350,9445872513899338104949),(353,77378373754329416634458265),(360,8634112124236333826086),(362,210564329357387),(363,563001636373880885),(374,855787295844155546),(377,9372081031804976890040),(385,633901773416957429610569990296),(386,93091568020694714965794841),(392,228704727564376),(393,633901773896640328971605983412),(395,1657381844389732399),(398,1148543812014375081),(400,4746648405947485753995376602808361),(403,112163139592373),(404,38387748627754820164919355),(410,5192923331761203860032088981323956),(411,1135012671898730676),(412,3187019),(414,111225012678635772398780444),(419,11806208973589243666463),(425,1720444884563222575),(426,16913301621),(427,25257908088026102303379721290785415209),(428,93696436745360302324047897),(429,9224227823600260194458),(430,5132068674101161135372060440739957),(433,927847638929727662),(435,113262651236535),(436,5192923330550765209224690315624600),(438,77078356106904328266588341),(443,864791195288797241),(445,9408979019155050913975),(446,1585315453050822687),(447,932350688801276086),(449,792339660444930361864583913525),(457,8671005668466027520170),(458,77682560577622833787977894),(459,1139516820744962200),(461,8671001154970526761116),(462,869297544702107805),(464,139103053717676),(465,3800443658732759752729),(468,1108011416911519913),(470,8597052037542956105888),(472,77380587377133459514654880),(476,126035018231867608928903218),(477,819747501359177781),(480,129660910084843282132140099),(494,118780688330212771570614290),(499,5172603779422717328185554061705378),(500,11953940565911048593474),(505,8670839013837727244442),(508,3800349060048760324114),(509,4612235513111626817577),(516,180326685646918),(529,9445872513898197254300),(541,1044962121438879927),(542,12101532535098526228488),(543,140203706032315),(545,633901773896644844668277391548),(546,202317119610959),(547,11806208975238779543593),(549,628949104905095597822871683231),(556,66498779238544706291056793),(563,99517145047188),(564,14228807843),(566,51177630847327096981725268918852296754),(569,1108013065977733273),(573,106393958312964498530172993),(578,1139536614638919861),(586,14228324441),(587,8412670159699880116306),(593,1585319299999031321),(595,1153061709118292126),(608,1108013065977651353),(609,115459500142646350010302574),(610,8449626698791972552867),(612,1148544910854889647),(613,99143944953966092527935513),(614,38387748627739974811689001),(615,93694149362605961423142934),(618,37783211800348677456191513),(619,65289853518029062678151320),(620,139654017663206),(622,631423777644419867465903194294),(627,314473646569839824157507305497),(628,12483739699),(630,2080991),(633,468424943143821337),(636,1711436584052072507),(646,93695551328666912121307177),(661,9076852032693327028405),(664,139103993241793),(665,4649955852125450542671042760781482283963662404),(666,68312168067070583887151299),(667,70428378623756191166537896),(668,8597214187472385908884),(669,140202229637301),(670,15906660549),(671,25704431710),(673,1630370142498906191),(674,9224480046620137947287),(683,4665330580999723262911285744295977),(685,3800484176835083935785),(686,125908309844131),(691,11806208975238511108125),(692,619044377177819624116650918055),(697,75565464631252238319632554),(699,140203504943297),(700,9076856557184413384862),(703,3800484193329973207122),(704,6936791016167085154457),(713,9076838541686392299686),(720,1630363545428901930),(721,37783212003037051785658428),(722,5111751598851494436377526739067060),(731,1071986469458493610),(732,77078245430942384246014138),(736,208921437380730),(737,68915929883496310778380439),(742,1135006073419399233),(747,140203303379125),(748,25503236221),(749,70126147164355531113824423),(752,2743242137651021501027802663144721432974237790),(753,58830785126485),(754,37783433282878050377572372),(755,71335294344899594626162860),(756,77078245480483631293259931),(758,38085258972482823352860702),(761,2854842514969544042291763847040558782481809576),(765,9445881521098727342267),(766,1603340297994412073),(767,1603350193733672996),(769,1144045712696787135),(775,9335110974768318029992),(782,42540468488669916706724356059891671081),(784,129757876101316),(786,569521333927353424921450283063),(787,1917051),(790,20273120547284908781240660139801239590),(792,4612235521359910502488),(793,1044962121438879913),(794,619040749404038425371928182938),(805,1148557009711071448),(807,3394493677627224023065),(813,1148557009039663221),(814,193524247789633),(818,71939646596768712168497321),(819,140203303379127),(820,2474746156628341653225581362954290),(821,623985859952658711299098132536),(825,37783433282878050847334441),(830,4058747622507420246057),(831,481940689828356137),(833,77078245219249010892988589),(836,1630372891277959242),(840,9445872513899808063691),(853,115461713986179000964137054),(854,309521885453314471244692078628),(855,20273120510146707602679252442516201513),(858,1139516821349032104),(862,75566497806546353012359327),(869,475425196851623680152498552926),(873,1720444884026638398),(874,23690330216),(877,77682892826165798889537686),(890,51509674169985534392068573060699299858),(891,213859441066002),(892,216058464321554),(893,1035953272848670804),(894,218257487577106),(895,210562785706072),(896,222655534088210),(897,15348186516967706411078),(898,13134604255219358687267),(899,166077403523387689947360473076590839218217),(900,4612140914429103874089),(901,28522119216),(902,38387748497132286344765465),(903,3547457),(904,20771581045707879933524273941736554546),(905,13208922725544896036974),(906,9335110974768183673018),(907,2474746160557461287975462441091122),(908,1153056759906476201),(909,213860246470686),(910,3947941027037617307676),(911,217708537167902),(912,13208364209916567019555),(913,124826092412252981700476978),(914,74356538834153958014361750),(915,1031441426213814467),(916,3186967),(918,3252503),(919,139652205379639),(920,15302295669),(922,127243944051482240049889330),(923,140202229637303),(926,3219749),(927,3252517),(928,1148548761762881719),(929,3252519),(930,1139536614102032565),(931,38387896201692564219666454),(932,3449129),(934,1585372632151998552),(935,1139539913710731452),(938,12987561775767646715996),(940,3416373),(941,3449141),(943,19275672138467955724214219629283131412),(944,75566571647587285265301674),(945,9224480046622218535074),(947,3449143),(949,104465887043750),(950,3383611),(954,140204713033918),(955,9224480048271418892451),(956,14093884496543291547703),(957,69827377848424),(958,569510453373561912382741987430),(964,1252017190694215701),(965,3383643),(966,3514715),(968,209463274078296),(969,3187015),(971,41543364930371610769799322827406672026),(972,3449161),(973,3481929),(974,105014300475547),(975,66498890031626629506416793),(976,14093884489946221781051),(977,3416411),(978,126035018231867610875183154),(979,255922915839867008887221528188940593045586),(980,4612100383681926307882),(981,3449173),(983,77380661420849021530718398),(985,1040444776640749731),(986,7859263334439393239193),(987,1153060608600088763),(988,1040435979809480854),(989,31133566367625808347283497),(994,3514721),(995,4353913543736966160434),(998,3416421),(999,3449189),(1000,2109620692289786548737523050782761),(1001,9335110974218427859112),(1002,626468692387845065625761702041),(1003,33249297426094275942604841),(1005,3449191),(1006,1108013065977659545),(1008,4624948992938567546805386831249571),(1009,126455112343653),(1010,3416427),(1012,3481963),(1014,8744675526429528965284),(1018,3023201),(1019,3800322046149255421993),(1022,76473782521135621226266792),(1023,11806208974138462511129),(1024,9224444022773874507949),(1025,302077016844076556262427672617),(1026,74357608907455764484366523),(1027,68915560935102388437794964),(1030,623997346445266223230250221770),(1031,14020552415698735562811),(1033,3416445),(1034,76171551079744411008540867),(1039,3137905),(1040,8560320691626841645225),(1047,68726389776420),(1049,76473007658793235773685908),(1055,9076856554436439851195),(1057,42041825423839193880542813731859947703),(1059,1108011416911618217),(1066,54407270116245668778098753),(1067,1153060608600088757),(1068,569510453226042011784687075380),(1069,209463139639321),(1076,628949106528620769134520156362),(1077,8744716073120833183892),(1078,1040457422299635881),(1079,38219199552121186337030554409224331320),(1080,14094267337701896216660),(1083,7261870194180952373619687216832553),(1085,886458763938100011655152197673),(1086,9335110974218427859130),(1087,8006846301925039898773),(1088,75566645434563581378576554),(1090,210565000396903),(1091,115460902140231947941298235),(1092,619044377251525533969667235989),(1093,74355727132375418844504216),(1099,5192923314532166044423979049222296),(1100,1040432131384565912),(1104,1053968770869780564),(1105,1126024165751013559),(1113,16912908405),(1114,9224435015573143109795),(1115,65289853518029062610895001),(1118,69823066997088299727077529),(1119,1153060608600146107),(1120,12987372617986227273780),(1121,9076676386809898647704),(1122,127008090005673),(1123,8449581680390569484436),(1124,1040457421293019305),(1125,9224444023324234260675),(1126,4612235513113841729572),(1127,215509513912350),(1128,139103590588597),(1129,14020088513049668362293),(1130,1040448624126238873),(1131,11437553315291949621270),(1132,139104127639708),(1133,3383607),(1134,2804202360970796040210),(1135,60480321003605),(1136,1612347497383387177),(1137,75566645434563579096678556),(1139,13020651699),(1140,1139541013624758459),(1141,71335072983970160288563362),(1142,1148547113099608242),(1143,77380661366775036589334682),(1144,633902378359595184929468006583),(1145,37783433336941040001318980),(1146,75566018042581648525205658),(1147,31132717844420014532444178),(1148,579425458483194352748829589560),(1149,19608344267834515087767680674813067302),(1150,9224480048271284650147),(1151,1153060609606656203),(1152,108504929525945064873050120),(1153,140204712665275),(1154,1711436586065338421),(1155,9076843046387410788543),(1156,3383659),(1157,37885472626030659617645009901913260082),(1158,13355992209000575574090),(1159,20771662175344178587908176713718603826),(1160,2535603292888287698282355087573024),(1161,13355992209000575574058),(1162,1071985917487964323),(1163,131404995608734),(1164,38884584276626822695322594395591966770),(1165,11990861072357764194370),(1166,7768455067109108246926667681275929),(1167,972894631594852509),(1168,76171551066228664860909738),(1169,74357498236005667233374371),(1170,5071184301648123405571903937028244),(1172,3383655),(1173,19275915564526237016440019565194584084),(1174,9298131907781208932548),(1175,9445872513899807908021),(1176,100617462005910),(1178,16040845467),(1179,140752992379096),(1180,619044377251525518025674735765),(1181,8707921675711229157559),(1183,1139545961225789623),(1184,127557644509337),(1185,3383679),(1186,15828171189940443119704),(1188,1108013066178961577),(1189,3416405),(1190,1058470717337813140),(1191,1139545960152047800),(1192,9076667383459068944534),(1193,9335160511064274591922),(1194,1148524020402397338),(1195,1153056760107901109),(1196,1035947225601851416),(1197,1153056759906574505),(1198,140752992084137),(1200,14020088509750529499195),(1201,104465887043734),(1202,71335183677961896317067420),(1203,9076667381809868628118),(1204,1071985917756334243),(1205,633902378359595177780964761774),(1206,27985420404),(1208,1148521271623344282),(1209,819738699427684393),(1210,1153056759034159285),(1211,11843264594621984317481),(1212,140751985369269),(1213,1724947383068590112),(1214,9224218816400669827226),(1215,3137889),(1216,38387896309799848615051289),(1217,9445881521098727342287),(1218,8781695141208057634985),(1219,12544308438262711230532),(1220,1148524020133961878),(1221,5152351080682461322716897906999454),(1222,166077403523370356972646836448270668455977),(1224,127557845835957),(1225,71939794188723605458084010),(1226,11585118262331840045082),(1227,869298094457921700),(1228,202317119676495),(1229,5213205735924504865740070982402244),(1230,1724948484660822076),(1231,40878466961411727771232231894925295784),(1232,9076870070184600985798),(1233,1153056760107802777),(1234,1139545961225789621),(1235,959366788336124057),(1236,210015244263479),(1237,1139539913106489500),(1238,1148557008100139191),(1240,1044962122512498852),(1241,15436906601),(1242,15302197353),(1243,633895727164397243246023319712),(1244,1441187618913329177),(1246,3947941025937434574866),(1247,38552297681425853346640671862313779362),(1248,819754098428944425),(1249,626466575439337518188859728020),(1250,140752857784489),(1251,11806208973589176557600),(1252,9224430509774895243442),(1253,93696104744503220824875030),(1254,828761849185206333),(1255,75566313352632909486923959),(1256,15436906595),(1257,427446162912244386470158854985494244532263),(1258,13208440772759567261734),(1259,202317119365161),(1260,103366375415972),(1261,93696104744501571624558614),(1262,9445881514501657313467),(1263,1711436585663029308),(1264,4612181473217049231402),(1266,1071983718196240547),(1267,208915598884980),(1268,1153056760107802793),(1269,9076622340864785825942),(1270,1720444884563615838),(1272,6641323321325099950121),(1273,1657385142991724585),(1274,8449568153646956716201),(1275,8707921670211926048931),(1276,93091014622876103306715156),(1277,1711436584656052283),(1278,945824577910340333719836385335),(1279,4685995459012809203767),(1280,8449527626198112706716),(1281,3137847),(1282,70730646787499310637891640),(1283,314473645684265486637397852198),(1284,193520355475541),(1285,108202919607636519910039593),(1286,12987372602589172170840),(1287,12986931216839736827929),(1288,619042261631404247767808622746),(1290,12765845024025770426450),(1291,609136625549371954367877677222),(1292,13208400240362920927302),(1293,1042382389669742510488693432373),(1294,572025879938318391),(1295,314474553264303626417764794428),(1296,7010605014608973611157),(1297,10403111061),(1298,24092983400),(1299,25703596136),(1301,4686022498754931515486),(1303,9408695264337355686042),(1304,9445602264933259935904),(1306,37783212003037051785543722),(1307,1711436585663029340),(1308,1724930340504141856),(1311,15435898921),(1312,3481969),(1313,233653603729456),(1314,8449568153646822359188),(1315,77380661434362020241457311),(1316,14020088513049064382517),(1317,9076870067985376362662),(1318,9076856554436439793845),(1319,9076856556085707235506),(1320,230905965682776),(1322,116560312819764),(1323,623987069653349679364358611097),(1324,9224480046622017249461),(1325,9224412494276874133685),(1326,38387748699820661211217982),(1327,2535603293492750608089669339357206),(1328,140202229637304),(1329,9445881521098995851486),(1330,9445602264933326872727),(1331,68727262265385),(1332,1603345245931348036),(1334,140204713033950),(1335,93091568025199964062130212),(1336,8560320675133361815716),(1337,128658296316003),(1338,102266796671027),(1339,7969952822024561991833),(1341,69218973125759544478572692),(1342,41543101241713486611381815001723764888),(1343,24696938599),(1344,631420149132809438718462279834),(1345,1076488965346123938),(1346,572017632795385911),(1347,1139527815861174425),(1348,17047142519),(1349,5111786248175313583494465213104277),(1351,1867881),(1352,9261310487121687404713),(1353,4685936921015491215398),(1354,13356005719799457685546),(1355,9335124487216333217962),(1356,990910679573102771),(1357,3121521),(1358,37783433390989183734480944),(1359,126459139391593),(1360,1153056759906500777),(1361,10805797016),(1362,1058450378654703779),(1364,2892097),(1365,25502392436),(1367,9224227824150619938979),(1368,125356406562981),(1369,139104060186811),(1371,55531646189653),(1372,9335110951675620638893),(1373,77078245444453183664996515),(1374,75566018042582198885171357),(1375,9224444022774277382349),(1376,1153061708312854715),(1377,1148524020133961894),(1378,1153059508886970537),(1379,210562785673248),(1381,1135019818925662388),(1382,11806208975238779543577),(1383,1040435980078080169),(1384,75566645434563581378683050),(1385,8633891473697612832933),(1386,1108011416911544489),(1387,70428378623773785366085813),(1388,9224480051570020999346),(1389,1139516820879220900),(1390,463921343516450841),(1391,9076667381809868628134),(1392,1720444882952609847),(1393,93696104730990772742447142),(1394,1630370142498906186),(1395,864791192536604731),(1396,945855710333045865099717197918),(1397,1585318752055468057),(1398,1657453321169076248),(1399,8338932739496235008195),(1401,959372285894140040),(1402,1108013067185840294),(1403,1058472918575931561),(1404,7859182271295569412253),(1405,13356496678130746671146),(1406,1071985916682657955),(1407,37783211800348677456191536),(1408,2080863),(1410,193520355442773),(1412,140203772428390),(1414,130857387729094),(1415,1153056758832832665),(1416,2576158208575498247632319557328949),(1417,9445881521098727104687),(1418,1153056758765650072),(1419,116558433771544),(1420,140752992379033),(1421,1736793),(1422,1657453321168732266),(1424,140751784042649),(1425,9335124487216131555484),(1426,9076843046387410550950),(1427,16980074548),(1428,116559507513384),(1429,1531287650886656020),(1430,4990047236500455050199247057485992),(1431,105564391415872),(1432,77380587633863379971121345),(1433,1153060608600219860),(1434,38387896309803696905748565),(1435,38387896309799848615051349),(1436,70126147164355531113824418),(1437,1441187619047546905),(1438,126034870648902874477248562),(1439,26642898978),(1440,193520355475481),(1441,9445872513899740963004),(1442,13134550210372348321833),(1443,12101532535097787752473),(1445,524944611959342265681901527099),(1446,131405465313438),(1447,2629947),(1448,8117526774614708166811),(1449,15705342051),(1451,13023694083003829846048),(1452,1144019870952112191),(1457,98966449619093),(1458,2474746160557571981953452359598130),(1461,14564368408),(1463,15385134048310855286810),(1464,633902378359595184929468055738),(1465,9224480051569819607203),(1466,9224480051569819574435),(1467,11806208975238712434713),(1470,626473226413129483444362313896),(1472,633902378470226107574183706792),(1473,75566645443575728972800163),(1474,210562785706069),(1476,65289078637663483025604744),(1477,23623090261),(1478,25703465045),(1479,229256563482677),(1480,572025876112662581),(1482,24696594473),(1483,9371756729744275439675),(1484,15302484165),(1486,756660269044211737),(1487,27918188648),(1488,10403119255),(1489,1126026914664243363),(1491,103915728519336),(1495,127243279892103603696345124),(1496,93091568047718511753240595),(1498,7890624894311046394157743347220502),(1499,108203214782563847118823462),(1500,36876591398277478443819058),(1501,1148521271623344298),(1502,3023205),(1504,1153060608197492923),(1505,8707908163813707784361),(1506,66497856770734982150938772),(1508,591805464076872770557117251720),(1512,130307900350620),(1513,864791196094103609),(1515,16040845470),(1516,77380661420849020792193182),(1517,8154433775211216740500),(1520,11806208974139200823337),(1521,1153056759033962649),(1522,140203773485214),(1523,93696436785893249061896230),(1528,475425194748433594189697400852),(1531,127007888580761),(1533,42540427933788688937144552583939440820),(1535,9372022455321329320094),(1536,619041354937053067384743846050),(1538,75566645434563580304875690),(1540,6491133679293981454720253359964205),(1542,96720264359761982035288117),(1544,609136019352261012152649007254),(1546,1950094376940412953),(1547,140203303379128),(1548,11806713380046446755896),(1549,1153061708111863998),(1550,21542797360),(1551,68915708509054978382643348),(1552,1148547113099509926),(1553,1058449279075770522),(1555,1130506872912519316),(1557,13826089157),(1559,9224367436838580076701),(1560,2878034384807786692636),(1561,6789217068525009748120),(1563,77380329289373803049451673),(1565,93696104744503220824875046),(1566,9372081023009688846360),(1567,4990047235895549229367036105523364),(1568,140203236270249),(1569,1148557008704118959),(1571,127007754477737),(1572,1153060608600146101),(1573,9445872513899338309819),(1575,15906611389),(1576,37783433332437438159093807),(1577,3137883),(1579,1044961019980849315),(1580,112162871140533),(1581,8486326532155280474271),(1582,1062978718233223331),(1584,128658162311253),(1585,15975173135897138233392),(1586,12987651858753498316884),(1587,77380587534774289812488357),(1588,65288783480752204265234568),(1590,619027450555939877247706792103),(1592,125359560949957),(1594,68726658228309),(1595,1720444884563640414),(1599,792352354387397244354023620664),(1601,1711436585662685243),(1603,140752992379064),(1604,9445881521098123124919),(1605,1657385142991724589),(1607,93091568025198314727579668),(1608,93091900089109639636361236),(1609,574473093789347045242760929416),(1611,127008090022057),(1612,878300893853974677),(1614,13826089159),(1616,93091014622876103306788884),(1617,64079857656643871671869592),(1619,9445840977706763092136),(1621,25502392421),(1622,77078097640791172657258659),(1623,75566645439072129009541283),(1625,75566645434563580237725866),(1626,1062978718837366954),(1627,233653200756777),(1628,140202028310681),(1629,127008962707640),(1630,819753550150434983),(1631,93696437024588977114882086),(1632,6678523088336269287572),(1635,9224218816401206755482),(1636,202318663213097),(1637,810737553594581141),(1638,1148520721666203814),(1641,193522570338392),(1645,11363757335096324431908),(1646,8449563650047194980504),(1647,93696437024585678647124006),(1649,9445872502353325154473),(1650,139654890045668),(1652,77380661420849021597524143),(1653,1153061708111470767),(1654,1076482920313839767),(1655,619039539887923000384047759510),(1656,5111786248175313583494465213120661),(1659,9224435015573008916643),(1660,314474553264303617621537333307),(1662,38388006981252143680856119),(1663,11806479192865823457325),(1664,88255385108873683681992741),(1666,107212988154007),(1667,13691871431),(1668,860289794953273506),(1669,9224480051569953775779),(1671,17047715963),(1673,70126220825230486764150952),(1674,12101532543345467449352),(1675,77078097798419358906990767),(1676,25569378408),(1678,5213153742139295070122232398553224),(1680,9298154414233064259756),(1681,9298154414233064259749),(1682,6862999535720380473462),(1683,202317052551247),(1685,1067477920552427668),(1686,1153056758832758937),(1688,1153061709118423230),(1689,1153061709118160991),(1691,1026924630970245282),(1693,9445840978256586244289),(1694,125356406186101),(1695,76473782381494341534449819),(1697,9408879925118163730598),(1698,4685765759488022167590),(1700,139101912670395),(1701,76473265985269513026232484),(1702,112163139592379),(1704,2787928026217675777565866755544321201949442210),(1705,23958765672),(1707,9445872513896586518699),(1709,208915598884924),(1711,24697970798),(1715,13020602547),(1716,69219341984065531151794349),(1718,1031425481885638804),(1719,9408884439713913954479),(1720,97318457376933),(1723,70124781916130796891324552),(1727,131407411994782),(1728,9224241334949502181530),(1729,9408979023552694599858),(1730,8117526774614708134039),(1731,140201558532279),(1733,77380661434362019100459201),(1734,4612208471722250657818),(1735,562984042241630234),(1737,13020618931),(1738,860287595661549730),(1739,9076870067985375895718),(1740,1148547113099706558),(1741,1022418282630906004),(1743,74357387487964138539524244),(1744,9224214307853038772375),(1745,15436529783),(1747,128658297356387),(1748,15436079223),(1749,1126026914529951907),(1750,9372081031806050631864),(1751,1058450378587398298),(1752,140201558532283),(1753,17047535735),(1756,623997346445266223230250295493),(1757,619041354937035044741709250732),(1758,70730646521753942979231792),(1759,9224435015574619676847),(1763,96722478149251443165265980),(1764,139653413257335),(1766,1135019818925662394),(1767,77378373745326615627628704),(1768,13826056389),(1769,138553767395445),(1770,68915892985504563731906708),(1771,828762948898160788),(1772,94905178138070439944429594),(1776,8781650092016168157382),(1777,41543162098845817585492202763215798434),(1779,626468692719931498797232283835),(1780,139102718009527),(1782,864793395117137981),(1785,824258248953856148),(1790,8707921672961711890605),(1794,869298094323679380),(1795,9335110958272690364570),(1796,66799940656189649328455816),(1799,1736787),(1801,139654017630367),(1803,9224435015574619766959),(1804,7822284278442500808763),(1805,106663500767381),(1806,111229587984626990443200612),(1808,93700237387201062685179960),(1813,3023177),(1814,106663500800151),(1821,108207346889268453679317030),(1823,8449491592453157134484),(1824,8523251547150365376687),(1829,115461049885321323726422110),(1830,75566940573463209871712434),(1831,1711471770639220828),(1832,945856919258847435093477081182),(1833,1720501510016548926),(1835,14094366441079263150174),(1836,990909030104211609),(1840,68915892976495715209724052),(1842,37782990615078320954892329),(1844,113262516986039),(1845,945855710333027820464302375006),(1850,873798943896707223),(1854,9335178530961013440693),(1855,12483723315),(1856,1153056759906377881),(1857,9224218816401005469850),(1858,1585315452379734041),(1859,138553902006399),(1861,71032730672951778725888163),(1862,126456052408487),(1863,576945347238037414245242708116),(1867,1148539963321016431),(1868,619041959436878882496033841338),(1870,131407344877727),(1871,1035953270701187124),(1872,9408979023553231634622),(1873,76473782516629821971726493),(1874,15435948139),(1875,13356478662632524308554),(1879,4501501008774993559626),(1880,824257148703932567),(1881,5071211538445124444651609642148008),(1882,1135037413527888044),(1885,202317522018345),(1886,20273120547284909150279138700817891378),(1888,8634103152776307867758),(1890,9224480048271418941603),(1891,564564737845572516420505993272),(1893,140753059111093),(1896,67103537305263849730162838),(1898,75566571647587285131018405),(1903,14966907074),(1904,1148557008972775605),(1905,574473698252265855907775398024),(1909,1062975421308903593),(1910,945857221305749329620755202142),(1911,609136019573621941037566279830),(1913,13577857572928991584321),(1914,842273746974982294),(1916,855786745887121574),(1918,619040748813742612264443461786),(1919,9445881518899099869371),(1921,1031448571629945001),(1924,138554371817629),(1925,14094447449247102910558),(1927,84022742796681727227125778),(1931,9298226471827102138524),(1932,72241877939066984071413896),(1933,1026924630970269861),(1934,810740296265965623),(1936,106394106067088561897455704),(1938,15436415081),(1939,8486533698288767803528),(1940,7822284278447064383545),(1941,767591740213023276102954287163),(1942,4624914332431003841494180722098260),(1945,138554371768477),(1946,9372081023009689075764),(1947,229256563949660),(1948,1108011416710095001),(1951,115461049885321323726422078),(1953,1067478468093321378),(1954,75564874330933331311657111),(1955,9298226494917047722164),(1958,1657383493657174057),(1959,9076843046387410657446),(1960,9076843046387410657483),(1962,139102986444987),(1963,139103724642473),(1967,93698613740388025641656358),(1970,8560329705972250853545),(1971,1153056758832636057),(1972,9224444022774008684714),(1973,8486533698288767803544),(1976,37783433332437440373948484),(1977,7969952822024763351198),(1979,9224480048271284691107),(1983,574474000778877679640929181832),(1984,1126026914529992867),(1985,1126026914530025635),(1986,13614246626032509296714),(1987,24696963173),(1990,2878034384807786717212),(1993,9076653868811761737881),(1995,631420149132809441467375648930),(1996,9408897951063156179119),(2000,819750801170038951),(2002,2535603285633552143932917880659988),(2005,1153056760040693929),(2006,9445881521098123075767),(2010,1139548160517480629),(2012,959372835650158749),(2013,14295916706),(2014,61662338072320388378099860),(2016,873797844385079445),(2017,909835989534924979),(2018,14966964375),(2020,1058472918307455145),(2022,16913170525),(2023,125358553464925),(2026,2064477),(2032,125908578394281),(2035,77078356106901578279559349),(2037,9408708773487305867414),(2038,9445881518900173955294),(2040,130305014243502),(2042,1720444884563271739),(2043,193520221036569),(2049,1736797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1835613 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31a41dd8c0d10dd 0x228c573870f10b2 0x3eec44180131056 0x19bc08786cd0e4e) (w 0x70c0e285970cda 0xe8401285d308a6 0x16cc2dd835d09a6 0x145c2df874f10d2)) (q (w 0x63c04786130c2a 0x1bc40198b01115e 0x289c72b410f857a 0x5ac087809b031f) (w 0x185413188af1602 0x43e01d8175081e 0x5d430a8b01031d 0x22bc04d803b02d7))) (q (q (w 0x1bc4587824e831f 0x196c39881c3811e 0x76e0c7810f0066 0x223c30387f51d09) (w 0x5d4127c49116d6 0xdfc4bc80330136 0x3a843758731007e 0x63c10d808f021e)) (q (w 0xe020c7c1db0076 0x43c39841db9c26 0x17743ba88ae84c7 0x12643a642bd8ba6) (w 0x177416a86ce859f 0x22bc30986151152 0x98c01988570dd6 0x223a131c03b031e)))) (q (q (q (w 0x220c37588af0692 0xcc298803f10ae 0x63c08782630e62 0xb042cc87dc821f) (w 0x63e019808f1ba6 0x3484131c0cb1d1d 0xb043ee801d09b6 0x10cc6388763047e)) (q (w 0x126c7dd84890916 0x1840c78467011e 0x3ef216acdd30066 0x10cc16a832704c6) (w 0x119c7dd84890916 0xb0403087dd031e 0xcc24d808f1ba6 0x126c1608206831f))) (q (q (w 0x63c01988b3040f 0x115a0c7c03b021e 0x98e6c386dd0dbe 0xb5625f8e6510b9) (w 0x200a196c08f0f5d 0x7343b1432f8602 0xcba199c08f047e 0x218419988830442)) (q (w 0x6d401986150c92 0x282c0078900865f 0xcbc42088bb02d2 0x15c2d985bb0ba6) (w 0x5d420786170a2e 0x63c13a89730076 0xcbe0878355021e 0x5d4197809b044d))))) (q (q (q (q (w 0x1fe43e28104844f 0x89c45d883d13e6 0xec0ba832f0136 0x132a082c18f021e) (w 0xef41f4878f0f26 0x1e64205840d087a 0x3c24c86070fe6 0x11ac45d883d0c8a)) (q (w 0x43c01d81750066 0x282a113c09b031e 0x185c0ba809b144a 0x1542113c227065f) (w 0xccc76a8a450906 0x166428b80570b76 0x21844ba89570576 0xd5a1aec08f0066))) (q (q (w 0x15c2d985d31602 0x1bbc45783550a2e 0x103c309861506ba 0x644087803b02ea) (w 0x22a43248227031e 0x22b4082888f0076 0x3c9c4264105821e 0x9d40c7803b0022)) (q (w 0x4160878355020a 0x89e0d6810f1159 0x316c6824105820a 0x296426b43578016) (w 0xd76019851907de 0x304456b80650a71 0xd746c988a31c9a 0xcc7dd808f0cf6)))) (q (q (q (w 0x2c044c0883880cb 0xd763098615115e 0xa1c17b82091df9 0x23c37782631a46) (w 0x98c1ae88a884c7 0x6c4068801f0862 0x43c2018ba1187e 0x38fc29b8ecb081e)) (q (w 0x386c24684b9044e 0x145c0478d931822 0x63c0328fbb1146 0x89a032c03b0066) (w 0x386c03285411bae 0x23c6c988a31822 0x196019803b1f76 0x19428c8a591165))) (q (q (w 0xcc7dd810f011e 0x1944fa88b280cb 0x22ca032c033021e 0x1960878065055a) (w 0xdd40918f4512c5 0x91c19d86f3199a 0x57c1684227855a 0x1cdc1ca88af1602)) (q (w 0x11f433c8d69044e 0x35b4135806308ee 0x22b40d682ad0296 0x63c087803b02ea) (w 0x1947bb82470a36 0x35b2113c033011e 0x91c4454263855a 0x76c2fa8d8686bb)))))) (q (q (q (q (q (w 0x2e845e2807483b7 0xac419b81db051e 0x11e400f826306ba 0x48c2a883f108fa) (w 0x16cc70b85bb1daa 0x89c02b8c5d19ee 0x19428d8f77048e 0x23c01d840f0066)) (q (w 0x414439818f021e 0x332201dc10f06aa 0x225424c8b471c56 0x3a12032c07f106a) (w 0x212424c89ed12fe 0x19441684e310a6 0x12640cf40659106 0x1f0c66988ac820b))) (q (q (w 0x43e24c8b470f36 0x105a0c7c4bf09f1 0xce438d83fd02ce 0x10941f4878f0f26) (w 0x2d1c205843d076e 0x1d9c3cc87db06b2 0xcc235861b0c26 0x2944007829d02ea)) (q (w 0x191441c884d0932 0xec31b863b1e06 0x21cc35188b306aa 0x26c542888282cf) (w 0x59c45686970d32 0x59e439803b02ea 0x126c31d8639038d 0x59c01d80331166)))) (q (q (q (w 0x71e3788b0e833f 0xec34b809b02c1 0x130c4138a41033e 0x67c34b809b038e) (w 0xcc309861502ce 0x21820b0c03b0c5e 0x1654548416784be 0x184c100419f8566)) (q (w 0xec34b809b02ea 0x80645986c91602 0x1bc41cb81a506d1 0x1d320d2c2ad15b6) (w 0x6c435989790922 0x24c4461835d1c36 0x1f14454855f02be 0x221c41288290fb6))) (q (q (w 0x5d430b8613034a 0x58410082ad0c5e 0x1a6444186970136 0x89e364803b1602) (w 0xcc1138099150d 0x6c204cc20102c2 0x230c1ae8e1b1c9e 0x18542af815f1262)) (q (w 0x18bc0ba86170c26 0x58410082ad0076 0x208c40988250fb6 0x2c0404184bf1152) (w 0x8041aa8207115a 0x20e36480990066 0xedc212891b07d1 0x81c0878838844f))))) (q (q (q (q (w 0x26c2cd82270066 0x3c0c42680830882 0xcc23583550a52 0xec31d863702ea) (w 0x7ca041c0990402 0x28041368965086e 0x1bcc6828e1b15f2 0x315c7818c5b1822)) (q (w 0x18ec31c863706aa 0xab4364803b0c5e 0x20c76580331282 0x5aa041c1610402) (w 0xec04186970136 0x49463b40838d92 0x1a5c4d2809b1602 0x1b2401d862f0c26))) (q (q (w 0xcc4c884911282 0xe9a04cc1610402 0xd9c0148d7101ca 0x230c1ff81870e4a) (w 0x265c241800b07aa 0x18dc20780331c0a 0xab4317863b0c72 0x43e44c803b033e)) (q (w 0xcc24081f306a9 0x5ae01d86390c6e 0x39844b28c4f03e5 0x1bcc57c810f02d6) (w 0x264476588990132 0x18e431b80331282 0x80415686c90c76 0xec0b08083033e)))) (q (q (q (w 0x24e04180930133 0xf5c2418de900c9 0x2c461856d07aa 0x26c04b8899100e) (w 0x164404986970d32 0xab4041819f0132 0xcc30981610402 0x18e431b8175081e)) (q (w 0x19601d862f0c76 0x20e444781051099 0x7bc01d863702ea 0xd5c0a589d90676) (w 0xd542c88a7b00c6 0x18e4019801315e6 0x264429d869d0d2a 0x1b64144869b0136))) (q (q (w 0x18bc03288af12f2 0x20e01d863b055a 0xab404189f506a9 0x19445786950066) (w 0x3c0c1aa40838076 0x26631d86370127 0x22b44268fd503f5 0x264082c873111e)) (q (w 0x220c34a853b0106 0xec03288af0d3a 0x21cc7ea80dc8107 0x22b444783011072) (w 0x22bc34e88830d2a 0x20c24d803b00ca 0xcbc45440998066 0x21cc1aa884d0b22))))))) (q (q (q (q (q (q (w 0x175c01d869b0d2a 0x26603288af0132 0x170a06ec4bf02f1 0x16442b683270a6a) (w 0x175c4c48ac3021e 0xec31c8637081e 0x22641568065115e 0xcc041849b0132)) (q (w 0x1f6c0af8e3a821f 0x93c3f98ac3021e 0x184c04c809b0c0e 0x1a6c0ba80330c2e) (w 0x20c01d8065115e 0x1a5431d86370126 0x20e01d8065115e 0x22ca049c2c50639))) (q (q (w 0x19445786950106 0x6dc38e403b8076 0x248c2a640658372 0x1d0c0b840838a2a) (w 0x11442dc40998e3e 0x8c277410f889a 0x3f0c4734027804e 0x1460288b3282c3)) (q (w 0x23c37181db1a61 0x164450b416b99d6 0x17f20b8c08f0a2a 0xcb20bac58f1aa6) (w 0x306a0edc69506d6 0x11d46d541f3920e 0x267c0c48cbd0bb6 0x23c4ad8b1302e2)))) (q (q (q (w 0x199c2eb89370a2a 0xf0c2ed41718b22 0x1b845868a4b1dbe 0x1454047895b02e2) (w 0x17ca0b8c5910bae 0x23c34d8ce906d6 0x7ce0f98a6283f7 0x5ae34d8fad02d5)) (q (w 0x114c14287150c05 0x2614464817f048a 0x8062c885151eca 0x58c0f389d91dc5) (w 0xafc0d781b30406 0x1d8a0b1c1510b2e 0x152c0a383ef11ce 0x165c07a80b30a9a))) (q (q (w 0x13fa0a3c517011e 0x14c2e741af96ae 0x3bac2a781ef07da 0x33046cd82731ace) (w 0x58c008808b0336 0x157415f81510752 0xd4a101c08f0b2e 0x26a040c081103e)) (q (w 0x1f72113c5d31fda 0x352123c08f0592 0xacc6238a911f02 0x70404d40d58b2a) (w 0x2d120e0c08f0ba6 0x108a12fc9d7177a 0xcac1d88c490196 0x98e34b86f10576))))) (q (q (q (q (w 0x1f8218ec4930fa1 0x1d8c2e38185039a 0x1a64047851d1276 0x3602193c245007e) (w 0xac44b3835f14ca 0x24d421f432f811e 0x1bbc04789551dfe 0xdbc08784ee866f)) (q (w 0x175c19b85991836 0x43e2bb86ef0d36 0x3ed40e182631fcd 0x110c36043398d2a) (w 0x2c840f5859886a7 0x176445643699d96 0xe5631e84888703 0x1a646a48d3f12f9))) (q (q (w 0x10321dbc4d10742 0xb0a1ddc6071c56 0x1a742fd42c386de 0xf5626f8b01077b) (w 0x78c426859706a9 0x142c2bd86a30fae 0x21cc25385f51156 0x1b8c7d683790ba6)) (q (w 0xef434e88a90dce 0x89a1f4c08f09be 0x346427c4227811e 0x15ec26f822707db) (w 0x223c1f48883097e 0x53c5b543e99602 0x53c63a889a829f 0x23c25f88a90cea)))) (q (q (q (w 0x129c2fa88ab029f 0x1a7437386e306f2 0x23c26f8b01077a 0x243a1fac3e9111e) (w 0x302401684ab0dea 0xa4c5f88d8f0d5a 0x1d6c3b3870f0c92 0x27a440b881d10c2)) (q (w 0x29c43984e909f2 0x1b9c0b58fd50682 0x23c35184df0d36 0x220c180868707d2) (w 0x22ac454888f07ea 0x1a6c53143fd9602 0x137c45583fd1602 0x363425685a287fb))) (q (q (w 0xc0445386450a0a 0x3d7c38081728817 0x16740dd861f0a22 0x8643b387e90b42) (w 0x206425680a30442 0x320c6c68aff102e 0x27a408240a38d0e 0xa44051864910c2)) (q (w 0x361c439840b190e 0x137c37389830682 0xfa4447808f0d46 0x166c04d83f51106) (w 0x63a082c55507fa 0xec2ce87e91032 0x26c44186870c2e 0x3b2c2e641738b36)))))) (q (q (q (q (q (w 0x41458c86a3033e 0x28a0c7c88f07d2 0x5cc0c788730686 0x26c1fa8883111e) (w 0xa442aa83fd0b36 0x28e04783e90cee 0x21cc0cf8ecb1d81 0x223c08280a30816)) (q (w 0x26c1fa888307d2 0x223a051c3fd0b36 0xff458080a3029e 0x1a747d640a387d2) (w 0x199436e8284820b 0x3dfc008849b010e 0xacc6b7817f192e 0x13c46e414f8b2a))) (q (q (w 0x30c41c8404f8092 0x91c41c81030096 0x45c272804f1136 0x104c208841503aa) (w 0x165430f859d146a 0x1fa418688ab0136 0x336c40e870f1032 0x21cc11782931922)) (q (w 0x1d6c32484df029e 0x1a144308905102e 0x2c0407a80a3111e 0x1bdc0158bb48097) (w 0x7c0e9813f0e76 0x26c42a68f09086a 0x14042828513114e 0x104c25084150e22)))) (q (q (q (w 0x22ac04d888f0d46 0x1bdc39d4173825e 0x75413e813f0056 0x168408a85110a26) (w 0x12c0b9890d0b3a 0xa4c66d8c91045e 0x20643ad87670fd2 0x19241868905102e)) (q (w 0x644342888f10c2 0x22ac04d85950aaa 0x2c040a7887301ea 0x2782025c4df0146) (w 0x4f40a0830f03aa 0x5ce43682028283 0x220c2d1823f1399 0x5cc453840b0a0a))) (q (q (w 0x22ac04d888f0d46 0x2c040a7887301ea 0x12c15f84df0146 0xd41bc80ae831f) (w 0x307c54082ef0182 0x9dc11f82f915a6 0x141444185a30d3a 0x5340a888a70816)) (q (w 0x26c447818f028a 0x53c43980f51156 0x12c26f80a31602 0x128409788cc82a3) (w 0x22ac342850502a2 0x420a8cb0101ea 0x9bc0f381b30116 0x9dc11f815104d6))))) (q (q (q (q (w 0x223c294840b1106 0x21cc07a88ab0136 0x137c0518b01029e 0x23c0258949057e) (w 0x5cc45386450b2a 0x502025c6a30096 0x3402045cea50e42 0x50632b855f1916)) (q (w 0x413f8f0f04f1 0x195c09e82391a02 0x40eb86108003 0x5042e986e90682) (w 0x137c04588ab0d36 0x20bc2818191011e 0x205c3ed87670f9e 0xc5c38f873f0e5a))) (q (q (w 0x1a8c1c088191482 0x22a4447857d0a52 0x13842728b010096 0x322c74b833a8003) (w 0xb4a045c6a303a6 0x1d0437488830682 0x174c0f14141811e 0x45c57d869b0282)) (q (w 0x334045813d0232 0x21cc4ec8df305f2 0xc5c38f873f0002 0x204452087e90eda) (w 0xe042be882f1032 0x1a8c26f84e509c2 0x6443428b01111e 0x22a428186450a52)))) (q (q (q (w 0x258a000c2510096 0x220c1ba89711446 0x22e17c83010362 0x22a4000812f105d) (w 0x156439140018096 0xed437c823503c6 0x6f40a041198d0a 0x26c75286230d36)) (q (w 0x2642b085630ba6 0x1d4445484df10e6 0x195c50d40218042 0x233c59f81190042) (w 0x111409984e50e3e 0x29043b68a690bfe 0x204462887cf0fb6 0x234c18688171032))) (q (q (w 0x140c00088610afa 0x1a14580888f0c8a 0x602588a90322 0x8628b80570a99) (w 0x26640c8a4114fd 0x218412382a91ed5 0x26448285c10233 0x22ac4548685111e)) (q (w 0x229c2cb812f0042 0x46209ec04b0002 0x4662cb80330c92 0x22a445580991555) (w 0x12c00088a70232 0x12444c3889a8133 0x336c4398fe1139e 0x292440b87ab0eb6)))))))) (q (q (q (q (q (q (q (w 0x2f0c2a5886107ae 0x26434d851700ae 0x223c3518fd5027a 0x4642cb86851602) (w 0x60258001114e 0x1a92025c0c301d5 0x1f9c40b8ae50942 0x163c30440998d0a)) (q (w 0x28dc40c8a410233 0x442682210136 0x46209ec8ab111e 0xec2ce87e50fe2) (w 0x26c342813d0c2e 0x223c000884d0442 0x1a9208cc4bf1156 0x19142c584bf0492))) (q (q (w 0x44268685114e 0x14342f6413d911e 0x506309861b03fa 0x53e1c7896d0f01) (w 0x9b444d80431655 0x40c41c82c1040e 0xa640a0814f09ea 0x22c4418873047e)) (q (w 0x88436482f90602 0x4f42cd87670f56 0x19cc43084e109ca 0x137c04786e90682) (w 0x1a8c7ea81190d36 0x223c000884d0d0a 0x81c32e41419602 0x1f14354814f8066)))) (q (q (q (w 0x5463c087871026 0xf5c58680531d31 0x1ddc3a0898707ce 0x81c43980331136) (w 0xe3441c829909ea 0x8840a88b3b0712 0x218409e85170f56 0x23c37483410ce6)) (q (w 0x3f5408c869b09be 0x442686850d46 0x36520b9cb01111e 0x16445258f51122a) (w 0xa6443d80291152 0x21cc11f8d1706f2 0xc0404581411106 0x19cc430817305f2))) (q (q (w 0x23c26f86e90682 0x44268685111e 0x2c0434d87db0ece 0x3f5408c813d0a2e) (w 0x5444dc41418d46 0x21cc7c9808b1072 0x23c339887710c2 0x1d9c4268685111e)) (q (w 0x1a8c7ea813d0fb6 0x166c58486dd0ba6 0x28c00085ef1e4a 0x5042fb85f50052) (w 0x1aa2051c1191602 0x81c0198ebb1536 0x8840a887ff1072 0x50c39e88ce82a3))))) (q (q (q (q (w 0x5a4390834b0332 0xc3c045838710e6 0x884342825102a2 0x1f6c3a4888f109a) (w 0x1a8c7ea813d0a52 0x2c242e984e109ca 0x5042f78f250b36 0x28c58080010232)) (q (w 0x292452188188117 0x17bc792808b10c2 0x1a8c7ea81410ba6 0x213458082210d0a) (w 0x608c888f0002 0x2e0c68487410311 0x341c2d988010b7a 0x3e645868a4b157e))) (q (q (w 0x23c2c885ef1b32 0x1a92045c5170d36 0x218465588a7029e 0x1f0444786851492) (w 0x625f8001102e 0x426f85771601 0x14542c88d508147 0x265208ccf83011e)) (q (w 0x2b9410b80df095a 0x15ec4548a9d11c2 0x189c1c28c17190e 0x2e3c3f887d90d92) (w 0x1fa41138093109a 0x277c408876d1032 0xc1c32480a31156 0x137c3778eff1106)))) (q (q (q (w 0x29ba09ec001011e 0x1d6c09e8291032e 0x22ac11389df102e 0x1fc418386490146) (w 0x137c77f8883171e 0x21343778861011e 0x4f60008b010126 0x22a42bd865701bd)) (q (w 0x310456287111b1e 0x6e442684a1095a 0x89c54a85fd0b46 0x205c40c87cf0fd2) (w 0x4f4453825d0a0a 0x192405188ab070a 0x1fc411883070d92 0x1bbc77f8883171e))) (q (q (w 0x404784df1602 0x127c39a40df90c2 0x368c28580990e22 0x174c25385f91152) (w 0x322437386e306de 0x220c183823101be 0x192458086ef1dfe 0x404784df10c2)) (q (w 0x26605188ab0c4e 0x142c0f1803b1d5d 0x22ac04d86271152 0x19140f140df8146) (w 0x15ec06f8591114e 0x26c04c80010bae 0x2e5a04ccb010146 0xde477e40df9512)))))) (q (q (q (q (q (w 0x1ba209ec69d0046 0x2e7a013c027011e 0xb544224141971e 0x2e9c1d541418282) (w 0x53e1ba8afc8287 0x15da0a8c11d0315 0x8247d0417383f6 0x63e20f85b68313)) (q (w 0xb142ca8d1d02b5 0x174c4d0809a82b7 0x140c3834197811e 0x10440db88dc8333) (w 0x16742cf823b082a 0xcba0cfc9090e46 0x44a0d8c6990636 0x23c419a41b9818e))) (q (q (w 0x12ec33441bd8b32 0x125441b883b162e 0x138c56389a883a7 0x21342c784f283ab) (w 0x2aa459d41d79072 0x12ec41c884d1fee 0x74a0fdc8830686 0x22bc4548b011302)) (q (w 0xafc6d186790dd6 0x12740fd83a9118a 0x8dc34984bb011e 0x19a20e9c03f1106) (w 0x26c75d41fb8cae 0x144c2cf41fd9482 0x214c00b86fd0376 0x3aec1ec83e1008e)))) (q (q (q (w 0x1f94520846f08e2 0x1f0c17e82ff0f56 0x3fdc32787c10f7e 0x12ec235803308be) (w 0x11e04d83430d26 0x2b7c4b3845519d9 0x1bbc04782b1020a 0x2e405241bb887e)) (q (w 0x194c59b402d805a 0x1a8c67240b99162 0x85e4a2881a8407 0x282210cc58d0639) (w 0x3cdc3df8099098e 0x181a11ac4c70c8e 0x26d40f142398136 0x92615c8d948477))) (q (q (w 0x212212ec9b502f1 0x1e7417a426d852a 0x21341fd888e84ef 0x6ca13ec861114e) (w 0x9fe0be85b31fe2 0x14542c8808f1659 0xae015827a8553 0x29f215ccf511939)) (q (w 0x2fa098c8990262 0x2b2c45a42d3918e 0xb5634f81cd154a 0x10cc26d80c511e9) (w 0xc1e54584890916 0x13c289850f1171 0x11bc23883b907c2 0x252c01986291142))))) (q (q (q (q (w 0xc3665b875c809f 0x10c0228959091d 0x5c12d86fd113e 0x18ac284850708da) (w 0x2ebc29780bd0612 0x1fcc1eb84270f9e 0x193425c861104be 0x6443f18139053e)) (q (w 0x1f8c18682211162 0x9e2022c8b10322 0x322205ec16f0696 0x272209cc66117b2) (w 0x1274033425f847a 0xc3e090821a861b 0x147432f869b03e5 0x384c2278b4c83e7))) (q (q (w 0x309a18bc5bb0b6a 0x315c005831d90d6 0x250c36888ae865f 0x8d4456434b9022) (w 0x92e1258e8a870f 0x2c4177804b051d 0x836122820d0422 0xbbc17b832501d5)) (q (w 0x198c0a842118d32 0x3940118725050a 0x8f41b383a71866 0x3ac1f94151854e) (w 0xd7c4a8839d0a56 0xd7e1b08362854f 0x9142b9804b05ed 0x52c134825286c3)))) (q (q (q (w 0x94e62c83f10aa2 0x1bb47f580f30271 0x4f21b1c69506d6 0x30144b4413d81de) (w 0x14944768abb0252 0x12094c5ef0d36 0x2a946d780ef0186 0xe3626983b686cf)) (q (w 0x362a1c7c23f149d 0x1bb459886950dda 0x260c4b5439d8d2a 0x1a543768c430cbe) (w 0x264c0e283a08753 0xeaa1dac6c50757 0xaa1d5c7b70d6e 0x1494657402b805e))) (q (q (w 0xfc42a48e7c805f 0x30421dbc48d1066 0xee611e828b1946 0x1fba12cc30b04b1) (w 0x67e347860d033e 0xd0c4e38b4f1bb1 0xf663758b008617 0x23c24d85990c95)) (q (w 0xf841658ca687c3 0x1d8a1f0c6eb011e 0x332c64c83e78a4e 0x93c48643e9811e) (w 0x193445587350fce 0x15f43138861045e 0x123c22e88a9114e 0xf847b383e9091a))))))) (q (q (q (q (q (q (w 0x369c21a90031b46 0xa344398d4905b2 0x1b0c1de8d31044e 0x2f0445f86bf1f5a) (w 0xfc04786990dd6 0x181a1f0c4b91eaa 0xfa64138a41151e 0x15ec33b82b31369)) (q (w 0x290411c43f3811e 0x22bc36983f5904e 0x35476043fb8136 0x26c4578b011cae) (w 0x1a2c72b8ec117ee 0xff6580809b115e 0x26c7aa803f144e 0xff61fa83fc8817))) (q (q (w 0x22a2193caf7064d 0xc9c6d98b011456 0x22bc34584b90816 0x1bac01c43e187c2) (w 0xfd201cc699011e 0x189c4578e4b07e6 0xfce01c8b011b66 0x6d44558913114d)) (q (w 0x18d21fac0af0896 0xf4c1fa8e831bc2 0xe343b18527079e 0x23c35d84d309a2) (w 0x136404d82450d32 0x208c3f286f109da 0x189c45783f31c96 0xf3e01c8b011b66)))) (q (q (q (w 0xf4e243887f0919 0x2423287630792 0x23c1f343f5811e 0x9de13b82ee87cf) (w 0x9dc0da859f1639 0x26c31382450d32 0x371c4898c7e882f 0xa4415982b5084b)) (q (w 0x6d409182db050e 0x20ac387809b011e 0xfd41f3841705f2 0xf3c34c8245007e) (w 0x208c3f288271482 0x36cc31388af1c96 0xfcc37880391602 0x1bc40d843e79b4e))) (q (q (w 0xfce25d81928363 0x138c25d8da91669 0x552213c09b0d16 0x14542c886431eca) (w 0x91434c803f011e 0x11ac11a88ad18c2 0x2c0429f8e5682ab 0x226a21ac8af0d16)) (q (w 0x226a21cc8ad046a 0x5fc66688af02aa 0xe221ec2b315ee 0x64a220c6eb117e) (w 0xd0445384bb1526 0x23c4f5828902be 0x1a2c59b44438566 0x2c0425d81930976))))) (q (q (q (q (w 0xacc0478ad51b66 0x10f4220889b115e 0x1c2222c43900de 0x2ae41148c9300ae) (w 0x21c6bb81770506 0x152a038c699048a 0x110c02b85171bce 0x91424e80710512)) (q (w 0xfc047817b0566 0x19b444d88af0362 0x2c0421a88bf088a 0x10e4037843d0882) (w 0xc8c0f38c9280e3 0x138c24a84f683cf 0x2ac17a4435915e 0x20da21ec5230b52))) (q (q (w 0xe8e446884b0746 0xf41e883c716f9 0x19bc2c88c010516 0x1ff404285170b7e) (w 0x9140478ec500a2 0xa2e34c803f00e2 0x1a6465a88e905e9 0xa2c0388598878f)) (q (w 0x22f42e28de08887 0x15e46bf82830b66 0xf341e8849700e6 0x147434c8245007a) (w 0xdcc5c48496879b 0x19b427683cd0512 0x91404786eb0cde 0x11a470781b1007e)))) (q (q (q (w 0x16ca222c0710026 0x1a646a488e911fe 0x1a6455e84228893 0xfc03884968897) (w 0x1122227c28b1c1e 0x914143844b0ad6 0x3822236c8bf0a3a 0xf3422484230196)) (q (w 0xdd401484ed0be2 0xad4236837306e2 0x4c22288bf089e 0x110c4e4851d08d2) (w 0xfc0388245011e 0xdce1458e0f0d32 0x229c44d9003156d 0x3fa221cb01079b))) (q (q (w 0xa2c221851d0bde 0x11a45ba40ff86e6 0x8361b8820c888b 0x34121b8c3750885) (w 0x190c325803d1c26 0x84415a85ad093a 0x62c1b8828f1df2 0xa2c0388245041a)) (q (w 0x1a6422280ff06e6 0x1dd42214071811e 0x1c6145807106e2 0x22ba07fc6eb0209) (w 0x4f45eb415582aa 0x1bac1ba89dd01fe 0x1a641228ba302aa 0x109c457415580e2)))))) (q (q (q (q (q (w 0x226c03881550072 0x83430240718872 0x1d8c18b84c482ab 0x23c34f80b30666) (w 0x229a106c071048a 0x84641c888f173a 0x1bcc5908fab0002 0x1a8c038808f054e)) (q (w 0x22bc345827c8517 0x1a8c3798b2101aa 0x2722153c0710516 0x78a199c2450d3e) (w 0xccc09b89b51a7a 0xac456f81851f76 0x23c14582a7055e 0x163c3bd413780e2))) (q (q (w 0x3d94457884d1156 0x164421d8a4f0a2a 0x4dc047824500e2 0xa2e4a28828826f) (w 0x29044268f4d111d 0x138c32986ab104e 0x1f143aa86a3115e 0x2c8432986ab1052)) (q (w 0x138c25f86a30de6 0x1dec45c42a7915e 0x1bcc4e28f25054e 0x1a8c457813700e2) (w 0x145c10685a4854f 0x1a8c03882a70166 0x23c777420d826e 0xabe24c8838854f)))) (q (q (q (w 0x2aac30c803b0961 0xcce40987a3097e 0x1a8c457820d1d0d 0x4dc101420d826e) (w 0x1d8c0e683168407 0x23c34f80b30a2e 0x432059c071048a 0x3f544c0410d81ca)) (q (w 0x20e46d980991152 0x22bc345808f1e72 0x26416843718d46 0x10ac4964373915e) (w 0x3c940af8372884f 0x23c56f80b306e2 0xac40388203026e 0x108422b4137841a))) (q (q (w 0x1ae42e4857308b6 0x2cc6a584d90806 0xe3400486991782 0x13b4091811d030a) (w 0x23c456812712a6 0x2ce09b8071048a 0x47654f82d1115d 0x224c432804510a1)) (q (w 0x1142f08e1c808b 0x12dc20785bd0ba6 0xa0c140809d0966 0x1e8c5208aa51846) (w 0xc5c411882711d2 0x2cc54f811d1dda 0x254c22e8b011b66 0x614093812302ee))))) (q (q (q (q (w 0x1a2c122808f02be 0x6c434c803f115e 0x105a022c137115a 0xe3434c86c5051a) (w 0x2ce6d38071048a 0xc8208ec3e700e1 0x47417b8341088e 0x1c3c05982f9064a)) (q (w 0x209c41587e51482 0x91404d8e4b1046 0x1a6401f88af0d16 0x47609b88ad0362) (w 0x14946118f1b0495 0x4dc456803f023a 0x3bb4725411d808a 0xb74075828e824f))) (q (q (w 0x92a0bbc245064a 0x2cc2e3852502ba 0xe3434c803f0d8a 0x208c3f28071048a) (w 0x92a059c8271482 0x98442942038a4a 0x5dc54f811d0bba 0x2cc78d8203011e)) (q (w 0x22bc3458653024e 0x11409b88ad007e 0x21742fe8894823b 0x80c08e88911092) (w 0x208c05987cd1e36 0x22bc3458653024e 0x4dc45681b1007e 0x27c445c40b3808a)))) (q (q (q (w 0x644d5411d8136 0x5761018f1b02ba 0x224c458811d10a1 0x22bc0ae84e30166) (w 0x22b41c681b1007e 0x1140388245026e 0x22b420580708167 0x117450a83c6823b)) (q (w 0x4745ba81cd07c2 0x1304411857b0f46 0xa1c1ae81271cd2 0xacc6d98b0109da) (w 0x22bc345808f0166 0x4dc456838d0d32 0x2ce0228071048a 0x311c08ec9b507f9))) (q (q (w 0xfc05983271f06 0x4dc45681b10d32 0x164412a40b380e2 0x29047928606824f) (w 0x5de4578e57104e 0x23c1598f3906b9 0x5de04d81768407 0x7341c98155152d)) (q (w 0x2c04093820302ee 0x114059851b11fa 0x1c4122808f0012 0x22b434c88af0d16) (w 0x3aec4264045826e 0x1a2c58081768167 0x14547dd8a4f115e 0x23c12280450ec6))))))))) (q (q (q (q (q (q (q (q (w 0x4dc456869900e2 0x11ec2c189d4824f 0x35dc790888f02be 0x4424887db0f8a) (w 0x2b542cb88251052 0x395c159817b1e72 0x22bc3458b01024e 0x1a643b185150362)) (q (w 0x1c40228fbb149e 0x4dc456808f048a 0x7c40df822a824f 0xc8c34c85c7038a) (w 0xf241e7848682ab 0x1d8c7dd81778a4e 0x1a64038808f048a 0x371c4fc884c837f))) (q (q (w 0x1d6c3e2870f1182 0x394c41288291056 0x26ac15382f90682 0x2d8c02c8e1b0162) (w 0x13b424483e10086 0x6fc56c81550742 0x3c942cc84c10546 0x1a2c122808f02b2)) (q (w 0x6c434c803f115e 0x11409380711f76 0x38ea058c137115a 0x3da441285d30fb6) (w 0xd0416d815f1ca6 0x386c4d582a71dea 0x3eec244848700b2 0x15ec0bd87630a02)))) (q (q (q (w 0x91456c82b30cf6 0x5560388699011e 0x134435b8c711085 0x1d8c457868b02aa) (w 0x1140938699048a 0x19e409b88ad1b66 0x1c404780b10566 0x1143b18fbb02ee)) (q (w 0x1a64038808f048a 0x2c60938137115a 0xf3c1fa83251d45 0x9143b1803f0a4e) (w 0x55634c8071011e 0xfc047817b03cd 0x2c040d882110362 0x19b4338849b0022))) (q (q (w 0x11409381550f6e 0x1c40588137115a 0x16429e848c82b3 0x3eec0ac89ab0d8a) (w 0x49c0aa8ad90ec6 0x1a640478245008a 0x5660388137115a 0x2ae41a0828b1ca5)) (q (w 0x5540ac84b90742 0x2c4248849b1602 0x22bc3458071048a 0x11409b88ad0362) (w 0x2fdc06a4045824e 0x3eec24d879e8163 0xc9c0d8811c81ab 0x114093803f0162))))) (q (q (q (q (w 0x11609b88ad00e2 0x2f5c7e287b90d79 0x3fc22087b70bf2 0x1a7403886eb0eea) (w 0x1fa4212411d86ea 0x1a9c19988190f02 0xbe47a3854d1a7a 0x87c0da811f0cde)) (q (w 0xa4415a8361020a 0x1dac6a180011f8a 0x14840c28f83199a 0xdd4122808f0f72) (w 0x26c45686850376 0x28ba082c0450d3a 0x1a740918aaf0096 0x3a7407987408097))) (q (q (w 0x12c66682b500ea 0x47e0228375048a 0x33bc06185e90009 0x47c1478181155e) (w 0xdd4122808f020a 0x47e022811d0d3a 0x3eb4372824d17ad 0xc1c24686710792)) (q (w 0x258c14482b51516 0x3eec08e83750376 0x1c404782450ec6 0x9a091c0450d3a) (w 0x28bc1ad8efd1506 0xf246c240278d3a 0x3eec0138e2d1742 0x23c08f87630246)))) (q (q (q (w 0x1a741ba8071048a 0x2b2c10f4027808a 0x12341558c710316 0x23b45278eb31516) (w 0x6ec7dd876301aa 0x9c56c811d06ea 0x11434e808f048a 0x3c5c16a411f80e2)) (q (w 0x30c6d089630247 0x2a946d781cd17ca 0x474013811f029e 0xdd40dd869d048a) (w 0x7344904027808a 0x258a08ecaa50a4a 0xdd4122876b0096 0x34419f404b808a))) (q (q (w 0x17a40628004823f 0x414025811f12e2 0x23c1c6801d023a 0xdd40dd8071048a) (w 0x1601380450d3a 0x8240c589c903a1 0x25c406280eb051e 0xdd434e82451776)) (q (w 0x62c4e48efc8097 0x258c0758a2f0412 0x12c068811f0ed6 0x1a74122808f003a) (w 0x9c02283750376 0x12e03880051f76 0x4f419186830051 0x3fc1d087b708aa)))))) (q (q (q (q (q (w 0x1402586eb0eea 0x1a740388245004e 0xe2002c04506ea 0x2b3c03886eb0f6e) (w 0x9e0228375000a 0x124410b83550d51 0x34426d84330916 0xe617c86850972)) (q (w 0x12fc34282170d51 0xe4244849106aa 0x386c000897105f2 0x2b640a38e2d1cea) (w 0xa240388cad1f76 0xdd412280050566 0x11434e81bb011e 0x3e5a013c027115a))) (q (q (w 0x3bf407580190186 0x5ec6568289004e 0x1a741ba80050566 0x16122808f008a) (w 0x316421584290919 0x9e34f85b1198e 0x316201ccbe517fd 0x1a7c66385b71a56)) (q (w 0x71416d8c1e808b 0x3c40138039008a 0x29341c788890082 0x8fc56c800516e6) (w 0x356a013c69f011e 0x208c40988ad0d0a 0xde44578a890d9e 0xc7c3cb85d30072)))) (q (q (q (w 0x18f47dd8c2305f2 0x23c1a08005004e 0xfc45686850d3e 0x308c01b8888804f) (w 0x2b6401383151c0a 0x9e34f808f047e 0x1e424d8bdb01a9 0x147467240379f76)) (q (w 0x3eec04780bf107e 0x2872022c3650a62 0x5242e980571a7a 0x107417285bd0b76) (w 0x21cc0478ad90a46 0xd7c013869f000a 0xd944578531115a 0xde47094045808a))) (q (q (w 0x147402280050072 0x12e0478fbb107e 0x12fc4308a49111d 0x1a2c6e480a30696) (w 0x9c1a088ad115e 0x23c7dd883f0a3a 0x16da038c045000a 0x1a7c1058e8311d2)) (q (w 0x26ac16d85b681d7 0x3c44a6805911b2 0x381c1d080eb0052 0x114002812b00e2) (w 0x23c7dd883f11ce 0x1bac3db404b8096 0x3fe2f2888e81d7 0x218a082ca5f111d))))) (q (q (q (q (w 0xf5c08288651ee2 0x368c03c849b116e 0x3eec439804100d2 0x41645686850a02) (w 0x10c08ec0ff10c1 0x22b43428873020a 0x3ac4568105897e 0xd04002804b06f2)) (q (w 0x2fc4738045004e 0x23c7dd883f0a3a 0x21843ad8c8e8097 0x2f4c39888250086) (w 0x3543458e53091a 0x352435d88af0852 0x1443987b701d6 0x3eec41f851d017e))) (q (q (w 0x41208fc2f9011e 0x47c456807106f2 0x147402585b105ea 0x23c47380bf107e) (w 0x9c1a0869f000a 0x2aaa025c0451f76 0x1a1405181ad0696 0x1c60028a89115a)) (q (w 0x9c1a0841d1b62 0xde403841058096 0x1408285bd0072 0x148c02280270682) (w 0x23c0258ad905ca 0x1ac41c40718d3e 0x96c0ec80170dfa 0x218425e8ca10466)))) (q (q (q (w 0x10c5e988a704f6 0x5e05a80d308b2 0x39c7b9849b0221 0x2a642488a0c816b) (w 0x174c7c340e7878a 0x229c00b80e70b7a 0x26ac3a784590e62 0x8b429183b310e6)) (q (w 0x1d9c3ad869f15b2 0x1f144138a41104a 0x2a2434586d11052 0x23c07588af000a) (w 0x57c6af8574802f 0x218444782931a8a 0x16ec2e986050796 0x5c35b8dbf0b6a))) (q (q (w 0x1b444138a41016a 0x22bc0958a890d16 0x1c43db80eb1602 0x9c1a0800510e6) (w 0x8b429180451f76 0x12c56c82e505b2 0x27da00bc69f011e 0x208a022c1cd189e)) (q (w 0x2a24776804b8666 0x28c3428005115e 0x51c0454071915a 0x2204045cf3300ae) (w 0x3c5c0388db10bea 0x7342928009004e 0x5c61188e90d3e 0x374c2e98a1c80e3))))))) (q (q (q (q (q (q (w 0xc641cd88af11c6 0x22b4038835f06ca 0x9c002887311d2 0x149434f808f16e6) (w 0x1c600b8c23039a 0x2112004c0090f65 0x9e205ac85d1d76 0x2d41178cbf04da)) (q (w 0x2904004815d02be 0x188441288270ece 0x1a2c58086050dae 0x36c456588af1512) (w 0x32d421485d306be 0x22d462e802f1b7e 0x734611804500e2 0x9c00b8b730a4a))) (q (q (w 0x1a7c0028873011e 0x3ac04540098682 0xe465988810256 0x6c3b080ed000a) (w 0xb9c56c85250f3a 0x24174869f011e 0x1e8c4118eec802f 0x24542078b01096e)) (q (w 0x22bc004845d013a 0xd9454485311a1e 0x23c5b98005002e 0x15c79940278d3e) (w 0x14c41af80270be2 0x1e7400d8761002e 0xb9c56c82e90a4a 0x5e34f808f0012)))) (q (q (q (w 0x293c298836519c9 0x5c3b1851d1f76 0x1a7c047800905ce 0x30ac215848c804f) (w 0x138c0fa402f883e 0x9c4038cdd31e6a 0x16dc695801f03da 0x36c44578dc9005e)) (q (w 0x147452782dd10e6 0x3b401c88ad0ec6 0x5c7dd80350156 0xba404782e715b2) (w 0x9c002869f0012 0x22e7b4848c805f 0x136c20c8d2b0b6d 0xe404580ab005e))) (q (q (w 0x293c00280ed004e 0xb9c56c80350ec6 0xba400b8fbb011e 0x63a017c69f0012) (w 0x3ac46c84d10256 0x9c01c808b005e 0x3eec01a80ab149e 0xba40768ad9002e)) (q (w 0x14047800905ce 0x136c04540098d3e 0x3eec31f85171572 0x2434f801f15fa) (w 0x205426d848c802f 0x23c00b883f1646 0x2457e8fbb0d3e 0x12344028f68802f))))) (q (q (q (q (w 0x2bf47dd869f011e 0x30bc00b40278012 0x5e004869f004e 0xbe21b842b0b6d) (w 0x33c200bc027002e 0x353431f8523006a 0x264c2da8c591a92 0x136a013cafd0d3e)) (q (w 0x30bc017802711b2 0x9e00b80090d3e 0x126c64c8b631441 0x239c2de83c5090e) (w 0x3eec34f863f047e 0x9c00b800915fa 0x2b6401a82f6804f 0x1a7c0478017004e))) (q (q (w 0x9f200bc00915fa 0x2b0433882290352 0x9e22b84ed087e 0x10bc00884030d0a) (w 0xe54362848d115a 0x3a342d885a901aa 0x2ac40e580ad0052 0x7c52782e3183e)) (q (w 0xd400b81c50156 0x14740028fbb15b2 0x23c0048afd0ec6 0x100c013402f8d3e) (w 0x122c342849b0022 0xe842198431115a 0x307c0148ab1005e 0xd417180ad003e)))) (q (q (q (w 0x2b640e581c50156 0x3a342d88fbb149e 0x2457e87630a3a 0x5c002869f011e) (w 0x3eec01b8040804f 0x30f41178fa4805f 0x154678843f1e6a 0x9401780431112)) (q (w 0x293c56c800510e6 0xbe43b1851d1f76 0xbc4068801f0972 0x22b4342869f004e) (w 0x2bf400b81c50742 0x19e2012c08f0012 0xbe047839f074a 0xbc01bc4ed01ed))) (q (q (w 0x386c2408cf1087e 0xbc47dd8ad91112 0x7141d0869f004e 0xa4047800915fa) (w 0xe600b81cb004a 0x3f1402ac6e919c9 0xe8401280390082 0x293c56c8017038a)) (q (w 0x2bf43b1851d1f76 0x2434f8027011e 0x1e40798054804b 0x9406a8fbb149e) (w 0x1d8c28e800515b2 0x23c0048afd0d3e 0x33c421f8ce48073 0x293c01c80411112)))))) (q (q (q (q (q (w 0x147456c80271f76 0x2457e869f0ec6 0x4947354039811e 0x14c44578b010d16) (w 0x12446d180390eea 0x35400287630a3a 0x1a7c0478ad9004a 0xa201cc00915fa)) (q (w 0x44c020c45701ee 0x72c3ba853109da 0x31c421780270b62 0x386c02c8a4f090e) (w 0xe42018fbb0912 0x9456c80d5002e 0x2457e87630a3a 0x10202ac69f011e))) (q (q (w 0x2b2c21f802f09da 0x10bc70d840300aa 0x84c243848918e2 0x9c17880250072) (w 0x1d8c527851d0b62 0x72c7dd869f15b2 0x23c0048afd002e 0x10dc21585b2804b)) (q (w 0x2054013c487125a 0x205201cc531005f 0x1a7c01288e70a62 0xffc02b8eb48083) (w 0x7c06580f70052 0x72c2d5843702c2 0x10fc276853105d6 0x239c01c849b0a8a)))) (q (q (q (w 0x18fc34f8017038a 0x12340478005004a 0x2457e8fbb0082 0x7c768802880ab) (w 0x1542d9841b083a 0xbac0e58041091a 0x126c2a2843f09da 0x5c0e288e70072)) (q (w 0x1a7c0048afd1f76 0x23c00280250c7e 0x21344e8892a8083 0x15643088a9114e) (w 0x5841ff80571019 0x3dc014841d0b66 0x120c64c801b018e 0xe424d85450082))) (q (q (w 0x14298843f09da 0x2bf40e58fbb0d3e 0x8fc31f808f0012 0x5c01282eb11ce) (w 0x2a2402b80708073 0x58437483ff115e 0x21cc456881515de 0x2bf47dd869f000a)) (q (w 0x8fc31f808f0012 0x16ac01c802511ce 0x2a7c02a4041802e 0x121c74686710352) (w 0xfdc1e183ff0022 0x17c3988de110e6 0x171411484ed02fa 0x1edc1d585bf11b2))))) (q (q (q (q (w 0x1402180410eea 0x72c0e28fbb0d3e 0x8fc31f800915fa 0xe401282df11ce) (w 0x55a020c0170b56 0x36e202ac8ad0eea 0x3f0c1f580550d46 0x18fc004869f0e4e)) (q (w 0x5c2d5802511ce 0x28c67e888e80b3 0x12e41d088af115a 0xf0c228848d0dd2) (w 0x14439808f00b2 0x2457e8fbb0d3e 0x944738017038a 0x374a02cc0410072))) (q (q (w 0xffc24680570742 0xfac02a40718786 0x1c43938fc31a7a 0x7147dd804100b2) (w 0x239c11f800915fa 0x10600b85ab004a 0x1cc202ac49b0fa9 0x22a202cc025047e)) (q (w 0x39ac41287cf14d2 0x19b413f8d130c4a 0x3dc06384890ce2 0x1a2c02a85450022) (w 0x2c044578a8909da 0x21cc3ba87b70756 0x2bf47dd869f000a 0x8fc31f808f0012)))) (q (q (q (w 0xa401c82eb05be 0x7c1eb81cb0082 0x1640e28fc307d6 0x239c00b85ab0e4e) (w 0x1c9c7e18db9004a 0x94473863f0d3e 0x26fa02cc0170b56 0x3d475a80718cda)) (q (w 0x151407b84ed11de 0x7c24d80cb080a 0x1a7c0028437004e 0x2457e81c51f76) (w 0xb7c11f863f011e 0x72c020802905d6 0x239c02c83c3002e 0x1c42e84079804a))) (q (q (w 0x6c27688ef01ea 0x151464c81b901ee 0x1234243849b080a 0x3eec34f800500f2) (w 0x23c0048afd038a 0xbac16f823f0c7e 0x72c02080290072 0x239c02c83c3002e)) (q (w 0x151407b401b804a 0x13b42468055018e 0x6c3ba83ab11b2 0x10401480590786) (w 0x72c7dd869f000a 0x18fc047800915fa 0x9417582df11ce 0x1a7c1da401b802e)))))))) (q (q (w 0x8a40d9827c8083 0x23bc02ac6710cda 0x16645686850022 0x3dc06580c70919) (w 0x1514020805909da 0x7c014891f0936 0x23ac20d841d02fa 0xe400d85b31196)) (w 0x7147dd869f000a 0x23c0048afd0396 0xb7c473823f0c7e 0x5e00b802505d6))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12885925983),(1,9298185936131316842623),(2,1532087),(3,107214867234971),(4,129206912016571),(5,959373385405841557),(10,309521885453314471244692078612),(11,130857656033467),(14,16913244333),(16,1058473471217803428),(19,5111786262079620891689513607905476),(21,93696104730989123407618067),(22,1270046982769172501),(23,5111786262079620891689513607905475),(25,1736821),(26,106663500800149),(27,9371801761345254408342),(29,958539),(30,116011497177239),(31,16980074677),(34,1058467421152043171),(35,579406716516991581757423149081),(37,210564866326622),(39,4650023916408677975157341028775194087693631532),(40,140754468823269),(41,1067482319739986101),(42,349848160594362917918307047268459278737530),(43,130307900358885),(45,1148547663124029642),(50,3947941034184375779356),(51,1139545960152047797),(55,121510263480489),(58,89620802109591),(59,107214598766743),(61,945855710333045834862811856990),(63,4686004479955757916201),(64,4686004476656820281385),(65,74357645814464607665275043),(66,9335160516013352173746),(70,9335083931726922555545),(71,247),(73,140203102052521),(75,1040448624193347737),(76,1024095),(77,1917039),(81,15771607135),(83,9298194946629509234856),(85,873801142919995547),(86,873801142920011931),(87,107212988186779),(88,8523422699879124074665),(89,202321414701121),(90,13577668428346006814772),(91,209463274078233),(92,569521331529015449175211081813),(94,767558491468936445948074541103),(95,9076856556085707292859),(100,9297996781644740804696),(106,990909029030314137),(107,93696104703966975552135199),(108,9445872505653001093288),(110,563010433540931672),(111,9371765743543955390523),(112,124825059142337090847719446),(117,1148557008972718267),(125,106390084235487043775725593),(127,58033051577010363539300372),(134,88521156264087),(135,9408897948861582450856),(138,3763586174641670250533),(140,619039843558341050225277698216),(142,58035080732385765629550612),(144,633902378359595169533687972022),(145,5111749109974135031097265919123612),(148,1148547113099608227),(149,1144028117692047542),(152,5071179350795103346101100672778392),(154,93091568047714663261380649),(156,77380661420819881519407262),(160,58035080926042200082284603),(161,633883637795502614265554337952),(168,4178654280033674109586094586896536),(173,636371004071352799089283842184),(176,909835989534859443),(177,8449473576404574814344),(178,11806208975238712434729),(179,11806780997269889998907),(181,77380661353286230221521079),(184,9445881510653232668865),(185,77380661353286228275290280),(186,495454789661270057),(188,495453139924385880),(196,100067035119783),(198,1148534466165514392),(201,8486529150702836219989),(202,140753059193015),(203,127558852591727),(204,166077403523387689947360486587389721329705),(205,69823915646399280080822425),(207,19608465969720683743489849883845951506),(208,140752991887513),(210,76473634938154388731371672),(214,12080619637),(215,27808540770860408785731616),(220,105563922038933),(222,23386869886714558034617218247010699390987412078760),(224,140754602672239),(225,9335178531510299402421),(227,1139545959950721177),(228,98964436009064),(231,77682892826207030642688150),(233,626461739662272072376635629623),(234,572005535550201888),(235,92369178034241),(237,77380661434353223074324663),(238,4990047236500454897061466631118984),(239,77380661434351021567942824),(241,68727262265448),(242,71939646596757716448125064),(245,619039843521447547234048868504),(249,1153061708111872231),(251,69827377922073),(253,2474709017822368122600645051473970),(254,233661924909097),(255,11806488200064876847145),(256,5152358506811318336496582952034454),(258,77378373745326615359168672),(259,125908377051289),(263,2832534963458777038849319417614613948122153130),(268,30528992921485734199074857),(269,9408979025752254890190),(270,1657385142991560745),(273,22971951976621062603735068),(274,77682818958153849293316249),(275,140754602934383),(282,1024085),(284,24697978984),(285,1026913082406764654),(288,631420452950751891107704324258),(289,810716658712412248),(291,127557644394649),(292,75566387076544513810170023),(295,8006846300271074410571),(297,584376917884791657618050867381),(300,762606125446892033885715275796),(302,8412471962828402294872),(303,9224430509774895243445),(305,9335110963770651222184),(315,75564800543957036473540764),(318,8412580087707332485242),(322,855785096552431766),(338,11843769077495245381657),(340,8523427202928928522408),(341,140203504623791),(343,1245273),(347,619044377251584082413218054306),(348,9076843046387410624711),(350,139100972507239),(353,77380661164105355500970137),(359,1585372632151998489),(361,609137532169891135104952524948),(363,563001636373880885),(374,855787295844155546),(377,9372081031804976890040),(385,633901773416957429610569990296),(386,93091568020694714965794841),(389,36874635840718390211903514),(390,9335160503366552297624),(391,42540468506039465927860318935052665014),(392,228704727564376),(393,633901773896640328971605983412),(398,621517536435331903864467529876),(404,38387748627754820164919355),(406,9445881521098928734398),(407,41709335873301198049095646175473107125),(409,229256563998814),(410,5192923331761203860032088981323956),(411,140200686084277),(412,9408979013654875119784),(414,111225012678635772398780444),(419,11806208973589243666463),(425,77380587633866129219944636),(426,16913301621),(427,4665481626611654494922750465073301),(428,93696436745360302324047897),(430,9076626847212990914712),(431,113262651236539),(433,77078356057342739045867686),(435,1058468520730779811),(436,77380476854310947268239528),(438,77078356106904328266588341),(443,864791195288797241),(445,9408979019155050913975),(446,1585315453050822687),(447,932350688801276086),(448,25503432932),(449,792339660444930361864583913525),(451,2064469),(458,1022438076189417620),(459,1139516820744962200),(462,1148557008570065089),(464,139103053717676),(465,524944611295133351298407792724),(468,1148557008704356545),(470,8597052037542956105888),(472,77380587377133459514654880),(475,626473226191728028211454845076),(476,4990042278996239864870197674573974),(477,495453139521536008),(478,1153061707843354811),(480,129660910084843282132140099),(486,15302557790),(489,66498779337643691852857500),(490,140752992034911),(492,17249050719),(494,118780688330212771570614290),(500,25704562798),(502,4612181471567177850939),(505,1035953265466654805),(508,3800349060048760324114),(509,1144042955192647742),(516,180326685646918),(529,9445872513898197254300),(531,76170481069496849223213252),(538,1585406721039466588),(540,2064596),(541,1044962121438879927),(542,5071189255524306447185589386363037),(543,140203706032315),(545,17047519444),(549,633901772826621074210498764978),(563,99517145047188),(564,14228807843),(569,1108013065977733273),(578,1139536614638919861),(586,14228324441),(587,8412670159699880116306),(593,1585319299999031321),(595,1153061709118292126),(608,1108013065977651353),(609,115459500142646350010302574),(612,1148544910854889647),(614,38387748627739974811689001),(615,93694149362605961423142934),(618,37783211800348677456191513),(622,631423777644419867465903194294),(627,314473646569839824157507305497),(628,12483739699),(630,2080991),(664,139103993241793),(665,4649955852125450542671042760781482283963662404),(667,70428378623756191166537896),(669,140202229637301),(673,1630370142498906191),(674,9224480046620137947287),(683,4665330580999723262911285744295977),(685,3800484176835083935785),(691,11806208975238511108125),(692,619044377177819624116650918055),(699,140203504943297),(703,3800484193329973207122),(704,6936791016167085154457),(713,9076838541686392299686),(742,1135006073419399233),(747,140203303379125),(748,25503236221),(749,70126147164355531113824423),(753,58830785126485),(754,37783433282878050377572372),(755,71335294344899594626162860),(775,9335110974768318029992),(782,42540468488669916706724356059891671081),(787,1917051),(790,20273120547284908781240660139801239590),(792,4612235521359910502488),(793,1044962121438879913),(807,3394493677627224023065),(818,71939646596768712168497321),(820,2474746156628341653225581362954290),(821,623985859952658711299098132536),(825,37783433282878050847334441),(830,4058747622507420246057),(831,481940689828356137),(836,1630372891277959242),(840,9445872513899808063691),(854,309521885453314471244692078628),(855,20273120510146707602679252442516201513),(858,1139516821349032104),(869,475425196851623680152498552926),(874,23690330216),(877,77682892826165798889537686),(893,1035953272848670804),(894,218257487577106),(895,210562785706072),(897,15348186516967706411078),(898,13134604255219358687267),(900,4612140914429103874089),(901,28522119216),(902,38387748497132286344765465),(903,3547457),(905,13208922725544896036974),(906,9335110974768183673018),(907,2474746160557461287975462441091122),(908,1153056759906476201),(910,3947941027037617307676),(911,217708537167902),(913,124826092412252981700476978),(915,1031441426213814467),(916,3186967),(919,139652205379639),(920,15302295669),(922,127243944051482240049889330),(930,1139536614102032565),(931,38387896201692564219666454),(932,3449129),(934,1585372632151998552),(940,3416373),(941,3449141),(943,19275672138467955724214219629283131412),(945,9224480046622218535074),(947,3449143),(949,104465887043750),(954,140204713033918),(956,14093884496543291547703),(958,569510453373561912382741987430),(964,1252017190694215701),(965,3383643),(966,3514715),(968,209463274078296),(972,3449161),(976,14093884489946221781051),(977,3416411),(978,126035018231867610875183154),(979,255922915839867008887221528188940593045586),(980,4612100383681926307882),(981,3449173),(986,7859263334439393239193),(987,1153060608600088763),(989,31133566367625808347283497),(994,3514721),(995,4353913543736966160434),(999,3449189),(1001,9335110974218427859112),(1002,626468692387845065625761702041),(1003,33249297426094275942604841),(1005,3449191),(1006,1108013065977659545),(1010,3416427),(1014,8744675526429528965284),(1019,3800322046149255421993),(1027,68915560935102388437794964),(1031,14020552415698735562811),(1033,3416445),(1040,8560320691626841645225),(1055,9076856554436439851195),(1059,1108011416911618217),(1066,54407270116245668778098753),(1067,1153060608600088757),(1069,209463139639321),(1078,1040457422299635881),(1080,14094267337701896216660),(1086,9335110974218427859130),(1087,8006846301925039898773),(1090,210565000396903),(1091,115460902140231947941298235),(1099,5192923314532166044423979049222296),(1100,1040432131384565912),(1104,1053968770869780564),(1114,9224435015573143109795),(1119,1153060608600146107),(1121,9076676386809898647704),(1122,127008090005673),(1127,215509513912350),(1128,139103590588597),(1130,1040448624126238873),(1131,11437553315291949621270),(1132,139104127639708),(1133,3383607),(1135,60480321003605),(1136,1612347497383387177),(1139,13020651699),(1140,1139541013624758459),(1141,71335072983970160288563362),(1142,1148547113099608242),(1143,77380661366775036589334682),(1144,633902378359595184929468006583),(1145,37783433336941040001318980),(1147,31132717844420014532444178),(1148,579425458483194352748829589560),(1149,19608344267834515087767680674813067302),(1153,140204712665275),(1154,1711436586065338421),(1156,3383659),(1157,37885472626030659617645009901913260082),(1160,2535603292888287698282355087573024),(1161,13355992209000575574058),(1163,131404995608734),(1164,38884584276626822695322594395591966770),(1166,7768455067109108246926667681275929),(1170,5071184301648123405571903937028244),(1172,3383655),(1175,9445872513899807908021),(1176,100617462005910),(1179,140752992379096),(1180,619044377251525518025674735765),(1183,1139545961225789623),(1185,3383679),(1191,1139545960152047800),(1197,1153056759906574505),(1198,140752992084137),(1200,14020088509750529499195),(1202,71335183677961896317067420),(1211,11843264594621984317481),(1212,140751985369269),(1213,1724947383068590112),(1220,1148524020133961878),(1221,5152351080682461322716897906999454),(1222,166077403523370356972646836448270668455977),(1228,202317119676495),(1229,5213205735924504865740070982402244),(1230,1724948484660822076),(1233,1153056760107802777),(1234,1139545961225789621),(1235,959366788336124057),(1238,1148557008100139191),(1240,1044962122512498852),(1241,15436906601),(1242,15302197353),(1243,633895727164397243246023319712),(1244,1441187618913329177),(1246,3947941025937434574866),(1248,819754098428944425),(1249,626466575439337518188859728020),(1250,140752857784489),(1251,11806208973589176557600),(1253,93696104744503220824875030),(1255,75566313352632909486923959),(1256,15436906595),(1257,427446162912244386470158854985494244532263),(1260,103366375415972),(1261,93696104744501571624558614),(1266,1071983718196240547),(1267,208915598884980),(1268,1153056760107802793),(1277,1711436584656052283),(1278,945824577910340333719836385335),(1279,4685995459012809203767),(1280,8449527626198112706716),(1281,3137847),(1282,70730646787499310637891640),(1283,314473645684265486637397852198),(1284,193520355475541),(1285,108202919607636519910039593),(1286,12987372602589172170840),(1287,12986931216839736827929),(1288,619042261631404247767808622746),(1291,609136625549371954367877677222),(1292,13208400240362920927302),(1295,314474553264303626417764794428),(1299,25703596136),(1304,9445602264933259935904),(1307,1711436585663029340),(1308,1724930340504141856),(1311,15435898921),(1312,3481969),(1314,8449568153646822359188),(1315,77380661434362020241457311),(1322,116560312819764),(1323,623987069653349679364358611097),(1325,9224412494276874133685),(1326,38387748699820661211217982),(1328,140202229637304),(1331,68727262265385),(1334,140204713033950),(1335,93091568025199964062130212),(1336,8560320675133361815716),(1337,128658296316003),(1338,102266796671027),(1339,7969952822024561991833),(1343,24696938599),(1346,572017632795385911),(1347,1139527815861174425),(1348,17047142519),(1359,126459139391593),(1360,1153056759906500777),(1361,10805797016),(1362,1058450378654703779),(1365,25502392436),(1368,125356406562981),(1369,139104060186811),(1371,55531646189653),(1377,1148524020133961894),(1382,11806208975238779543577),(1384,75566645434563581378683050),(1388,9224480051570020999346),(1390,463921343516450841),(1392,1720444882952609847),(1393,93696104730990772742447142),(1396,945855710333045865099717197918),(1397,1585318752055468057),(1398,1657453321169076248),(1401,959372285894140040),(1402,1108013067185840294),(1404,7859182271295569412253),(1408,2080863),(1410,193520355442773),(1416,2576158208575498247632319557328949),(1418,1153056758765650072),(1420,140752992379033),(1421,1736793),(1424,140751784042649),(1426,9076843046387410550950),(1427,16980074548),(1428,116559507513384),(1431,105564391415872),(1435,38387896309799848615051349),(1436,70126147164355531113824418),(1437,1441187619047546905),(1438,126034870648902874477248562),(1439,26642898978),(1440,193520355475481),(1441,9445872513899740963004),(1445,524944611959342265681901527099),(1448,8117526774614708166811),(1449,15705342051),(1452,1144019870952112191),(1458,2474746160557571981953452359598130),(1461,14564368408),(1463,15385134048310855286810),(1464,633902378359595184929468055738),(1465,9224480051569819607203),(1467,11806208975238712434713),(1472,633902378470226107574183706792),(1474,210562785706069),(1477,23623090261),(1478,25703465045),(1479,229256563482677),(1480,572025876112662581),(1482,24696594473),(1483,9371756729744275439675),(1484,15302484165),(1496,93091568047718511753240595),(1499,108203214782563847118823462),(1500,36876591398277478443819058),(1508,591805464076872770557117251720),(1512,130307900350620),(1513,864791196094103609),(1515,16040845470),(1520,11806208974139200823337),(1521,1153056759033962649),(1522,140203773485214),(1523,93696436785893249061896230),(1531,127007888580761),(1533,42540427933788688937144552583939440820),(1536,619041354937053067384743846050),(1540,6491133679293981454720253359964205),(1544,609136019352261012152649007254),(1546,1950094376940412953),(1548,11806713380046446755896),(1550,21542797360),(1552,1148547113099509926),(1555,1130506872912519316),(1557,13826089157),(1559,9224367436838580076701),(1563,77380329289373803049451673),(1565,93696104744503220824875046),(1568,140203236270249),(1569,1148557008704118959),(1571,127007754477737),(1572,1153060608600146101),(1573,9445872513899338309819),(1575,15906611389),(1577,3137883),(1579,1044961019980849315),(1581,8486326532155280474271),(1582,1062978718233223331),(1584,128658162311253),(1585,15975173135897138233392),(1586,12987651858753498316884),(1587,77380587534774289812488357),(1590,619027450555939877247706792103),(1595,1720444884563640414),(1603,140752992379064),(1611,127008090022057),(1612,878300893853974677),(1616,93091014622876103306788884),(1621,25502392421),(1628,140202028310681),(1629,127008962707640),(1641,193522570338392),(1646,8449563650047194980504),(1647,93696437024585678647124006),(1649,9445872502353325154473),(1650,139654890045668),(1660,314474553264303617621537333307),(1663,11806479192865823457325),(1666,107212988154007),(1669,9224480051569953775779),(1674,12101532543345467449352),(1682,6862999535720380473462),(1683,202317052551247),(1686,1153056758832758937),(1689,1153061709118160991),(1691,1026924630970245282),(1693,9445840978256586244289),(1694,125356406186101),(1700,139101912670395),(1702,112163139592379),(1707,9445872513896586518699),(1715,13020602547),(1720,97318457376933),(1729,9408979023552694599858),(1731,140201558532279),(1734,4612208471722250657818),(1739,9076870067985375895718),(1743,74357387487964138539524244),(1745,15436529783),(1747,128658297356387),(1748,15436079223),(1750,9372081031806050631864),(1751,1058450378587398298),(1752,140201558532283),(1753,17047535735),(1757,619041354937035044741709250732),(1758,70730646521753942979231792),(1764,139653413257335),(1766,1135019818925662394),(1767,77378373745326615627628704),(1768,13826056389),(1769,138553767395445),(1770,68915892985504563731906708),(1777,41543162098845817585492202763215798434),(1780,139102718009527),(1782,864793395117137981),(1790,8707921672961711890605),(1799,1736787),(1803,9224435015574619766959),(1804,7822284278442500808763),(1808,93700237387201062685179960),(1824,8523251547150365376687),(1829,115461049885321323726422110),(1832,945856919258847435093477081182),(1833,1720501510016548926),(1835,14094366441079263150174),(1836,990909030104211609),(1845,945855710333027820464302375006),(1855,12483723315),(1856,1153056759906377881),(1871,1035953270701187124),(1872,9408979023553231634622),(1875,13356478662632524308554),(1880,824257148703932567),(1881,5071211538445124444651609642148008),(1882,1135037413527888044),(1885,202317522018345),(1886,20273120547284909150279138700817891378),(1888,8634103152776307867758),(1891,564564737845572516420505993272),(1893,140753059111093),(1898,75566571647587285131018405),(1904,1148557008972775605),(1905,574473698252265855907775398024),(1909,1062975421308903593),(1910,945857221305749329620755202142),(1913,13577857572928991584321),(1921,1031448571629945001),(1924,138554371817629),(1925,14094447449247102910558),(1932,72241877939066984071413896),(1934,810740296265965623),(1938,15436415081),(1939,8486533698288767803528),(1940,7822284278447064383545),(1941,767591740213023276102954287163),(1942,4624914332431003841494180722098260),(1948,1108011416710095001),(1951,115461049885321323726422078),(1953,1067478468093321378),(1955,9298226494917047722164),(1959,9076843046387410657446),(1962,139102986444987),(1963,139103724642473),(1971,1153056758832636057),(1984,1126026914529992867),(1986,13614246626032509296714),(1990,2878034384807786717212),(2005,1153056760040693929),(2012,959372835650158749),(2013,14295916706),(2016,873797844385079445),(2017,909835989534924979),(2020,1058472918307455145),(2022,16913170525),(2023,125358553464925),(2026,2064477),(2042,1720444884563271739),(2043,193520221036569),(2049,1736797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1835613 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fc47383c51bf9 0x239c508883e8037 0x91c4da40258d3e 0x1403b81e30af6) (w 0x374c45680170ba6 0x1a7c0478ad9047e 0x19d42bd81e28073 0x174c0478be50db6)) (q (w 0x3392020cdd3115a 0x13b407b80290be2 0xe4020c04100b3 0x122416983a10196) (w 0x385c00c8ad9047e 0x2400b80250a46 0x245a01cc08f0d3e 0x11fc065816101ee))) (q (q (w 0x3e44bd8f0a80e3 0x1c436280d3115a 0x22bc54484ed1602 0x2b6416f8e170ba6) (w 0x126c2a284910b76 0x94291869f0072 0x23c0028009002e 0x41c02a86e680e3)) (q (w 0x2ac423f80d301d2 0x101434287271f86 0x16c5f285f5115a 0x126c008807101d6) (w 0x16ec70b82df0072 0x9456c823f0a46 0x1a7c0478009002e 0x30bc24640398032)))) (q (q (q (w 0x1a7c01c83c50b5e 0x23c0048017004a 0xa42f780368073 0x2b640b08453080a) (w 0x23c0048017004a 0x2f9c44740298d3e 0xfbc2418040806f 0x15140e585af0052)) (q (w 0x17c06382ed0d8a 0x1401c80cd019e 0x9456c823f0a46 0x1a7c0478009002e) (w 0x229c1f588ea8053 0x204c0e28cab003e 0x1b3417c882305da 0x22b47ea8649143e))) (q (q (w 0x148c00b85d30012 0x23c56c823f10c2 0x2c040028a890d3e 0xbb201cc8af0d16) (w 0x10635d83a1038a 0x3fa02ac7b70faa 0x3f5401c86851972 0x154456800510e6)) (q (w 0x8fc43080090936 0x326434f808f15b2 0xa456c823f0086 0x2dcc0048017004a) (w 0x136a01cc08f0d3e 0x156244848b07d6 0x16407c8a390d99 0x10142f788af1512))))) (q (q (q (q (w 0x106c70b816108a6 0x11fc26d801d11d6 0x5c2e980090972 0x1a7c2a28ad9047e) (w 0x1a1405180050a46 0x76248808f115a 0x6e1f5801b003d 0x72020c0410f6d)) (q (w 0x122c24680410936 0x2dcc01480390036 0x2400b802515b2 0x21fa00dc69f011e) (w 0x762468487019a 0x741f583ef0ba1 0xbb40f78c4f11d2 0x2b6411f801b0b4e))) (q (q (w 0x23c00b8009004a 0xfa4366401b8d3e 0x22bc5448b010d16 0x174c00280a917ca) (w 0x9f200ec0170036 0x19b41d381b30d0a 0x9600888ad0ce2 0x22bc54489431e15)) (q (w 0x3bc55586e71022 0x94456808f015e 0x1424d80a31546 0xb8400b85d30012) (w 0x8fc6e988ad0036 0x9634f808f15b2 0x22b434284bf0239 0xa611f800510e6)))) (q (q (q (w 0x11cc1d680e3015d 0x12240218c990052 0x236400f81e9004a 0xfac1f78f43003a) (w 0xb8411f8b730012 0x6c34f808f15b2 0x121c060887e803b 0x8fc00d801d091a)) (q (w 0x7634f808f15b2 0x30bc46c843709b5 0x23c56c82eb003a 0x76004801b0d3e) (w 0x12d400fcc530d99 0x22bc5448b010d16 0x1425c84db01d6 0x2741e980170ba6))) (q (q (w 0xf1420d840f047e 0xbac291801d0b76 0x6c34f808f15b2 0x946178b50804b) (w 0xbac00e85bb078a 0x1a7c0478ad90a46 0x213200ec01b0012 0x19b44548ee30aae)) (q (w 0x34dc67287b70ce2 0x14746d180bf10e6 0x239c2d682ef000a 0x2c04457868b0012) (w 0x4400b80ad17ca 0x6c01a883f072a 0x23c5b9801d01aa 0xfc67240258d3e)))))) (q (q (q (q (q (w 0x147405f80250053 0x740568be5107e 0x1a7c0478b730036 0x352426d4025802e) (w 0x22b46e98a1e806b 0x2c04014803509a2 0xbe445780051b46 0x2f9417780250972)) (q (w 0x2ac056851d0b5a 0x7447380bf107e 0x1a7c0478b730036 0x6e00b85d30012) (w 0x36bc55280c30245 0x11412985d8803b 0x1e3440d8aa50c7a 0x28c62e840f096e))) (q (q (w 0x36bc04e868508ba 0x22b4004801b1f76 0x1e2c25f84b2804b 0x2f441aa86a71022) (w 0x30c17c845d004a 0x28c3428daf013a 0x6c7dd8aa5115a 0x7c25b40258012)) (q (w 0x28c34285d3081e 0x2674776401f915e 0x3172014cbd11a7a 0x22bc5448029003e) (w 0x28c012801d0aee 0x5c00288ad0d0a 0x27417c836708ba 0x3eec6d78aa50186)))) (q (q (q (w 0x208a00ec0090036 0x1a2c261840f16de 0x22bc5448b0118ba 0x7429880eb11b2) (w 0x2a946d780c3013a 0x174c00d845d1f76 0x260028009002e 0x1a7c047846916e5)) (q (w 0x1cbc43940178012 0x1bac37880050037 0x8bc430401d8012 0x1a7c31f843c803f) (w 0xa62df8442804b 0xb941af841d0b79 0xd6473869f0d6a 0x29b41728ad11b61))) (q (q (w 0x1401a801b11de 0x5c47480250d3e 0x22fc062800900de 0x36c200bc8d9003a) (w 0xbb401480258bea 0x22fc06288e90b4e 0x2400b88d9003a 0x20a43e28434802f)) (q (w 0x4ac6e782c70da2 0x1a2c5808a890682 0xd7c00d4029915e 0x2132014c0050052) (w 0xd0445388610ab6 0xa421f8b811152 0x31422582f50b4e 0x16fc2e3806f0196))))) (q (q (q (q (w 0x23a446c869f002e 0xfc00e88bf0972 0x5e00288730012 0x140c32b861d0d5d) (w 0x1eec424401d909a 0x21cc117808f003a 0x383c028801b114e 0x1b9a00ec01b0dd6)) (q (w 0x2c0453686eb004a 0x9634f808f09be 0x1bac36082f90039 0x1a7c00288610036) (w 0x2400b8ab3007e 0xb412c80a48037 0x36c1df86fd0e66 0x1e8c25984b10062))) (q (q (w 0x2094411811b0eb6 0x1de43a38b11140e 0x76345822f0526 0x7400b8ab3111d) (w 0x21cc16688af1512 0x247078033000a 0x16a014cb27004a 0xa437588a90d22)) (q (w 0x5c004869f0036 0x130c20081968037 0x106425887a31046 0x1654345840f0836) (w 0xb6504888c8053 0xb400e8a0910bd 0x21cc16688290f8a 0xb67078033000a)))) (q (q (q (w 0x174c28e80290b65 0x1a2c01684c31cd6 0x352437588af1512 0x6c03786c5117e) (w 0x2acc01f869f000a 0x940048e0f002e 0x6e25d888c802f 0x5e0049003002d)) (q (w 0x22b411a80091135 0xf744674009802e 0x2c641658c86802f 0x2c0425d802c804b) (w 0xfc3138f570986 0x226c11a88ad0136 0x21cc45786550012 0x7405a4029800a))) (q (q (w 0x209c52084bb09c6 0x189c166834f0d9e 0x26c01f845f0066 0x21cc45786550012) (w 0x8d44568029000a 0x2e14728401d9136 0x189c00e801b09c6 0x22bc32a889b0012)) (q (w 0xd4a00ec00510e6 0x74378831b1a76 0x22b434c8009011e 0x86200ec89b046a) (w 0x2184453884d16a6 0x1401280298976 0x240c004803f08be 0x226c11a88ad0dd6))))))) (q (q (q (q (q (q (w 0x117c42a402d803a 0x22b401f888f0976 0x137c01681a1046a 0x7448186eb077a) (w 0x7644d8235115a 0x229c3a685890da9 0x19d424883d5005b 0x1a645fb85951896)) (q (w 0x2404d801d011e 0xd640fc871c8063 0x1a241a78c090ace 0x22ac44788391226) (w 0x1d6c39888a7045e 0x20ac38788230fca 0x1d9c430822f006e 0x2a2431384c3104a))) (q (q (w 0x1bac45780090136 0xd6002887317a6 0x37445e486711335 0x164c7a780110c66) (w 0x57c01a85151b2e 0x1d9c430822f006e 0x22bc54484c3104a 0x23c04d80310dd6)) (q (w 0x1654004862710e6 0x745fb800517a6 0x223c57588388063 0x206c3e280011faa) (w 0xc445681ad1556 0x28da000c01d17ee 0x22ac4308fd50c92 0x26c36688231026)))) (q (q (q (w 0x2431388ad0132 0x31044578a890063 0x600280011eae 0xc4201ac04b0d99) (w 0x26401bc333097e 0xfc46288ad0922 0x600486270002 0x2cbc41a849902f1)) (q (w 0xe425f81d68073 0x12fc004809b0132 0x744d3803f115a 0xd2020c001000a) (w 0x195404d803589c6 0x10419b88af008b 0x14004862710e6 0x8ea020c03f115a))) (q (q (w 0x22b4004809b0002 0x181a025c0411ba6 0x1b344138a41136a 0x144578a891602) (w 0x2404d80010c4e 0x1644818ec080b3 0x4004809b0096 0x3524379404b8082)) (q (w 0x3d1c13b4059841e 0x2402c86eb1e12 0x11947dd80830c82 0x19d41f880050312) (w 0x145457a85db08ea 0x23c02080010232 0x1660258591003a 0x1646a6839918d9))))) (q (q (q (q (w 0xfc423a86750cf6 0x3eec57a81830bb6 0x4002808f0232 0x164400e85150082) (w 0x11445640018096 0x434e88af0d32 0x1443980090c4e 0x212c3eb888c8003)) (q (w 0x13a00ec89f1142 0x18ac4338407026a 0x67450588e10aca 0x1fc43a4875b0fb6) (w 0x88414c80330fe6 0x3aec0b485850cae 0x762c2801d0976 0x3f3411a83a3113d))) (q (q (w 0xd2020c495115a 0x189c00288af1b92 0x2404d88ad0002 0x415f8f24808b) (w 0xe1404788611b5a 0x24142bd86a30d92 0x208c40980090c4e 0x243138f3e8097)) (q (w 0x13e00080051b46 0x289a02cc0090135 0xd3c02780590096 0x2972025c00510e6) (w 0x2b340358309137a 0x142c2b38f391072 0x229c455871302da 0x30ec4e582931152)))) (q (q (q (w 0x26c6d1808f164e 0x1c3c41287db0ece 0xd3c4568e531056 0x189c025800510e6) (w 0x1b2439780010012 0x12e1c2800510e6 0x21cc671801d1099 0x1bac04d83850c4e)) (q (w 0xfc00280090002 0x226c4538235115a 0x12c45780011152 0x1bac62588a6803b) (w 0x1fc453f404f8d3a 0x22b404c88ab0666 0x22bc0048627009e 0x4454801d0096))) (q (q (w 0x12e00088a8803b 0x14439867d1099 0x2404d804b003a 0x1663da8a56809f) (w 0x16e456835503c5 0x12c294857d0136 0x20e202fc009003a 0x35c1a680e100da)) (q (w 0x93c47b86eb17c6 0x118423184af115e 0x130c5db85431d4e 0x24a448488db0e46) (w 0x368c313808f1286 0x26c0008a73070a 0x22ac025804f0afa 0x7429487310012)))))) (q (q (q (q (q (w 0xfc4308293045e 0x13e002887300be 0x1f9402784a91d4d 0x1fcc3f887ef0e6a) (w 0x1cc4430822f0c0e 0x15f4455805f007e 0x146d1862710e6 0x26c025800114e6)) (q (w 0x226c00e85290012 0x7c2be87c6809f 0x740028da310e6 0x8d4456803f0002) (w 0x24455401d809e 0xcb200ec04b003a 0x2434e86ef06ca 0x26dc102401f8002))) (q (q (w 0x2c9c00f8044807f 0x3392022c01d111e 0x223c162884714c2 0x74000808f0d46) (w 0x23c162894e8097 0x7402588ad111e 0x3d541818ab28097 0x7444782c50de2)) (q (w 0x22ba025c04b0936 0x12c447801f0062 0x7400080051b46 0xe1a018c04504a2) (w 0xc4037889b1eaa 0x223a018c01d111e 0x1f6c389401d803a 0x2c041a086d7104a)))) (q (q (q (w 0x240c35a809b115e 0x46d180090c4e 0x1600e8031000a 0x204c022864913cd) (w 0x22bc04c8e571046 0x189c000801d003e 0x600288ad0012 0x220c5c787d911c1)) (q (w 0x17540bc40058002 0x269c41c84990013 0x22ac51f800510c2 0x1625f819104ea) (w 0x444186930665 0x32e40ef89c0803b 0x86c1a0837f11f2 0x1a54375809b1d42))) (q (q (w 0x40478005115a 0x1efa002c19104ea 0x20e47ea8b410666 0x1a4c2988cb9115a) (w 0x7e00280011106 0xc617c86eb1685 0x7c44787f7014e 0x444180050d36)) (q (w 0x22b2002c19104ea 0x223c04c87f70062 0x4441869b0aee 0x281200fc00509be) (w 0x220c44783430532 0x7c0c882750002 0x3a841a08a048063 0x26441c88ad053a))))) (q (q (q (q (w 0x1400f80311972 0x9d4000808f0322 0x7e32b88fa800b 0x1d941fc806b04f5) (w 0x1c7c59f8b3d16ca 0xa5c00f816f02da 0xdb41a088610e62 0x138427288ad1d42)) (q (w 0x195c11b808f0132 0x22ac00088830d26 0x1f7a018c5830136 0x118420a83db0782) (w 0x1b41fc88f71432 0x160c285865700d6 0x88a022c16d02de 0x10440db8861060a))) (q (q (w 0x244c305836d0076 0x1f9452083811d4e 0x1d943b488130eb2 0x26c00088830d26) (w 0x213404988a7070a 0x1f94381403b9156 0x1141fc85430826 0xec13d806b00da)) (q (w 0x8dc00f816f02da 0x444186930cae 0x22ac45385830136 0xa5c42680930062) (w 0x3a841b6834110c2 0x24c33b883900b6 0x23c16286ef1972 0x7e2c1809b109a)))) (q (q (q (w 0x23c34a86eb061d 0x3f541f640318002 0x7c4478031115a 0x4441809b0b06) (w 0xda00fc00504ea 0x129439a40378146 0x193c1c5830b0f06 0x215c17c88610e62)) (q (w 0xdc45686eb1686 0x20e424c81030536 0xd0c34d8693046e 0xde44780011106) (w 0x28404f85df0679 0x363402d83e31482 0xe041aa88f31032 0x3d9c37588ad1faa))) (q (q (w 0x23c4e888a7006e 0x444186930cae 0x223c2c18005109a 0x113426e4037803e) (w 0x842a58ed51856 0xdc28b80570b2e 0x213434d8001011e 0xde0028275003e)) (q (w 0xe0426f80b71071 0x15dc65c80931faa 0x7c42680370a62 0x4710401f800a) (w 0xee0008312806f 0xbec1108c1d1371 0x21344308839147e 0x142022c0011106)))))))) (q (q (q (q (q (q (q (w 0x4c579404b8dd6 0x201c1ab8c10809f 0x285a02bc23d011e 0x164428a8b251186) (w 0xfbc4d8405b811e 0x190c1db8d6704ce 0x164428a8745090a 0x25c46a405f811e)) (q (w 0x3b5419889d880d7 0x3f0446c83d11b76 0x43e9880700ba 0x18e431e823d0582) (w 0x3864335406f988e 0x22b411a80011106 0x229c436884c80e3 0x204c38789fb1372))) (q (q (w 0x12643a687bf0f92 0x26403583011072 0x22b411a889b111e 0x79203bc0011106) (w 0x2b843d088730ba6 0x220c3a687bd1286 0x442ca888f0002 0x2314248806b09c6)) (q (w 0x23c7d586eb115e 0xf647d5407980ee 0x12740cd83cd011e 0x1e603c8077118a) (w 0x8843648a890e19 0x20e44780011106 0x21f445383e513fd 0xcc44d807f0136)))) (q (q (q (w 0x2a24041883900d6 0x1dc03c884d10e6 0x4441888f0d92 0x22e5ca884c8107) (w 0x279430f85d300fd 0x97c22e806f0a66 0xf94204869707ee 0xab444188a718c2)) (q (w 0x226c019884d0b1e 0x1fc4000806b1636 0x20c04587f30f32 0x1be03b888f00f2) (w 0x1c5404d8b010f41 0x1fbc4a1806f0b22 0x4441806b0116 0x1b2403c8077111e))) (q (q (w 0x226c8018a0e80df 0x26c28e86970ec6 0x1e1c4a187c50f42 0x226459d8b010efe) (w 0x20c11e806f1072 0x220c04786c90692 0x213444780770002 0x321c098406f80f2)) (q (w 0x1672041c2ad1d96 0x21ca032c59f00ca 0x220c41c8083008e 0x1a545b88079111e) (w 0x2c6c44d808f0002 0x1bc45780770dd6 0x2c6446f88a6808f 0x26c455889b008e))))) (q (q (q (q (w 0x1bac000869516e2 0x1dc047806f115e 0x1fec1a18c14808f 0xda441c80b310e6) (w 0x26c023806b00be 0x22bc375869516e2 0x223c03c884d00de 0x1dc0008883011e)) (q (w 0x223403f884a808f 0x20a43e28b0500bf 0x1254000888318ee 0x1744e1406f89c6) (w 0x3cb444f40198032 0x20a458087c51716 0x22bc3468a871ca6 0x45ac80471106))) (q (q (w 0x23c3798c3680bb 0x223202ec05d008e 0x3f3411a803319f2 0x444188ad009e) (w 0x316c4c5876a809f 0x342c46c863d1802 0x1a5c54380191d66 0x36cc02e8b01009e)) (q (w 0xb040238001011e 0x126c44d4019915e 0xb0445682f3046a 0x3eec72c404f811e) (w 0x1847b38467044a 0x13c221805d811e 0x2e3403d40198032 0x22bc3468da909c6)))) (q (q (q (w 0x13e0008883008e 0x13c44f85dd00bd 0x36a410380011106 0x11c0298eeb115e) (w 0x3e3200cc0190a2e 0x1441e6404f8202 0x17e00c84390dd6 0xf942748da31d79)) (q (w 0x137c453816b13a2 0x2c6c25c889b00be 0x1bac0288c491c1e 0x6434980470872) (w 0x17e01980011106 0x3eec03bcdcd1249 0x4c0d3846704e6 0x1841038d2d0dd6))) (q (q (w 0x17c57987dd0936 0x23c16080190d36 0x190403b40198002 0x17e522826f04e6) (w 0x1fb40f088b50015 0x3734132833b15b2 0x18c34d8001011e 0x1c0e7802e80ef)) (q (w 0x18fc3208d670a8a 0x18c03b89d904d6 0x4047805f0372 0x18c2003c69b0032) (w 0x264010802f86aa 0x11c00384910cda 0x12fc00088830d0e 0x1a1c0174007915a)))))) (q (q (q (q (q (w 0x26425f80011106 0x179c15b4021915a 0x145c0a581530a96 0x1244336802100a6) (w 0x8634d8047011e 0x3b547dd8427090d 0x14c28b814b0a8e 0x24e2029c69b0002)) (q (w 0x3ad46f1405f84ce 0x122c2448b990866 0x5340a28fbb00be 0x23c33d80530b32) (w 0x1c010869b0002 0xab40534007808e 0x11c0008007057e 0xdc5018ae8800f))) (q (q (w 0x86457800106ee 0x20a43e284bf1419 0x1e00386f2806f 0x25e403d8491006d) (w 0x220c34380190042 0x22bc45680990002 0x339201bc0471b66 0x11c04780370e32)) (q (w 0x12440174037800e 0x23c15f87190cf2 0x26400088830d0e 0x2132017c8ad097e) (w 0x12fc4478b6b15ba 0x25e400f887280a7 0x22b402388a900a6 0x1e0038037005e)))) (q (q (q (w 0x20a43e282cf1071 0xbe6d984e300f6 0x444188af0d1a 0x6442b86eb006f) (w 0xca2003c047000e 0x14e44f888d0ca6 0x64c32986ff00f5 0x4441869300a6)) (q (w 0x14e45784e3092a 0x20dc1a4865309cd 0x1a4c25d801b113e 0xf200dc4e3092a) (w 0x10404780851a0a 0x337478183b918b6 0x1c00c808f0a2e 0xf611e82ad008e))) (q (q (w 0x220c457801b00a5 0x3b847e6401b8002 0x23c58a40418972 0x223442d883680a7) (w 0x1bac45682350d4a 0xf400d804100a6 0x1c34980330032 0xab40008883008e)) (q (w 0x1c411a8f288037 0x1b400b403d915a 0x118c4cc87050a5a 0x1c8c4ed8ae3017a) (w 0x1bec3e787671482 0x1f043e187bd113a 0x3fdc02882fd05fe 0x22bc02086eb0c9e))))) (q (q (q (q (w 0x195c081858303aa 0x223441b8e191e52 0x8dc3498033113e 0xf4000888310e6) (w 0x6424a80470036 0x140c7954017800e 0xf2020c7670e6a 0x6c439801703a6)) (q (w 0x224202fc019000e 0x1a4c02f889303f6 0x44418873046e 0x12ec00c84950036) (w 0x11c003801708be 0x865808020802f 0x1a4c79380d90dd6 0x6c01e80011106))) (q (q (w 0x640088007008e 0x6644244007802e 0x15a00bc6571122 0x24c43b580f100ea) (w 0x20943ed855f02be 0x22bc271865300f6 0x11c6d386270002 0x66003809b055a)) (q (w 0x1bac4578da900dd 0x6c24e89788037 0x6e003809b008e 0x1d146c1802f115d) (w 0x23c76585990a6e 0x1c02386270002 0xbe00d823d055a 0x11c79288d10031)))) (q (q (q (w 0x6601786eb0036 0x22bc00c8db30ef9 0x11c000802f0dd6 0x11c31380208033) (w 0x640188019000e 0x20e200cc007008e 0x12fc447884d15ba 0x11c4548019115a)) (q (w 0x6e02388a88033 0x22ac1278f850c0d 0x8604d8627114e 0x27a433c857b093a) (w 0xafc04786eb1542 0x2bb2017c0070032 0xccc3df87f115d6 0xbc4568099097e))) (q (q (w 0x1c3138047111e 0x165c62b8162805f 0x6600c82bf0022 0x26c00c82af0059) (w 0x1c01788af09c6 0x359c53b80548033 0x17402c82731f76 0x18400981a708ce)) (q (w 0x23c57987dd0936 0x229a009c0190582 0x22a444d88ab0bc6 0x165c0238013000e) (w 0x13fc05d8064805b 0x1f943e2847106fa 0x1fcc3f887f90f56 0x220c45580b30a16))))))) (q (q (q (q (q (q (w 0x1c04d86270002 0x226c447802d0066 0x6c0098e0f1636 0x36cc194888e800f) (w 0x22b437588af1602 0x268c44d8b1b046a 0x4441808f000e 0x400c02380130032)) (q (w 0x743df40078026 0x22b404c84bf09ee 0x14544e78b388027 0xcd425c825c8033) (w 0x17e46c38d330032 0x4c34a837b1f02 0x7cc33a809b0922 0x1c047843b0002))) (q (q (w 0x15bc15c82408027 0xaac2f788ed0252 0x66000808f0a3a 0x6404d85cd0071) (w 0x1bac4568099097e 0x23c260843b0026 0x5044564013800e 0x26c0008883000e)) (q (w 0x22ac33f88a68033 0x6e430888f109a 0x2e64013401d800e 0x23c412086eb0cda) (w 0xaac2f788ed0252 0x23c00e851d0d36 0x7600985910002 0xe8409681e11aad)))) (q (q (q (w 0x2dc400c81bd18ce 0x3eec2b4835d0cde 0x7431e86390c82 0x15ec0038001011e) (w 0x22b200cc0130b22 0x6459086eb04fa 0x1a4c00380130b22 0x7fa009c0011106)) (q (w 0x223c42688a712ee 0x1c2c413401990c2 0x22bc0038018803b 0x9e00088830026) (w 0x223c42682a50705 0x130421d88611072 0x4c45780270b22 0x4e0038001011e))) (q (q (w 0x4c0038045111d 0x21840b2884c804f 0xd24729882b0e1e 0x444188af0d1a) (w 0x4e009888f000e 0xb645680070359 0x5407c80431b3d 0x9f4110829f0722)) (q (w 0x1c3c73f8861109a 0x23c0168961103a 0x37b44418693056a 0x22b425f80070002) (w 0x2c8444780130dd6 0x22a2009c0270936 0x774058401597ee 0xacc003808f0b2a))))) (q (q (q (q (w 0x5400888a9004f 0x4401340158026 0x26416b402797ee 0x444186eb115a) (w 0x9c01b402d855e 0x5ac010402f8026 0x271433c802709be 0xacc04786770af6)) (q (w 0x57c2b040218026 0x8540d482bd07f2 0x4bc0998341068a 0xe045bb83470722) (w 0x204c3878bb104ae 0x1efc3e4875b0fb6 0xa8417d81030f82 0x1cc43a689d1114e))) (q (q (w 0x15ec0108839111e 0xbc0168677138a 0x1c0478011055e 0x5400980270566) (w 0x8600088830462 0x26641f1804f09f5 0x229c28188f30c22 0x223c5c787bf0fe2)) (q (w 0x1a4c4568099097e 0x5400088830dd6 0x15ec0478f391ece 0xb60098021048e) (w 0x36cc2718885110d 0x91c2bd802d115e 0x5400980270042 0x1c43080011106)))) (q (q (q (w 0x5600388608027 0x223c02682fb0ebd 0x223a010c2311072 0x444188af1696) (w 0x24dc00d4027800e 0x9c375869516e2 0x22b40038001011e 0x127464b849d046a)) (q (w 0x2c6400d40278026 0x1bac34a8b710342 0x22b40038001011e 0x183c0fe402d846a) (w 0x213400c87850b22 0x4441888f02ce 0x3c6200cc8af000e 0x8047a7808700e6))) (q (q (w 0x165415a808f0a2a 0x19942218c9702fe 0x9c01680190b2a 0x226c0098235115a) (w 0xa8401040198026 0x220c41c889b2006 0x383c00a80330002 0x864478013092a)) (q (w 0x404024850b033d 0x6bc3af809b1156 0x1bac110829f00a2 0xcc0038b97109a) (w 0x22b425d8e0f0462 0x220c44782fb046a 0x2c0459b40278002 0x9c4e286eb115e)))))) (q (q (q (q (q (w 0x8c42498669114e 0x220c3498e0f002a 0x22b400984bb0002 0x9e00c88a9046a) (w 0xa7c1a08c630ff5 0x21347508ef30442 0x15fc45389c500a2 0xbec33b857b1636)) (q (w 0x36cc44788a90dd6 0x8d425d88ad004e 0x540008883011e 0xad400980191c1e) (w 0x4e009889b0042 0x12fc42f86731095 0xd0c3498007046a 0x4c43980011106))) (q (q (w 0x1d9469389d28033 0x18b41ef87710fe6 0x140c38b80410f4a 0x1fdc425884f1652) (w 0x29544c6402185f6 0x22a401088451d3e 0x4441869314ea 0x1c00988731e3a)) (q (w 0x1cec39487888043 0x45c08a813f099e 0x1ea407e8be119fe 0x1d943c085e50d5a) (w 0x2e3c25f84d51222 0xd0c0038a750c92 0x4c439829305f6 0x9e00088830d26)))) (q (q (q (w 0x6611a80191119 0x1c00080df1105 0x12c018402d8026 0x64456402f8026) (w 0x174c0108016806f 0x48454f84a7148e 0xdc3758695005e 0x29d4439808f0aaa)) (q (w 0x1a4c70780070026 0x44418033005a 0xec5c08bfa802f 0x1c00086eb0d2a) (w 0x94019802d0026 0x22b43758013000e 0x66019802d0032 0x646d180171151))) (q (q (w 0x1fdc42640178026 0xc45a182f9111e 0x220c00b86eb0d2a 0x4c43985550002) (w 0x40098555014e 0x6a00cc8a9002f 0x2e3c45686eb1702 0x220c00380130f02)) (q (w 0x213200dc0190002 0x21cc17d801b17c2 0x218400088830026 0x223a00dc88f000e) (w 0x1bac4568861004e 0x6400d8529004a 0x5e0098007002e 0x2a2427184cd1099))))) (q (q (q (q (w 0x220c0098017115e 0x223c00388610002 0x43498882802f 0xcc0978a6e8033) (w 0x23c1648f390356 0x6e2cb80011106 0x20ac00d870f1831 0x5c00c8ae10d96)) (q (w 0x1d6c44182fb0686 0x29d43b38be702be 0x5414980070002 0x2b84412801310e6) (w 0x21cc000888309c6 0x103200dc8a70026 0xf74248800d0af6 0x1cac04a80910356))) (q (q (w 0xe243c480f9042a 0x1c3c1a38567138e 0x1b2c415891d0592 0x1e6400b801915c2) (w 0x1954650802b0086 0x4cc09d812f0686 0x193417d875b14de 0x220c46b80690036)) (q (w 0x29d43b38be702be 0x5414980070002 0x36271801310e6 0x195400688251fe9) (w 0x4c43980011106 0x229c4e88bb8801b 0x684740889b1366 0x6404786eb1ece)))) (q (q (q (w 0x4009801714ea 0x6846d14007800e 0x5c0098839000e 0x128c3a640078dd6) (w 0x1e1c18587c5055e 0x6441c8acd0206 0x5417d88730686 0x5600088830026)) (q (w 0x2fdc00dc01f1151 0x1c45682351136 0x34457801500fa 0x223c00b801310e6) (w 0x1c9c1ff8150800f 0xc74216832f04d2 0x25940c383f11ae2 0x16c5008a5b14e2))) (q (q (w 0xac457c85910a2a 0x22647dd8007047a 0xa240868a30801b 0x4e00382b1011e) (w 0x445682351d8d 0x2246138352802b 0x8600c80b8802f 0x22bc27184bb156d)) (q (w 0x256c6d48b96804b 0x22bc27180250042 0xcc0008883011e 0x8d445686f108d6) (w 0x2812012c4bb000e 0xa5442640278002 0x24647508341004e 0x3640ed887314ea))))))))) (q (q (q (q (q (q (w 0x64000808f0126 0x1bc4235803308be 0x8d44568025000e 0x117c00c890a804f) (w 0x124c25d846b0066 0x4441823113a2 0xb0a015c02710c2 0xd8c09c85990346)) (q (w 0xdac49f89ad00a6 0x11ac0478da30562 0x22b434a80070de2 0x94013802b046a) (w 0x33944238d24804b 0x1b240038001011e 0x1c6f488ad1b52 0x12fc2718242804f))) (q (q (w 0x9e0138491115a 0x23c49f857b0471 0x138c72588271482 0x9c29880191b52) (w 0x160c5424027800e 0x1c298809b1152 0x4441802710e6 0x22b45c888608057)) (q (w 0x220c01388730056 0xabc12140278002 0x1c01388af1972 0xae45684bf0132) (w 0x14c40ed801b10e5 0x9c45786ef0056 0x6e012889b000e 0xe7404d89fd115d)))) (q (q (q (w 0x2e3c41288ad0a62 0x444187650ece 0x2132012c0070032 0x22b4113864914ce) (w 0x337c457839d02e2 0x285c0af88611106 0x21cc000895b0a2a 0x16446438291032a)) (q (w 0x9e00d8007011e 0xae58083a91159 0x1d940128b8f09be 0x44308883004e) (w 0x1c2c8819510e6 0x163c1dd40258036 0x2dac4268227001e 0xf5c0128a8902e2))) (q (q (w 0x6542488a170bb6 0x164428a895b126e 0x9604780070036 0x2b844118b8f10c1) (w 0x9e04c80011106 0x124404c80010191 0x9c43982b11976 0x1bc445686ef115e)) (q (w 0x9600d8007004a 0x1c24430402d914e 0xb40008883115a 0x21840ba88aa805f) (w 0xb401785310136 0xd8a016c84d000e 0xdac1d487750ad6 0x1e44407402f927e))))) (q (q (q (q (w 0x22bc65c84bf055e 0x220c45680030132 0xe01280070002 0xbe047802f000d) (w 0xeba018c09b0da9 0x14c41fd40378286 0x3ac41424039800e 0xdc01181871c82)) (q (w 0x13f407c80390682 0x27040178b010062 0x1bc40e382af109a 0x1c04780030a62) (w 0xa4401289b50036 0x9c4564003805a 0x2c47ab88af10e6 0x6c00380031882))) (q (q (w 0xbc4564003804a 0xdac2bd81c10392 0x1bbc00d82b1032a 0x4245eb4023800e) (w 0x1c3778775006e 0x383c014889a804b 0x310400180230552 0x114461080070036)) (q (w 0x941b78249094e 0x1bbc0018a61093a 0xea462180231882 0x9634a80070036) (w 0xaa401282c7092d 0x1c62080031c1e 0x52012c0230036 0x217c42582950552)))) (q (q (q (w 0x21cc01288ad046a 0x6c0038c410046 0x2c6c63240158006 0x8d442f8b8f0f7e) (w 0xc0008883115a 0x542214023802a 0x6c001808f1a76 0xe00380230de2)) (q (w 0x5641b803303ed 0x69410a801d10e1 0x22b44d283970af6 0x1c000808f002a) (w 0x63445740158006 0x560018007002a 0x5411a830d1159 0x56003808f0006))) (q (q (w 0x1c00182bb0119 0x160200dc0150872 0xce4211810b007e 0x6c00a82bb0d2a) (w 0xcac04789a50de2 0x7600380030872 0xaec13180170761 0x19c378801b002a)) (q (w 0xc21c832b011e 0x3f3c0104015800e 0x2c0444d88af0036 0x269400a8595003a) (w 0x1c001808f0872 0x1e9c28183f2802f 0x542ca8db3002e 0x124400e889b1602)))))) (q (q (q (q (q (w 0x19c1958e0f0af6 0x23c00d8439134a 0x1c00182bb0032 0xc0d289a4802b) (w 0x36f200bc08f000e 0x15ec10a887306a2 0x14c44d28397002e 0x5400c80011106)) (q (w 0x6e04780070006 0x339400ec5971041 0x540018007109a 0x1554457801b0043) (w 0x3ee4009401b80fa 0x2b0c11e836b0346 0x175c00f8873109a 0xc00a801b0dde))) (q (q (w 0x4e03e8555000e 0xc00a8b6b0a75 0x19c010401b800e 0x54009801b16d6) (w 0x155404780070006 0x11cc10385988027 0x540018007011e 0x20e400981910aaa)) (q (w 0x345410e80fa8037 0x20a43cc8a410f8a 0x1b340408825104e 0x444185dd003f) (w 0x6c00785870032 0x19ec24888af0026 0x2642eb85551b66 0xc4d288ad0576)))) (q (q (q (w 0xa010c08f000e 0x22aa011c01511a2 0x2647ea81730012 0x14ec002849110e6) (w 0xc00a88af0dde 0x8c4568587000e 0x6442aa80210b32 0x126400f40058026)) (q (w 0x6400088830bba 0x22b400d800f0b0e 0x166401180050ca6 0x4c0c885550042) (w 0x166401188ad0132 0x155400981910042 0x26401588a8800b 0x2626f8005000e))) (q (q (w 0xda002c0051151 0xdac2648d0501ca 0x1a8400586ef1312 0x226400b81eb1baa) (w 0x1403580070576 0x2e00180150002 0x2264005815b12b9 0x22bc54480348017)) (q (w 0x3445685d7001f 0x6400e80230b22 0x54002806b000e 0x22b2009c09b0006) (w 0x6437886ef001e 0x24ba007c09b000e 0xe5c44b863b0386 0x1403580070576))))) (q (q (q (w 0x22b200bc003002a 0x244da801701ba 0x1403582af0136 0x3c0098003002a) (w 0xc047800f1f56 0x1c009800b000a 0x54002806b0022 0xd540fb400b8006)) (q (w 0x3434d88af1072 0x8f444c8fc90ec6 0x1474001806b011e 0x2c29888ad000a) (w 0x334a006c007002a 0x22b4002806b055e 0xd4436888290f8a 0xc00480011106))) (q (w 0x1c00a800b0a62 0x6400688730caa 0x31040b8810e8003 0x445786ef0aee) (w 0x1c00180050016 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h43 h45 h48 h54 h56 h60 h64 h100 h107 h112 h120 h122
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u109 := (R u45 Z2276 45)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u36 := (R (R (R Z4103 u43 43) u100 100) u107 107)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have good : Claims4 f s1835613 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1139 71),(R (R (R Z1794 u67 67) u100 100) u107 107),(R Z2855 u120 120)⟩,⟨⟨Z531,Z4079,Z531,Z531⟩,Z1353,Z2156,(R u57 Z3106 57)⟩,⟨(R u48 Z755 48),Z1485,Z2488,Z3325⟩,⟨Z935,Z1584,Z2651,Z3615⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3881,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u56 Z1181 56),(R (R Z1903 u69 69) u109 109),(R u57 Z2921 57)⟩,⟨⟨(R u45 Z596 45),Z4118,(R u45 Z596 45),(R u45 Z596 45)⟩,Z1387,(R u45 Z2278 45),(R Z3155 u109 109)⟩,⟨(R u65 Z828 65),Z1514,(R u121 Z2529 121),Z3386⟩,⟨Z981,Z1626,(R Z2723 u54 54),Z3661⟩⟩,⟨⟨⟨Z417,Z4030,Z417,Z417⟩,(R u121 Z1251 121),(R u7 Z1974 7),(R u121 Z2944 121)⟩,⟨⟨(R u70 Z664 70),Z4161,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u124 Z1417 124),(R u48 (R u45 Z2333 45) 48),(R Z3206 u122 122)⟩,⟨(R Z869 u2 2),Z1534,Z2577,Z3498⟩,⟨Z1035,Z1661,Z2785,Z3760⟩⟩,⟨⟨⟨Z463,(R (R Z4053 u43 43) u107 107),Z463,Z463⟩,Z1297,(R u57 (R u45 Z2081 45) 57),(R u121 Z3038 121)⟩,⟨Z709,Z1460,(R u48 (R u45 Z2384 45) 48),Z3251⟩,⟨Z900,Z1562,Z2617,Z3570⟩,⟨(R u70 Z1091 70),(R u36 Z1704 36),(R u56 Z2813 56),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1148 71),(R (R u36 Z1820 36) u40 40),(R (R u56 (R Z2881 u54 54) 56) u64 64)⟩,⟨⟨Z566,Z4088,Z566,Z566⟩,Z1371,(R Z2166 u122 122),(R u57 Z3116 57)⟩,⟨Z771,Z1492,(R u57 Z2497 57),Z3333⟩,⟨(R Z945 u67 67),(R Z1609 u64 64),(R u56 (R u36 Z2659 36) 56),Z3619⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3885,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1213 u72 72) u120 120),(R u70 Z1938 70),(R u57 Z2926 57)⟩,⟨⟨Z609,(R (R Z4126 u43 43) u107 107),Z609,Z609⟩,Z1403,(R u45 Z2287 45),(R Z3181 u64 64)⟩,⟨(R u65 Z835 65),Z1519,Z2541,Z3422⟩,⟨Z998,Z1635,Z2733,Z3708⟩⟩,⟨⟨⟨Z431,Z4035,Z431,Z431⟩,(R u121 Z1258 121),(R u71 Z1991 71),(R u57 Z2953 57)⟩,⟨(R u70 Z673 70),(R u124 Z1421 124),(R u48 Z2342 48),Z3211⟩,⟨Z878,Z1538,Z2586,Z3510⟩,⟨Z1043,(R u65 Z1676 65),Z2796,Z3764⟩⟩,⟨⟨⟨Z474,Z4061,Z474,Z474⟩,Z1312,(R (R Z2112 u107 107) u109 109),(R u124 Z3085 124)⟩,⟨(R u71 Z721 71),Z1468,(R u48 Z2392 48),Z3263⟩,⟨Z907,Z1566,Z2624,Z3577⟩,⟨(R u70 Z1099 70),(R Z1718 u2 2),Z2818,Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3873,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1155 71),(R u45 Z1860 45),(R (R u56 (R (R Z2885 u40 40) u54 54) 56) u64 64)⟩,⟨⟨Z574,Z4095,Z574,Z574⟩,Z1375,Z2223,(R u57 Z3123 57)⟩,⟨(R (R Z790 u72 72) u112 112),Z1500,(R u57 Z2505 57),Z3341⟩,⟨Z951,(R Z1613 u64 64),(R u124 Z2675 124),Z3641⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4017,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1223 57),(R u70 Z1946 70),(R u121 Z2936 121)⟩,⟨⟨(R (R Z631 u69 69) u109 109),Z4147,(R (R Z631 u69 69) u109 109),(R (R Z631 u69 69) u109 109)⟩,(R u124 Z1408 124),(R u45 Z2297 45),Z3187⟩,⟨Z847,Z1525,(R Z2564 u54 54),Z3437⟩,⟨Z1002,Z1639,Z2745,Z3715⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4042,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1269,(R u71 Z2002 71),Z2999⟩,⟨(R u70 Z679 70),Z1431,Z2372,(R Z3234 u64 64)⟩,⟨Z886,Z1547,(R Z2592 u122 122),Z3524⟩,⟨(R Z1053 u69 69),(R u65 Z1684 65),(R Z2805 u120 120),Z3780⟩⟩,⟨⟨⟨Z503,Z4066,Z503,Z503⟩,(R Z1320 u122 122),Z2140,(R u124 Z3097 124)⟩,⟨(R u71 Z729 71),Z1477,(R (R (R Z2431 u107 107) u109 109) u112 112),(R u124 Z3303 124)⟩,⟨(R Z919 u3 3),Z1571,Z2642,Z3593⟩,⟨Z1105,Z1736,Z2844,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3877,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u56 Z1172 56),Z1881,(R u57 Z2917 57)⟩,⟨⟨Z578,Z4101,Z578,Z578⟩,Z1380,(R u48 (R u36 Z2241 36) 48),(R u121 Z3138 121)⟩,⟨(R u1 Z800 1),Z1510,(R u121 Z2522 121),Z3378⟩,⟨Z973,Z1620,(R (R Z2696 u100 100) u120 120),Z3654⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4022 u43 43) u107 107),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1231 57),Z1952,(R u121 Z2940 121)⟩,⟨⟨(R u6 Z638 6),Z4153,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1413,Z2329,Z3199⟩,⟨Z860,Z1530,Z2570,Z3472⟩,⟨Z1019,(R u1 Z1649 1),Z2750,Z3739⟩⟩,⟨⟨⟨Z454,Z4048,Z454,Z454⟩,Z1292,(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),(R u124 (R u121 Z3026 121) 124)⟩,⟨(R u7 Z694 7),Z1455,(R (R Z2378 u109 109) u112 112),Z3241⟩,⟨(R Z895 u66 66),Z1553,Z2611,Z3564⟩,⟨(R u6 Z1074 6),(R u36 Z1695 36),(R u56 Z2809 56),Z3786⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u107 107),Z4072,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1344,Z2148,(R u124 (R Z3101 u122 122) 124)⟩,⟨Z739,Z1481,(R (R u48 Z2458 48) u64 64),Z3319⟩,⟨Z928,Z1576,Z2646,Z3610⟩,⟨(R u7 Z1122 7),(R u36 Z1749 36),Z2849,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3839,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1142 71),(R (R (R Z1796 u67 67) u100 100) u107 107),(R Z2856 u120 120)⟩,⟨⟨Z553,(R (R Z4080 u43 43) u107 107),Z553,Z553⟩,Z1365,Z2158,(R u57 Z3110 57)⟩,⟨(R u48 Z758 48),Z1486,(R u57 Z2490 57),Z3327⟩,⟨Z937,Z1585,(R u56 (R u36 Z2653 36) 56),Z3616⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3882,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1184 u8 8),Z1905,(R u57 Z2922 57)⟩,⟨⟨(R u45 Z599 45),Z4121,(R u45 Z599 45),(R u45 Z599 45)⟩,Z1389,(R u45 Z2280 45),Z3158⟩,⟨(R u65 Z830 65),Z1516,(R u121 Z2531 121),Z3388⟩,⟨Z984,Z1628,(R Z2724 u54 54),Z3682⟩⟩,⟨⟨⟨Z421,Z4031,Z421,Z421⟩,(R u121 Z1252 121),(R u7 Z1976 7),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u70 Z667 70),Z4167,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1418,(R u45 Z2335 45),(R Z3207 u122 122)⟩,⟨(R Z870 u2 2),Z1535,Z2579,Z3501⟩,⟨Z1037,(R u65 Z1670 65),Z2786,Z3761⟩⟩,⟨⟨⟨Z466,Z4056,Z466,Z466⟩,Z1298,(R u57 (R u45 Z2083 45) 57),(R u121 Z3040 121)⟩,⟨(R u71 Z714 71),Z1462,(R u48 (R u45 Z2385 45) 48),Z3258⟩,⟨Z902,Z1563,Z2618,Z3572⟩,⟨(R u70 Z1093 70),(R u36 Z1705 36),(R u56 Z2814 56),Z3801⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3861,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1150 71),(R (R u36 Z1824 36) u40 40),(R u56 (R (R Z2882 u40 40) u54 54) 56)⟩,⟨⟨Z568,Z4089,Z568,Z568⟩,Z1372,(R Z2167 u122 122),(R u57 (R u45 Z3117 45) 57)⟩,⟨Z777,Z1493,(R u57 Z2499 57),Z3335⟩,⟨(R Z947 u67 67),(R Z1610 u64 64),(R u56 Z2660 56),Z3620⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3886,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1214 u72 72) u120 120),(R u70 Z1940 70),(R u57 Z2927 57)⟩,⟨⟨Z612,(R (R Z4127 u43 43) u107 107),Z612,Z612⟩,Z1404,(R u45 Z2289 45),(R (R Z3182 u54 54) u64 64)⟩,⟨(R u65 Z837 65),Z1520,Z2551,Z3424⟩,⟨Z999,Z1636,Z2736,Z3710⟩⟩,⟨⟨⟨Z433,Z4037,Z433,Z433⟩,(R u121 Z1260 121),(R u71 Z1997 71),(R u57 Z2954 57)⟩,⟨(R u70 Z674 70),Z1422,(R u48 Z2343 48),Z3231⟩,⟨Z880,Z1539,(R Z2588 u122 122),Z3514⟩,⟨Z1045,(R u65 Z1679 65),Z2797,Z3775⟩⟩,⟨⟨⟨Z477,Z4062,Z477,Z477⟩,(R Z1317 u122 122),Z2117,(R u124 Z3088 124)⟩,⟨(R u71 Z723 71),Z1471,(R u45 Z2398 45),(R u124 Z3291 124)⟩,⟨Z911,Z1567,Z2627,Z3579⟩,⟨(R u70 Z1100 70),Z1724,Z2819,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3874,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1156 71),(R u45 Z1866 45),(R u57 Z2914 57)⟩,⟨⟨Z575,Z4096,Z575,Z575⟩,Z1376,(R u48 (R u36 Z2234 36) 48),(R u57 (R u45 Z3124 45) 57)⟩,⟨(R (R Z791 u72 72) u112 112),Z1507,(R u57 Z2506 57),Z3372⟩,⟨Z952,Z1614,Z2677,Z3642⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4018,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1225 57),(R u70 Z1949 70),(R u121 Z2937 121)⟩,⟨⟨(R (R Z632 u69 69) u109 109),Z4148,(R (R Z632 u69 69) u109 109),(R (R Z632 u69 69) u109 109)⟩,(R u124 Z1410 124),(R u45 Z2299 45),Z3188⟩,⟨Z854,Z1526,Z2565,Z3445⟩,⟨Z1003,Z1640,Z2747,Z3733⟩⟩,⟨⟨⟨Z450,Z4043,Z450,Z450⟩,Z1287,(R u71 Z2003 71),(R u57 Z3010 57)⟩,⟨Z682,Z1450,Z2374,(R Z3235 u64 64)⟩,⟨Z889,Z1549,(R Z2593 u122 122),Z3531⟩,⟨Z1057,(R u65 Z1685 65),Z2806,Z3782⟩⟩,⟨⟨⟨Z506,(R (R Z4067 u43 43) u107 107),Z506,Z506⟩,(R Z1321 u122 122),Z2141,(R u124 Z3098 124)⟩,⟨(R u71 Z730 71),Z1478,(R u48 Z2436 48),(R (R Z3314 u112 112) u120 120)⟩,⟨(R Z921 u3 3),Z1572,Z2643,Z3595⟩,⟨(R u7 Z1116 7),(R (R Z1741 u66 66) u100 100),Z2845,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3878,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1174,Z1884,(R u57 Z2918 57)⟩,⟨⟨Z579,(R (R Z4113 u43 43) u107 107),Z579,Z579⟩,Z1381,(R u124 Z2265 124),(R u121 Z3142 121)⟩,⟨(R u1 Z808 1),Z1511,(R u121 Z2523 121),Z3382⟩,⟨Z975,Z1622,Z2700,Z3656⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4025,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1234 57),Z1958,(R u121 Z2941 121)⟩,⟨⟨(R u6 Z644 6),Z4156,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u124 Z1414 124),(R u48 (R u45 Z2330 45) 48),Z3200⟩,⟨Z863,Z1531,Z2571,Z3488⟩,⟨Z1022,(R u1 Z1650 1),Z2751,Z3756⟩⟩,⟨⟨⟨Z457,Z4049,Z457,Z457⟩,Z1293,(R (R (R (R Z2063 u72 72) u100 100) u112 112) u120 120),(R u124 (R u121 Z3027 121) 124)⟩,⟨(R u7 Z697 7),Z1456,(R (R Z2379 u109 109) u112 112),Z3245⟩,⟨(R Z896 u66 66),Z1558,Z2613,Z3566⟩,⟨(R Z1079 u54 54),(R u36 Z1696 36),(R u56 Z2810 56),Z3787⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u107 107),Z4075,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1345,Z2150,(R u124 (R Z3102 u122 122) 124)⟩,⟨(R u48 Z746 48),Z1482,(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3320⟩,⟨Z929,Z1578,Z2647,Z3611⟩,⟨(R u7 Z1127 7),(R u36 Z1752 36),Z2850,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1144 71),(R (R (R Z1797 u67 67) u100 100) u107 107),(R Z2857 u120 120)⟩,⟨⟨Z557,Z4084,Z557,Z557⟩,Z1369,Z2161,(R u57 (R u45 Z3111 45) 57)⟩,⟨(R Z760 u8 8),Z1487,(R u57 Z2493 57),Z3328⟩,⟨Z939,Z1587,(R u56 Z2654 56),Z3617⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3883,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1200,(R u6 Z1912 6),(R u57 Z2923 57)⟩,⟨⟨(R Z601 u5 5),Z4122,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1392,(R u45 Z2283 45),(R (R Z3179 u54 54) u64 64)⟩,⟨(R u65 Z832 65),Z1517,(R u121 Z2532 121),Z3390⟩,⟨Z990,Z1629,Z2729,Z3684⟩⟩,⟨⟨⟨Z424,Z4032,Z424,Z424⟩,(R u121 Z1255 121),(R u7 Z1978 7),(R u57 Z2951 57)⟩,⟨(R u70 Z668 70),(R u124 Z1419 124),(R u48 Z2340 48),(R Z3209 u122 122)⟩,⟨Z873,Z1536,Z2580,Z3505⟩,⟨Z1039,(R u65 Z1673 65),Z2787,Z3762⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4057,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1301,(R u121 Z2098 121),(R u124 Z3083 124)⟩,⟨(R u71 Z717 71),Z1465,(R u48 (R u45 Z2386 45) 48),Z3259⟩,⟨Z903,Z1564,Z2619,Z3574⟩,⟨(R u70 Z1095 70),(R u36 Z1707 36),(R u56 Z2815 56),Z3803⟩⟩⟩,⟨⟨⟨⟨Z141,Z3866,Z141,Z141⟩,(R u71 Z1152 71),(R (R u36 Z1825 36) u40 40),(R (R u56 (R (R Z2883 u40 40) u54 54) 56) u64 64)⟩,⟨⟨Z569,Z4091,Z569,Z569⟩,Z1373,(R Z2168 u122 122),(R u57 Z3118 57)⟩,⟨(R (R Z787 u72 72) u112 112),Z1494,(R u57 Z2502 57),Z3337⟩,⟨(R Z949 u67 67),(R Z1611 u64 64),(R u36 Z2663 36),Z3629⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4015,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1216,(R u70 Z1941 70),(R u57 Z2929 57)⟩,⟨⟨Z618,(R (R Z4130 u43 43) u107 107),Z618,Z618⟩,(R u124 Z1405 124),(R u45 Z2291 45),(R Z3183 u54 54)⟩,⟨Z840,Z1522,(R Z2562 u54 54),Z3425⟩,⟨Z1000,Z1637,Z2739,Z3712⟩⟩,⟨⟨⟨Z437,(R (R Z4038 u43 43) u107 107),Z437,Z437⟩,(R u121 Z1261 121),(R u71 Z1999 71),(R u57 Z2955 57)⟩,⟨(R u70 Z676 70),Z1428,(R u48 Z2345 48),(R Z3232 u64 64)⟩,⟨Z882,Z1540,(R Z2589 u122 122),Z3515⟩,⟨Z1048,(R u65 Z1681 65),(R Z2802 u120 120),Z3776⟩⟩,⟨⟨⟨Z480,Z4063,Z480,Z480⟩,(R Z1318 u122 122),Z2135,(R u124 Z3095 124)⟩,⟨(R u71 Z726 71),Z1475,(R (R (R Z2429 u107 107) u109 109) u112 112),Z3294⟩,⟨Z913,Z1569,Z2630,Z3589⟩,⟨(R u70 Z1102 70),Z1725,Z2832,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3875,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1163,(R u45 Z1869 45),(R u57 Z2915 57)⟩,⟨⟨Z576,Z4097,Z576,Z576⟩,Z1377,(R u48 Z2236 48),(R u121 Z3132 121)⟩,⟨(R u1 Z795 1),Z1508,(R u121 Z2516 121),Z3373⟩,⟨Z957,Z1617,(R u124 Z2682 124),Z3645⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4019,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1226 57),(R u70 Z1950 70),(R u121 Z2938 121)⟩,⟨⟨Z633,Z4151,Z633,Z633⟩,(R u124 Z1411 124),(R u45 Z2300 45),Z3192⟩,⟨Z856,Z1528,(R Z2567 u54 54),Z3460⟩,⟨Z1004,(R u1 Z1644 1),Z2748,Z3735⟩⟩,⟨⟨⟨Z451,Z4046,Z451,Z451⟩,Z1290,(R u71 Z2004 71),(R u57 Z3012 57)⟩,⟨Z686,Z1451,(R (R Z2376 u109 109) u112 112),(R Z3236 u64 64)⟩,⟨(R Z892 u66 66),Z1550,Z2594,Z3546⟩,⟨(R u6 Z1063 6),Z1687,(R u56 Z2807 56),Z3783⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u107 107),Z4070,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1322,Z2145,(R u124 (R Z3099 u122 122) 124)⟩,⟨(R u71 Z732 71),Z1479,(R u48 Z2442 48),Z3317⟩,⟨Z925,Z1573,Z2644,Z3596⟩,⟨(R u7 Z1118 7),(R (R Z1742 u66 66) u100 100),Z2846,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3879,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u56 Z1176 56),Z1890,(R u57 Z2919 57)⟩,⟨⟨Z580,Z4116,Z580,Z580⟩,Z1383,(R (R (R Z2271 u100 100) u107 107) u112 112),(R u121 Z3144 121)⟩,⟨(R u65 Z821 65),Z1512,(R u121 Z2525 121),Z3384⟩,⟨Z976,Z1623,(R Z2721 u54 54),Z3658⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4026,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1246 121),(R u7 Z1971 7),(R u121 Z2942 121)⟩,⟨⟨(R u6 Z653 6),Z4157,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,(R u48 (R u45 Z2331 45) 48),Z3204⟩,⟨(R Z866 u2 2),Z1532,Z2573,Z3489⟩,⟨(R Z1027 u5 5),(R u1 Z1653 1),Z2752,Z3758⟩⟩,⟨⟨⟨Z459,Z4050,Z459,Z459⟩,Z1294,Z2064,(R u124 (R u121 Z3029 121) 124)⟩,⟨(R u7 Z703 7),Z1457,(R Z2380 u109 109),Z3246⟩,⟨(R Z897 u66 66),Z1559,Z2615,Z3568⟩,⟨(R u70 Z1086 70),Z1699,(R u56 Z2811 56),Z3789⟩⟩,⟨⟨⟨Z527,Z4076,Z527,Z527⟩,Z1346,Z2152,(R u124 (R Z3104 u122 122) 124)⟩,⟨(R u48 Z749 48),Z1483,(R (R u48 (R Z2460 u40 40) 48) u64 64),Z3321⟩,⟨Z931,Z1579,(R u56 Z2648 56),Z3613⟩,⟨(R u7 Z1129 7),(R (R Z1772 u3 3) u43 43),(R Z2853 u120 120),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1146 71),(R u36 Z1808 36),(R (R u56 (R (R Z2880 u40 40) u54 54) 56) u64 64)⟩,⟨⟨Z562,Z4085,Z562,Z562⟩,Z1370,(R Z2164 u122 122),(R u57 Z3112 57)⟩,⟨Z768,Z1488,(R u57 Z2496 57),Z3331⟩,⟨Z942,Z1588,(R u36 Z2657 36),Z3618⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3884,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1212 u72 72) u120 120),(R u6 Z1923 6),(R u57 Z2925 57)⟩,⟨⟨Z607,(R (R Z4125 u43 43) u107 107),Z607,Z607⟩,Z1402,(R u45 Z2285 45),(R (R Z3180 u54 54) u64 64)⟩,⟨(R u65 Z834 65),Z1518,Z2537,Z3412⟩,⟨Z993,Z1634,Z2730,Z3707⟩⟩,⟨⟨⟨Z425,Z4033,Z425,Z425⟩,(R u121 Z1257 121),(R Z1979 u40 40),(R u57 Z2952 57)⟩,⟨(R u70 Z670 70),(R u124 Z1420 124),(R u48 Z2341 48),(R Z3210 u122 122)⟩,⟨Z875,Z1537,Z2583,Z3508⟩,⟨Z1041,(R u65 Z1675 65),Z2788,Z3763⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4058,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1303,(R u121 Z2100 121),(R u124 Z3084 124)⟩,⟨(R u71 Z720 71),Z1466,(R u48 Z2390 48),Z3260⟩,⟨Z905,Z1565,Z2620,Z3575⟩,⟨(R u70 Z1097 70),Z1710,Z2817,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3868,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u71 Z1153 71),Z1852,(R (R u56 (R Z2884 u40 40) 56) u64 64)⟩,⟨⟨Z571,(R (R Z4092 u43 43) u107 107),Z571,Z571⟩,Z1374,(R Z2169 u122 122),(R u57 (R u45 Z3122 45) 57)⟩,⟨(R (R Z789 u72 72) u112 112),Z1496,(R u57 Z2503 57),Z3339⟩,⟨(R Z950 u67 67),(R Z1612 u64 64),(R u56 (R u36 Z2666 36) 56),Z3632⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4016,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1220 57),(R u70 Z1944 70),(R u121 Z2935 121)⟩,⟨⟨(R (R Z628 u69 69) u109 109),(R (R Z4131 u43 43) u107 107),(R (R Z628 u69 69) u109 109),(R (R Z628 u69 69) u109 109)⟩,Z1406,(R u45 Z2294 45),(R (R Z3184 u54 54) u64 64)⟩,⟨Z845,Z1523,(R Z2563 u54 54),Z3427⟩,⟨Z1001,Z1638,Z2742,Z3713⟩⟩,⟨⟨⟨Z440,Z4041,Z440,Z440⟩,Z1263,(R u71 Z2000 71),(R u57 Z2956 57)⟩,⟨(R u70 Z677 70),Z1430,Z2346,(R Z3233 u64 64)⟩,⟨Z884,Z1541,(R Z2591 u122 122),Z3519⟩,⟨(R Z1051 u69 69),(R u65 Z1682 65),(R Z2803 u120 120),Z3778⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z4064,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R Z1319 u122 122),Z2138,(R u124 Z3096 124)⟩,⟨(R u71 Z727 71),Z1476,(R (R (R Z2430 u107 107) u109 109) u112 112),(R u124 Z3297 124)⟩,⟨Z916,Z1570,Z2641,Z3591⟩,⟨(R u70 Z1103 70),Z1727,Z2843,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3876,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u56 Z1170 56),(R Z1875 u5 5),(R u57 Z2916 57)⟩,⟨⟨Z577,Z4100,Z577,Z577⟩,Z1378,(R u36 Z2238 36),(R u121 Z3136 121)⟩,⟨(R u1 Z798 1),Z1509,(R u121 Z2519 121),Z3375⟩,⟨Z964,Z1619,(R u124 Z2688 124),Z3653⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4021,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1229 57),(R u70 Z1951 70),(R u121 Z2939 121)⟩,⟨⟨(R u6 Z635 6),Z4152,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1412,(R u45 Z2302 45),Z3198⟩,⟨Z858,Z1529,Z2568,Z3469⟩,⟨Z1013,(R u1 Z1647 1),Z2749,Z3737⟩⟩,⟨⟨⟨Z453,Z4047,Z453,Z453⟩,Z1291,Z2005,(R u57 Z3014 57)⟩,⟨(R u7 Z691 7),Z1453,(R (R Z2377 u109 109) u112 112),Z3237⟩,⟨(R Z894 u66 66),Z1552,Z2610,Z3563⟩,⟨(R u6 Z1069 6),Z1693,(R u56 Z2808 56),Z3784⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u107 107),Z4071,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1343,Z2147,(R u124 (R Z3100 u122 122) 124)⟩,⟨Z735,Z1480,(R (R u48 (R Z2456 u40 40) 48) u64 64),Z3318⟩,⟨Z926,Z1575,Z2645,Z3603⟩,⟨(R u7 Z1120 7),Z1746,Z2847,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3880,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u56 Z1178 56),(R (R Z1900 u69 69) u109 109),(R u57 Z2920 57)⟩,⟨⟨(R u45 Z590 45),Z4117,(R u45 Z590 45),(R u45 Z590 45)⟩,Z1386,(R u45 Z2277 45),(R u121 Z3149 121)⟩,⟨(R u65 Z824 65),Z1513,(R u121 Z2528 121),Z3385⟩,⟨Z977,Z1625,(R Z2722 u54 54),Z3660⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4027,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1249 121),(R u7 Z1973 7),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z661 70),Z4160,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u124 Z1416 124),(R u48 (R u45 Z2332 45) 48),(R Z3205 u122 122)⟩,⟨(R Z868 u2 2),Z1533,Z2574,Z3491⟩,⟨Z1032,(R u1 Z1659 1),Z2784,Z3759⟩⟩,⟨⟨⟨Z460,Z4052,Z460,Z460⟩,Z1295,(R u57 (R u45 Z2070 45) 57),(R u121 Z3036 121)⟩,⟨(R u7 Z706 7),Z1459,Z2382,Z3247⟩,⟨Z898,Z1561,Z2616,Z3569⟩,⟨(R u70 Z1089 70),Z1701,(R u56 Z2812 56),Z3791⟩⟩,⟨⟨⟨Z528,Z4077,Z528,Z528⟩,Z1348,Z2154,Z3105⟩,⟨(R u48 Z752 48),Z1484,(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3323⟩,⟨Z933,Z1581,(R u36 Z2650 36),Z3614⟩,⟨(R u7 Z1130 7),Z1784,(R Z2854 u120 120),Z3835⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
