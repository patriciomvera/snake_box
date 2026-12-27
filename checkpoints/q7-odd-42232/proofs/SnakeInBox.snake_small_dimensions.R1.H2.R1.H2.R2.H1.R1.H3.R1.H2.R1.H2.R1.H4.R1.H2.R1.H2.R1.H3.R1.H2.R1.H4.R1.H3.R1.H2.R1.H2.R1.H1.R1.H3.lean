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
private def s2223706 : Store4 := (node (node (node (node (node (lf 155653) (lf 11511056563710617518104) (lf 13355938164155175485482) (lf 3441023)) (node (lf 1812127763) (lf 140200686117023) (lf 8389615675) (lf 10201735192)) (node (lf 14966579351) (lf 6375989319) (lf 3277077) (lf 12214517814)) (node (lf 837765199746654370) (lf 778327) (lf 3375445) (lf 837765199746654370))) (node (node (lf 1122437) (lf 67624059232283) (lf 8523735119) (lf 12214902838)) (node (lf 47832447000599) (lf 9445602264933327044768) (lf 2089087) (lf 1187926)) (node (lf 6644097059) (lf 712787) (lf 3227943) (lf 125357211287616)) (node (lf 12819226791) (lf 1585318752055656528) (lf 3539291) (lf 12819226791))) (node (node (lf 237573) (lf 68723570860061) (lf 974931) (lf 2031749)) (node (lf 7969822190145161576596) (lf 97926681079912863791333380) (lf 141304291885304) (lf 10201251864)) (node (lf 30239724216359) (lf 103367511432038939215052822) (lf 3359031) (lf 126458065109076)) (node (lf 3557187603) (lf 1603338648727339044) (lf 3424615) (lf 3557187603))) (node (node (lf 1302673) (lf 35738356244535) (lf 1876181) (lf 12886007872)) (node (lf 6241361941) (lf 1663051) (lf 3383707) (lf 139649252048936)) (node (lf 89464347826474012186542088) (lf 12765696389844770111562) (lf 3547567) (lf 128658296356966)) (node (lf 93696104730989123407855654) (lf 7047274597) (lf 3506547) (lf 93696104730989123407855654)))) (node (node (node (lf 1204357) (lf 136902151184567) (lf 130857655943338) (lf 1089543)) (node (lf 1220629) (lf 140200551833759) (lf 1007723) (lf 12080783412)) (node (lf 4362346527) (lf 14966972619) (lf 3408153) (lf 138550679928886)) (node (lf 15906218155) (lf 6376054863) (lf 3490133) (lf 15906218155))) (node (node (lf 188423) (lf 94905178124558541550665754) (lf 140203773485231) (lf 12885991488)) (node (lf 100615582834835) (lf 5033746499) (lf 141304358887647) (lf 15704662122)) (node (lf 29139809902627) (lf 679955) (lf 3522857) (lf 138551351017536)) (node (lf 26941189365801) (lf 1585317652275527712) (lf 3440993) (lf 26941189365801))) (node (node (lf 9887797121271134814212) (lf 68723839311917) (lf 1007667) (lf 17046741118)) (node (lf 1946378259) (lf 56630687883331) (lf 3187075) (lf 138548666662936)) (node (lf 88859811084653856798556166) (lf 48934106603593) (lf 3178809) (lf 139652204838996)) (node (lf 3959840803) (lf 1892455) (lf 3441003) (lf 3959840803))) (node (node (lf 1695903) (lf 69823216705591) (lf 7986798679) (lf 14228185172)) (node (lf 2214846491) (lf 1679437) (lf 3244301) (lf 12080185396)) (node (lf 128105521160359) (lf 761933) (lf 3162439) (lf 16644915306)) (node (lf 104465954168998) (lf 7047274537) (lf 3187075) (lf 104465954168998)))) (node (node (node (lf 1335431) (lf 136902151184565) (lf 1957999) (lf 1187973)) (node (lf 46732801187861) (lf 11806208975238779568176) (lf 68727731888189) (lf 12483436602)) (node (lf 4362346521) (lf 5436465225) (lf 3277083) (lf 12482953274)) (node (lf 4228259887) (lf 8523604055) (lf 3424599) (lf 4228259887))) (node (node (lf 1237127) (lf 104466155389082) (lf 7449944145) (lf 14228168788)) (node (lf 1253401) (lf 46734143692867) (lf 140754603065566) (lf 16912621692)) (node (lf 55528357437477) (lf 12544182333624451366932) (lf 3457325) (lf 15301640264)) (node (lf 3288703017) (lf 6778806307) (lf 3375461) (lf 3288703017))) (node (node (lf 1286277) (lf 95509714816837451367415836) (lf 13651140118577370775602) (lf 11274616839)) (node (lf 10404224882845128286226) (lf 98531217821735768159698950) (lf 3260675) (lf 11274879016)) (node (lf 127005875314855) (lf 5973385289) (lf 3522875) (lf 2031702)) (node (lf 11363464596172608782372) (lf 108203214782563847118798886) (lf 3408241) (lf 11363464596172608782372))) (node (node (lf 270353) (lf 69823216672799) (lf 17249018073) (lf 15301927012)) (node (lf 4228112407) (lf 6241755205) (lf 3162383) (lf 126455917625396)) (node (lf 8560118009301034107016) (lf 6241820749) (lf 3424585) (lf 17047683198)) (node (lf 1515577) (lf 7047028777) (lf 3416479) (lf 1515577)))) (node (node (node (lf 73733) (lf 9150449853405299277976) (lf 7449960495) (lf 11275378728)) (node (lf 1237015) (lf 141300197728433) (lf 1711436586065559612) (lf 1187912)) (node (lf 2617548835) (lf 663625) (lf 3457315) (lf 139650460008506)) (node (lf 7449600047) (lf 14966964382) (lf 3359067) (lf 7449600047))) (node (node (lf 40134926082057) (lf 33539064504365) (lf 1657385142991847472) (lf 15301910628)) (node (lf 84628054252200188107194376) (lf 55530505183301) (lf 141304359002361) (lf 98966247473176)) (node (lf 88255274378863047984037892) (lf 103367511432038939215151174) (lf 3424565) (lf 16912449608)) (node (lf 864788446912544912) (lf 7181459523) (lf 3506533) (lf 864788446912544912))) (node (node (lf 918828892453732484) (lf 139101174472861) (lf 2039989) (lf 12214255623)) (node (lf 2214830101) (lf 57729259987013) (lf 3449251) (lf 126455112319016)) (node (lf 8486322024707295297670) (lf 136903762026649) (lf 3375425) (lf 128658162139236)) (node (lf 11363464596172608667668) (lf 130857454854310) (lf 3359091) (lf 11363464596172608667668))) (node (node (lf 1319057) (lf 140200686117051) (lf 1153058409375531192) (lf 16912449543)) (node (lf 12819112095) (lf 6376005711) (lf 3293455) (lf 139650057355316)) (node (lf 58827831894059) (lf 8389369885) (lf 3195211) (lf 58827831894059)) (node (lf 35737953542185) (lf 136355080077480) (lf 3539325) (lf 35737953542185))))) (node (node (node (node (lf 286739) (lf 136901614297269) (lf 13355992209000575352874) (lf 3473791)) (node (lf 10134659219) (lf 140200551866551) (lf 8523833451) (lf 11274616849)) (node (lf 14966841503) (lf 7449731143) (lf 3162391) (lf 125356540198966)) (node (lf 3020251173) (lf 778319) (lf 3391829) (lf 3020251173))) (node (node (lf 1220741) (lf 34638576115739) (lf 8523735087) (lf 12482723845)) (node (lf 47832446984211) (lf 4765294659) (lf 14093884496544902529118) (lf 15301640209)) (node (lf 87650737709102135901454371) (lf 5839151171) (lf 3408169) (lf 126456722931776)) (node (lf 16040452263) (lf 1585318752055656480) (lf 3318163) (lf 16040452263))) (node (node (lf 368645) (lf 35738221977645) (lf 974899) (lf 16912449541)) (node (lf 7969822190145161576584) (lf 1630279) (lf 141304291885248) (lf 125354526933016)) (node (lf 56628540153895) (lf 103367511432038389123694614) (lf 3408183) (lf 128657088397396)) (node (lf 3959873587) (lf 13134550210374361710628) (lf 3457383) (lf 3959873587))) (node (node (lf 1433745) (lf 69823350956091) (lf 8523800679) (lf 589831)) (node (lf 6241624093) (lf 7181279307) (lf 3178761) (lf 100067638165556)) (node (lf 89464347826477860678582280) (lf 12765696389844770111514) (lf 3178821) (lf 16644882534)) (node (lf 93696104730989123407855638) (lf 57731273498697) (lf 3539315) (lf 93696104730989123407855638)))) (node (node (node (lf 1335429) (lf 101717107875993) (lf 139104127639757) (lf 1106053)) (node (lf 46732801122323) (lf 7084410014100092207262) (lf 8255266875) (lf 12214255633)) (node (lf 35736342732825) (lf 14966972615) (lf 3424537) (lf 139650191573046)) (node (lf 12685025453) (lf 8523604055) (lf 3539285) (lf 12685025453))) (node (node (lf 319495) (lf 94905178115550791936065562) (lf 140203773452495) (lf 589829)) (node (lf 100615985504407) (lf 6644359235) (lf 141304358887615) (lf 2031633)) (node (lf 55528088969251) (lf 1744981) (lf 3162411) (lf 139650862661696)) (node (lf 3288719401) (lf 6913040483) (lf 3473761) (lf 3288719401))) (node (node (lf 1286289) (lf 68723839311901) (lf 811091) (lf 139271)) (node (lf 3959660571) (lf 56630687948871) (lf 3195139) (lf 98967321215016)) (node (lf 127004935774371) (lf 48934106603545) (lf 3359035) (lf 15301640278)) (node (lf 3959840787) (lf 56631493189671) (lf 3457387) (lf 3959840787))) (node (node (lf 1695919) (lf 69823216705583) (lf 7986798647) (lf 704519)) (node (lf 2214846487) (lf 5436448843) (lf 3260685) (lf 116560312827956)) (node (lf 6789194545579406164104) (lf 1024093) (lf 3211591) (lf 138554169589866)) (node (lf 104465954168982) (lf 7047258185) (lf 3219847) (lf 104465954168982)))) (node (node (node (lf 1597575) (lf 136902151184553) (lf 7449960551) (lf 10200743941)) (node (lf 83417800140907063963435012) (lf 11806208975238779568160) (lf 208915598884956) (lf 12885426193)) (node (lf 87045020344130017658339344) (lf 663631) (lf 3178785) (lf 125356808634426)) (node (lf 7449485359) (lf 6376054815) (lf 3473751) (lf 7449485359))) (node (node (lf 1368199) (lf 1548349) (lf 202317522337872) (lf 704517)) (node (lf 18143619768341) (lf 55530236715075) (lf 140754603065534) (lf 17046683665)) (node (lf 55528894308389) (lf 12544200348022960848916) (lf 3211569) (lf 15435874376)) (node (lf 4362477609) (lf 7181492323) (lf 3391845) (lf 4362477609))) (node (node (lf 1417349) (lf 106115557187757) (lf 2072825) (lf 11275395112)) (node (lf 1286173) (lf 127007486173379) (lf 3326211) (lf 116559507521576)) (node (lf 127005875298467) (lf 5973385241) (lf 3178813) (lf 16912449622)) (node (lf 11363464596172608782356) (lf 108202919607636519910162470) (lf 3441009) (lf 11363464596172608782356))) (node (node (lf 401425) (lf 96111964126363120197550110) (lf 16711884985) (lf 15436144742)) (node (lf 6375858207) (lf 15906480331) (lf 3211535) (lf 128654940913716)) (node (lf 1400875) (lf 8389369941) (lf 3457353) (lf 139654889193596)) (node (lf 35737953558581) (lf 136904835916005) (lf 3441021) (lf 35737953558581)))) (node (node (node (lf 172037) (lf 1531963) (lf 8523735143) (lf 12080021509)) (node (lf 30238247673875) (lf 7121298999747529801888) (lf 1711436586065559612) (lf 14227767313)) (node (lf 2885984291) (lf 5839167571) (lf 3178789) (lf 12885491776)) (node (lf 11879702695) (lf 17047478430) (lf 3391835) (lf 11879702695))) (node (node (lf 79790579942186610048679940) (lf 33539064504349) (lf 202317119488048) (lf 15436128358)) (node (lf 119307817394327) (lf 55531042054213) (lf 141304359002305) (lf 105563317338136)) (node (lf 8412526040113556504708) (lf 103366625961301253300994070) (lf 3473717) (lf 17046683720)) (node (lf 3691421747) (lf 7181459491) (lf 3539301) (lf 3691421747))) (node (node (lf 647199) (lf 9298010295745849426076) (lf 2072805) (lf 12482723847)) (node (lf 4093911069) (lf 99135754527527676485877828) (lf 3482023) (lf 128654135607336)) (node (lf 1384489) (lf 6376104019) (lf 3408193) (lf 16644866148)) (node (lf 1499191) (lf 127558852591782) (lf 3391859) (lf 1499191))) (node (node (lf 1450129) (lf 106115691372703) (lf 8523849851) (lf 16912539772)) (node (lf 14966595743) (lf 7449747535) (lf 3326223) (lf 102266795671606)) (node (lf 58827831861283) (lf 68725718556749) (lf 3244363) (lf 58827831861283)) (node (lf 35737953542169) (lf 61030076801099) (lf 3359103) (lf 35737953542169))))) (node (node (node (node (lf 548883) (lf 106115288719529) (lf 130857723322570) (lf 3506559)) (node (lf 10403094675) (lf 140200551866527) (lf 1040507) (lf 11275477032)) (node (lf 1318945) (lf 7449862223) (lf 3277079) (lf 126456051843126)) (node (lf 4094009381) (lf 1040479) (lf 3424597) (lf 4094009381))) (node (node (lf 1351813) (lf 32439015923739) (lf 140203773485287) (lf 12483338298)) (node (lf 47832447049751) (lf 5033730115) (lf 14093884496544902529086) (lf 15302008932)) (node (lf 11208532131) (lf 5839151123) (lf 3424553) (lf 128655746220096)) (node (lf 16040583343) (lf 1585318752055590944) (lf 3375457) (lf 16040583343))) (node (node (lf 368669) (lf 35738221977629) (lf 1007715) (lf 16912523388)) (node (lf 7969822190145161560200) (lf 47834058006599) (lf 141304291852480) (lf 126454038577176)) (node (lf 56628003266595) (lf 1777753) (lf 3424567) (lf 16644735060)) (node (lf 3691405347) (lf 1603336999258325028) (lf 3506535) (lf 3691405347))) (node (node (lf 1695889) (lf 35738356211743) (lf 8523800663) (lf 1105992)) (node (lf 12684861595) (lf 7181262915) (lf 3178765) (lf 102266661453876)) (node (lf 89464347826477860678565896) (lf 12765696389844098957338) (lf 3195205) (lf 138553901154406)) (node (lf 93696104703966975552176150) (lf 57731273498665) (lf 3252619) (lf 93696104703966975552176150)))) (node (node (node (lf 1597573) (lf 136901614297257) (lf 139104127639725) (lf 1187845)) (node (lf 29139004497941) (lf 9371810785588751483038) (lf 1007675) (lf 12215001142)) (node (lf 2214830105) (lf 16040714439) (lf 3490073) (lf 12482838586)) (node (lf 15906349229) (lf 8523604047) (lf 3359063) (lf 15906349229))) (node (node (lf 581639) (lf 104466222637226) (lf 140203773452463) (lf 1089608)) (node (lf 711652314142883974) (lf 6644392003) (lf 141304358756543) (lf 2031761)) (node (lf 55528894275619) (lf 12544200349672429731908) (lf 3195179) (lf 14227767368)) (node (lf 4362477615) (lf 7181475939) (lf 3490145) (lf 4362477615))) (node (node (lf 1417361) (lf 68723570810925) (lf 811059) (lf 1187847)) (node (lf 3959676955) (lf 98530627489893313900199942) (lf 3219847) (lf 100066832859176)) (node (lf 100617059377319) (lf 5973401673) (lf 3391803) (lf 15435874390)) (node (lf 1482805) (lf 65428391780423) (lf 3285391) (lf 1482805))) (node (node (lf 927837191354318982) (lf 69823216705567) (lf 7986667575) (lf 1106006)) (node (lf 2080595991) (lf 5167996997) (lf 3293453) (lf 12080300084)) (node (lf 8560118005452542083208) (lf 761885) (lf 3227975) (lf 139653681234026)) (node (lf 101167352037526) (lf 7047258153) (lf 3375485) (lf 101167352037526)))) (node (node (node (lf 873787397950718084) (lf 136902151184537) (lf 8523735147) (lf 10201636888)) (node (lf 83418980732527781374738436) (lf 11806208975238511067168) (lf 208915598884924) (lf 12886089792)) (node (lf 106113677910169) (lf 5436448841) (lf 3211553) (lf 16644522042)) (node (lf 3154468903) (lf 69825364418591) (lf 3490135) (lf 3154468903))) (node (node (lf 1630343) (lf 35738222026805) (lf 202317522337840) (lf 1089622)) (node (lf 18143619768329) (lf 55531042021443) (lf 140754602934462) (lf 17046839422)) (node (lf 55528894341157) (lf 12544200349672429617172) (lf 3375413) (lf 15704342600)) (node (lf 91880723694654925561987088) (lf 6913024067) (lf 3424613) (lf 91880723694654925561987088))) (node (node (lf 1679517) (lf 139101174472891) (lf 2040037) (lf 12080021511)) (node (lf 2214830107) (lf 113263053914246) (lf 3350935) (lf 11274993704)) (node (lf 127005875364007) (lf 5973286937) (lf 3277119) (lf 17046683734)) (node (lf 11363446580124630417428) (lf 108203214755541699262988326) (lf 3457393) (lf 11363446580124630417428))) (node (node (lf 663569) (lf 96114251527134608856825886) (lf 141303956185305) (lf 2031623)) (node (lf 10805829787) (lf 5436465227) (lf 3244303) (lf 16644472884)) (node (lf 58827831877675) (lf 6241820701) (lf 3490121) (lf 58827831877675)) (node (lf 31339772813353) (lf 136904835915945) (lf 3473789) (lf 31339772813353)))) (node (node (node (lf 303109) (lf 34638710399003) (lf 7449927759) (lf 12080685108)) (node (lf 47830433718291) (lf 9445602264933595545776) (lf 208915598639164) (lf 14228267092)) (node (lf 6644080675) (lf 696403) (lf 3309861) (lf 116561118134336)) (node (lf 12819243183) (lf 6376104017) (lf 3440987) (lf 12819243183))) (node (node (lf 756683911430455428) (lf 68723570860085) (lf 1007735) (lf 15704563818)) (node (lf 6789122479188201341064) (lf 55531042086981) (lf 141304358969537) (lf 10201137176)) (node (lf 1368103) (lf 103367511432038939215151126) (lf 3506485) (lf 14227783764)) (node (lf 3959857203) (lf 1876069) (lf 3359079) (lf 3959857203))) (node (node (lf 647215) (lf 9298023808193998979228) (lf 2072789) (lf 12483354682)) (node (lf 6241394717) (lf 99135754527527676485877768) (lf 3514795) (lf 16644374568)) (node (lf 26940786663461) (lf 6376104011) (lf 3440961) (lf 138553766936676)) (node (lf 34638307680295) (lf 130857387475110) (lf 3424627) (lf 34638307680295))) (node (node (lf 1543675923) (lf 140200686117047) (lf 8389615723) (lf 17046683655)) (node (lf 10671579287) (lf 5302214727) (lf 3178773) (lf 12214403126)) (node (lf 10994736874783114616866) (lf 68725718556701) (lf 3260747) (lf 10994736874783114616866)) (node (lf 31339638497305) (lf 13355992209000575549514) (lf 3383707) (lf 31339638497305))))) (node (node (node (node (lf 9518817198302440767492) (lf 106115288719513) (lf 130857723322538) (lf 3539327)) (node (lf 10403111059) (lf 140200551833775) (lf 8523833403) (lf 12080021521)) (node (lf 2214846489) (lf 13893198023) (lf 3375385) (lf 16644489270)) (node (lf 11068316686594672508964) (lf 778271) (lf 3473749) (lf 11068316686594672508964))) (node (node (lf 73735) (lf 94905178124558541550665770) (lf 140203773485263) (lf 12885426181)) (node (lf 84022336846697872777953286) (lf 6644342851) (lf 14093884496544902398014) (lf 15436226662)) (node (lf 11476983971) (lf 680003) (lf 3457321) (lf 16644571200)) (node (lf 1450033) (lf 1585318751787155488) (lf 3408225) (lf 1450033))) (node (node (lf 630829) (lf 68723839311925) (lf 1007699) (lf 17046683653)) (node (lf 1269787) (lf 56630687899719) (lf 3162371) (lf 16644243480)) (node (lf 88858040197222780681601030) (lf 5973401685) (lf 3506487) (lf 138552693194836)) (node (lf 3691405331) (lf 1603338648727093284) (lf 3359083) (lf 3691405331))) (node (node (lf 1433759) (lf 69823350956087) (lf 8523800631) (lf 14227767303)) (node (lf 1302559) (lf 12175328513094859710530) (lf 3195149) (lf 105565196386356)) (node (lf 128104984289447) (lf 761941) (lf 3342661) (lf 139653412798566)) (node (lf 105015642742935) (lf 7047274569) (lf 3449251) (lf 105015642742935)))) (node (node (node (lf 1204359) (lf 136901614297241) (lf 1135037413527748780) (lf 1089553)) (node (lf 46732801155093) (lf 1581121) (lf 2072701) (lf 12482723857)) (node (lf 4362346525) (lf 16040845519) (lf 3162395) (lf 116560715481146)) (node (lf 3288719399) (lf 8523603999) (lf 3408215) (lf 3288719399))) (node (node (lf 1122439) (lf 104466222637210) (lf 1144045712428351662) (lf 14227767301)) (node (lf 819742003734659206) (lf 13624729795) (lf 140203773386943) (lf 16912449553)) (node (lf 29140078370853) (lf 12544200349672429731860) (lf 3309867) (lf 704584)) (node (lf 35737416605737) (lf 6778806339) (lf 3514795) (lf 35737416605737))) (node (node (lf 1679505) (lf 68723570810909) (lf 679987) (lf 10201653272)) (node (lf 3959644179) (lf 98531217785703672605851654) (lf 3227907) (lf 105564391079976)) (node (lf 127005338443943) (lf 5973401625) (lf 3440955) (lf 15704342614)) (node (lf 33538661834789) (lf 108203214782563847118798918) (lf 3375473) (lf 33538661834789))) (node (node (lf 1187857) (lf 69823216672815) (lf 17249018089) (lf 15301640199)) (node (lf 4228112411) (lf 5436448837) (lf 3326221) (lf 125356405981236)) (node (lf 8560118009301034123400) (lf 8389369941) (lf 3342663) (lf 16913465468)) (node (lf 104465886920854) (lf 57731139051561) (lf 3391869) (lf 104465886920854)))) (node (node (node (lf 1089541) (lf 136901614182553) (lf 7449960527) (lf 11274616837)) (node (lf 7822230220957683957892) (lf 11806208974138999439392) (lf 1711436586065559612) (lf 589841)) (node (lf 864779649745649808) (lf 663629) (lf 3277089) (lf 138550948364346)) (node (lf 4228243495) (lf 17047478478) (lf 3277145) (lf 4228243495))) (node (node (lf 1122313) (lf 68723839311931) (lf 1657385142991847472) (lf 15301640197)) (node (lf 48930482233367) (lf 46734412161093) (lf 140203706269886) (lf 92369177608216)) (node (lf 88253503491431971867082756) (lf 52232641470535) (lf 3391797) (lf 2031688)) (node (lf 797232803100295312) (lf 6913024035) (lf 3457381) (lf 797232803100295312))) (node (node (lf 1679533) (lf 139101174472877) (lf 2040021) (lf 12080701492)) (node (lf 1946378261) (lf 44535120453701) (lf 3416479) (lf 125355600674856)) (node (lf 8486285992611741450374) (lf 12691760790363645214744) (lf 3350935) (lf 126459138850916)) (node (lf 11363464594523139899412) (lf 130857454854342) (lf 3482023) (lf 11363464594523139899412))) (node (node (lf 1187977) (lf 106115691405495) (lf 141303956054201) (lf 2031751)) (node (lf 10805829783) (lf 5436465223) (lf 3260687) (lf 138550545711156)) (node (lf 58827026554915) (lf 8389369933) (lf 3162443) (lf 58827026554915)) (node (lf 31339772813337) (lf 136904835899561) (lf 3506557) (lf 31339772813337)))) (node (node (node (lf 565253) (lf 33539064487963) (lf 7449927727) (lf 12214255621)) (node (lf 47830836387863) (lf 9445602264933595545760) (lf 17249050861) (lf 704529)) (node (lf 2886000675) (lf 5704933395) (lf 3162407) (lf 12885606464)) (node (lf 11745452199) (lf 6241787937) (lf 3490139) (lf 11745452199))) (node (node (lf 630801) (lf 68723570860077) (lf 974947) (lf 2031621)) (node (lf 7969714099905612644488) (lf 97926090784102505085681668) (lf 141304224751809) (lf 116558433779736)) (node (lf 25841275035683) (lf 103367511405016791359471638) (lf 3522869) (lf 125358553464916)) (node (lf 3557187619) (lf 1603338648727339076) (lf 3408231) (lf 3557187619))) (node (node (lf 9961593105864873607174) (lf 1564735) (lf 2072757) (lf 12885426183)) (node (lf 4093878293) (lf 99135754527527676485861384) (lf 3547567) (lf 138549740404776)) (node (lf 89464347826477860678582308) (lf 6376022091) (lf 3522881) (lf 139653278580836)) (node (lf 93694038668630720082395158) (lf 1908841) (lf 3473779) (lf 93694038668630720082395158))) (node (node (lf 1812111379) (lf 140200686117039) (lf 1024123) (lf 17046757502)) (node (lf 12819095703) (lf 7449731147) (lf 3195157) (lf 116560447045686)) (node (lf 129205167038635) (lf 1826911) (lf 3342667) (lf 129205167038635)) (node (lf 35737953443865) (lf 13355992209000575549482) (lf 3408255) (lf 35737953443865))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd63a283470ea1 0x124c3bbc4d90be5 0x1dee279805e8ef3 0x17ac279477d899a) (w 0x12523bfc05f0996 0x102c02c4781848e 0x17f42a0440b881a 0x131c2f484e4881b)) (q (w 0x1a2a0c0070092 0x133427344c7898e 0x13cc3c1c049099b 0x634179805889e7) (w 0x16020c6c4070812 0x16da179c58d09c2 0x1dfc003478589b6 0x170e2eb85c28eff))) (q (q (w 0x171a3c3c1a500d9 0xff23c4c5ed0bfa 0xc34036478b875a 0xc343c3478d885a) (w 0x1e1e1d583c0861b 0x16f23c7c2bb0785 0x8f40e847918bfa 0xc741984793837a)) (q (w 0x15b62f2856c8f2b 0x179c300479789ea 0x13742ba47998b22 0x1e6e270854a8aeb) (w 0x14823cec48d01a1 0x120432145218bca 0x191c23d86428f3f 0xf0e1d583c28f43)))) (q (q (q (w 0x17ea3d1c36b092d 0x1e1429d47a58bfa 0x1ea62f885828f4f 0x16243d5c5af0a79) (w 0x1e823d7c1d50f5b 0x161a3d0c4bd097e 0xcc43d8c5b70bae 0x1ed626e85888f67)) (q (w 0x14fa02cc25700b1 0xe14253425789be 0x1ede26b85be8a7f 0x1e5600f801b0f29) (w 0xcd23dcc5f10bdd 0x18bc321833586e6 0x7c00d845708a6 0x149e26d85268f77))) (q (q (w 0xcc23dec20303d5 0x1efe00f801b0636 0x11ec31182830c8d 0x12523e0c6430902) (w 0x1f0e29c84d90be6 0x18fc3e2c20903d5 0x129a3e3c6270c3e 0x1f2629a84e10bf6)) (q (w 0x17ec27085810f75 0x11941c5863f094e 0x1f1c12f827d0c8e 0x1e723e3c6270c3e) (w 0x8ba000c0410002 0x1234311479d84aa 0x11fc321479d8f3a 0x121c311479d8f3a))))) (q (q (q (q (w 0x1e7413e82770c8e 0x44431387c70f3b 0x2dc31980a10c3e 0x188a05bc0c70132) (w 0x16bc28647c7845e 0x16ce2f885b28a1b 0x6c22c81d50c35 0x17c429b47cb803a)) (q (w 0x1f3e17d84a28f9b 0x162424b84dd0bed 0x6860d0806c8fa3 0x2e40ec87cd0a11) (w 0x1f4e00e801b0032 0x129a291c5b30a45 0x1f5e23287d58722 0x1f2a3ecc283045d))) (q (q (w 0x1f6e3ec8623043e 0x7aa3eec15107b1 0x17ec3eb47df84ee 0x6c05c850709c2) (w 0x1f6c32345078032 0x186c3e982330a0e 0x142426b853708b2 0x31c00d80190172)) (q (w 0x1f6e22c861a8a0f 0x16941d383190c55 0xe2c25385fb09c2 0x1efc31747e188ca) (w 0x1f962c084570fc7 0xf3a3f3c3ab07a9 0x1f823f4c41b0756 0x1f8605b8633069e)))) (q (q (q (w 0x1efa3f5c7770b09 0x1f6a3e8c3730fa2 0x9f40f547ed83f6 0x1f8432387ed0c4e) (w 0xd3c04c850703e2 0x18cc050861f016e 0x8cc10e87c68a0f 0x97c06381fb0fa6)) (q (w 0x1f863bb85388f8f 0x186c3e387c50c4d 0x264283825f0f7a 0x18cc1a780a10c3e) (w 0x741e14507816e 0x141c31f43c3803e 0x1f1623d86468a0f 0x1f123e3c34f0c65))) (q (q (w 0x88431182510fb2 0x1ef412f82930466 0x14dc2ae81d50c36 0x142428584d709b2) (w 0x7400d80190172 0x189c22480430082 0x154c3f680c70f3a 0x189c000850f0992)) (q (w 0x1f1c31f80c70f3a 0x141c31980a10c3e 0x604c80ed016e 0x76400cc7e1092d) (w 0x10e2f385248083 0x59205bc4df0a51 0x17c42d340ed87e2 0x91c3e941658b06)))))) (q (q (q (q (q (w 0x94622986428443 0x44422c861b0442 0x13742c487ba8443 0x7400d81d50a7a) (w 0x1f7c31181bd09af 0x189c22c861b0412 0x187c3e380990442 0x8a2110c6330142)) (q (w 0x7ac321825f047a 0x191c12f87d689b3 0x13842fd87bd04fa 0x1f1c3f686270fca) (w 0x18cc050861f0442 0x114c26c45078132 0x152c283861b037a 0x1f7c3f2862309c2))) (q (q (w 0x8840f887ed0c4e 0x187c3e380010132 0x135a000c6330142 0x88622c861b0892) (w 0x1f7c31184530f3d 0x8840f881fb0c4e 0x187c00084590c36 0x1f1c04c86330142)) (q (w 0x17c26a84fa8003 0x7c00d83348443 0x135617c87ce866b 0x135e28185e90a25) (w 0x155226cc2c7079d 0x9cc27dc4f70b9a 0x431f427380be 0x141e08280c28003)))) (q (q (q (w 0x18aa285c3490c55 0x17f42c6450f869a 0x14a62f385908a4b 0x129a29bc7990671) (w 0x1022a5c46704ce 0x91c1b9801d0036 0x154e1c5854a8083 0x115c317804104a1)) (q (w 0x94622c861b0083 0x18bc2c283730ef1 0x143c2aac4570f76 0x189c25f86430a1f) (w 0x94631f863304a2 0x15761a283590fc5 0x160e10a80410c4d 0x6ec31187df0c3d))) (q (q (w 0x14f40ea858d8f26 0x1574321858909ba 0x7400d847908a6 0x157600086130132) (w 0xf7c00f801d078d 0x1f2a311c4550c6e 0x16dc26d853b0b1a 0x7422986430c46)) (q (w 0x26402086270aba 0x116430d86330b06 0x18fc12880010c26 0x1063ed863e8003) (w 0x17b2128c3470fa1 0x91c128455d8f4a 0x115c229862f0c86 0x157424942518c66))))) (q (q (q (q (w 0x190c28786328b07 0x1041288627097e 0x155432140418c7e 0x7c423c8453068a) (w 0x18cc28587be84a3 0x18bc2db84db0b0e 0x10412884570c46 0x18fa000c63f0002)) (q (w 0xf1431b404188b2 0x111400f801d08aa 0x94629d84db0b6e 0x6c020861b03aa) (w 0x4224863f003a 0x114c3e081ea8a17 0x10430d81f30c3e 0x142c0f887a10c4e))) (q (q (w 0x10604c863f0002 0x16241e284dd0b71 0xd1431b862f0662 0x6c23c845508ae) (w 0x111c222801f003a 0x136c2c3833289bb 0x190c2db81d70922 0x114c31182510c5e)) (q (w 0x137422c861b08ae 0x111c00f801d0036 0x142c0f880410892 0x15ca000c63f0002) (w 0x9f425a40418bae 0xff41af845084a3 0x17b427085c70bb2 0xe405c435f8936)))) (q (q (q (w 0xf843a640b983fa 0x96402c44498e96 0x9660a8816e80b3 0x752248c5e90aed) (w 0x110c047813303fa 0x13743d383c089bb 0x1502270c43f0266 0x32c06782e505c6)) (q (w 0x5d40bd836306c2 0xefc3d8832c82eb 0xce2285c2bb02f7 0x1324263450f858e) (w 0x13263be84e6898f 0xcba273c2bb077d 0xfac2734555811e 0x15de22b86ac8ae7))) (q (q (w 0x1ab2272c4e50091 0x8d4149458d88a6 0x23604681d28b8f 0x132a279c4f300bd) (w 0xeb41df44cb8bd6 0x190e15e83be8c27 0xc6421d4779875a 0x1e7618c84328efb)) (q (w 0x10d23bbc7770b69 0x16dc1df415d82ba 0x128a26dc58709b6 0x137c2af45b78716) (w 0x157e0a983dc89bf 0xcba3cfc36b0925 0x105425147a18636 0x1dc10682588f63))))))) (q (q (q (q (q (q (w 0xe041d0425980f6 0x1ef618d832c8f77 0x10d23e0c2bb0659 0x28419e47c58366) (w 0xbcc19647c788da 0xc6c16382bb0672 0x17c42ed47cb88d2 0x16bc2a347cf8b1e)) (q (w 0x3641d147d18b2a 0x19403083988fa7 0x7443d3878e8fb3 0x179c2e047db8266) (w 0x15162f385448fc7 0x99c2a581e10c02 0xf443db85da8a97 0xe823dbc14308a2))) (q (q (w 0x1fb61a887e58632 0x1fbe1a981110745 0x1ec23cbc79700bd 0x4cc3c347b18906) (w 0x10d420884b28fe3 0x1fd60dd81d08fe7 0x169a3fbc3f50d09 0xe8c24b87f98f72)) (q (w 0x1ff62ae84a28ff7 0x17ec3ffc5fd0b9d 0x200625185fb8866 0x1692401c7910bd9) (w 0x8f424b48058a4a 0x82415048078902 0x12f403d807904fa 0x202e23f84929013)))) (q (q (q (w 0xffa406c34d0d31 0x11f424943ff8f12 0x16b62d785ac8f13 0x17a407c4bb04a1) (w 0xeb41e044f589ea 0xb1c29b84a29023 0x1eac0e945378836 0x201419c45898b12)) (q (w 0x204e18c82da8f57 0x125a40ac5d70ba9 0x97c0f44817848e 0x1f961a687e49033) (w 0x8ba40dc5c30b25 0xeac273481d810e 0x20862f38570903f 0x124a411c2dd0be6))) (q (q (w 0x200e23d87e91006 0xf022dac5e70b69 0x1dde1f584930eee 0x1612412c4250961) (w 0x1fac19645858bce 0x209e15d87eb8926 0x10ea414c3e1077d 0x11ec249482b8366)) (q (w 0x16de23d85b6905b 0x742417c4b90961 0x17342824831837a 0x141602f80a709ee) (w 0x1f3e22887cf0671 0x13c23d3c7a703a1 0x148c0b048338bd2 0xeac1d6876082c3))))) (q (q (q (q (w 0x4cc3d387f08a47 0x6f40dd86fa8f4f 0xd4418e87c08df7 0x20d6387870d0f83) (w 0x11420d0c0330341 0xd440bd45db8bb6 0xeac285417b863a 0x9ec05581ea8a17)) (q (w 0x20de1a387bc84f7 0xe241d382f70671 0x9c41ca84a68713 0x125c06d83a29073) (w 0x20ee2f985a906f2 0x20f63b384650e99 0x20fe38084650e15 0x20fc233846d0ea9))) (q (q (w 0x21060a881e8907f 0x1f5c20d825f0e82 0x1d1c3a4847b0b6e 0xf42421c4bf097a) (w 0x21161d584630836 0x6322b4c5e90ad1 0x396118822d01ca 0x12540c6c7b90ba1)) (q (w 0x404036422d886a 0x12f425984b5061e 0x211e1a6872c8463 0x1ffc2de48498e7a) (w 0xcf422583d08fff 0xe2c2f385910b82 0x81442186010836 0x11ec116484388c6)))) (q (q (q (w 0x8cc12a841b0e8e 0x210c150829f034e 0x5443a0813d0132 0x53411887491092) (w 0x1d1434e866903d2 0x212e39e82050fbe 0x213622a83e10e7d 0x5443a080f71096)) (q (w 0x8143ef874503d2 0x1d1c23d8494909f 0x59c14e823304aa 0x5343a282310e92) (w 0x19a410287df03d2 0x8cc24a42558d3a 0x1d1c043847b045e 0x11e405d8453015a))) (q (q (w 0x16fc2f885ef04aa 0x210c427873f108a 0x8c43a488490e7a 0x1d1434e8669029a) (w 0x7a409e81510e82 0x212c10287df0132 0x1d14426874508aa 0x8140f481510e82)) (q (w 0x69c119829c810f 0x106c23d8435092a 0x216042822e829b 0x107c02f84fb04e9) (w 0x10441eb4231883a 0x9d623f879e84ab 0x1592042c0850029 0x133429944fb8bd6)))))) (q (q (q (q (q (w 0x1a266c1b50092 0xeac39f44cb8996 0x69c119822c8acb 0x179c2b882dc9087) (w 0x10ec27185d30076 0xa6c27881a70bd2 0x1b4073811500be 0xee05882c305a6)) (q (w 0x41419087ab074d 0x21440e84710182 0x1a74318803b002a 0x19a434d862f0cce) (w 0x1d241c58319069a 0x208a01dc2c3097a 0x4ec0b88495006e 0x8cc129829908aa))) (q (q (w 0x1d1c23d82130c62 0x1d2418c834d097e 0x1f441a04085897a 0x11b405081f703ca) (w 0x21401d40c18376 0x116437580c10d7e 0xb0c09e814f0296 0x1d041fa83d707b2)) (q (w 0x1044211841b0842 0x1bfc236821302b6 0xe2c396834d010e 0xee25e87490e7a) (w 0xec042c5fb0b6d 0x12fc3a487470632 0x1cf4236872d097a 0x1e7201dc0870dfe)))) (q (q (q (w 0xf3c2de85fd0b9e 0xeac23684b30822 0x173c0a640c1858e 0x16f42f885fd0bde) (w 0x3043a487e90b7e 0xfd439f8741058e 0x1cf4236872d07ee 0x114c3a380870dfe)) (q (w 0xa7a073c2130076 0x11f407d82a11086 0x1094216874300da 0x1d1c33480c10e82) (w 0xc3c208869d08a6 0x115439f84b3096a 0x84c39680870dfe 0x16aa060c03b0e7a))) (q (q (w 0x10ec1d385d50bae 0xa7414f81a7020a 0xdc0d38170829b 0x15c42ea82dd0efa) (w 0x17cc2fa85e70bae 0xe2c0a68233092a 0x5fc09d847b0632 0xf6407282c30296)) (q (w 0x10543a0874307ae 0x1cf439684110836 0x11e41a280c10e92 0x1a74229874708aa) (w 0x84c01d84590c62 0xc64042403781ce 0x11b439680370077 0x1d2404386ff0e7a))))) (q (q (q (q (w 0xde22987470182 0xce2042c44b077d 0x13b2043c3910642 0x74a060c0490b46) (w 0xe3c25340e181c2 0x122073c27101cb 0x124c127824d06ee 0x20cc02f414b892a)) (q (w 0x39c264814a829b 0x39e23d84210846 0x1cfa01bc0370e89 0x1cb41f5814b88aa) (w 0xde3a28037029f 0x14e20bfc5a50745 0x175c2e542538bce 0x1cf41a680868533))) (q (q (w 0x129212ac2550586 0x129212ac2550bf6 0x119c2f9860101ce 0x174c21940e788f6) (w 0x1fa4163873c8537 0xc6414d85e70b82 0x106c13b86ff08ce 0xa6e1f082790e92)) (q (w 0xda14ec2d70865 0x1cb422a873f0536 0x95214dc7410e8a 0x1cb42c883eb0632) (w 0x18bc33380e70bce 0x1cfc233825f0d36 0x1164375874708f6 0x1d2422a83f508a6)))) (q (q (q (w 0xdc13b86ff04f2 0x97201bc7450536 0x7ec149405780ae 0x9409d40e78222) (w 0x55e01981568277 0x45a0acc03302b1 0x1ec0dc411780f2 0x2be01880ae8373)) (q (w 0xc32056c0310159 0x1ec0db4255806a 0x25e0118096836f 0xb52017c02f0079) (w 0xfd412c403d806a 0xa6e23d878084b3 0xafa049c01b0125 0x7c16042bf803e))) (q (q (w 0xb3e01682ce8583 0xb32168c02d05a1 0xac0a342cd805a 0x5260158148828f) (w 0x4e2014c029014d 0x7409b40a7803a 0x4e603981b4826f 0x44a04ac01b0129)) (q (w 0xd43c6411380e2 0xb4e1f287f0836b 0x211213dc20704f5 0x119c41c42d587c2) (w 0xd061f3881e861b 0x152a1c7c3e30a15 0xfbc3ed43f788ce 0xee232803a88e3)))))))) (q (q (q (q (q (q (q (w 0x200a118c41b0461 0x122c0ba44c987c2 0xd7e23e835e82eb 0x1a267c4cf000d) (w 0x134c00344d189a2 0x134e2758048800f 0x122271c4e90091 0x13dc02f404989de)) (q (w 0x17e27c805e89d3 0x61a091c5190245 0x177c22841878a62 0x13b62ec845089d7) (w 0x1142277c5dd08a1 0x178c22844f18bc2 0x48e2eb812288a3 0x16520c3c5d7030d))) (q (q (w 0x16bc2cf44f78b5e 0x142e2b0855089f3 0x13b228cc5fd0b31 0x17c42a644ed8bfa) (w 0x14e62f8859a8a63 0x13ba2a5c5f10bb5 0x17a428144ef8bce 0x147e2f4851e8a07)) (q (w 0x13fa295c5e90a55 0x17ac29644ff8bd6 0x15362f585788a5b 0x15f2267c5e5099d) (w 0x173426845518b9a 0x134e2e684d289a3 0x17a274c5cd09d1 0x155c003405f8b46)))) (q (q (q (w 0x1262ab8048800f 0x52018c0310029 0xd400a40338066 0x155e32e8014806b) (w 0x522b0c6530029 0x19cc00a45718ce2 0x15f632780148af3 0x522c8c6570029)) (q (w 0x19fc00a45958cca 0x166e33b80148b33 0x522cfc67b0029 0x19a400a45a38cc2) (w 0x5633680148b5f 0x1b2007c00f00d9 0x4c03640118022 0x1b6305806c8027))) (q (q (w 0x1b2017c021005d 0x18942ab406d8c22 0x158630c85608aaf 0x15e22b8c6390ae1) (w 0x18542be45798c76 0x164630e85908afb 0x16622cac62d0b29 0x19042cd45998c92)) (q (w 0x167e322859e8b37 0x16ba2d1c6290b45 0x18d400a45af8c62 0x16de1a487ca802b) (w 0x1e1a2dec3e50f4d 0x7fc14b45c18262 0x62420445cb8222 0x4cc0e84189880a))))) (q (q (q (q (w 0x1e4a2e6c1bd03f2 0x62420745d58266 0x1f0c2ea45d7880a 0x1b1a2ecc23d0902) (w 0x124a2edc751069e 0x1dc01745dd8902 0x177e1f6875a805f 0x1c622f0c101015d)) (q (w 0xe5a2f1c48108f6 0x129a1cbc39b00d2 0xff21cdc46704d2 0x6240c045e58826) (w 0x179e03583090812 0x1c1c38a839b0ee1 0xc5c18984f28bd3 0xe8408681070bd7))) (q (q (w 0x19d435586c70746 0x70c0f041078c7e 0xe141c087548bdf 0x173611a85cc8be3) (w 0xb9a2fdc21d06c5 0xec43bf45fd8a9a 0x98c3e485cc8c17 0xebc1d682e68c23)) (q (w 0x14d428c84ed06c2 0x8cc02c883105d2 0x4143bd829f0a9a 0x6f41d083a309aa) (w 0x166253826b04da 0x94c29c85fb1061 0x129c02c85a90b4e 0xcbc2c2859c80b3)))) (q (q (q (w 0x44c06a80d906c6 0xe8c26a84e90a2e 0xba618e83670742 0xd8c03f83030efd) (w 0xcbc19c83af0762 0x161429484ef0a72 0x7f417485a90b4e 0x128c136826b00b2)) (q (w 0xc741b38133094e 0x17ee2328611037a 0x131c06685130225 0xe8c03f80d7011e) (w 0x19161d783b106c6 0x182a327c2390a81 0x1eb43d0460b875e 0x81c363808f03aa))) (q (q (w 0x18fc2f485fb03e2 0x1aac33a86ad0c82 0x1c9c0de83670266 0x17a638a84650c22) (w 0x14e42d686450f41 0x17fc302858509de 0x6f430885e90c02 0x1bd41b3831d08ca)) (q (w 0x1d6c38a876f0ea2 0x1d1431f86dd0cea 0x1dd42f88771090a 0x1d3c212874c8bd3) (w 0xeac1d683810bf7 0x194e1c0873c8c8b 0x15ea32bc3810dd9 0x17a22bdc2e7099e)))))) (q (q (q (q (q (w 0xaf419645e9896a 0xcb415d872e8cbb 0x162332c7a90cc3 0x9ac10482e903fa) (w 0xe6c253870104da 0x1c7c33285a70bfe 0x1a7c335861106ce 0x18d43aa87530d42)) (q (w 0x15ba02cc133063a 0xbf4332c2cf000e 0x154428b4669805a 0xbd42a8c11305ce) (w 0x14942d283a10746 0x22c06686690672 0xaec15e8091011e 0xeac1d783b1075a))) (q (q (w 0x1e842e6836306c2 0x14e42a58795065a 0xc740de87a90f9a 0x134c28b466d86ce) (w 0x23c11c811309a7 0x173441880cb05d6 0x95c1b183610f42 0x13c4228859d0f6a)) (q (w 0x4cc18e81bd09de 0x22c332445180ea 0xb419687a10576 0x19961d883af0756) (w 0x32c06782eb0c9d 0x95c1b183611062 0x19942c0858b0a32 0xc7422883af0762)))) (q (q (q (w 0x1d417b802d0266 0x44c26b802888a3 0x135e07580cb019e 0x16742c2866509dd) (w 0x7e40fe84d706c6 0x4075845103ea 0xcf41d083a305ee 0x19b42c785a70672)) (q (w 0x618e81bd06ce 0x17fa02cc5f100b2 0x114c3a944518a96 0x16602c83470c9f) (w 0x19b619682bb0da1 0x16602c84530dbd 0xb3a282c26b0a09 0x15a42638671876e))) (q (q (w 0xbf42b4c2c10ac6 0x164229875c8ce7 0x19de229874680b3 0xec4334405980b2) (w 0xf942e0467b8756 0x724267866909c6 0xf962d9867b0a96 0x123402c84530ded)) (q (w 0xcb415d873a80b3 0xb9c0bc81868b83 0x1e0c1548233034e 0xa7c1508491029a) (w 0x135c28985150676 0x41417582f50226 0x163c2d383a10746 0x8243d480cb019a))))) (q (q (q (q (w 0xd842e684dd0e56 0x162c28c825706c6 0x4cc2e085810b0e 0x19f435986e106ce) (w 0x76c22084650c8e 0x1d2a0bcc83f0c9e 0x1cba19dc75f08ca 0x5e426bc34706a2)) (q (w 0x1d24232873c82f3 0x1be423286ec8b83 0x16419d85c102f2 0x34202cc5f1091a) (w 0x5e6075808101aa 0xd8c2ce85851069 0x664274851102f2 0x129c25182f701d6))) (q (q (w 0xce419e83a10746 0x196c2c785a70bfe 0xc7424283670d1e 0x5e6387834708ca) (w 0xd9c0bc87a91069 0x1c3c38c87130e22 0x12d42f8805902f3 0xbf433240598bd2)) (q (w 0x1e5419c836706c2 0x161429484ef0a72 0xc6c2f4c6010bfe 0x43704647837a) (w 0xf92323c647094e 0xaf415a80d900fa 0xcf41b083a30576 0x16b419687a10672)))) (q (q (q (w 0x18142c285290a72 0x129c1b386010bfe 0x1b2c30d86550d0e 0xd1c18d86470df2) (w 0xb5c04586728c8f 0xaac1b083a105da 0x16b419687a10672 0x161429484ef0a72)) (q (w 0x196e30085ff0c0a 0xd9c1a381bd094e 0x18dc33786ef0ebe 0x193c246831b0c8e) (w 0x5e2323c6770be2 0x6f42a541798be2 0xb41f2867b0d96 0xaa417682bb00ea))) (q (q (w 0xe841d180d900fa 0xd9c1978361065a 0xcf43a285390f2a 0x1d6c3a883210672) (w 0x18142c285290b5a 0x1dc425386010bfe 0x5e424686470eea 0xc6c33641798be2)) (q (w 0x1b6421286da8c8f 0x191a327c3ab075a 0x20bc32784f10f6a 0xc6c0de80010dbe) (w 0xaec374464786ce 0x1094379464f865a 0x19b61d583ad0de2 0x138c0d48131030d))))))) (q (q (q (q (q (q (w 0x89426584cf0ef6 0xbac27881c9043e 0xd8406580cf0552 0x161c3da851906c6) (w 0xbdc075864f0b02 0xce419e83a10746 0xd9c18d858f0b4e 0x61e34386550c36)) (q (w 0x1b9c292811102fd 0x13f440783390126 0x32c26386e307ca 0x72c15d82bd056a) (w 0xd8c1b081c90386 0x14e42a5832f065a 0x20bc33681870f52 0x186c32a86870dee))) (q (q (w 0xc6c1b386470d96 0xeac1d685fa8127 0xd9c330858109da 0x1bb4417831d037a) (w 0x24e33b80930ea6 0x22c16b82ef0ad1 0xaac17b832f065a 0x1fb41dd866882ff)) (q (w 0x18dc3ab84250eb2 0xecc2bd41878556 0xbac0c381a9876e 0x14641b18361019e) (w 0x18dc155817f0b02 0xd9c1d082f70cde 0x4a40bb8122830f 0x131c01482e70282)))) (q (q (q (w 0x158c2818491029a 0xa8c16b82ef0582 0xcb41b0808f0116 0x13ac2c084f9065e) (w 0x3ac0c384ed09e2 0xcf41d083a305ee 0x18dc2c785a70672 0x6f41b386a30cde)) (q (w 0xb6421941238636 0x10943ac83bb0cd2 0xab420886370eae 0xbf42d588150352) (w 0x19bc31b818702fe 0xbb4197808b055a 0x159a0a0c367065a 0x1fb41dd82c1000e))) (q (q (w 0x19bc31b84250eb2 0x5dc0d4875682ef 0x14942d283a105ea 0x22c17681410672) (w 0xcbc1968361055a 0x48c3d485390a96 0x20bc1b381bd0636 0x1b5c33786ef0e96)) (q (w 0x24c39f875d0c6e 0x24c26b86768127 0x1bd400086dc8127 0x1d6c3ba87450ea2) (w 0x1982000c48d0126 0xd9c32284ed0b02 0xe043a9882f063a 0x24e32b81bd09ae))))) (q (q (q (q (w 0x24a091c3810e95 0xe043a84093891a 0x432981230126 0x1c5c22987148003) (w 0x16412f81790002 0x1d403883a68003 0xc0c3cb82ce80b3 0x24e016826b0946)) (q (w 0x87408981fd1061 0x5de18c82dc8283 0x20c403e81fd0129 0xda4272823903ae) (w 0x5020bcc1bd06da 0x5e41b183a30196 0x13a40a685010a2e 0xb413584a30606))) (q (q (w 0x1f3c19e80f100b2 0x13dc27685350b4a 0x129c13184f109f2 0x6f4190854b0bfe) (w 0x61e1a687368283 0x6a6136826b09e5 0x422b845d0edd 0x1392000c3970436)) (q (w 0xdb41b48179025e 0x15bc27e82cf0fca 0xf5a0bcc007098e 0xd1c42341c987e6) (w 0x87e40287e48397 0x153c2ce8175044d 0x8960b2832c82eb 0xb661a3831b0cb5)))) (q (q (q (w 0xbde22d84550edd 0x740ea40018002 0xc6439a43038036 0xc5618a83a0872f) (w 0xc9c2a543e586d2 0xca426744918772 0x135e1a985548653 0x13c618c83550741)) (q (w 0xb9a27cc3510e35 0x44c1d282eb05ea 0x132c00385150afe 0xab430883ad0762) (w 0x23c3d784d68a03 0xd8c10e81d28a9f 0x16042c5851904ae 0x6f40fe808f09ae))) (q (q (w 0x1e0a10ec367063a 0x15021b8c37506e2 0x32c06782ad05d6 0x169c1b183610742) (w 0x16043d4851909da 0x153c26b8129025e 0xd9c18e81bd06a6 0x155609983c68a9f)) (q (w 0xb7a2b3c1130749 0x3c01945698072 0x2440e940338026 0xcf22bdc1bd0476) (w 0x4bc41845818636 0x10543ac459d8472 0x135626a83a08b4b 0x1e3a040c0810451)))))) (q (q (q (q (q (w 0xaec1f7832d0896 0x132c11c80808bf7 0x1412040c1bd0f06 0x49c0c0450584da) (w 0x2e41cf82de824f 0xd4c01c82bb0bf6 0x14ec0208785011e 0x60629e850d0f6a)) (q (w 0x132a16fc38b0b01 0x13521cfc3b1075e 0x34c089438d871a 0x5340c5851304b6) (w 0x41417d829f0542 0x62e1d184a30742 0x96e18f808b065d 0x1d4214fc1130711))) (q (q (w 0xc9419e42fb8716 0x8f424a438980fa 0xc561bb831489ab 0x166a17dc45705f5) (w 0xab43bf450d8022 0x4a404585fb85fe 0x74c251836109de 0x1e941c2831d1062)) (q (w 0x19d435582530a32 0x201c2f985ed0c7e 0x9b40de823d06e6 0x532308c74504d6) (w 0x20dc08985130cd6 0xfc17582ed074a 0x1243258006807f 0xab401f82e70afe)))) (q (q (q (w 0xd8427782ff07f6 0x23c1c2831d0946 0x16740e981290116 0x16b418188310af6) (w 0x161412985190f4a 0x201c2f985ed0bee 0x9b40de823d06e6 0x52a003c26304d6)) (q (w 0x201c2f982530baa 0x1e308800706d6 0x17b401fc7a50a7d 0x1c29fc36b100e) (w 0x1754230875a800f 0xdac40385f304a6 0x178c0038457000e 0x17ea003c21b0002))) (q (q (w 0x22c2778361023a 0x115c3694461863a 0x128c36e84610bf7 0x14643d2883103a6) (w 0x9ac2f985ed04a6 0xe1429f880704da 0x1a0c30b865106d6 0x8f410d85e3000e)) (q (w 0xe92003c1bd0002 0x145c173811305d6 0x32c11084e90afe 0x128c17f83fb055a) (w 0x1e942d6836106c6 0x17b42fb84ef0a32 0xc741c288070be6 0x1d141b586750d56))))) (q (q (q (q (w 0xbae135826d037a 0xe8c1d082ef0aa1 0x198c2804461865a 0x115423c86230e96) (w 0x11841a2834706a2 0xfec15680cb019e 0x13bc1b0836305fe 0x16d413681bd063a)) (q (w 0x62a2a8c3850b0a 0x1a6c333871d1092 0x16b41c284a30aa2 0x17b42fb85190f4a) (w 0xbac1b588070be6 0x97c10d85e3091e 0xd0a175c26b04da 0x1414265856d0ce2))) (q (q (w 0xab4067877b09ea 0x13bc1b0836305fe 0x62c3a88321069a 0x14643d285ad0946) (w 0x17cc2f685f70a52 0x19d43558727100e 0x178c247836b0c7e 0x9b412f81bd0436)) (q (w 0x417582fb04d6 0x7c40fc81f503fa 0x41758457000e 0x1c0fe81f903e2) (w 0x86c2f1853e8317 0x8020c5c0010316 0xd8417f814d0a92 0xe14251831d09ae)))) (q (q (q (w 0x1b4c22b86dc8403 0x161428c87a50402 0x9ac13185f30bda 0x14fc403826d04d2) (w 0x62c341865106d6 0x86c00085e3000e 0x11841dd84c6800f 0xe8408982f50a26)) (q (w 0x1d520c5c2ad0746 0x8062f8873b0fca 0xdac40385f70b5a 0x44a003c001000e) (w 0x442c8426981d6 0xbae344800f0026 0x88c17f860b09dd 0x14641b18361019e))) (q (q (w 0x88e13a85f30bda 0x124a17ac7b904e9 0x9ac3bd42fb8f72 0xc84111446184da) (w 0x9ac22a86ef0dda 0x186c25384a304da 0xe141b586870caa 0x1be41b586f50b06)) (q (w 0x86c00085e3000e 0x6f411d808c8003 0x23609481d4800f 0xe9c15583190125) (w 0x149427685ad0672 0x129c13685350a7a 0x88e24384a30836 0x152608985eb074d))))))))) (q (q (q (q (q (q (q (q (w 0xb9a070c23b01c1 0xcb41b082a705da 0x169c2c284ef0a72 0xa9e18e82e90b52) (w 0x1084230854d0eea 0x6f433a86ab0f62 0x98c135826d0946 0x1d141b38487094e)) (q (w 0x121c10e84a685d3 0xe1436e82e90e8a 0x3860de80e085d3 0xb401381770cc5) (w 0x44c2748516804f 0x15462f5856682ef 0x24c17683f10ad1 0x14e419c83610556))) (q (q (w 0x169c410852909de 0x1e0c1b481070b52 0x18fc135826d0bd6 0x128c21084610836) (w 0x121c25386750d56 0x1d4419080b10bb6 0x43411180068acf 0x2d4076410d837a)) (q (w 0xce419e82ab0126 0x14d411185270a4a 0x6c42ce81410a76 0xc840868567025e) (w 0x9b40de87510bb6 0x106c355863f094e 0x7f405884870946 0x1412049c6dd0656)))) (q (q (q (w 0x14e41b1833d019e 0x16a42d383690a52 0x98c24385490f06 0x9ac274851708c2) (w 0x8aa05ac32104da 0x101c2d081730a16 0x8ec065840b06c6 0x34e0de80d306da)) (q (w 0xb9c2c7853906c9 0x25400280cf0712 0x11c11c812f03ae 0xe6c0de80b50446) (w 0x11842a684ff0f62 0x145c13181130642 0x9ac251842109d2 0x61c24384a704da))) (q (q (w 0x24c3a8832101a6 0x19d435587b10ed2 0x1dbc31f86410d5a 0xe1425184110dba) (w 0x16174832b090e 0x74a049c0cb06c5 0x6f411d80e10fa6 0x18142d6860104a6)) (q (w 0x1f9406e83a6816b 0x8d407340d38632 0xfc439b40e184c6 0x2cc04684c681cf) (w 0x17ac1b483a709ca 0x16b43008253020e 0x1aac33a863f0c0a 0x57a046c1fd0162))))) (q (q (q (q (w 0x6ac0bc8129027e 0x27c155808d00ba 0xcf42a58339013a 0x6f43a885db0642) (w 0x16b429480430bfe 0x1aac33a863f0c0a 0x7f42ce80070162 0xf24073860104a6)) (q (w 0x17636e832b090e 0x6ac27283170871 0xedc1da808d098e 0xcf42a5809d013e) (w 0x17fc3a885db0642 0x180c40a86010a52 0x2c435586750c7e 0x1743b1841b07d2))) (q (q (w 0x6f40fe80070b3a 0x1b743008253090e 0x44c18b84d2800f 0x1761d183a101d6) (w 0x1804294805b053d 0xe9a02dc6050b5a 0x16c167831904d2 0xda43c185150ad6)) (q (w 0x94c2ce80b500ba 0xce419e86050b5a 0x16e30085290642 0xa413580030101) (w 0x144c28a8503029a 0xb141d380eb0226 0x1cdc18c83e501a6 0xce4155805b03ea)))) (q (q (q (w 0x14c43008529067a 0x19d431f86050b5a 0xc842a583c90d56 0xe24385ff037a) (w 0xa014c36d0125 0x13143a8828f030e 0xe00386dd0002 0x1d6a003c3210ea1)) (q (w 0x152c1d5805b88b6 0x1dbc2ff8487000e 0x140de80030ec6 0x140402d4003870a) (w 0xd841b180cf019a 0xc741b3854f0a96 0x121c0de857b070a 0x17fc29c860104a6))) (q (q (w 0x1dbc36e86050b5a 0x1d1435586750c7e 0x62a003c003000a 0xd841b1825b019a) (w 0xc741b3854b0052 0x18042c28487037a 0x18142d685ff0a72 0x1d143ba86750c7e)) (q (w 0x1c0fc81fd070a 0xe00280030dba 0xc000848f0981 0x1613184a68007) (w 0x14ac263849102f9 0xa003c09509fa 0x264283405b88ae 0xc841a6833d074e)))))) (q (q (q (q (q (w 0xdc428b85508103 0xa9a046c77b09d2 0x10843bd854d09f2 0x1ec4136826b043a) (w 0x121c0de84a70946 0xd9c1c2865f0d26 0x16b43f6871a8127 0xe141b380930c0a)) (q (w 0xfc2ac40938e3a 0x8d40fc81b30522 0x121c25f809304c6 0x24e1a88738807f) (w 0xa9a04ac31b0671 0x1084110857f0126 0x1ec4136826b043a 0x121c0de84a70946))) (q (q (w 0xe1414786af0cf2 0x1fb439c409d86ce 0xd9c04e86050b5a 0xfc3a384c3070a) (w 0xfe001800100b6 0x65408f8183000d 0x7cc1fb883103a6 0x8a406780cb044e)) (q (w 0x121c11a82630a62 0x20436a4007837a 0x83c01786d10632 0x1adc1ac80070d9a) (w 0x14a42d684df01c2 0x17fc302860704a6 0x185c24384a70c02 0x12fc36782630ca2)))) (q (q (q (w 0xfc00080030dbe 0x1b42003c3850656 0x16b41b380818fda 0x98c24384a70c0a) (w 0x1b4c1c284bf0d9e 0x401f86df000e 0x4a40be40078006 0x36406a81d70456)) (q (w 0x201a01fc045037a 0x1fe41d0404586d6 0x1ee4022409d900e 0x1d403883a4813f) (w 0xd8415682e68167 0xc5c1ab832109de 0x2d61d283a30632 0x153405a803f02ed))) (q (q (w 0x13a423085970a5a 0x6c00e81d6807f 0x2d624384d48037 0x17540e9808f0295) (w 0x7f405a85f304a6 0x2ca065c23d037a 0x198a059c69b06e6 0x33633383730fda)) (q (w 0xfa046c4210119 0x9b40de87b10842 0x128c129826304d6 0x17f4230403f890e) (w 0x108415683fb008e 0xa42778361011a 0x9ac136803f063a 0x16b428c879b04c6))))) (q (q (q (q (w 0x17cc129801b0bee 0x17b43d284a3037a 0x2cc1b580cd090e 0x32c05a85f70b5a) (w 0x1f840e9401b847a 0x14fc1c2801a807f 0x1c001848700b6 0x16b41c280808007)) (q (w 0x1b4c1b988070bee 0xe003800300b6 0xcb2003c36f100d 0xc3b8401b863a) (w 0x16e1f8877c808f 0xc3b98453008d 0x16b41b58200808f 0x178c11e84950bee))) (q (q (w 0x11e10d8003008e 0x44414a40818dea 0x16c374408d83fe 0x180c40a86cb0366) (w 0x1b9c1318487094e 0x1bdc04084bf070a 0x602386f90002 0x16e16a815d0f0d)) (q (w 0x6a2040c23f0929 0x2042ee837706f2 0x1a1c21084870c36 0x6c421d40b38caa) (w 0x16b406983150352 0x2cc2fa85f7102a 0x1a1c32a861b069a 0x1bb4210831907e2)))) (q (q (q (w 0x1be436580010dd2 0xfc42438801008e 0x1be436586e90632 0xdac3f240b3808e) (w 0x18142d686e90dda 0x1be40598487094e 0x125a000c001008e 0x2059c3790482)) (q (w 0x602386f9070a 0x1292023c1f90e4d 0x2d6243826b0846 0x1ce03a80730871) (w 0xcc2065c78509d5 0x4cc40840cd8f5a 0x17e2069c3ed019f 0x14641b040d58a16))) (q (q (w 0x115c0a540e18bda 0x46c0c1817c81cf 0x44009803081d7 0x74422683c08063) (w 0x544106816c81db 0x78c0cb81e4820f 0x44e079877a821b 0x1ffc21a411f8602)) (q (w 0xf840cb819105aa 0x1e0c08f41298836 0xae40718129023f 0x124c24a84a5030a) (w 0x1e943c383bf0786 0x17442e785b50f72 0xf841d5847b0ba6 0x1e74016841b08c6))))))) (q (q (q (q (q (q (w 0xb1c34f841b07c2 0x205414e83be825f 0x128c30086030b6a 0xf841d5847b025e) (w 0x4da097c41b08c6 0x14cc28e81390536 0x63c07187830182 0x10d40c2811905e2)) (q (w 0x16c249849500e6 0x1e1c1df83c305aa 0x16d43f187b9102a 0x11ec30085ff0c06) (w 0x16e20d83e10756 0xc04151838b0599 0x17d41ce84928183 0x15bc06083bf0f0a))) (q (q (w 0xeac03984330442 0x129409480f307c2 0x128c180812f005a 0x11ec20d846300b6) (w 0x306016811e80e7 0x1a2c343820303d1 0x13bc35581dd039e 0x132c15f831f01e7)) (q (w 0x4f408c825f09f6 0xcdc079411f85e2 0x30408f856b059a 0x4f417880e3030a) (w 0xb5424984950546 0x1ee43c383bf0786 0x174c2e885b50fc6 0xb4097830100e6)))) (q (q (q (w 0x97c25183e10756 0x11ec02d84a50252 0x10ca039c41b08c6 0x13243f185d3073a) (w 0x16c2518073079e 0xeac1f084630836 0x4f440c405b88f6 0x1ce23182d5094a)) (q (w 0x3b2060c0cb077d 0xa5a065c5b504a6 0x1742076c24b0216 0x4cc06540f38b66) (w 0x8c2085c24703f2 0xf440f281e101e2 0x16c41238791081a 0xeac16985bd0286))) (q (q (w 0x126a08fc1bb07c2 0x1624198412988fe 0x4be18d834b011e 0x4de16482cb0efd) (w 0x11a419f881b07a9 0x4fe234850e8273 0x12d20a0c0fb022d 0x2ac05e414381f2)) (q (w 0x4560118021022a 0xd9c2a985e905b1 0xc6c3048017090a 0x52e1c58465068e) (w 0xc6c3e382f309ad 0x13b42f6415d868e 0x5f6123849c82f3 0x4fa0c2c2bb0b29))))) (q (q (q (q (w 0xc3c1cc4187843e 0x1fb20c7c4b30317 0x64618d813f100a 0x57a0cbc48507ed) (w 0x112c066415f8366 0x33615d878f03aa 0x5b40b8819b0371 0x5b60298021004a)) (q (w 0x606099818103a9 0x5060a08143022d 0x1f920a1c42d00d9 0x37c3d0419b8702) (w 0x3643d040df81c6 0x37606f829301ba 0x37e243826d01c9 0x38e20983b30f6d))) (q (q (w 0x2c00483210029 0xb5c21b40e5801a 0xf3c0b5862d034e 0x18642e985bf0426) (w 0x38c277854b0182 0x11ac1d98021004a 0x18940e1848b07c2 0x30625e84b504f2)) (q (w 0x188431c864101ca 0x242bc830f0822 0x2c2158159001a 0x38e03684270c7a) (w 0x19020acc4bd0b35 0x38e07181a988aa 0x6ae2d784570b35 0x6c6071806b0731)))) (q (q (q (w 0x3940d880c10b35 0x15e40d184110c72 0x34004800b085a 0x188407184290c7a) (w 0x85405e40c18352 0x572071c0230042 0x167c2c8863106d6 0x15f4229845908ae)) (q (w 0x40407d863501c6 0x2425e84b506fe 0x166c140800d0016 0x3400580090182) (w 0x56425840c18c42 0x38e0058009001a 0x18d2072c13f0af1 0x30407140fb868e))) (q (q (w 0x24229859a81c7 0x12ca0aec00d0016 0x2c00680c102b2 0x13bc0ba41598012) (w 0x164431c823d075a 0x18f4320845908aa 0x183c30480170bce 0x189424081c306fe)) (q (w 0x24005800d0b3e 0xdac31a832108da 0x9e413f828100da 0x5742cf815904be) (w 0x2c00480c101c6 0x167a036c621001a 0x31c11740c188a6 0x1214253836304be)))))) (q (q (q (q (q (w 0xfbc06640c7870a 0xdcc41340cd8266 0xaec1f583bf0896 0x1b4324847b0c5a) (w 0x17d41b9849281c7 0x192423d80e30f0a 0x6a431c406d80da 0x1dda036c0fb00da)) (q (w 0x115c2d740e38266 0x34320806d02b3 0x602036c00b0012 0x5742cf4181811e) (w 0x24005800d00da 0xcbc223881680db 0x14f412987b50be6 0x23c1b9835303a6))) (q (q (w 0x167c0ac815d848e 0x34005800908a6 0x6ec036862903e6 0x2c004859b0c42) (w 0x8bc2ab41b1801a 0x78c07f826103af 0x2404c80af01fa 0x18a40f9800d0016)) (q (w 0x188423681bb00da 0x7cc13085c683bb 0x99405281e28403 0x87623681bb03e6) (w 0x8862ad87b9102d 0x9720a1c42b0285 0x8a611782238972 0xa4c100823303ad)))) (q (q (q (w 0x7cc006800b0012 0x75e03686290c42 0x8bc12e84b90b35 0x144006800b0012) (w 0x242cd420180a6 0x1502115c00d0016 0x89c15b82b10306 0x3743de88310242)) (q (w 0x94c277879b09be 0x17cc2f685f90b0a 0x5c1b98481100e 0xc6c11a860f0c12) (w 0x78c05180c1068e 0x3400580090bde 0x98423681bb03e6 0x18a4320862d0c42))) (q (q (w 0x30206ec63500da 0x3742a187b9000e 0x3400580090c82 0x24006800b0356) (w 0x3e407a81d6800f 0x26405f8105022e 0x144011802103c6 0x6ec036862903e6)) (q (w 0x18d423681b10c2a 0x8a40a040c18c42 0x14408b80f901ea 0x88c25a40dd80a6) (w 0x2bc2f080ff03ba 0x734036805300a2 0x3d611580090c6a 0x48605f84730179))))) (q (q (q (q (w 0x1854011802101ea 0x155c11580dd0362 0x24006800b000e 0x39207ac06d039a) (w 0x12d418d814306fe 0x11dc318862d0966 0x2fc05e834506b2 0x18540118021015e)) (q (w 0x8ac06e86350362 0x3400580070aae 0x13dc03681cd0012 0x12d205fc0f50a8e) (w 0x7342f080fd0402 0x2c003855700da 0x48405f8009001a 0x6c430a80230042))) (q (q (w 0x1c2ab822b01ba 0x734004800d0016 0x115c11540bf80da 0xa14057812081cb) (w 0x155c11580dd017e 0x340058009000e 0x73403680230042 0x1922003c1b10c2a)) (q (w 0xd6431880070296 0x185403686290c82 0x18840dd86350362 0x2fe2428552815f) (w 0x18a431085450c02 0x18d4003864900da 0x1c05f864881bb 0x188431a806d0c52)))) (q (q (q (w 0x181c26f80c0817f 0x99c05780dd017e 0x18a431080070c92 0xdbc197400780da) (w 0xdbc094406d863a 0x1c22c861c815f 0x3400580090b36 0x2fe3dc855a800f)) (q (w 0x55a060c4bd02d9 0x2ec05640dd8346 0x3d60ce81b88177 0x8401283f5020d) (w 0x119416f4107800e 0x18ec0a184b28243 0x4a61c0858108d2 0x11a42c0837f0969))) (q (q (w 0x7ac04c86350182 0x7c400388410af2 0x30600680090016 0x79c05e80f9022d) (w 0xaec1b987bc81f3 0x114c316859f0c6a 0x2400681a90c72 0x3720a0c7a90016)) (q (w 0x19020a1c00b0286 0x3dc05641418282 0x186406081670542 0x11642c8857d03fa) (w 0x12f40058009001a 0x7c413e81e903d6 0x4a431a40c1800e 0x7ac04c80c1022a)))))))) (q (q (q (q (q (q (w 0x1904003827d097a 0x3060a0858f03e2 0x18d418d82c70271 0x7ac0f48099027a) (w 0x18e41f183ab000e 0x3d40b541158352 0x3d60298021004a 0x3d40f381170179)) (q (w 0x14401180210512 0x4542ca40bd800e 0x18540838579017a 0x18a40fc81fb0c32) (w 0x190422c85910182 0x2c004800d03e2 0x2640908634817b 0x3060f8800703d6))) (q (q (w 0x7e430c80f901e9 0x14401180210c52 0x7c422c8591000e 0x8e0058009001a) (w 0x189424387d70029 0x30412f802304ee 0x1c006800b0012 0x5042ff858f0c82)) (q (w 0x155a011c0bd0c92 0x1cc0f4848704ee 0x15e416a841b027a 0x7ec30c85a3020e) (w 0x1924011857d03fa 0x5042df85ff017a 0x2432084590b22 0x18e4003800d0016)))) (q (q (q (w 0x1922011c1f10352 0x12fc25e859f00b6 0x18e4006800b0012 0x8c0d540518352) (w 0x8e006800b0012 0x1ce19083810679 0x135a05ec4850fa9 0x3061b9815d089e)) (q (w 0x20dc2c285f30939 0x114c2cf824706e6 0x18a431a862d0576 0x6a431c80e50c62) (w 0x2400684590b22 0xe4419e40f58016 0x2407a859a81f3 0x131a07ac00d0016))) (q (q (w 0x182400b81c1037e 0x9f42e887f2822b 0x16c1a086490b66 0x114c22b859f0c62) (w 0x15e40d383e300a2 0x24012810702e2 0x1c010800d0016 0x7a2010c1a90c72)) (q (w 0x192413b84b301ba 0x167c2ec805b0aae 0x1c1e4805108a6 0x6a431c84590b22) (w 0x3400580090ac2 0x50c07b82a0804b 0x3dc05d4051897a 0x2ee00484790542))))) (q (q (q (q (w 0x12fc2cf803b0029 0x7a402886490176 0x15841f7800703d6 0x2c004800d0042) (w 0xee20881a90c72 0x14a4161833f0c69 0x10fc22585f307ae 0x4cc1b587770926)) (q (w 0x192423d803b0132 0x5540db80bb097a 0x14c012863b03d2 0x17642ab87df04ee) (w 0x18e401085610046 0x1c22c85910352 0x3407a84530b3e 0x52010c0090016))) (q (q (w 0x2c004800d0636 0x18b40108640804b 0x334226878e8043 0xb1c00a403b8266) (w 0x342dc857505b6 0x18e415d800b0012 0xeac18c83bf0352 0x2400681070af2)) (q (w 0x6a431c82bb0016 0xaec1ef855480a3 0xcb2029c1a90c72 0x14c2dc87b506ce) (w 0xaec0288561004a 0x3422c859107be 0x6a431c800b0012 0x34005800902b2)))) (q (q (q (w 0x3e2010c0210c5a 0x842cd40518642 0x86006800b0012 0x24029c2090b35) (w 0x84003800d0016 0xad408a84e48177 0x18e42d982d2819b 0x3942d740dd8352)) (q (w 0x396006800b0012 0x37428480b90b29 0x16442be808f0222 0x840038203041e) (w 0x242b080bb0c52 0x166c072800d0016 0x2e6006800b0012 0x2ee121813503b1))) (q (q (w 0x2e406ec20d0b35 0x1c006800b0012 0x37401040b98042 0x340058009000e) (w 0x2406e861881eb 0x84003800d0016 0x33615e80cc81bb 0x3400580090309)) (q (w 0xea07bc1a90c72 0xee1f782bb0f66 0x23c01280f70661 0x6a41e28638804b) (w 0x7642268245019a 0x162c3c2825703aa 0x37409980250b0e 0x18e4011860f002e)))))) (q (q (q (q (q (w 0x172a00bc08f0352 0x156c07a8561035e 0x5c12180bb0f9a 0x8c006800b0012) (w 0x5e04781a90c72 0x5c011c0530b45 0x1c006800b0012 0x8c01040178042)) (q (w 0x24006800b000e 0x9623f87808047 0x41c2b083ed0215 0x3400580090c82) (w 0x2e431d81a90c72 0x14c2f9802480a7 0x9422e859e804b 0x2c00b85af0046))) (q (q (w 0x12ca00bc009001a 0x80c2cd4023884a 0x2c00480170c3a 0x5e0038021001a) (w 0x5c30a820f0b35 0x3400580090042 0x1e07280fb000e 0x26098812b0a81)) (q (w 0x2e19f83010679 0x10ca006c2f90225 0x7d408f40178822 0x962b182c08043) (w 0xca01ac0070069 0x1c0184033800e 0x43c1ba83a2800f 0x6ec0f981e08063)))) (q (q (q (w 0xddc04084cc80a7 0x9fc25940818166 0x13ca05cc4bb085a 0xe841d1831101b6) (w 0xc9c19440bb862a 0x36e22384a2819b 0x37619084510179 0x124a010c46b0041)) (q (w 0x111c072c7850bea 0xd4415d838f077e 0x3cc27340f586e6 0x128a07bc3190866) (w 0xdcc3c440f9890a 0x39607283be81f7 0xf741eb816907f1 0xbe41828432820f))) (q (q (w 0x30c0418096821f 0x1e403b804b018a 0xdec15b832c8097 0x91c0dd81d28107) (w 0x5c4092816e812f 0x20b2061c07b00ee 0x7ec06041138aba 0x45640686a08183)) (q (w 0x11ec1b988270d31 0x1a7418d858d0d62 0x456356811508ae 0x1a8208bc3731059) (w 0x115c34e4115822a 0x48622c86ac823f 0x1a72092c1f70d12 0x17540c086b108ba))))) (q (q (q (q (w 0x174c4154129837a 0xb0c18c82dd1042 0x1a541aa813d07ba 0xfbc08a86b51012) (w 0x1ab412c86850072 0x15cc08f412b8d32 0xeb421c85d30b6a 0x109435483190366)) (q (w 0x1a141f7812b0822 0x1ab440482590d2a 0x4ae34c81150d6a 0x1a8423680a100e5) (w 0x10cc2e983550a52 0x1a3434c84110632 0x1fdc356412b8256 0xd5441082dd0072))) (q (q (w 0x4ac1ee82c307b2 0x4c634c8319027a 0x1a5425e87d90961 0x1a1434c83191056) (w 0x1ad409e83d907ea 0x4c42e9812b022a 0x4ae34c83eb0d5a 0xf041df82b30011)) (q (w 0x10fc04d83770102 0x77c24980b30326 0x17cc3be84330bde 0x94c3c28815081a) (w 0x1bc306853b0a6a 0x12040e183190c9a 0x4a422c868880df 0x5c422c813a8103)))) (q (w 0x1341fa82130186 0x1de1de807b00ee 0x1634358806f0101 0x4ac12f82790d22) (w 0x1a34092828f07d6 0x1a1408a86b51012 0x37c6ad00ee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1144013272673861691),(1,76773431130070052338360373),(2,115457101795695840444555323),(3,7600842271575050961040),(4,16783045073334918462869202503613857796),(5,103367511405016791359545366),(6,118478235568433871456436230),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(10,106663500726358),(11,202326179381328),(12,1391681012522254396),(13,1531274456747122756),(16,2535556246632068606639091914768390),(17,1153061708111863998),(18,14315123802947623362626),(19,180326886998023),(20,12765696389844098834461),(23,1376393),(24,12986931214640713572381),(25,7600842276523591581840),(26,109414427410578),(27,954869236425367636),(29,2048741273108432201379575635451924),(30,13826056386),(31,14056689230934203318292),(32,3481929),(33,3449129),(34,208915598368821),(35,1116998264529788969),(36,15089778950057228369924),(37,7969948304130679447697),(40,12618144968447101689878),(41,93696104744503220824875046),(43,9298082356639026282652),(44,193520355442705),(45,69827377815653),(46,479133192919831409645242526354955785338884),(47,14942214005766452543494),(54,1531292598688981012),(55,69822587386224536925577241),(57,1540295949653041174),(59,9187518986335493955685),(65,102763306749625409194270793),(66,1603338648727216196),(67,12618144968447101689926),(70,11806208975237974138905),(73,138546787328085),(74,103367511432038939215175750),(75,93091900089109639636361236),(78,37782400265222568704172085),(79,229256563482677),(83,10773348923201055662114),(86,86871620378770),(87,208915598581820),(90,1720444884563222575),(91,3547433),(92,1148557008704118959),(93,32154429945816230233684603901816223710809642024964),(94,1720444884563451966),(95,3121473),(96,12544348966809523101721),(99,945890769034245210118560645202),(101,127243279892103603696345124),(102,1787974684080390148),(103,13134563722822712467497),(105,1603340297994412073),(106,3121467),(109,14093884494345342271571),(110,38387896309797099365974066),(111,1720444884563222559),(112,14056968475004438724682),(113,309521885785527021149855588393),(114,37783433336941040001318980),(115,16710926420),(117,1342130966160039973),(118,96718677547953526690521113),(121,3023205),(122,37782769249650786830032969),(123,4058752126109262454857),(124,1720444884563640414),(125,208915598762069),(131,9150657044280147230905),(133,127244054668888038971973673),(134,93696104703966975552249878),(135,202317119610959),(137,210565000568924),(138,9731825765),(139,208915733127253),(143,16711295060),(144,1482897),(145,15301640287),(146,79718418669593),(147,837765199746654375),(149,1040411235293913113),(151,215427259018350419494434127897),(155,17115575191167699038926681480905146372),(159,103366958029716727928602697),(163,10846928735012546469922),(164,10847144907794660253730),(166,14351918195407746891782),(167,136903425597524),(172,1121502970715979860),(175,89464347867014655371427876),(176,107900466575597107100811272),(178,2892117),(186,38365778471049785308155220104408572953469990780932),(187,1582186419313723367543556622385158),(188,14056968488198980911154),(189,31435797993686594593824836),(190,1711436584052072501),(191,3791262813148036956871466950581407628000280580),(195,31133308257342108713238601),(196,130857655943341),(197,16040845470),(198,3121521),(199,1153061707306221726),(200,31133308257342108713263177),(203,38386863053415099488682022),(205,193520221216841),(208,927846537807249552),(218,9408915964909761839248),(228,1121527164602982598),(229,14227808343),(270,11437373174605322559519),(271,1544786355409313865),(272,11843372712351337291829),(274,13023815695588878073924),(278,4612235518062046445616),(296,1153061707239137463),(297,3449141),(298,1076469725167599760),(299,3547445),(301,12544200349672429494291),(313,1582186424452580546205703156662278),(314,3113085),(317,106115154305177),(332,3481963),(358,12027664488512367419458),(360,12027736550504854511682),(373,927840490963058740),(378,3416189),(379,1876092),(381,229256563998812),(385,1387139475112869893),(390,14093884496542821703711),(410,1531292598688980997),(413,139653278523492),(431,2535593387555138236777355211669554),(454,945892580172179116144431136847),(459,15704342609),(463,14499595759925105573892),(481,1603338648861581317),(511,14056968483801538510890),(548,126459138875478),(568,2048766031908885809044951690264617),(611,14351864145614343290884),(613,14499438098204019703812),(615,14647012050793696116740),(616,14794586003383372529668),(619,12544200348022960726041),(620,886400735498763035597200875593),(621,1535784654316781636),(622,93091678890326284491366425),(623,3547457),(624,35969380511212844699951129),(625,14610163604140780027908),(626,14315015698961427202052),(630,15237560108916392214578),(631,15532708014095745040434),(632,1585318752055533593),(634,14610172612439680614406),(635,3514711),(646,74961001748459372992938128),(652,3383643),(655,3186983),(656,3252519),(657,128658296316003),(660,3449175),(667,2576168112700459907925870444691529),(674,3449143),(677,15385134061506068627506),(678,3219787),(687,1071983718196240547),(690,1026937270186041428),(692,812120101089506725772176728089),(694,3252551),(696,1026927378541199460),(697,1603336999258464329),(698,3514697),(699,1745041),(700,1035934577795940454),(704,103367511432038939215175702),(706,3449173),(710,2072721),(714,106663500726344),(716,1144020968852832382),(719,1135013769598091388),(722,1053967665653997668),(726,3514721),(729,3416421),(730,3449189),(731,31133566520768538924982345),(736,139652204781652),(737,3481959),(741,11806208974138462511129),(742,11363649248705535975465),(747,9298230999068846948554),(748,4612140914429103874089),(751,136354743525417),(754,13355992207351039672394),(755,8781708647607618191522),(759,93696104730990772742447142),(760,2080863),(765,136900472635432),(777,1603340298196131908),(801,13134550210374361849933),(809,14227857492),(811,12080373812),(814,102762421323925919114084429),(818,3791264174277504640625925377674616561044201476),(820,252562438029986288850331385860),(893,102266795630643),(956,13134563722822712729677),(957,14462598659850004201478),(958,202317119430704),(960,1711436586065338421),(961,14499483139698522718212),(962,3481957),(963,1603338648861581348),(964,208915598762076),(965,13355992209000575574090),(967,107598235323386772274618404),(971,12064521930267762491398),(972,3137879),(973,3383611),(974,202317522337865),(975,25502392442),(976,12544200349672563974164),(977,208915598884924),(978,3383679),(980,3416405),(984,1720444884563615838),(988,3416445),(989,1585317652275585104),(990,12544200349672563974212),(991,1531272257656758277),(992,1531279404817883209),(994,1657385142991724585),(1006,1071984270166646953),(1007,869297544769233046),(1009,3449191),(1010,1585318752055648329),(1011,108203214755541699464314918),(1013,37783433282890696774795332),(1014,1585318752055631945),(1015,12986931216839736827929),(1018,11363464596172743024676),(1020,3121505),(1021,37783433291900095253938208),(1022,14056991008397483425886),(1027,1711436584052023349),(1028,1148554807130644625),(1029,25502392412),(1032,1603340298196131876),(1033,12101532535098123534404),(1034,3481969),(1035,14020088513049064382517),(1038,855787295843999891),(1040,3449161),(1042,1153061708111864030),(1043,309521885785499997353873653833),(1044,1603338098971525188),(1045,1657381842846228521),(1046,208915733127260),(1047,1148557009912447198),(1053,15495828038945962917917),(1054,139653412741222),(1055,17047142519),(1056,1040435979876753577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2223706,get4 s2223706 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2223706 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xbac0998161019d 0x8c15086a90422 0x1e4031806100ca 0x45435a84bd00f6) (w 0xe403780770d0a 0x1a3409280770d0a 0x4ac08a86b51012 0x10ea037c6ad07d6)) (q (w 0x6cc0b180430ba6 0x10e18c81ff0072 0x10141eb82af0079 0x39201ec065084a) (w 0x47c03bc2bb06e6 0xf435483ad08fa 0xfd42c686b1081e 0x1bc34a80430d0a))) (q (q (w 0x13402783eb0d5a 0x4ac1de81150d6a 0x10e042832c807b 0x1a6201ec03d0d31) (w 0xf841d5869d01ea 0x1634358803d0d4e 0x9e4259403d8aee 0x1ea42d98042809b)) (q (w 0xcb422284da8087 0xc6c1f582bb104e 0x1a74350869906e6 0xf4340834506b2) (w 0x32c2f9404f8d5a 0x5f4037c13307da 0x85c34a8685048e 0x12c1b981f1042a)))) (q (q (q (w 0xbac01e86810d3a 0x19403180610242 0x163435886ad009e 0x14a01ec6ad08ae) (w 0x1ee43cf404b84ce 0x18614181e8809f 0x1ab401e84550d49 0x91c0f987f4807b)) (q (w 0x196008803280c7 0x1b7203cc03d0341 0x1d8a03dc20f0416 0x1c1a040c6dd02a2) (w 0x1ce2042c70908a6 0x1b241a5808f0076 0x1d743a386f70dbe 0x114c101820d041e))) (q (q (w 0x214220845508ae 0x1b1a01dc1f108da 0xaec238812f00f6 0x23e0f88443087e) (w 0x1da43c285df019d 0x12ec26e80230a76 0x1d6c10c86c704fa 0x1bd422e874508b6)) (q (w 0x41a04dc15b08be 0xb6c21c82c30822 0x15d42e883190366 0x81c2dc85b30e4e) (w 0x4cc04d83ef0f1e 0xaec22f86f5087e 0x1d6c22e87450e6e 0x2074056409b88b6))))) (q (q (q (q (w 0xa0c11781ef01fa 0x81439382350e2a 0x26c36e808100f6 0x1cdc1a4808f0466) (w 0x117c3ad87450dea 0x1d8c3b7845b08ba 0x11b404284690076 0x110c0fd812e8077)) (q (w 0xd9c410817480f7 0xc643b482db0702 0xc1c258849f080a 0xf741ef82c30616) (w 0x2a4003842b0fba 0x1c9c11a807b0d8e 0xa2413e82870e2a 0x21040f6806104be))) (q (q (w 0x110421e86dd0102 0xec23680850886 0x11a43b186ab0cea 0xaec22f86f50c7e) (w 0x1d141a4845b0eb6 0x1ee01e876f08ba 0x1c54030813d02bd 0x4cc39380470b9a)) (q (w 0x116c3ad845f0dea 0x54c2158032808f 0x9f425d81e90966 0x1b1c023827b0172) (w 0x16ec05b825709ba 0x1ec09983ef0f1e 0xec2368085087e 0x116c3ad84690ec6)))) (q (q (q (w 0x117c37a845d0e8a 0xf6a023c03d0ede 0x1cda03dc7dd036a 0xfd403d4047808e) (w 0x1ce203dc03d02a2 0x1ec36f81f908e2 0xa241418717046a 0xca03dc443087e)) (q (w 0x11bc08083d70616 0x20601e84b3096e 0x2ac1f684e10d91 0x1b7c040842b0066) (w 0x7a4420815502a6 0x1d1c22a875d03d6 0x114c22c86f708ae 0x1ec3944033807a))) (q (q (w 0x1d9437b803304fa 0x114c22c875d0e8e 0xec023845508ae 0xce234846d010a) (w 0x1b4c38781f90bb1 0x1bf201dc45701ce 0x4c2bc4047904e 0x1ee01e8011001e)) (q (w 0xdcc1a388270e65 0x10f422b87410882 0xce22a87570066 0xf72040c19f024d) (w 0x1d4006408f884a 0x1462328050801b 0x15ca04dc4650179 0xc3c2f340a9875a)))))) (q (q (q (q (q (w 0x2ce1548668815b 0x12014c48d0051 0x1c40bb4005890e 0xe2508002816f) (w 0x2205cc02d026d 0xfac03b4009803a 0x1de23e87ea803b 0x17205ec3eb01ed)) (q (w 0xf843c3405d80b2 0xe0e680028187 0x5fa067c31b0cc9 0x11a401940f58896) (w 0x68c01e80648067 0x1d4c00e872e80cb 0x114c019874b0e7a 0x10fc21e845708aa))) (q (q (w 0x3de07f82548067 0x44009800f0b3d 0x10a425940fd807a 0x192083c28701ff) (w 0x5cc20441158202 0x4861c08752823f 0x1d4c1c085b70e71 0x1d7422b874706ce)) (q (w 0x114c3b2845508a6 0xee01d871c824b 0x1a093c3ab1051 0x204a003c03d001e) (w 0x4a61f582bb06a2 0x124a01dc4570075 0x4be18d812b82f2 0x1b8a098c3470f75)))) (q (q (q (w 0xd0a09bc6e50386 0x3c61ca84a701e2 0xf641eb830b00f1 0x10c2d341398206) (w 0xaec1a883eb0fda 0x40408181ea8087 0x209a09dc2090203 0x1bda0a0c31b0692)) (q (w 0x50e22c845308fe 0x115437781410dd1 0x114c37b84570dd6 0x1bac1b7814308b2) (w 0x116422986f708ae 0x146a0a1c4590dda 0x36c09f414b8a3e 0x106c232834d0716))) (q (q (w 0x170c30185c509ee 0x121423f877281b7 0x55e0c6843282a7 0x7b41ed80f707b1) (w 0x4c28640f7807a 0xe0409f415d807a 0x114c3ad415f8642 0x9520b0c2f70eba)) (q (w 0xf40094163807a 0x3e01e800e8027 0x1e8a008c03d0021 0x9dc0f4403d88fe) (w 0xaec112813082cf 0x52c053416986ce 0x4640ca81830292 0x52614184b68233))))) (q (q (q (q (w 0x4c00780110029 0x3c0098598802b 0x5ae1b384d68297 0x5b621f81330781) (w 0x52a06cc0d9016d 0x11a4382414b8022 0x11ac3a6416f8e02 0x1b020b7c16f08da)) (q (w 0x1afa0b8c73d06a6 0x5c60b88347069e 0x1db20bac4691079 0x1d5a0bbc47b08fa) (w 0x5f629187590766 0x1d4a0bfc4631079 0x1daa0c0c7730716 0x1d520c2c47b0906))) (q (q (w 0x1c120bac17502fe 0x1dca0bfc46308ce 0x1c820bbc177030a 0x11ac3b341858366) (w 0x1bba0bfc17f0e16 0x720c9c721048e 0x1db439d8773075a 0xa2a0cac75f0e92)) (q (w 0xc37b406b80d6 0x1b9a0cec7170ee6 0x89a0cfc23d046e 0x69425840d581aa) (w 0x1d2400186ea8343 0x35440341a38e1e 0x1d8206ac481033e 0x4da0cfc41b082a)))) (q (q (q (w 0x19c21741378df6 0x6160c286d680cf 0x1cf2003c0ab000d 0x2ae0e5872f06a2) (w 0x12520aac15503d1 0x1b4a0d2c47d07fe 0x1f920d3c6eb0266 0x42c2f941a98b5a)) (q (w 0x6ae18c872c8217 0x89a0aec00f02b9 0xf520d7c23d037a 0x20b2015c02d0056) (w 0x1c41d441b186ee 0xc6c37f41b580ea 0x6e602d8752836f 0x160202dc05b0e8d))) (q (q (w 0x12040d7405d80ba 0x9fc14080fc835f 0x6fe1d985e481fb 0x1d32035c06900d5) (w 0x107c11641c38826 0xdcc09741ad835a 0x1f140c68498825f 0x12f412841d3846e)) (q (w 0x55e0ab849283ab 0x1bba033c06900cd 0x16c39f40698006 0x1bac2ec86d280b7) (w 0x5141e841d78e7e 0x4241d14145883e 0x12040bc88068213 0x131a0bcc1bd06e6))))))) (q (q (q (q (q (q (w 0x1e0c272877b028a 0x57e1a6815e828b 0x1362098c3670261 0xec0a141d988d2) (w 0x6b61f081ac8077 0x3720c8c3510321 0x119407840dd88ca 0x5de0bb819481e3)) (q (w 0x3d206ac1bd01a9 0x119429b40f5805a 0x5a618d8168832b 0x17202cc0590175) (w 0x121406e405d868e 0x3560e680d48177 0x74a06ec34702d1 0x4d43c341698902))) (q (q (w 0x2441ba832e83a7 0x77e209874283bb 0x3c00980110b29 0x3fe13f80fe83c3) (w 0x1d220f1c37305f5 0x6e43a5405b80b6 0xf3c20e84f48373 0xc8c19280b9099e)) (q (w 0x15140dd821d09de 0x6ec27741e78fc6 0x16e02d874083db 0x125a05fc0bf0b95) (w 0x9e425a403f807e 0x6ec0f9803e83df 0x6e60dc874c807f 0xf5a0dbc1b70e01)))) (q (q (q (w 0x2102032c3db00ca 0x10543a141f7841a 0x1e40b183d88403 0x15402b407980ca) (w 0x15e049874680ab 0x1c22049c4150e69 0x1c0a0b1c72904ce 0xeb405e4203803a)) (q (w 0x83407b8840817b 0xfb407240f782a2 0x5462da80c281cb 0x1ada01fc247007d) (w 0x14c394420583f2 0x111420040538e12 0x1dac1d6875c840f 0xbc417783a08417))) (q (q (w 0x81e10384028423 0x1b5c0c285cb0e41 0x3cc3be41858d86 0xfb4004881081e7) (w 0xfcc0324009856a 0x1c6c094872080cb 0x4be236812e8427 0x2a10ac1110d79)) (q (w 0x2e0a684c70146 0x133c00580a30219 0x1c3a005c4e309ca 0xa0c25a40a383ae) (w 0x1de40048612821b 0x6cc11082908013 0x17c43f641d7848e 0x7360e68142842f))))) (q (q (q (q (w 0x1d1a07bc3f501ed 0x32a10cc36b06ce 0x1ca065c13307da 0x286050846d069e) (w 0x886394836f0e39 0x88e39c82bb0eb9 0x1cf2036c06d0662 0x652112c321063a)) (q (w 0x88c00d41958896 0x1d241b987728453 0x65e1c881968457 0x8b60f0834d0029) (w 0x15c418c80dd0029 0x3c009803500ca 0x4c00781590022 0x5c41740358022))) (q (q (w 0x16a41d0836b0b3e 0x57c2c98529102a 0xe6400a822d0702 0xd403d83e70632) (w 0x3e008800f0026 0x36c0ec84450329 0x3c0a5838b0836 0x8b401a807b07ce)) (q (w 0x574007c1e1002a 0xe3405b83a28023 0x560b287c08027 0x1af200bc31901b9) (w 0xc3c25a40358576 0x42032c06b0966 0xdac0ab406b8512 0x664253407b8632)))) (q (q (q (w 0x20420440db8946 0x26c3cc80508103 0x26e0d583a080a3 0x2062128081011d) (w 0xdac047c0e104e9 0x894055818681c3 0x1d5a0a5c72d0e7a 0x57a021c7330086)) (q (w 0xfc44154157843e 0x5763fc819a82b3 0x6420b2c2150e35 0xd435f41878702) (w 0x13625e804c806b 0x157a0c8c31d0e7d 0xe6403280ad0616 0x8c21288250206))) (q (q (w 0x1b140b586f080cb 0x1ee23f807a815b 0x5ae37381ff0d95 0x5ac0fe81fb0d9d) (w 0x1aec10286b882d7 0xd4361416b82d6 0xd60b884d7065a 0x7e43c0824700dd)) (q (w 0x1bf4101870880df 0x1daa0cac43f08ce 0x34a0ecc47f0912 0x3ce1f881b301e6) (w 0x1c020ecc45303b1 0xfbc0bd41e18702 0x1e20bdc3670576 0x640e840798206)))))) (q (q (q (q (q (w 0x2060c480808033 0x1dcc0ce84650ea5 0x1c04133871e8207 0x1f1438d41898722) (w 0x6343be419d8f3a 0x3a0e8c1b3031b 0x12c425a84270502 0x1dca007c4bd01fe)) (q (w 0xd9c08440ff82c6 0x58e1f081d28213 0x75a040c4250101 0x1efc06741d383f2) (w 0xae0158144819f 0x2a0a2c46b03cd 0x12e4259400b88da 0x12cc09d818a83af))) (q (q (w 0x4ee25e81d504fa 0x1c4a085c10b0f01 0x1c34388870f002e 0x61a0c5c45708aa) (w 0xbd42d3418786ce 0x79e0f185a683ab 0x196011827d00c9 0xf1a0fcc247015d)) (q (w 0x21a09ac4e5026a 0x42c374408788ca 0x42e39886d10e36 0xc8407083fb0255) (w 0xfd43ee41fb86d6 0x128419d806883fb 0x16d41f6816c80d3 0x11423285f30daa)))) (q (q (q (w 0x119400040038006 0x40c03480030dda 0x1022001c18b0942 0x104c3b540698612) (w 0x104c39a41038eca 0x66c3a642038e66 0x9d41b585f70b5a 0x1d3a102c1030406)) (q (w 0x9d42f9852902be 0x80c08182050826 0x57e0c3874e8207 0x1e22102c3870f2d) (w 0x42e085818d831a 0x1d7439c80f30ded 0x42e0d9810b01e7 0x1c6c37383ad01c5))) (q (q (w 0x38e08587210e52 0x3ca085c36b0e51 0x38e071810b06d6 0x17dc2d6819b0da9) (w 0x1b7c368836b04ea 0xf7c0ec81cd01c6 0x38e08183f307ea 0x1b6c39281d104e9)) (q (w 0xf7c071876b0e6a 0xb42071c10307ea 0x13c40da82a3040a 0xb742b480270336) (w 0x17cc2fb88210b5a 0xe418c836b0f12 0x10641aa83c907be 0x115c39e4027882e))))) (q (q (q (q (w 0x17dc2d6819b0073 0x3ce1b5827502f6 0xea4036838701b1 0xd442c285ad0742) (w 0x1cfc0c885f30bee 0x3cc33784570f3e 0x1064147831906d6 0xfcc0ec8027082e)) (q (w 0x50a013c0e30206 0x9d42f985b501a6 0x40c1f980270e62 0xfec09180e0804f) (w 0x764013844b075a 0x17ea013c10307e6 0x1b4436b83ad003a 0xfcc1fa81d9004e))) (q (q (w 0x115c3a3401d8206 0x1b7c39c817b004f 0xfd400e875d0416 0x1d3a00ec10307e6) (w 0x124c2fb85ad0336 0x1dac39a81d906d6 0x77a00ec453003a 0x562036c41302be)) (q (w 0x34e0cd85ab102a 0x14a40e482c3010d 0x66c06e85a90b4a 0x1d3c1a38093072e) (w 0x67c208820106ce 0x169a049c457082a 0x6a4101404f809e 0x1d343cf83810bee)))) (q (q (q (w 0x1cd206cc36b03b2 0x364209845700da 0xc7401a406d824a 0x366185882e806b) (w 0x38e25981390961 0x11540bb80f3897a 0x24c00e841108a6 0x92049c45700da)) (q (w 0x1fc218814d0012 0xd8c09880310212 0x161428c85ad0f42 0x17dc17282e30b6a) (w 0x3ec04785f30bda 0x106420b80770702 0x1cb439786d10e72 0x2639a86630d2e))) (q (q (w 0x634012c0d30ea5 0xc618c81b307e2 0x1b5436f815d01f5 0xc610c80310da6) (w 0x1dac3a781e70335 0x76400480310e86 0x1e22004c2190156 0x1ca41c087e50ff2)) (q (w 0x24392871f0e36 0x115c07b82250432 0x26229806d0126 0x71429480b30671) (w 0x7ec07085f3038e 0xc61c0846d04ea 0x9e3ae80dd004d 0x1d4c39e88270e95)))))))) (q (q (q (q (q (q (q (w 0xc437e40778e5e 0x16b40cd87350c56 0xc61e484930bee 0xc439c8319004d) (w 0x894055821900ee 0x24229845708aa 0x75a004c06d03b2 0x1ef2013c82f00f2)) (q (w 0xc604a858f0f52 0x1b622d80dd0ebd 0x54c0f185a7042d 0xc6403687730456) (w 0x115c3a487550e76 0x9d40a885f280db 0xccc03f839e80f3 0xad4173409381ca))) (q (q (w 0x1dec2a6809305da 0x129c06d842101de 0x1e942f985850946 0x1292049c82d0bda) (w 0x7aa059c4a30312 0xd82003c155000e 0x34e16682fd0602 0x37618983830741)) (q (w 0x1d4a072c3ab0e95 0x114c3574087810e 0x40e22b86aa81f7 0x1d41a8804f0751) (w 0x11fc081869b00e2 0x1aac07d869706d6 0x1c61bd865c809f 0x9e1eb80d9004d)))) (q (q (q (w 0x16a404d81f90425 0x164c29487b90082 0x11c38140758b1e 0x10f423686ff008f) (w 0xe0403a833881b3 0x10941eb82c301b2 0x1da03ac2250432 0x89410c807508fe)) (q (w 0x5c0b040758156 0x1d439c87530e8e 0x3cc0fe84550286 0xfd42128457004e) (w 0x11b41118030804f 0x1d4c09087090e8e 0x163a018c0ab0432 0x88203ac33905ea))) (q (q (w 0x21a079c82d0f02 0x14a43dc80f300ae 0x20fc05986010bfe 0x54c0a1806d0822) (w 0x15e161845308ae 0x1d4c0dd81f3032d 0x50c07987290e12 0x21e229845702a6)) (q (w 0x5040a6837d0269 0x20e04182bb07d6 0x1c0c37e834901e2 0x187c38081b70dfe) (w 0x20a078c04f0cb2 0x1c6c18d8349061a 0x189c38f871d0e42 0x13c078804b0cbe))))) (q (q (q (q (w 0x12c07f80528097 0x1e9405984230842 0x16d42c285450a52 0x20fc04385f30bda) (w 0x54c0a1845500da 0x4f4161845308ae 0x9c1fa805707b2 0x1ee4043404b81ee)) (q (w 0x1b441f80b30bfe 0x3dc013845302a6 0xf5c20883db027a 0xd2025c3f50096) (w 0x11c38440358432 0x93402e8076808f 0x2c400f8091092e 0xd400d832f0452))) (q (q (w 0x14a43dc85ad0136 0x18042ff86050b0a 0x8942f882190946 0x50c22a80ab02a6) (w 0x6e2298457107e 0x864018807500ed 0xb0c22a80ab044a 0xa3c00d841107ae)) (q (w 0x3dc41f83f50096 0x9c036845702a6 0x6e01385f108a6 0x4a402085ab0261) (w 0x19bc335802d0632 0x198c22b866708aa 0x24c1b1401f8cea 0x17b43d285190f62)))) (q (q (q (w 0xc7423d808f0926 0xb6027801f06de 0x7c06d883b0025 0xc61c0871e8027) (w 0x1e0a01ac04f09c9 0x13c024404b809e 0x7c027805e8093 0x7c02784f480a7)) (q (w 0x7c027877a80af 0x17e00f84c680bb 0x1342041c01f0995 0x7c05b4087803e) (w 0x7c0278020811f 0x24e02780b88043 0x162006c01f0019 0x7c0664059803e))) (q (q (w 0x7c02781448137 0xae027802a8163 0x2e00f804f0015 0x7e00f804f04e5) (w 0x1d3201ac05f0069 0x15943a0404f81ca 0xab404385108167 0x17fc0508012810f)) (q (w 0x13bc138858f0b4e 0x4e19080bb0a96 0x4b402480c90105 0x1262b7856b02c6) (w 0x12d2035c28700d5 0x461cc80110342 0xa32050c3810e99 0x5a4373406780ce)))))) (q (q (q (q (q (w 0x109c03540b786d6 0x14840a3406780ce 0x19c25a40b980ae 0x2ee08681070962) (w 0x3205fc0bf0929 0x234124804b0332 0x7fc3f780bf01da 0x12e1848080801b)) (q (w 0x2060ce879d0da1 0x1b52046c3810e9d 0x24401a40bf8702 0x60c08d80390116) (w 0xff40d282e305ca 0x234004843f08da 0x18c2fa8299048e 0x6ec0f98303012e))) (q (q (w 0x17cc12980f703c2 0xc423f86570f02 0x48a01ac5f1004e 0xd7c1d6808b88aa) (w 0x246046800906ba 0x29c03e805f0a35 0xee41dd818303ca 0x1e2c1fe82070232)) (q (w 0x6ec18180350122 0xa640f98063012e 0x17cc2fa82530a8a 0xc432b82470f02) (w 0x241e4815b08fe 0x3dc0f08027011a 0x89a01ac4590be2 0x52425b818b04be)))) (q (q (q (w 0x70404983d480bf 0x11a405884ef0172 0x18e3f183210726 0x70403d83cd09d9) (w 0x11fc1518083059a 0x110c075805e80fb 0xf4c1ea84110386 0x2841bf81e10172)) (q (w 0x7b2029c0530a5e 0x26c03e805308d6 0xe1c02b805d0ada 0xf0c087812d00c6) (w 0x20543cd81270186 0x17b40d685b50fc6 0x1e0412385f30bea 0xeac22c865707c2))) (q (q (w 0x56c23f85f10062 0xd604580350142 0x17cc0df835d0925 0x195a029c47f0b92) (w 0x11fc091806f08b2 0x11540188035017e 0xdfc00785f0806b 0xd6c2774057806a)) (q (w 0x5bc1d9805306be 0x1044008842b0142 0x94425a84b10502 0x7bc0c5823d037a) (w 0xdfc32b85f1097a 0x15c04681d9006a 0x1744040401188b2 0x2dc3654035813e))))) (q (q (q (q (w 0xc640124035806a 0x2f2012c7390432 0x9c3ae876b0012 0x1d1c01286df08aa) (w 0x9609284570e72 0x1d1c39c81870ea5 0x12c07e402788ae 0x3c2128023009a)) (q (w 0x2a4094876b0586 0x8a42c387850082 0x9c3b284550eba 0x115c10c874706a2) (w 0x1ce40128729097a 0x8640c087ec801f 0x1d1c10c80150e8e 0x1ce422b84550eba))) (q (q (w 0xc3c08a400f801e 0x82408681670fbe 0x124a00ac04d097a 0x1b2011c0090ffa) (w 0x6c3684025822e 0x1fb43158731005a 0xdcc01185f70b5a 0xe142478153032a)) (q (w 0x9e036811700da 0xdcc1c2841b0085 0xe1424781530946 0x1b41b9811300da) (w 0x342013c02702fe 0x9a016c07f01ae 0xdcc089402788aa 0x1b4232872e8083)))) (q (q (q (w 0x14e03680c70097 0x17dc2d687ed0095 0x94036838506e6 0x7c14780548097) (w 0x3bc20884210bae 0x8c25384a301b6 0x1fb417080530096 0xc741c2836106c6)) (q (w 0x1040ed83730436 0x123c0a9845908aa 0x16b42f6851900da 0x8e01380250bee) (w 0x23c0dc83470ff5 0x3e400280290842 0x406f80f7070a 0x116422a8041016a))) (q (q (w 0x1464036848f02a6 0x8c0c5823d0bda 0x942f9858509ae 0x161b98143004e) (w 0x1b40ba80f70005 0x123c002845508b2 0xe18e8023004e 0xd8c07782ff003d)) (q (w 0x129c25180db06c2 0x10d2002c7a50a32 0x6cc03883a9001a 0x1bbc1a9811107d2) (w 0xdcc35c86cb0c36 0x61406586b6801b 0x2b400682470182 0x161440a85ad09be))))))) (q (q (q (q (q (q (w 0x17cc2fa85f70bf2 0x5ac23f831d04ea 0x1b3c0998078801b 0x3439087230dce) (w 0x1c8403c8722801b 0x12d4080818e803f 0x2ec03380688047 0x5e406a817d02e6)) (q (w 0xa0c03582870316 0x4ec18e837304be 0xc019814308aa 0x83c106800c804b) (w 0x115422c80030276 0xc0128022801b 0x58c0154025801a 0x1d343a5844901d2))) (q (q (w 0x37410882a5009e 0x774039836106c6 0x16b419a832d04b6 0x161429487e30a32) (w 0x17cc2f685f70b6a 0xc741b980af0ff6 0x73c095402788fe 0x64c391801f0756)) (q (w 0x34a00fc47f048e 0x190c03c82a90092 0x18cc3a584490fce 0xd441a3804f0e9a) (w 0x7a404c813d004e 0x17cc3f185b503d6 0x17b428c836306c2 0x11fc18e8373015e)))) (q (q (q (w 0x6bc08f817c804f 0xa0c255818b02f2 0xd84170802704be 0x2bc2f6879b0a32) (w 0xcc0068025003e 0xdcc22c84550286 0x4ec008847f063a 0x3d4098400d8006)) (q (w 0x7e1a380950f7e 0xe841d1831902c9 0x16b419581710022 0xc09d83730bee) (w 0x9623f83730926 0x1ba2013c4b70005 0x1c6c36881d308b2 0x1fb413e825f08fe))) (q (q (w 0x16b4001801106e6 0xdcc07b880b0bee 0x1a013c027001a 0xc013842b00d6) (w 0x9e0068025041e 0x83c25484af0045 0x9410780228053 0x414062402b8006)) (q (w 0x16b419783a30112 0x1e7c2f985f70b0a 0x1c18583d708ea 0x11fc18e8373005e) (w 0x9c0148011041e 0xcac05580030056 0x3407b800d004a 0xf7c00e8034800f))))) (q (q (q (q (w 0x19422c80e301ee 0xa0c13e84ad0316 0x940138029000e 0x1d2001c003001a) (w 0x123c023807708da 0x7a003c32b0156 0x161429485ad019e 0x4bc2f985f705fa)) (q (w 0x3640dd849301c2 0x123c0038077008e 0x2ac23f831d06e6 0x11540a180110656) (w 0x28402140038006 0x1e22a874106ce 0x115c37f80030109 0x46229800e801b))) (q (q (w 0xdfc0a5401d8006 0x4f41e884110292 0xa0c0fb874100c2 0x11a439e401f841a) (w 0x1d041d583e1003e 0x115439f828303ee 0x7e00780030432 0x1f8c00f80f700b5)) (q (w 0x11fc10c84930be6 0x114c007800308aa 0x11fc0378142803f 0x3c00180e70da6) (w 0x9d200fc01f08a6 0x86c10c80050bda 0x1704112847f03b6 0x1c7400a806d070a)))) (q (q (q (w 0x114c0078003003e 0x21c016400588ae 0x4741b1836100fe 0x15142778519043a) (w 0xfc2f985ed0032 0x6ec40b824703e6 0x1cf423684590dd6 0x3410d822500ae)) (q (w 0x18bc23f8219000a 0x3c00184570e3a 0x6c4005401588a6 0x2942a285290f72) (w 0x129c02886010bfe 0x162005c46d08fe 0x2c137827103aa 0x2ac00983b1075e))) (q (q (w 0x11b4317847f0e5a 0x64126824f0e7a 0xa3c23f821900da 0x1bac0fa81bb034e) (w 0x894369800d08b2 0x1400a803700ae 0x114c00780030e7e 0x1094026400b88ae)) (q (w 0xc3a080150016 0x115422b8453001e 0x116401086ea8017 0x1b4c00584550e7e) (w 0x3c0018015006e 0x14006821b08a6 0x1ec396400588ae 0x44002814f0012)))))) (q (q (q (q (w 0xea002c457003a 0x3dc229800f0006 0x114c10c400b800a 0x194c396874102ae) (w 0x115c005801d0e7a 0x1bac0e986d28017 0x123422c800306d6 0x34002818b04c2)) (q (w 0x44001871d0016 0x12340c5401388ae 0xf40084015800a 0x62c0a182350be6) (w 0x72c19c4011800a 0xfd422b83db0586 0xc841c085290026 0x151423685ef027a))) (q (q (w 0x9840a181f30022 0x140c5800b001a 0x13bc22b80b28027 0x5419c834708aa) (w 0x14a422c8005026e 0x2c006846d0702 0xf2c22b80068033 0x4dc00a801909de)) (q (w 0x11b42f7832108b2 0x50c0f980110a8a 0x62c005800d04c2 0xe2003c013000a) (w 0x1c229800f0006 0x3c085809c800f 0x116437380050316 0x1c7c1a683190062)))) (q (q (q (w 0x1c38d8453000e 0x62c25e8000800f 0x28a000c007000a 0x2e002800f0006) (w 0x4622b801d0e59 0x163c2a584550165 0x2ac329813f08d2 0x4400a82250e7a)) (q (w 0x140c581bd0e82 0x4e00e84570dd6 0x4006827d0045 0x5b40f881f50346) (w 0x16d400d86d30016 0x11421985f30012 0x17440d580e707d6 0x50c007809f0006))) (q (q (w 0x140c5845308aa 0x115c0098011000e 0xe3b7800188b2 0x1d12002c0010eb5) (w 0x43a840078002 0x600087368013 0xdac000819b0011 0xc13a85f70b5a)) (q (w 0x1c00b80088007 0x116c002800108ba 0x6 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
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
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  intro h45 h48 h54 h56 h60 h64 h100 h107 h112 h120 h122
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u109 := (R u45 Z2276 45)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223706 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1400 u60 60),(R Z2723 u54 54),Z3883⟩,⟨(R u1 Z379 1),Z1570,(R u57 Z3112 57),Z3980⟩,⟨(R u71 Z730 71),(R u7 Z1976 7),Z3417,(R Z4067 u107 107)⟩,⟨(R Z1051 u69 69),(R u48 (R u45 Z2383 45) 48),Z3707,(R Z1051 u69 69)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1438,(R u56 Z2814 56),Z3910⟩,⟨Z484,Z1638,Z3211,(R Z3996 u107 107)⟩,⟨(R u1 Z808 1),(R u57 (R u45 Z2076 45) 57),Z3501,Z4095⟩,⟨(R u71 Z1153 71),(R (R u48 Z2456 48) u64 64),Z3741,(R u71 Z1153 71)⟩⟩,⟨⟨(R u6 Z258 6),Z1491,(R u57 Z2921 57),(R Z3934 u60 60)⟩,⟨Z576,Z1716,(R (R Z3311 u112 112) u120 120),(R Z4022 u107 107)⟩,⟨Z903,Z2195,Z3572,Z4117⟩,⟨(R u57 Z1226 57),(R (R Z2563 u54 54) u58 58),Z3787,(R u57 Z1226 57)⟩⟩,⟨⟨(R u71 Z301 71),Z1535,(R u122 (R u121 Z2980 121) 122),Z3954⟩,⟨(R u6 Z651 6),Z1852,Z3341,Z4047⟩,⟨Z975,(R u45 Z2297 45),Z3620,Z4153⟩,⟨Z1344,(R u56 Z2648 56),Z3840,Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1408,(R (R Z2752 u113 113) u125 125),Z3897⟩,⟨Z421,Z1579,(R u57 (R u45 Z3122 45) 57),Z3984⟩,⟨(R u48 Z749 48),(R u71 Z1999 71),Z3433,Z4075⟩,⟨(R u70 Z1093 70),(R u48 Z2387 48),Z3713,(R u70 Z1093 70)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1451,Z2847,Z3914⟩,⟨Z503,(R u1 Z1653 1),Z3245,Z4006⟩,⟨Z847,(R u57 (R u45 Z2083 45) 57),Z3515,Z4100⟩,⟨Z1164,(R (R u48 Z2461 48) u64 64),Z3760,Z1164⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1496,(R u57 Z2925 57),Z3938⟩,⟨(R u45 Z587 45),Z1760,Z3318,Z4030⟩,⟨Z921,Z2225,Z3581,Z4122⟩,⟨(R u57 Z1234 57),Z2594,Z3805,(R u57 Z1234 57)⟩⟩,⟨⟨(R u71 Z312 71),Z1547,(R u57 Z3013 57),Z3958⟩,⟨(R u7 Z688 7),Z1905,Z3375,(R Z4051 u100 100)⟩,⟨Z986,(R u48 (R u45 Z2331 45) 48),Z3642,(R Z4159 u60 60)⟩,⟨(R (R Z1370 u89 89) u123 123),(R u56 Z2654 56),Z3866,(R (R Z1370 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1414,Z2806,Z3902⟩,⟨Z440,(R Z1609 u64 64),Z3168,Z3988⟩,⟨(R u48 Z758 48),(R u48 Z2016 48),Z3446,(R Z4080 u107 107)⟩,⟨(R u7 Z1118 7),(R u45 Z2394 45),Z3719,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1480 u89 89) u125 125),(R u56 Z2865 56),Z3918⟩,⟨Z527,Z1695,(R (R Z3258 u123 123) u125 125),Z4012⟩,⟨Z858,(R Z2141 u58 58),Z3531,(R Z4106 u100 100)⟩,⟨(R u56 Z1176 56),(R u57 Z2497 57),Z3775,(R u56 Z1176 56)⟩⟩,⟨⟨(R u70 Z274 70),Z1506,(R (R u57 Z2929 57) u58 58),Z3945⟩,⟨(R Z601 u5 5),Z1772,Z3323,(R Z4036 u100 100)⟩,⟨Z933,(R u48 Z2234 48),Z3596,(R (R Z4129 u60 60) u107 107)⟩,⟨(R Z1291 u58 58),Z2616,Z3827,(R Z1291 u58 58)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1553,(R u122 Z3090 122),Z3966⟩,⟨(R u7 Z703 7),(R u6 Z1923 6),Z3382,Z4057⟩,⟨Z1003,(R u48 Z2340 48),Z3654,(R Z4166 u60 60)⟩,⟨Z1375,(R u56 Z2666 56),Z3875,Z1375⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1427,(R u56 Z2810 56),Z3906⟩,⟨Z474,Z1628,(R (R Z3182 u54 54) u64 64),(R Z3992 u100 100)⟩,⟨(R u1 Z795 1),(R u56 (R u48 Z2028 48) 56),Z3483,Z4089⟩,⟨(R u7 Z1130 7),(R (R (R Z2430 u107 107) u109 109) u112 112),Z3733,(R u7 Z1130 7)⟩⟩,⟨⟨Z161,Z1486,(R (R u56 Z2884 56) u64 64),Z3926⟩,⟨Z553,Z1705,Z3291,Z4016⟩,⟨Z868,Z2191,Z3566,(R Z4111 u100 100)⟩,⟨(R Z1213 u120 120),(R u57 Z2505 57),Z3782,(R Z1213 u120 120)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1523,(R u122 (R u121 Z2976 121) 122),Z3949⟩,⟨(R u6 Z644 6),Z1802,Z3333,Z4042⟩,⟨Z950,Z2265,Z3614,Z4148⟩,⟨(R Z1295 u58 58),(R (R Z2642 u113 113) u123 123),Z3833,(R Z1295 u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1564,(R Z3103 u123 123),Z3975⟩,⟨(R u71 Z720 71),(R u7 Z1967 7),Z3388,Z4062⟩,⟨Z1019,(R u48 Z2345 48),Z3663,Z1019⟩,⟨Z1386,(R (R Z2699 u100 100) u120 120),Z3879,Z1386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1405,(R Z2724 u54 54),Z3884⟩,⟨(R u65 Z396 65),Z1573,(R u57 Z3116 57),Z3981⟩,⟨(R u71 Z732 71),(R u7 Z1977 7),Z3422,Z4070⟩,⟨(R u6 Z1063 6),(R u48 (R u45 Z2384 45) 48),Z3708,(R u6 Z1063 6)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1440,(R u56 Z2815 56),Z3911⟩,⟨Z490,(R u1 Z1644 1),(R Z3232 u64 64),Z4001⟩,⟨Z814,(R u57 Z2078 57),Z3509,Z4096⟩,⟨(R u71 Z1155 71),(R (R u48 Z2458 48) u64 64),Z3756,(R u71 Z1155 71)⟩⟩,⟨⟨(R u6 Z259 6),Z1492,(R u57 Z2922 57),Z3935⟩,⟨Z578,Z1746,(R (R Z3314 u112 112) u120 120),Z4025⟩,⟨Z907,Z2196,Z3574,Z4118⟩,⟨(R u57 Z1229 57),(R Z2565 u58 58),Z3789,(R u57 Z1229 57)⟩⟩,⟨⟨(R u71 Z302 71),Z1538,(R u57 Z3010 57),(R Z3955 u100 100)⟩,⟨(R u6 Z653 6),(R u45 Z1860 45),Z3351,Z4048⟩,⟨Z976,(R u45 Z2299 45),Z3632,(R Z4155 u60 60)⟩,⟨Z1345,Z2650,Z3841,Z1345⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1409,Z2787,Z3898⟩,⟨Z431,Z1581,(R u57 Z3123 57),Z3985⟩,⟨Z751,(R u71 Z2002 71),Z3434,Z4076⟩,⟨(R u70 Z1097 70),(R u48 Z2388 48),Z3715,(R u70 Z1097 70)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1453,Z2849,(R Z3915 u100 100)⟩,⟨Z506,(R u1 Z1656 1),Z3246,(R Z4009 u60 60)⟩,⟨Z849,Z2117,Z3517,Z4101⟩,⟨(R u56 Z1170 56),(R u57 Z2490 57),Z3761,(R u56 Z1170 56)⟩⟩,⟨⟨(R u70 Z271 70),Z1497,(R u57 Z2926 57),Z3939⟩,⟨(R u45 Z590 45),Z1763,Z3319,Z4032⟩,⟨Z928,Z2227,Z3589,(R Z4125 u107 107)⟩,⟨(R u57 Z1235 57),Z2610,Z3806,(R u57 Z1235 57)⟩⟩,⟨⟨(R u71 Z313 71),Z1549,(R u57 Z3014 57),(R Z3959 u107 107)⟩,⟨(R u7 Z691 7),(R u6 Z1909 6),Z3376,Z4052⟩,⟨Z998,(R u48 (R u45 Z2332 45) 48),Z3644,Z4160⟩,⟨(R (R Z1371 u89 89) u123 123),(R u56 Z2659 56),Z3868,(R (R Z1371 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1419,(R u56 Z2807 56),Z3903⟩,⟨Z442,(R Z1610 u64 64),(R (R (R Z3179 u54 54) u58 58) u64 64),Z3989⟩,⟨Z760,(R u56 (R u48 Z2019 48) 56),Z3469,Z4083⟩,⟨(R u7 Z1120 7),(R u45 Z2395 45),Z3721,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1481,(R (R u56 (R Z2880 u54 54) 56) u64 64),(R Z3919 u107 107)⟩,⟨Z528,Z1696,(R (R Z3259 u123 123) u125 125),Z4013⟩,⟨Z860,(R Z2142 u58 58),Z3546,(R Z4107 u100 100)⟩,⟨(R u56 Z1181 56),(R u57 Z2499 57),Z3776,(R u56 Z1181 56)⟩⟩,⟨⟨(R u70 Z275 70),Z1509,(R u122 (R u121 Z2973 121) 122),Z3946⟩,⟨Z633,Z1784,Z3327,Z4037⟩,⟨Z939,(R u48 Z2236 48),Z3598,(R Z4130 u107 107)⟩,⟨(R Z1292 u58 58),Z2617,Z3828,(R Z1292 u58 58)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1555,(R u122 Z3094 122),Z3968⟩,⟨(R u7 Z706 7),(R u70 Z1941 70),Z3384,Z4058⟩,⟨Z1004,(R u48 Z2341 48),Z3656,Z4167⟩,⟨Z1376,Z2675,Z3876,Z1376⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1428,(R u56 Z2811 56),Z3907⟩,⟨Z477,Z1634,(R (R Z3183 u54 54) u58 58),Z3993⟩,⟨(R u1 Z798 1),(R u57 Z2067 57),Z3488,(R Z4090 u100 100)⟩,⟨(R u71 Z1142 71),(R (R (R Z2431 u107 107) u109 109) u112 112),Z3735,(R u71 Z1142 71)⟩⟩,⟨⟨Z162,Z1487,(R (R u56 (R Z2885 u54 54) 56) u64 64),Z3928⟩,⟨Z560,Z1707,Z3294,Z4019⟩,⟨Z896,Z2192,Z3568,(R Z4112 u100 100)⟩,⟨(R u57 Z1220 57),(R u57 Z2506 57),Z3783,(R u57 Z1220 57)⟩⟩,⟨⟨(R u7 Z296 7),Z1532,(R u122 (R u121 Z2977 121) 122),Z3951⟩,⟨(R u6 Z647 6),Z1820,Z3335,Z4043⟩,⟨Z951,(R u45 Z2277 45),Z3615,(R Z4150 u60 60)⟩,⟨Z1322,(R (R Z2644 u113 113) u123 123),Z3835,Z1322⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1566,(R u57 Z3106 57),Z3976⟩,⟨(R u71 Z721 71),(R u7 Z1968 7),Z3390,Z4063⟩,⟨Z1022,Z2346,Z3665,Z1022⟩,⟨Z1387,Z2712,Z3880,Z1387⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1406,(R (R Z2747 u113 113) u125 125),Z3885⟩,⟨(R u65 Z399 65),Z1576,(R u57 (R u45 Z3117 45) 57),Z3982⟩,⟨Z739,(R u7 Z1978 7),Z3427,Z4071⟩,⟨(R u6 Z1074 6),(R u48 (R u45 Z2385 45) 48),Z3710,(R u6 Z1074 6)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1445,Z2843,Z3912⟩,⟨Z493,(R u1 Z1647 1),(R Z3233 u64 64),Z4002⟩,⟨(R u65 Z821 65),(R u57 Z2080 57),Z3510,Z4097⟩,⟨(R u71 Z1156 71),(R (R u48 Z2459 48) u64 64),Z3758,(R u71 Z1156 71)⟩⟩,⟨⟨(R u6 Z261 6),Z1493,(R u57 Z2923 57),Z3936⟩,⟨Z579,Z1751,(R (R Z3315 u112 112) u120 120),Z4026⟩,⟨Z911,Z2223,Z3575,(R Z4120 u60 60)⟩,⟨(R u57 Z1231 57),(R (R Z2566 u54 54) u58 58),Z3791,(R u57 Z1231 57)⟩⟩,⟨⟨(R u71 Z303 71),Z1540,(R u57 Z3011 57),(R Z3956 u100 100)⟩,⟨(R u70 Z667 70),(R u45 Z1869 45),Z3372,Z4049⟩,⟨Z977,(R u45 Z2302 45),Z3633,Z4156⟩,⟨Z1346,Z2651,Z3854,Z1346⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1410,Z2788,Z3900⟩,⟨Z433,Z1584,(R u57 (R u45 Z3124 45) 57),Z3986⟩,⟨(R u48 Z752 48),(R u71 Z2003 71),Z3437,(R Z4078 u100 100)⟩,⟨(R u70 Z1103 70),(R u48 Z2390 48),Z3716,(R u70 Z1103 70)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1476 u89 89) u125 125),Z2850,(R Z3916 u100 100)⟩,⟨(R Z522 u107 107),(R u1 Z1659 1),Z3247,(R Z4010 u60 60)⟩,⟨Z854,(R Z2138 u58 58),Z3519,(R Z4102 u100 100)⟩,⟨(R u56 Z1172 56),(R u57 Z2493 57),Z3762,(R u56 Z1172 56)⟩⟩,⟨⟨(R u70 Z272 70),Z1499,(R u57 Z2927 57),Z3940⟩,⟨(R u45 Z596 45),Z1768,Z3320,Z4033⟩,⟨Z929,(R u48 Z2228 48),Z3591,(R Z4126 u107 107)⟩,⟨Z1269,Z2611,Z3823,Z1269⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1550,(R u57 Z3015 57),(R Z3960 u107 107)⟩,⟨(R u7 Z697 7),(R u6 Z1912 6),Z3378,(R Z4053 u107 107)⟩,⟨Z1001,(R u48 (R u45 Z2333 45) 48),Z3645,Z4161⟩,⟨(R (R Z1372 u89 89) u123 123),(R u56 Z2660 56),Z3873,(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1420,(R u56 Z2808 56),Z3904⟩,⟨Z443,(R Z1612 u64 64),(R (R (R Z3180 u54 54) u58 58) u64 64),Z3990⟩,⟨Z771,(R u48 Z2022 48),Z3470,(R Z4087 u60 60)⟩,⟨(R u7 Z1122 7),Z2401,Z3722,(R u7 Z1122 7)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1482,(R (R u56 (R Z2881 u54 54) 56) u64 64),(R Z3920 u107 107)⟩,⟨Z532,Z1701,(R (R Z3260 u123 123) u125 125),Z4014⟩,⟨Z863,(R Z2143 u58 58),Z3563,(R Z4108 u100 100)⟩,⟨Z1184,(R u57 Z2502 57),Z3778,Z1184⟩⟩,⟨⟨(R u70 Z278 70),Z1511,(R u122 (R u121 Z2974 121) 122),Z3947⟩,⟨(R u6 Z635 6),(R (R Z1794 u100 100) u107 107),Z3328,(R Z4038 u107 107)⟩,⟨Z942,(R u48 Z2241 48),Z3610,(R Z4131 u107 107)⟩,⟨(R Z1293 u58 58),Z2618,Z3829,(R Z1293 u58 58)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1558,Z3095,(R Z3973 u60 60)⟩,⟨(R u71 Z714 71),(R u7 Z1962 7),Z3385,(R Z4060 u60 60)⟩,⟨Z1013,(R u48 Z2342 48),Z3658,Z1013⟩,⟨Z1377,Z2682,Z3877,Z1377⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1431,(R u56 Z2812 56),Z3908⟩,⟨Z478,Z1635,(R (R (R Z3184 u54 54) u58 58) u64 64),Z3994⟩,⟨(R u1 Z802 1),(R u57 (R u45 Z2070 45) 57),Z3495,Z4091⟩,⟨(R u71 Z1144 71),(R u48 Z2437 48),Z3737,(R u71 Z1144 71)⟩⟩,⟨⟨(R Z190 u100 100),Z1488,(R u57 Z2919 57),Z3930⟩,⟨Z574,Z1710,Z3297,(R Z4020 u100 100)⟩,⟨Z898,Z2193,Z3569,(R Z4113 u107 107)⟩,⟨(R u57 Z1223 57),Z2541,Z3784,(R u57 Z1223 57)⟩⟩,⟨⟨(R u7 Z297 7),Z1533,(R u122 (R u121 Z2978 121) 122),Z3952⟩,⟨(R u6 Z648 6),Z1824,Z3337,(R Z4045 u60 60)⟩,⟨Z952,(R u45 Z2278 45),Z3616,Z4151⟩,⟨Z1333,(R (R Z2646 u113 113) u123 123),Z3837,Z1333⟩⟩,⟨⟨(R u1 Z370 1),Z1567,(R u57 Z3110 57),Z3977⟩,⟨(R u71 Z723 71),(R u7 Z1971 7),Z3412,(R Z4065 u100 100)⟩,⟨(R Z1027 u5 5),Z2348,Z3666,(R Z1027 u5 5)⟩,⟨Z1389,(R Z2721 u54 54),Z3881,Z1389⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1407,(R (R Z2748 u113 113) u125 125),Z3886⟩,⟨(R u65 Z405 65),Z1578,(R u57 Z3118 57),Z3983⟩,⟨(R u48 Z746 48),(R u71 Z1997 71),Z3432,(R Z4074 u60 60)⟩,⟨(R Z1079 u54 54),(R u48 (R u45 Z2386 45) 48),Z3712,(R Z1079 u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1450,Z2846,Z3913⟩,⟨Z495,(R u1 Z1650 1),(R Z3234 u64 64),Z4004⟩,⟨(R u65 Z830 65),(R u57 (R u45 Z2081 45) 57),Z3512,(R Z4099 u60 60)⟩,⟨Z1163,(R (R u48 Z2460 48) u64 64),Z3759,Z1163⟩⟩,⟨⟨(R u6 Z263 6),Z1494,(R u57 Z2924 57),Z3937⟩,⟨Z580,Z1754,Z3317,(R Z4029 u60 60)⟩,⟨Z919,(R u48 Z2224 48),Z3578,Z4121⟩,⟨(R u57 Z1232 57),(R (R Z2567 u54 54) u58 58),Z3801,(R u57 Z1232 57)⟩⟩,⟨⟨(R u71 Z311 71),Z1541,(R u57 Z3012 57),Z3957⟩,⟨Z686,(R Z1875 u5 5),Z3373,Z4050⟩,⟨Z984,(R u48 (R u45 Z2330 45) 48),Z3641,Z4157⟩,⟨Z1365,(R u56 Z2653 56),Z3861,Z1365⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1411,(R Z2805 u120 120),Z3901⟩,⟨Z437,Z1587,Z3158,Z3987⟩,⟨(R u48 Z755 48),(R u71 Z2004 71),Z3441,Z4079⟩,⟨(R u7 Z1116 7),(R u48 Z2392 48),Z3718,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1477 u89 89) u125 125),(R Z2857 u120 120),Z3917⟩,⟨(R Z526 u107 107),(R u65 Z1679 65),Z3257,Z4011⟩,⟨Z856,(R Z2140 u58 58),Z3524,(R (R Z4103 u100 100) u107 107)⟩,⟨Z1174,(R u57 Z2496 57),Z3763,Z1174⟩⟩,⟨⟨(R u70 Z273 70),Z1500,(R u57 Z2928 57),Z3944⟩,⟨(R u45 Z599 45),Z1769,Z3321,Z4035⟩,⟨Z931,(R u48 Z2230 48),Z3593,(R Z4127 u107 107)⟩,⟨Z1274,Z2615,Z3826,Z1274⟩⟩,⟨⟨Z315,Z1552,(R u122 Z3089 122),Z3965⟩,⟨(R u7 Z700 7),(R u6 Z1918 6),Z3380,Z4056⟩,⟨Z1002,(R u45 Z2335 45),Z3651,(R Z4165 u60 60)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2663,Z3874,(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨Z35,Z1421,(R u56 Z2809 56),Z3905⟩,⟨Z472,(R Z1613 u64 64),(R (R Z3181 u58 58) u64 64),(R Z3991 u100 100)⟩,⟨(R Z789 u112 112),(R u56 (R u48 Z2025 48) 56),Z3472,Z4088⟩,⟨(R u7 Z1127 7),(R (R (R Z2429 u107 107) u109 109) u112 112),Z3729,(R u7 Z1127 7)⟩⟩,⟨⟨Z141,Z1485,(R u56 (R Z2882 u54 54) 56),Z3925⟩,⟨Z534,Z1704,(R (R Z3263 u123 123) u125 125),Z4015⟩,⟨Z866,Z2181,Z3564,(R (R Z4110 u60 60) u100 100)⟩,⟨(R Z1212 u120 120),(R u57 Z2503 57),Z3780,(R Z1212 u120 120)⟩⟩,⟨⟨(R u70 Z279 70),Z1522,(R u122 (R u121 Z2975 121) 122),Z3948⟩,⟨(R u6 Z638 6),Z1800,Z3331,Z4041⟩,⟨Z947,(R Z2247 u60 60),Z3613,Z4147⟩,⟨(R Z1294 u58 58),(R (R Z2641 u113 113) u123 123),Z3830,(R Z1294 u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1561,Z3097,(R Z3974 u60 60)⟩,⟨(R u71 Z717 71),(R u7 Z1965 7),Z3386,Z4061⟩,⟨Z1017,(R u48 Z2343 48),Z3661,Z1017⟩,⟨Z1378,Z2688,Z3878,Z1378⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1434,(R u56 Z2813 56),Z3909⟩,⟨Z481,Z1636,(R u122 Z3195 122),(R Z3995 u107 107)⟩,⟨(R u1 Z804 1),(R u57 Z2074 57),Z3498,(R Z4092 u107 107)⟩,⟨(R u71 Z1148 71),(R u48 Z2450 48),Z3739,(R u71 Z1148 71)⟩⟩,⟨⟨(R u6 Z257 6),Z1490,(R u57 Z2920 57),(R Z3933 u60 60)⟩,⟨Z575,Z1715,Z3303,Z4021⟩,⟨Z899,Z2194,Z3570,Z4116⟩,⟨(R u57 Z1225 57),(R (R Z2562 u54 54) u58 58),Z3786,(R u57 Z1225 57)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1534,(R u122 (R u121 Z2979 121) 122),Z3953⟩,⟨(R u6 Z650 6),Z1825,Z3339,Z4046⟩,⟨Z973,(R u45 Z2287 45),Z3619,Z4152⟩,⟨Z1343,Z2647,Z3839,Z1343⟩⟩,⟨⟨(R u1 Z373 1),Z1569,(R u57 (R u45 Z3111 45) 57),Z3978⟩,⟨(R u71 Z729 71),(R u7 Z1974 7),Z3413,Z4066⟩,⟨Z1039,Z2382,Z3670,Z1039⟩,⟨Z1392,(R Z2722 u54 54),Z3882,Z1392⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
