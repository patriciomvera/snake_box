import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2464782 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3375457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129205167038635) (lf 139653681234026) (lf 129205167038635) (lf 129205167038635)) (lf 128106595131529) (lf 66527500738601)) (node (node (lf 927837191354318982) (lf 835589) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855301943827497320592) (lf 53331750412361) (lf 132507192090831)) (node (node (lf 102815008792731) (lf 10201382936) (lf 102815008792731) (lf 102815008792731)) (lf 103916399583387) (lf 123709622509781) (lf 1711436585126035516)) (node (node (lf 11476983971) (lf 123158187999296) (lf 11476983971) (lf 11476983971)) (lf 9371810785588751548574) (lf 53332690034719) (lf 3227927))) (node (node (node (lf 1122437) (lf 3457387) (lf 1122437) (lf 1122437)) (lf 11879686315) (lf 12175328513094859710530) (lf 1630363545496281162)) (node (node (lf 29138736029715) (lf 14228185172) (lf 29138736029715) (lf 29138736029715)) (lf 104465954168998) (lf 8265082710607389065360) (lf 13577312604388730732592)) (node (node (lf 4093878293) (lf 128654135607336) (lf 4093878293) (lf 4093878293)) (lf 68723570860061) (lf 9150593986187708924056) (lf 141304359002361)) (node (node (lf 6641602578041397330052) (lf 139651399532616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9445602264933595480224) (lf 140202699579599) (lf 3457321))) (node (node (node (lf 79791760605864921497911300) (lf 3506553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879702699) (lf 6241787981) (lf 68726792478821)) (node (node (lf 1237015) (lf 10201735192) (lf 1237015) (lf 1237015)) (lf 66524279119897) (lf 14832804037) (lf 2072789)) (node (node (lf 6375858207) (lf 131953475846196) (lf 6375858207) (lf 6375858207)) (lf 106115557138605) (lf 53332555817045) (lf 9482770506746634698944)) (node (node (lf 57727649128485) (lf 131955757547606) (lf 57727649128485) (lf 57727649128485)) (lf 55531042086981) (lf 141302345490649) (lf 3277117))) (node (node (node (lf 1679517) (lf 10201636888) (lf 1679517) (lf 1679517)) (lf 62126769446957) (lf 6376005711) (lf 139104127639725)) (node (node (lf 84628054252200188107210760) (lf 15704662122) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136902151184565) (lf 48934106603545) (lf 1693419987324829752)) (node (node (lf 53330676293657) (lf 138550679928886) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405487) (lf 139103322218715) (lf 3178761)) (node (node (lf 6789194545579406164104) (lf 138553498501216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118211393151171) (lf 7449944167) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 129205167022243) (lf 138555109113976) (lf 129205167022243) (lf 129205167022243)) (lf 8560226109437932765320) (lf 62129453998121)) (node (node (lf 663569) (lf 16643981317) (lf 663569) (lf 663569)) (lf 31339638464533) (lf 62128917192781) (lf 140203773485263)) (node (node (lf 120409073885339) (lf 138548666662936) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844155546) (lf 123709622509769) (lf 141304224522429)) (node (node (lf 55528088969251) (lf 131954281152576) (lf 55528088969251) (lf 55528088969251)) (lf 1581121) (lf 140202833862875) (lf 3490073))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (lf 11879686309) (lf 129206375243971) (lf 131407546245323)) (node (node (lf 29139004497941) (lf 15033491552) (lf 29139004497941) (lf 29139004497941)) (lf 104465886920854) (lf 8855446076609772716176) (lf 141303419363505)) (node (node (lf 12684861595) (lf 139649252048936) (lf 12684861595) (lf 12684861595)) (lf 68723839311917) (lf 12765570287955624935450) (lf 141304358969585)) (node (node (lf 810742502202318980) (lf 14227898452) (lf 810742502202318980) (lf 810742502202318980)) (lf 5033730115) (lf 9371954918370892693662) (lf 3178801))) (node (node (node (lf 7379454313395251101828) (lf 3375485) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11745452199) (lf 13758980293) (lf 62129722662989)) (node (node (lf 100615985504407) (lf 12483436602) (lf 100615985504407) (lf 100615985504407)) (lf 66524279021593) (lf 990910679573102740) (lf 1040505)) (node (node (lf 14966595743) (lf 102266795671606) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401697948) (lf 51133398294605) (lf 3187075)) (node (node (lf 97318121824421) (lf 123159932829786) (lf 97318121824421) (lf 97318121824421)) (lf 117111747289283) (lf 9445746397716005191888) (lf 3408193))) (node (node (node (lf 385041) (lf 12214255621) (lf 385041) (lf 385041)) (lf 97318524526761) (lf 14027448523) (lf 1135039063399170220)) (node (node (lf 6789122479188201341064) (lf 16912621692) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184553) (lf 66526426882121) (lf 16712016089)) (node (node (lf 123708011454623) (lf 117660227125306) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117047) (lf 121510733455517) (lf 3195149)) (node (node (lf 8560118009301034107016) (lf 16107044964) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1646665) (lf 66527500755045) (lf 3178833)))) (node (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 1663051) (lf 132506789159081)) (node (node (lf 1712273) (lf 1105937) (lf 1712273) (lf 1712273)) (lf 1387139475112755220) (lf 114912858317001) (lf 1080995317913600174)) (node (node (lf 120409073868947) (lf 105564391079976) (lf 120409073868947) (lf 120409073868947)) (lf 35738222026805) (lf 119311441666201) (lf 141304358887615)) (node (node (lf 55528357437477) (lf 116561655005256) (lf 55528357437477) (lf 55528357437477)) (lf 11806208975238779502624) (lf 123710025162911) (lf 3490077))) (node (node (node (lf 1122439) (lf 3441009) (lf 1122439) (lf 1122439)) (lf 15906349229) (lf 129207314800843) (lf 130857723322538)) (node (node (lf 99516071190675) (lf 1106022) (lf 99516071190675) (lf 99516071190675)) (lf 66524279136309) (lf 1531274456747122756) (lf 9445818464107210014896)) (node (node (lf 14832378013) (lf 109963242962996) (lf 14832378013) (lf 14832378013)) (lf 95509714816837451367415836) (lf 122610245001371) (lf 141304358904001)) (node (node (lf 96218610196643) (lf 136353669906516) (lf 96218610196643) (lf 96218610196643)) (lf 111063963566275) (lf 53332555735073) (lf 3424565))) (node (node (node (lf 9887797121271134814212) (lf 3473789) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452263) (lf 14832771277) (lf 68726792429645)) (node (node (lf 118209782145171) (lf 14228267092) (lf 118209782145171) (lf 118209782145171)) (lf 136901614297269) (lf 122060287959190) (lf 1040487)) (node (node (lf 12819095703) (lf 117659958689846) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 68725987057749) (lf 3293443)) (node (node (lf 101716705222823) (lf 136354072559706) (lf 101716705222823) (lf 101716705222823)) (lf 954873085387358340) (lf 9445746397715736690848) (lf 3522881))) (node (node (node (lf 1433745) (lf 13422862408) (lf 1433745) (lf 1433745)) (lf 132503030849705) (lf 13893198023) (lf 69826572574823)) (node (node (lf 7969822190145161576584) (lf 98966247473176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9150449853405433594008) (lf 53332287332377) (lf 141303956185273)) (node (node (lf 8264866511433774596240) (lf 128655343566906) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911309471) (lf 8265136760400524181660) (lf 3326221)) (node (node (lf 58827831894059) (lf 15704342630) (lf 58827831894059) (lf 58827831894059)) (lf 128106595147973) (lf 62129454243913) (lf 3424597)))) (node (node (node (node (lf 73733) (lf 3424615) (lf 73733) (lf 73733)) (lf 3288703013) (lf 50033081278531) (lf 131957033337000)) (node (node (lf 10403094675) (lf 12214919222) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 123709085556937) (lf 62129454063665)) (node (node (lf 1286173) (lf 119858042454056) (lf 1286173) (lf 1286173)) (lf 33539064504365) (lf 136904298930377) (lf 140754603065534)) (node (node (lf 88255274378863047984037892) (lf 13422608456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197728441) (lf 140202699612375) (lf 3227941))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 1679437) (lf 1941613)) (node (node (lf 117108525703317) (lf 16644104312) (lf 117108525703317) (lf 117108525703317)) (lf 35737953542169) (lf 12544200349672429617172) (lf 9445818463007429755056)) (node (node (lf 1302559) (lf 123157382692916) (lf 1302559) (lf 1302559)) (lf 103916399665325) (lf 999920078253801626) (lf 141303956250817)) (node (node (lf 783718705347707014) (lf 123159664394326) (lf 783718705347707014) (lf 783718705347707014)) (lf 55531042021443) (lf 12986944728738600452128) (lf 3359035))) (node (node (node (lf 1286277) (lf 1105925) (lf 1286277) (lf 1286277)) (lf 35737416622125) (lf 15906611405) (lf 139104396091627)) (node (node (lf 7896026205551422750854) (lf 15033573472) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107875993) (lf 1777753) (lf 843831)) (node (node (lf 35736342749209) (lf 12214648886) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956091) (lf 68725718556749) (lf 3482023)) (node (node (lf 128104447402121) (lf 15033221216) (lf 128104447402121) (lf 128104447402121)) (lf 56630687899719) (lf 1603340847951945796) (lf 3375433))) (node (node (node (lf 1695879) (lf 14630821978) (lf 1695879) (lf 1695879)) (lf 132504104607917) (lf 16040714439) (lf 61030076833871)) (node (node (lf 50031738724379) (lf 116558433779736) (lf 50031738724379) (lf 50031738724379)) (lf 1414164371881812010) (lf 66526963769417) (lf 208915598770268)) (node (node (lf 2885984291) (lf 139650460008506) (lf 2885984291) (lf 2885984291)) (lf 140200551833775) (lf 1826911) (lf 3260687)) (node (node (lf 102816082665643) (lf 17046683750) (lf 102816082665643) (lf 102816082665643)) (lf 128107668906183) (lf 66528037642341) (lf 3359067))))) (node (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 102816082649251) (lf 136355548954736) (lf 102816082649251) (lf 102816082649251)) (lf 119311039013001) (lf 57731139051561)) (node (node (lf 139273) (lf 1089638) (lf 139273) (lf 139273)) (lf 8855301943827497287824) (lf 62128917192783) (lf 132507192090799)) (node (node (lf 120407194837147) (lf 128653061865496) (lf 120407194837147) (lf 120407194837147)) (lf 105015911211163) (lf 119311441764553) (lf 1711436585126035516)) (node (node (lf 93469629776035) (lf 12885721152) (lf 93469629776035) (lf 93469629776035)) (lf 9371810785588751483038) (lf 69825498701911) (lf 3408153))) (node (node (node (lf 1220741) (lf 3539307) (lf 1220741) (lf 1220741)) (lf 11611234469) (lf 120410416455883) (lf 1630363545496281130)) (node (node (lf 46730922074131) (lf 14362001415) (lf 46730922074131) (lf 46730922074131)) (lf 104465954168982) (lf 8855378520966094717072) (lf 141303419363565)) (node (node (lf 85837127663781805736280084) (lf 131952670539816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977645) (lf 1794139) (lf 141304359002353)) (node (node (lf 774711505958748292) (lf 117661971955796) (lf 774711505958748292) (lf 774711505958748292)) (lf 9445602264933327044768) (lf 140202699579551) (lf 3162411))) (node (node (node (lf 110512261243017) (lf 3539321) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 7315529805) (lf 59930565189709)) (node (node (lf 84023517546408279781031942) (lf 11275477032) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737953443865) (lf 121510330671253) (lf 2072757)) (node (node (lf 10805829787) (lf 136351522422836) (lf 10805829787) (lf 10805829787)) (lf 106115557138589) (lf 53332555817037) (lf 9482770504547611443392)) (node (node (lf 57727649128457) (lf 136353804124246) (lf 57727649128457) (lf 57727649128457)) (lf 97926090784102505085681668) (lf 141302345474265) (lf 3277119))) (node (node (node (lf 1679533) (lf 11275378728) (lf 1679533) (lf 1679533)) (lf 62126769446953) (lf 7449747535) (lf 1135039063399416012)) (node (node (lf 84628054252200188107194376) (lf 16107315312) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614280873) (lf 53332287348809) (lf 17249018089)) (node (node (lf 87046200935750735069642768) (lf 139650191573046) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200686117051) (lf 123709890977949) (lf 3211529)) (node (node (lf 8560118009301034123428) (lf 139653010145376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 927851487757353094) (lf 13208364209916567142438) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3375461) (lf 1335431) (lf 1335431)) (node (lf 837765199746654370) (lf 139654620758136) (lf 837765199746654370) (lf 837765199746654370)) (lf 8560262138234951729288) (lf 66527500509225)) (node (node (lf 1187977) (lf 16644087928) (lf 1187977) (lf 1187977)) (lf 33538661720085) (lf 62128917192777) (lf 140203773485231)) (node (node (lf 102815008776339) (lf 139648178307096) (lf 102815008776339) (lf 102815008776339)) (lf 103366643761306) (lf 136904298930391) (lf 1153060608667254972)) (node (node (lf 55528357404707) (lf 136352327729216) (lf 55528357404707) (lf 55528357404707)) (lf 35738356228145) (lf 123710025195679) (lf 3522841))) (node (node (node (lf 188423) (lf 3342703) (lf 188423) (lf 188423)) (lf 12685025453) (lf 129207314784459) (lf 130307900137643)) (node (node (lf 46731190542357) (lf 819207) (lf 46731190542357) (lf 46731190542357)) (lf 1515577) (lf 1744981) (lf 141303419347177)) (node (node (lf 14832345243) (lf 100067638165556) (lf 14832345243) (lf 14832345243)) (lf 68723839311901) (lf 122610379350219) (lf 141304358969569)) (node (node (lf 1368103) (lf 14227914836) (lf 1368103) (lf 1368103)) (lf 13356277955) (lf 9371950412022486253726) (lf 3309873))) (node (node (node (lf 237585) (lf 3391869) (lf 237585) (lf 237585)) (lf 12819226795) (lf 14832738507) (lf 62129722662957)) (node (node (lf 118208171548823) (lf 12886089792) (lf 118208171548823) (lf 118208171548823)) (lf 106115288719541) (lf 122610110881943) (lf 991335)) (node (node (lf 10671579287) (lf 105565330604086) (lf 10671579287) (lf 10671579287)) (lf 9298023808194401632412) (lf 68725718605909) (lf 3195139)) (node (node (lf 101716168335525) (lf 14630551642) (lf 101716168335525) (lf 101716168335525)) (lf 117111747322053) (lf 8302034753247350751392) (lf 3440961))) (node (node (node (lf 647185) (lf 12214902838) (lf 647185) (lf 647185)) (lf 106114751783085) (lf 14027448519) (lf 1957999)) (node (node (lf 7969714099905612644488) (lf 17046683665) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184537) (lf 66526426882073) (lf 16712016057)) (node (node (lf 123708011454621) (lf 123157785346106) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117039) (lf 139103053766861) (lf 3244301)) (node (node (lf 1400875) (lf 16643981412) (lf 1400875) (lf 1400875)) (lf 99135754527527676485877828) (lf 57731273498697) (lf 3211601)))) (node (node (node (node (lf 1597603) (lf 3506533) (lf 1597603) (lf 1597603)) (lf 3288703019) (lf 50033081294923) (lf 136904835670185)) (node (node (lf 1204243) (lf 10201653272) (lf 1204243) (lf 1204243)) (lf 11363464596172608667668) (lf 123709085573321) (lf 9372026984762365821102)) (node (node (lf 837756402579759250) (lf 109962437656616) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026797) (lf 136903762043033) (lf 141304358756543)) (node (node (lf 55528894308389) (lf 117661166649416) (lf 55528894308389) (lf 55528894308389)) (lf 11806208975238511067168) (lf 140202833862863) (lf 3211553))) (node (node (node (lf 1237127) (lf 3457393) (lf 1237127) (lf 1237127)) (lf 8707709976289488486564) (lf 129207314768067) (lf 1071986469458493610)) (node (node (lf 117108257235091) (lf 15704580202) (lf 117108257235091) (lf 117108257235091)) (lf 35737953558553) (lf 1531274456747122708) (lf 8892402629997261095088)) (node (node (lf 12684861589) (lf 116560312827956) (lf 12684861589) (lf 12684861589)) (lf 106115557187765) (lf 122060556427466) (lf 141304358772929)) (node (node (lf 100616656707747) (lf 138552693194836) (lf 100616656707747) (lf 100616656707747)) (lf 1613893) (lf 53332287299617) (lf 3473717))) (node (node (node (lf 1286289) (lf 3506557) (lf 1286289) (lf 1286289)) (lf 16040583343) (lf 15906513101) (lf 68726792429613)) (node (node (lf 118209782210711) (lf 14362001425) (lf 118209782210711) (lf 118209782210711)) (lf 106115288719529) (lf 118761685827734) (lf 1040471)) (node (node (lf 14966579351) (lf 119858981978166) (lf 14966579351) (lf 14966579351)) (lf 35738356244535) (lf 53332555767837) (lf 3350935)) (node (node (lf 97318121824393) (lf 138553095848026) (lf 97318121824393) (lf 97318121824393)) (lf 954875284410613892) (lf 9445746396616225063072) (lf 3547567))) (node (node (node (lf 1695889) (lf 14228168788) (lf 1695889) (lf 1695889)) (lf 132504104607919) (lf 14966972619) (lf 62129856897103)) (node (node (lf 7969822190145161560200) (lf 100065759117336) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9150449853405299277976) (lf 66526426865737) (lf 1153058409375531192)) (node (node (lf 8265006124671624773776) (lf 131953878499386) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866551) (lf 9298167940976811278492) (lf 3162383)) (node (node (lf 58827831861283) (lf 16107044966) (lf 58827831861283) (lf 58827831861283)) (lf 110514274869385) (lf 62129454243881) (lf 3473749)))) (node (node (node (node (lf 172037) (lf 3359083) (lf 172037) (lf 172037)) (lf 7315267629) (lf 58829979639883) (lf 136355079848104)) (node (node (lf 10403111059) (lf 12483354682) (lf 10403111059) (lf 10403111059)) (lf 105015777091751) (lf 132505178579145) (lf 13577312605488510992464)) (node (node (lf 2214830107) (lf 123156577386536) (lf 2214830107) (lf 2214830107)) (lf 33539064504349) (lf 123709622395033) (lf 140754602934462)) (node (node (lf 88255274414894044026257412) (lf 131954818023496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 7121298999747529801888) (lf 122610245099679) (lf 3309861))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (lf 4228243499) (lf 5436448843) (lf 62129722712165)) (node (node (lf 6641530511650192507012) (lf 16912539772) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524816023605) (lf 121510599237829) (lf 2072825)) (node (node (lf 2214846491) (lf 12080414772) (lf 2214846491) (lf 2214846491)) (lf 103916399665309) (lf 120960977551514) (lf 141303956119745)) (node (node (lf 819750800968704134) (lf 14362116182) (lf 819750800968704134) (lf 819750800968704134)) (lf 46734412161093) (lf 12986944728738332016672) (lf 3391803))) (node (node (node (lf 1417349) (lf 1106053) (lf 1417349) (lf 1417349)) (lf 62126769446959) (lf 8707854109071898132676) (lf 132507057873101)) (node (node (lf 1253401) (lf 1187940) (lf 1253401) (lf 1253401)) (lf 136901614297257) (lf 53332287348821) (lf 712759)) (node (node (lf 53330676293663) (lf 128655075131446) (lf 53330676293663) (lf 53330676293663)) (lf 96114251527134608588390430) (lf 68725718556701) (lf 3514795)) (node (node (lf 101716168319113) (lf 128657893703776) (lf 101716168319113) (lf 101716168319113)) (lf 113812943986883) (lf 1603340847951945764) (lf 3408201))) (node (node (node (lf 1433759) (lf 15033475168) (lf 1433759) (lf 1433759)) (lf 132504104607913) (lf 16040845519) (lf 61030076833839)) (node (node (lf 50031738740763) (lf 117657945423896) (lf 50031738740763) (lf 50031738740763)) (lf 1414164371881811994) (lf 53332287234073) (lf 208915598770236)) (node (node (lf 1306066984232058915) (lf 109964048269376) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 140200551833759) (lf 53332690034775) (lf 3293455)) (node (node (lf 129204361732267) (lf 131957099724906) (lf 129204361732267) (lf 129204361732267)) (lf 128106595147913) (lf 62129454227529) (lf 3391835))))) (node (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 129204361715875) (lf 138554572243056) (lf 129204361715875) (lf 129204361715875)) (lf 8560262142083443769540) (lf 66528037642313)) (node (node (lf 270353) (lf 15704563818) (lf 270353) (lf 270353)) (lf 1482805) (lf 53331750395977) (lf 140203907735759)) (node (node (lf 102814874558611) (lf 131951596797976) (lf 102814874558611) (lf 102814874558611)) (lf 104466222637226) (lf 136903762043093) (lf 17249050845)) (node (node (lf 1351717) (lf 12885737536) (lf 1351717) (lf 1351717)) (lf 9371810785588483047582) (lf 123710025195735) (lf 3424537))) (node (node (node (lf 1351813) (lf 3309933) (lf 1351813) (lf 1351813)) (lf 12684992683) (lf 129206509478091) (lf 13355938164705535279146)) (node (node (lf 46731190509587) (lf 14362402902) (lf 46731190509587) (lf 46731190509587)) (lf 101167352037526) (lf 8855446076609906966672) (lf 141303419363561)) (node (node (lf 10805813403) (lf 136350717116456) (lf 10805813403) (lf 10805813403)) (lf 35738221977629) (lf 1558297154291458122) (lf 141304359002337)) (node (node (lf 810740302977712260) (lf 119860995244116) (lf 810740302977712260) (lf 810740302977712260)) (lf 9445602263833815416992) (lf 8265145767599913156766) (lf 3195179))) (node (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819243183) (lf 7315628109) (lf 59930565189677)) (node (node (lf 100615582834835) (lf 12080783412) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023593) (lf 14832803989) (lf 1745077)) (node (node (lf 10805829783) (lf 138550545711156) (lf 10805829783) (lf 10805829783)) (lf 7084401006900703232156) (lf 68725987057755) (lf 9482761497348356702400)) (node (node (lf 89464347826477860678582308) (lf 138552827412566) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 112713432342723) (lf 123709622460577) (lf 3309887))) (node (node (node (lf 918828892453732484) (lf 12080021509) (lf 918828892453732484) (lf 918828892453732484)) (lf 91880723694654925561987088) (lf 7449731147) (lf 1135039063399415980)) (node (node (lf 101715094462613) (lf 16643981329) (lf 101715094462613) (lf 101715094462613)) (lf 136901614280857) (lf 66526963769431) (lf 17249018073)) (node (node (lf 106113677910169) (lf 105565599039546) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372719) (lf 121510733455565) (lf 3227913)) (node (node (lf 8560118005452542083208) (lf 835684) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 963880284776317062) (lf 1908841) (lf 3293515)))) (node (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (node (lf 1053937981860438178) (lf 139654889193596) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262142083443769480) (lf 136905372803273)) (node (node (lf 1319057) (lf 16912523388) (lf 1319057) (lf 1319057)) (lf 1387141674337476644) (lf 101553310987325458780586000) (lf 1144046262788374734)) (node (node (lf 120407194820755) (lf 100066832859176) (lf 120407194820755) (lf 120407194820755)) (lf 104466155389082) (lf 123709622509721) (lf 2089087)) (node (node (lf 55528894275619) (lf 138551351017536) (lf 55528894275619) (lf 55528894275619)) (lf 11806208975238779568176) (lf 123710025162959) (lf 3162395))) (node (node (node (lf 319495) (lf 3375473) (lf 319495) (lf 319495)) (lf 12684992677) (lf 120410416439491) (lf 131407411765419)) (node (node (lf 46732801155093) (lf 1106020) (lf 46732801155093) (lf 46732801155093)) (lf 35737953558581) (lf 51133264076821) (lf 141303419314353)) (node (node (lf 10805813397) (lf 102266661453876) (lf 10805813397) (lf 10805813397)) (lf 68723570810925) (lf 122610379350171) (lf 141304358969537)) (node (node (lf 56628540153895) (lf 128657088397396) (lf 56628540153895) (lf 56628540153895)) (lf 13624713411) (lf 1843297) (lf 3375413))) (node (node (node (lf 368657) (lf 3416479) (lf 368657) (lf 368657)) (lf 16040452267) (lf 15906480331) (lf 68727060930637)) (node (node (lf 118209782161559) (lf 13422960712) (lf 118209782161559) (lf 118209782161559)) (lf 101717107974313) (lf 122609976533143) (lf 991319)) (node (node (lf 12819095707) (lf 109963377180726) (lf 12819095707) (lf 12819095707)) (lf 9298010295745849426076) (lf 51133398294557) (lf 3219847)) (node (node (lf 92919941079177) (lf 14630568026) (lf 92919941079177) (lf 92919941079177)) (lf 7822338331541218279556) (lf 9445746397716005191840) (lf 3473729))) (node (node (node (lf 9961593105864873607174) (lf 12483338298) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849709) (lf 14966989007) (lf 62129856929895)) (node (node (lf 7969822190145161576596) (lf 17046839422) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614182553) (lf 53332287332425) (lf 16711884985)) (node (node (lf 123708011454617) (lf 12483067962) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117023) (lf 139103053766813) (lf 3260685)) (node (node (lf 32438747504683) (lf 16912449636) (lf 32438747504683) (lf 32438747504683)) (lf 99135754527527676485877768) (lf 57731273498665) (lf 3375445)))) (node (node (node (node (lf 873787397950718084) (lf 3539301) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020251173) (lf 50032947060803) (lf 136355549880520)) (node (node (lf 1543675923) (lf 11275395112) (lf 1543675923) (lf 1543675923)) (lf 12685090997) (lf 132505178595529) (lf 1144046262788145326)) (node (node (lf 981871590655615122) (lf 116559507521576) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026781) (lf 123709622493385) (lf 140203773386943)) (node (node (lf 55528894341157) (lf 123158724870216) (lf 55528894341157) (lf 55528894341157)) (lf 11806208974138999439392) (lf 140202833862815) (lf 3359011))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 981897982156300482) (lf 129758144315562)) (node (node (lf 117110136283283) (lf 16107233392) (lf 117110136283283) (lf 117110136283283)) (lf 66524816023607) (lf 1531272257522401300) (lf 9445818464107209818288)) (node (node (lf 14832345237) (lf 117659824472116) (lf 14832345237) (lf 14832345237)) (lf 106115557187757) (lf 999920078253801626) (lf 141304224751841)) (node (node (lf 100617059377319) (lf 139652204838996) (lf 100617059377319) (lf 100617059377319)) (lf 55530236715075) (lf 12986944728738600517712) (lf 3506485))) (node (node (node (lf 1417361) (lf 3539325) (lf 1417361) (lf 1417361)) (lf 8781505959783715651750) (lf 14832738501) (lf 110016382146554406048989228)) (node (node (lf 6715326495144419672198) (lf 14362484822) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288719513) (lf 999917878962077846) (lf 1040439)) (node (node (lf 14966841503) (lf 123157516910646) (lf 14966841503) (lf 14966841503)) (lf 35738356244527) (lf 68725987057741) (lf 3416479)) (node (node (lf 128104984289447) (lf 139652607492186) (lf 128104984289447) (lf 128104984289447)) (lf 954875284611965060) (lf 59930430971973) (lf 3178821))) (node (node (node (lf 1302663) (lf 14362001413) (lf 1302663) (lf 1302663)) (lf 106114751766697) (lf 16040714443) (lf 62129856897071)) (node (node (lf 1269787) (lf 105563317338136) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 48933972287513) (lf 2072701)) (node (node (lf 8265006124671624741008) (lf 136351925076026) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551866543) (lf 9298154428528259072156) (lf 3211535)) (node (node (lf 10994520702001000833058) (lf 16643981414) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 119311039013063) (lf 66527500754985) (lf 3490133)))) (node (node (node (node (lf 303109) (lf 3391851) (lf 303109) (lf 303109)) (lf 4094009381) (lf 58829979607107) (lf 1925227)) (node (node (lf 84672462880915) (lf 12886007872) (lf 84672462880915) (lf 84672462880915)) (lf 105015777091735) (lf 132506252353741) (lf 13577312605488510992432)) (node (node (lf 1946378261) (lf 11275108392) (lf 1946378261) (lf 1946378261)) (lf 68723570860085) (lf 136904298930329) (lf 1153061708313116862)) (node (node (lf 95119098552483) (lf 136352864600136) (lf 95119098552483) (lf 95119098552483)) (lf 9445602264933595545776) (lf 140202699612367) (lf 3326245))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243495) (lf 5167996997) (lf 68727060930667)) (node (node (lf 7822230220957683957892) (lf 17046683655) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 31339638497305) (lf 14832836821) (lf 2040021)) (node (node (lf 4228128799) (lf 12080431156) (lf 4228128799) (lf 4228128799)) (lf 139100906021045) (lf 122060489179290) (lf 141303419248833)) (node (node (lf 819750800901554310) (lf 14362132566) (lf 819750800901554310) (lf 819750800901554310)) (lf 55530505183301) (lf 12986944727638820388896) (lf 3440955))) (node (node (node (lf 1679493) (lf 1089553) (lf 1679493) (lf 1679493)) (lf 35737416605737) (lf 1695823) (lf 132507057873069)) (node (node (lf 84628054252200188107210772) (lf 835601) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614297241) (lf 48934106603593) (lf 2039929)) (node (node (lf 35736342732825) (lf 131953610063926) (lf 35736342732825) (lf 35736342732825)) (lf 96114251522628260181950494) (lf 123709890978005) (lf 3547567)) (node (node (lf 128105521160357) (lf 131956428636256) (lf 128105521160357) (lf 128105521160357)) (lf 118210990497987) (lf 1603338648727093284) (lf 3457353))) (node (node (node (lf 1695903) (lf 819205) (lf 1695903) (lf 1695903)) (lf 7084346957107568115856) (lf 8781650092566125297862) (lf 110621361574202983892762670)) (node (node (lf 50031738707987) (lf 123155503644696) (lf 50031738707987) (lf 50031738707987)) (lf 1414163272302936090) (lf 66526963769369) (lf 208915598639164)) (node (node (lf 11208532131) (lf 116561118134336) (lf 11208532131) (lf 11208532131)) (lf 7084410014100092207262) (lf 53332690034767) (lf 3326223)) (node (node (lf 102815948431523) (lf 136355146301546) (lf 102815948431523) (lf 102815948431523)) (lf 128107132035269) (lf 62129454227497) (lf 3440987))))) (node (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 129205167055019) (lf 139654083887216) (lf 129205167055019) (lf 129205167055019)) (lf 7969930299079227113608) (lf 66528037642281)) (node (node (lf 401425) (lf 16107217008) (lf 401425) (lf 401425)) (lf 33538930286629) (lf 62127843418185) (lf 140203907735727)) (node (node (lf 120407060603027) (lf 136349643374616) (lf 120407060603027) (lf 120407060603027)) (lf 104466222637210) (lf 119311441764505) (lf 141304224653533)) (node (node (lf 29139809902627) (lf 128655746220096) (lf 29139809902627) (lf 29139809902627)) (lf 9371806279240076607646) (lf 123710025195727) (lf 3473689))) (node (node (node (lf 1613957) (lf 3342701) (lf 1613957) (lf 1613957)) (lf 15906218155) (lf 120410282221763) (lf 1630362445917274154)) (node (node (lf 46732801122323) (lf 14630838362) (lf 46732801122323) (lf 46732801122323)) (lf 855785096552431766) (lf 8855446076609906933904) (lf 141303419363537)) (node (node (lf 10537361557) (lf 138549740404776) (lf 10537361557) (lf 10537361557)) (lf 68723839311925) (lf 1558297154291458074) (lf 141304359002305)) (node (node (lf 810742502000967812) (lf 123159530176596) (lf 810742502000967812) (lf 810742502000967812)) (lf 1597507) (lf 9371954918371161129118) (lf 3309867))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040468655) (lf 14027432139) (lf 68727060930661)) (node (node (lf 118207768879251) (lf 12215001142) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023577) (lf 14295802005) (lf 138555109834932)) (node (node (lf 12819112095) (lf 139650057355316) (lf 12819112095) (lf 12819112095)) (lf 9298023808194401697964) (lf 53332555816989) (lf 3162371)) (node (node (lf 89464347826477860678565896) (lf 139652339056726) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117111478853827) (lf 141302345441441) (lf 3350935))) (node (node (node (lf 253969) (lf 12080685108) (lf 253969) (lf 253969)) (lf 91882494582086001678942224) (lf 6375989319) (lf 1135037413930401964)) (node (node (lf 101715631349897) (lf 16644186232) (lf 101715631349897) (lf 101715631349897)) (lf 106115288604825) (lf 53332287348761) (lf 17249018041)) (node (node (lf 123705863954585) (lf 116560715481146) (lf 123705863954585) (lf 123705863954585)) (lf 106115691372703) (lf 139103053766869) (lf 3178765)) (node (node (lf 8560118009301034123400) (lf 15704342628) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 963883583311200390) (lf 62129454243941) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (lf 1053944579064422562) (lf 8560262142083443753096) (lf 136905372803241)) (node (node (lf 1450129) (lf 17046741118) (lf 1450129) (lf 1450129)) (lf 1387141674337476628) (lf 101553901283135817486237712) (lf 1144046262788374702)) (node (node (lf 120409073901723) (lf 102265856147496) (lf 120409073901723) (lf 120409073901723)) (lf 1548349) (lf 136903762043081) (lf 141304358887647)) (node (node (lf 29140078370853) (lf 139650862661696) (lf 29140078370853) (lf 29140078370853)) (lf 11806208975238779568160) (lf 140202833862871) (lf 3440925))) (node (node (node (lf 581639) (lf 3408241) (lf 581639) (lf 581639)) (lf 15906218149) (lf 129206509461699) (lf 130857723322570)) (node (node (lf 46732801187861) (lf 835591) (lf 46732801187861) (lf 46732801187861)) (lf 31339772813353) (lf 48933972254741) (lf 9445818464107210014928)) (node (node (lf 12684894365) (lf 105565196386356) (lf 12684894365) (lf 12684894365)) (lf 68723570810909) (lf 121510733373595) (lf 141304358904033)) (node (node (lf 56628003266595) (lf 131955623329876) (lf 56628003266595) (lf 56628003266595)) (lf 13624729795) (lf 53332689952801) (lf 3391797))) (node (node (node (lf 630801) (lf 3441021) (lf 630801) (lf 630801)) (lf 12819226791) (lf 14027432133) (lf 68727060930605)) (node (node (lf 118208171532435) (lf 14227767313) (lf 118208171532435) (lf 118208171532435)) (lf 101717107974297) (lf 122060287959238) (lf 991287)) (node (node (lf 14966579355) (lf 116560447045686) (lf 14966579355) (lf 14966579355)) (lf 9298023808193998979228) (lf 53332555767885) (lf 3227907)) (node (node (lf 128104447402149) (lf 131956025983066) (lf 128104447402149) (lf 128104447402149)) (lf 918844288368394372) (lf 9445746397716005126304) (lf 3506497))) (node (node (node (lf 1302673) (lf 12885991488) (lf 1302673) (lf 1302673)) (lf 106114751783081) (lf 16040730831) (lf 69826572574827)) (node (node (lf 7969822186296669536392) (lf 92369177608216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9150449853405433594024) (lf 66526963769429) (lf 141303956185305)) (node (node (lf 7084274890716363292816) (lf 12483084346) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911309487) (lf 139103322218653) (lf 3293453)) (node (node (lf 58827831877675) (lf 17046683748) (lf 58827831877675) (lf 58827831877675)) (lf 99135754527527676485861384) (lf 66528037642343) (lf 3391829)))) (node (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (lf 7315234859) (lf 58829979623499) (lf 136355549880488)) (node (node (lf 1812111379) (lf 12080701492) (lf 1812111379) (lf 1812111379)) (lf 846777897163456660) (lf 132506252353743) (lf 1974385)) (node (node (lf 981886983952621714) (lf 117659019165736) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311931) (lf 119311307448473) (lf 140754603065566)) (node (node (lf 88253503491431971867082756) (lf 13422592072) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 141300197744829) (lf 122610245099727) (lf 3195173))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (lf 3288719403) (lf 1053955576194228418) (lf 130857655943338)) (node (node (lf 99516339658901) (lf 16643981319) (lf 99516339658901) (lf 99516339658901)) (lf 35737953542185) (lf 1531274456545656852) (lf 9445818464106941382832)) (node (node (lf 14832607389) (lf 119858847760436) (lf 14832607389) (lf 14832607389)) (lf 106115557187741) (lf 122060556427418) (lf 141303956250849)) (node (node (lf 100617059360931) (lf 119861129461846) (lf 100617059360931) (lf 100617059360931)) (lf 55530505150531) (lf 12986944728738600517664) (lf 3522869))) (node (node (node (lf 1679505) (lf 3383707) (lf 1679505) (lf 1679505)) (lf 1450033) (lf 15906480325) (lf 110016824868412175078228012)) (node (node (lf 7895918115861830975622) (lf 14630920282) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136902151184567) (lf 122060220711062) (lf 843863)) (node (node (lf 1318945) (lf 12214632502) (lf 1318945) (lf 1318945)) (lf 35738356244511) (lf 68725987057693) (lf 3449251)) (node (node (lf 128105521160359) (lf 15033204832) (lf 128105521160359) (lf 128105521160359)) (lf 1630279) (lf 59930162274341) (lf 3342661))) (node (node (node (lf 1433735) (lf 14362386518) (lf 1433735) (lf 1433735)) (lf 132503030833321) (lf 14966972615) (lf 69826438324327)) (node (node (lf 32437673631771) (lf 109961363914776) (lf 32437673631771) (lf 32437673631771)) (lf 11584834534455803985946) (lf 66526426865689) (lf 68726792364093)) (node (node (lf 1335331) (lf 138550948364346) (lf 1335331) (lf 1335331)) (lf 140200551866527) (lf 9298167940976408625308) (lf 3244303)) (node (node (lf 10994736874783114616866) (lf 16912449638) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 114912455614601) (lf 57731273269289) (lf 3539285)))) (node (node (node (node (lf 565253) (lf 3441003) (lf 565253) (lf 565253)) (lf 7315365933) (lf 12175256455500821782594) (lf 61030211084363)) (node (node (lf 1220629) (lf 13422878792) (lf 1220629) (lf 1220629)) (lf 105015642742935) (lf 132506252353737) (lf 13577312605488242360368)) (node (node (lf 6241394717) (lf 11275124776) (lf 6241394717) (lf 6241394717)) (lf 68723570860077) (lf 136903761928345) (lf 140203706269886)) (node (node (lf 99517145063587) (lf 138551887888456) (lf 99517145063587) (lf 99517145063587)) (lf 9445602264933595545760) (lf 140202699612319) (lf 3408169))) (node (node (node (lf 79791760533807327459983364) (lf 3473785) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449600047) (lf 5436448837) (lf 62129722712141)) (node (node (lf 7822230220957885309060) (lf 17046757502) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 66524279119913) (lf 14564368581) (lf 2039989)) (node (node (lf 6375596059) (lf 128654940913716) (lf 6375596059) (lf 6375596059)) (lf 139100906021037) (lf 1810525) (lf 9482770506747171569856)) (node (node (lf 1384489) (lf 128657222615126) (lf 1384489) (lf 1384489)) (lf 55531042054213) (lf 141302345490653) (lf 3522875))) (node (node (node (lf 1417373) (lf 1187973) (lf 1417373) (lf 1417373)) (lf 62125695672361) (lf 5436465227) (lf 139104127639757)) (node (node (lf 84628054252196339615170568) (lf 1187942) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288703145) (lf 66526426882133) (lf 8121032761)) (node (node (lf 53330676293661) (lf 136351656640566) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405495) (lf 123709890977997) (lf 3383707)) (node (node (lf 128105521225897) (lf 136354475212896) (lf 128105521225897) (lf 128105521225897)) (lf 118211393167559) (lf 13134568226422339960868) (lf 3490121))) (node (node (node (lf 1695919) (lf 1089636) (lf 1695919) (lf 1695919)) (lf 8855234388183685070992) (lf 1712209) (lf 140203907735787)) (node (node (lf 10404224882845128286226) (lf 10201366552) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105016045559963) (lf 66526426767385) (lf 1711436585126035516)) (node (node (lf 11476967587) (lf 117660629778496) (lf 11476967587) (lf 11476967587)) (lf 9371810785588751548590) (lf 69825498701915) (lf 3162391)) (node (node (lf 129204227498147) (lf 138554169589866) (lf 129204227498147) (lf 129204227498147)) (lf 128107668906181) (lf 66527500738633) (lf 3318163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x283e089800300c9 0x26c44e184db13bd 0x13bc26f89b89423 0x268c27289a69427) (w 0x27ca508ca111426 0x27a2509c5e90bf2 0x17be50989e50bde 0x27ac4fa85e71405)) (q (w 0xad44974a138bde 0x13a44ca42b18562 0x13e44c942b589ca 0x252a15ac2b51372) (w 0x10c0f244e98576 0x285e06684d2942b 0x213a50cc3ad0c5d 0x287637c8a1b8eae))) (q (q (w 0x287e07a809f0139 0x1dd2510c77500d9 0x4036874b108e 0xf6c21683b09447) (w 0x289e19386fa944b 0xccc1834a298c8e 0x28b62ce85329457 0x197c0324a2f8862)) (q (w 0x21143f4465f8cc2 0x21143b346618ee6 0x4518c0510e8e 0x28d621986349467) (w 0x1da23a3c7470001 0x1dd43a6c0510e9a 0x1a2c34480808ed3 0x28de390871a8eeb)))) (q (q (q (w 0x19251cc24f0305 0x18c431b8231089a 0x28f62b580649477 0x28c600081951461) (w 0x14da51fc7591021 0x168c38f4a418222 0x1c8c38b4a4386ee 0x202523c685148b)) (q (w 0xc22524c37706ea 0x113429d4a4b83f2 0x293e33689d8949b 0x202528c7290e2d) (w 0x215c40d4a5384a6 0x188252ac8491037 0x18ec3114a578c82 0x296e104863694b3))) (q (q (w 0x1f52529c47914a5 0x7d252ec7e1108a 0x141426841f5846e 0x29861df85dc94bf) (w 0x205e3d68857102d 0xa92531c31d0519 0x140c2694a6585a2 0x1f7e3ad87de94cf)) (q (w 0x1ee2432c29110c9 0x151437e475f8ebe 0x29a62cc84d68f73 0x1774535ca3f0f65) (w 0x29be42687ee94db 0x20243da4a718fb6 0x29d614887f514e7 0x204640888350fe5))))) (q (q (q (q (w 0x1d6c3fa4a77896a 0x21343d782908eb7 0xba413d81e694f3 0x1ede3ae87b694f7) (w 0x134253ec55d0a6d 0xa9a53fc5010b1e 0xa8a540c2d306d2 0x21344254a838596)) (q (w 0xa9a543c839150b 0x10c429e4a8985a6 0x1d643d04a8b8b2e 0x1e8618b86fc8eb3) (w 0x176a546c33d060d 0x1f2a547c6470bce 0x1e32548c83b107a 0x1d5c41d478d908a))) (q (q (w 0x1e2640487889527 0x21344064a959082 0x6c35f8864901b 0x16142684865803a) (w 0x1ebe42687ae952f 0x1d5c4024a998f92 0x2a6e12780808eaf 0xc1a54ec7af0f05)) (q (w 0xd7c1514a9f86e6 0x2a8e50d87f09543 0x2a0a552ca1b0f61 0x2a9437e4a8386d2) (w 0x2aa61268304954f 0x200a555c30f060d 0xbea556c7ef109a 0x1d4c3be4aaf863a)))) (q (q (q (w 0x19fc528475380da 0x7a412181e48efb 0x1f7641a87dc9563 0x1aba559c1b30549) (w 0x134a55ac6b9048e 0x146c2e84ab78a0e 0x2aee1b4871a9573 0x2af634284950d6d)) (q (w 0x2afe1b586870e39 0x135a51ec56d1479 0x244a1fac4d107ea 0x247a560c5eb0bda) (w 0x2b0656089990c06 0x2b0e4e385051369 0x2b1615e803b01c5 0x2b1e4d0860313dd))) (q (q (w 0x15c04886670d71 0x179c4de405580aa 0x142c2e84ac99376 0x23404888d511b2) (w 0x2b3622a83d29597 0x2b3e28785191371 0x2b3c4ca850b1325 0xf3622a83cc959f)) (q (w 0x1164032856f0ccd 0x1c6c1b68a528adf 0xb4c1504ad18e2e 0xd2402f834695a7) (w 0xeb422483d2868f 0x1f8642287e08693 0x2b40c982bd0521 0x2b5453585da95ab)))))) (q (q (q (q (q (w 0x105c5194ad78326 0x149407c80fd083a 0x2b660f781f30a4e 0x176456dc8110961) (w 0x28744074add877e 0x2b41474a1d8bb2 0x2b8619386fc95bf 0x1be2571c6cd11a9)) (q (w 0x1d243a34ae58c82 0x23442808ae28e8f 0x2b8e53b85d88e93 0x1762573c6cd11cd) (w 0x2bae2ff8ae9877e 0x23b2576c6cb11bd 0x2b42594aef8d92 0x2bce57688e695e3))) (q (q (w 0x1d9c0284af58d7a 0x2bde35d8af28ecf 0x2be615d83110519 0x12d257dc6cb11cd) (w 0x2a41474afd815a 0x87410c839495ff 0x1da63b4806c843b 0x3723a5c8470e95)) (q (w 0x237a580c15d0152 0x2c1646a8b038dae 0x1762583c6410df5 0x1762321c6430782) (w 0x1b6446f4b09877a 0x22c16d81e89617 0x122c3504b0d811e 0x2c46245869a961f)))) (q (q (q (w 0x1c0450dca1b101d 0x2c5655187009627 0x1f4258bc6d311d9 0x10dc29e475d8eba) (w 0x2c6636488e68fa3 0xa9258dc5051609 0x15ec2da4b1d85b6 0x2c861df84b0963f)) (q (w 0x1a72591c5890b9d 0x5842db4b2584c6 0x2ca659088da964f 0xa4a595c1930bb9) (w 0x23a446d83270326 0xc3c37e4b2d8d76 0x1d5e3ab883a965f 0x177241dc0cd01e1))) (q (q (w 0x2982598c291095e 0x2cce0c9828d14d6 0x237a40cc83d1031 0x2cde4768b358da2) (w 0x2ce6276848b0b69 0x1762593c4f1164d 0x16642b84b3b8c72 0x14c5828b370b1e)) (q (w 0x64c2ed4b3d80ae 0x15cc3608b3c967f 0x14c02b858f0b32 0x2ade0668ab6967b) (w 0x2d0634e866b0e31 0x13e624584f90b69 0x22c06682dd01e1 0x2a144014b43811a))))) (q (q (q (q (w 0x2cda5a2c5b70dfa 0x1a543174b3d967a 0x1d5442586f8968f 0x212e0c0820c8eab) (w 0x2386470867f0d69 0x2c1202ac08f00a9 0xc7437e4b05967a 0xda416b83a2967b)) (q (w 0x2d26396808f011a 0x188a5a5c6470bb1 0x18ec2ed4b4d94aa 0x2d463d8828e969f) (w 0x1f425a9c67f0e3d 0x231a5aac0110222 0x18f437c4b0b9616 0x201e404880696af))) (q (q (w 0x1b825acc7271575 0x1d5e0b085b70eae 0x15c45768b1b11cd 0x1b258dc05300ae) (w 0x29cc14747778eee 0x2b2c57947f58fea 0x2c6c2d685c31606 0x1c942e84a73960a)) (q (w 0x2d6e24583ea9637 0x20ca5aec7350ba1 0x1cac4764833906a 0x2d7e36686d311ce) (w 0x1b825b0c4ff0dc1 0x1cac59b4a87950e 0x174457688e7166f 0x23402980570ae6)))) (q (q (q (w 0x2d8e582809114e6 0x188a5b2c4ff150d 0x1b045b14b6795b2 0x2d7458c88ec96c7) (w 0x2d8c2b885751636 0x234029805714e6 0xc1a2b8cb050122 0xefc25c4a738136)) (q (w 0x2c6e3238ae88973 0x2d76008809b0fa1 0x15da5b1c5ed1655 0x239c02980570d7a) (w 0x20f45a8405395da 0x2c344614057909e 0x1ec41498b2d030a 0xae4570884f107a))) (q (q (w 0x1afc4628327015a 0x1cec46088cb0dc6 0x142c56588d11686 0x14fc02985ad0aba) (w 0x2bb44738571160a 0x14e58588e911aa 0x1e122b8c37d0e3d 0x1aec0294785907a)) (q (w 0x203a029caed11ce 0x286c2ed480f907a 0x2bb62fd86f91597 0x20ba585c8110bb1) (w 0x1fc23aac69b0eaa 0x2a8c25847f1907a 0x191c1df8b0d8df2 0x2c0e5818052965b))))))) (q (q (q (q (q (q (w 0x1a825a8c5e70bb1 0x29c42584b6984c6 0x29c62f383bf07d6 0x17725b5c3730551) (w 0x1d125b6c4b11022 0x2dbe38f871706c6 0x10da5b8c6d71375 0x29ac1464b73875a)) (q (w 0x1dce422877294d7 0x135a5bac6d71355 0x22e40404b7782a2 0x64c5358b3e96f3) (w 0xdec2d1871a96f7 0x2dfe36c895696fb 0x2db25c0c37b0e35 0x2c825c1c193077e))) (q (q (w 0x1a1c35b4b8589da 0xdd438c4b8784e2 0xd454d4b898d0e 0x21343f784b09537) (w 0x2e2e36c890c8fdf 0x2e3644186d910d5 0x2e3e49e86d91255 0x25c64b88317130d)) (q (w 0x2e461b380c90545 0x1a6a5c9c4db0961 0x122c33685f10c7a 0x1840318344972b) (w 0xe641cb82a0868b 0x7740ed840e872f 0xe0403d837e83b7 0x27e436989bc86ff)))) (q (q (q (w 0x254436989628703 0x1b5436d89c6972f 0x17f45924b97972e 0x1b43b987a89733) (w 0x18c3324b9b84ca 0x292455446638cc6 0x4a451d46658d22 0x20ba51dc30d060a)) (q (w 0x2aa637d8a49950a 0x127c35b4b9d8d3a 0x1b2c4d54b9f8e7a 0x11ec0a980809743) (w 0xec25d1c7190e36 0x1b444da4ba5885e 0x2e8e3968ba2974f 0x1cec5d4c6130de5))) (q (q (w 0x2eb636b89a29757 0x26c40da8ba3174d 0x2a8415089ab1742 0x2e8645088d105a6) (w 0x2e725d1c5eb1351 0x1b444d54ba78c8e 0x50c0928170975f 0x2ece2cc871e9763)) (q (w 0x1b25dac2090609 0x1bca330c48f0cc2 0x26c25dbc6130a1e 0x253c3968bb98d9e) (w 0x1b544da4bbb9742 0x2e844a78bbb177b 0x2eec5db8bb89777 0x2eee4d18ba1129e))))) (q (q (q (q (w 0x2eea5dfc66b0e3d 0x2eee5d0894f0db6 0xc125e0c5450df1 0x5fc0d34bc38302) (w 0x26409380bc978b 0x184c28f86f2978f 0x2f2e10383049793 0x14ca5e6c54516ad)) (q (w 0x1d2c0004bcf8a7e 0x2eec1748bb88e97 0x26aa5ddcba1129e 0x26d44d78bd18ce2) (w 0x26d25e9c72d0e72 0x2f46335871917a2 0xcdc19a845300c9 0x9ec358839d0d6e))) (q (q (w 0x2f4c5e889af0c1e 0xba446888730cd6 0x253c3968bbc97a3 0x2aa434d4bd39742) (w 0x26cc31e830f1553 0x1aec24589ad0cca 0x168c2d089a70eea 0x234438c871b0b1e)) (q (w 0x2f445dd89911142 0x253c5de869717a6 0x2f140f446659742 0xcd45d88047061a) (w 0xe8c28585130d7e 0x183c13d86f3073a 0x21cc5e98665135e 0xba45dd88a111a2)))) (q (q (q (w 0x199436d89a28ccb 0x1ae2332cba1129e 0x15144d245c58b8a 0x269631e86fa8eeb) (w 0x1dbe02887ff0edd 0x2f46054832f051d 0x2f4e2ab832f0df9 0x2e844a786651771)) (q (w 0x2e862c7871a8ccb 0x1b25dcc2270419 0x197403247738ee6 0x53c1834bd58cb6) (w 0x2f66092839e97af 0x1ec240ec84d1039 0x2e8c33247b1907a 0x20f602180f28ccb))) (q (q (w 0x26aa410c8351041 0x19965dd89910cca 0x1ae241ac43108f9 0x1ada5d1c6b108de) (w 0x18ba5ddc47b08da 0xd8c5de4bdb8862 0x1996332835f129e 0x14ca5dec4310c69)) (q (w 0x10c0784bdd8862 0x2f86031834e97bf 0xe3a5f1c1370aee 0xd225f2c1610572) (w 0x11245b94349804e 0x2f1e0118bc696e7 0x6825d8c08d1761 0x940d241a1804a)))))) (q (q (q (q (q (w 0x68e01281a2834b 0xf520d3c025034d 0x9c1e743d5804e 0xf4e01383d2879f) (w 0x6f20dcc0350371 0x2340b941bd806a 0x6a601281a882e7 0x2fa140c08f0501)) (q (w 0xcc06c40bf8046 0x6ee01a81ba81b3 0x35206bc03301ad 0xdc52940d58066) (w 0x5c6046817094a7 0x11a0fac21303e9 0xc402240478062 0x5d60468174808b))) (q (q (w 0xa0a0b7c08d02dd 0x23c13e4213811e 0x9fe047827e84fb 0x2ea05ec0230179) (w 0x24425140bb8046 0x128e04884a48507 0x12a2250c0910941 0xc402444a58122)) (q (w 0xf4601383d08093 0xf921f1c03707c5 0xdc1f343e5806e 0x129e04884a687cf) (w 0xf32254c0271599 0x144c5a143cd804e 0x2d0e1118bc4959b 0x123a020c0190081)))) (q (q (q (w 0x6401e448f8112 0xfe00c803e807b 0xf0a246c0890919 0xac06143c3803e) (w 0x30e00e81988057 0x66a0cbc01d032d 0x21c1324199803a 0x58e04281628337)) (q (w 0x2afa043c08704cd 0x17b459f42658e62 0x2afe1768bc884cf 0x2b42580c2b91601) (w 0x17c458d4ad1806e 0x2b762f58adc9637 0x2cca576c64715d9 0x1d3c0004b338c06))) (q (q (w 0x63a880008e9f 0x1423a8c76d00a1 0x1dc4028476b8ed6 0x1db63bc806c80a3) (w 0x48a036c77b00d9 0x1e4409147718f1e 0x5ee3ca817a8247 0x1e2a091c8090245)) (q (w 0x1f4c3df47798fa6 0x1e2e42b87f88ef7 0x1eea0bdc85702f5 0x21343fd478f909a) (w 0x1dfe422877e8f23 0x1e5a3cac8450f45 0x211c3d24797908e 0x1e9642387e28f47))))) (q (q (q (q (w 0x1e023b2c8370ec9 0x20dc3cc4781906e 0x1d3e41b874e8f33 0x1db23a8c8290ea1) (w 0x1ffc3f2476d9052 0x63ff80008f77 0x1e72036c7ff00d9 0x1f1c028479d8f8e)) (q (w 0xce019801480a3 0x5203cc0790029 0xc400a47bf90b2 0xd601a80148063) (w 0x5201bc0370029 0x1dc00a407580ea 0x1f1e448801480ef 0x523e9c8a70029))) (q (q (w 0x225400a47e39136 0x1fe645680148fcb 0x523fdc8b10029 0x225c00a47ff9126) (w 0x20a644f80149013 0x5241bc8b30029 0x22e400a4845917e 0x21364548014908f)) (q (w 0x5242bc8bb0029 0x227400a48599132 0x224e45080149123 0x5244ac8a50029) (w 0x240404015916a 0x2e00580808013 0x202006c00d0101 0xa4020408190b6)))) (q (q (q (w 0xf6014803c8083 0x102014c029007d 0x20c01e403f8106 0xa60418028807b) (w 0x112020c021008d 0x8402440458042 0x1260128b42808f 0xc200bc0170f7d)) (q (w 0x21743e340318042 0x20642f80808107 0x1f8a3dfc8790fa5 0x218c3f247c790da) (w 0x1f8e43f87f88fa7 0x1ffa3f2c8830ff5 0x219c40447f990c2 0x1ffe43888288ff7))) (q (q (w 0x2112404c885106d 0x222c4234829911e 0x211643d884c906f 0x2162423c88d10ad) (w 0x21bc448484d90d6 0x2166439889290af 0x5242dc8771129 0x17b45bd4015910e)) (q (w 0x6460c885da90bb 0xe520d0c2230341 0x18da111c1610586 0xec2113c62f044e) (w 0x64c146486b8866 0x64c5314879856e 0x5fe0bf81a0910b 0x68631782270cd1)))))))) (q (q (q (q (q (q (q (w 0x1bea446c0610225 0x191c4428891954a 0x191c49d4893863a 0x216a44acb3d0df2) (w 0xa8a272c84509ca 0x191c4f3489781a2 0x22c02348998c7a 0x17f430389ea808f)) (q (w 0x227652789da9137 0x35a44fc3cb080d 0x1b644b148a182a6 0x27a2453c9f9114b) (w 0x226644c89fb0c82 0x27ba454c6410bb1 0x53c08948ad8bb2 0x22ce33686209163))) (q (q (w 0x22d6500864113dd 0x1b444ac48ad915a 0x134a45dc6d51173 0x5842dc48bf81aa) (w 0xdc01984d2949f 0x2dee30087569687 0x11cc31b82270415 0x9440c14bc580fe)) (q (w 0x5240b84bc9849a 0x2fa60a7811497cf 0x2fae41b86cf1099 0x2fb624484830ed1) (w 0x10325f7c2091475 0x325f8c46d08ee 0x27425f9c5a10b46 0x21e25fac9df0a8a)))) (q (q (q (w 0xf042584bf78622 0x2d9a2a7c54f17f3 0x1efa5b3c78b1036 0x235c00680090016) (w 0x98c15b838c91af 0x2ff62a084b297f7 0x2ffe26d84e31321 0x2ffc4d384dd1329)) (q (w 0x300655684b097ff 0x2602601c2dd1205 0x63c1464c0585ae 0xa8a18cc319031f) (w 0x98c1c64c07819a 0x7060e0838c9813 0x1342605c4850b69 0x303e2838c0d819a))) (q (q (w 0x304646e88af0ed1 0x16d2609c4f115e1 0x298260ac48b09f6 0x29d46094c178c06) (w 0x306615e8a75815a 0x2dca60dc3bf13d5 0x122434d4c1d88e6 0x2401a4c1f8c92)) (q (w 0x2bc1474c21801a 0xe3a612c31b1847 0x18c2613c31102b6 0x2a641474c2983fe) (w 0x103a54cc0ad17ca 0x2b3446a4c2b8a1e 0x14da566c8c71182 0x1fd42594c2d81ea))))) (q (q (q (q (w 0x2a661888a98985f 0xfba618c1810415 0xefc5908ac50b62 0x1f7405684f10076) (w 0x1ed43c4875b0f66 0x30ce05384b29643 0x28ca61ac5131819 0x30de1468319030e)) (q (w 0x1bea61cc0cd01dd 0x15546054c3b9436 0x214c40385b69817 0x30fe0058836987b) (w 0x1772620c00b0fa5 0x15443ba4c438bda 0x3400587fa8eeb 0xe3a462c8c50012))) (q (q (w 0x1282622c31702c2 0x194c0c84c47888e 0x1bec10b82f89893 0x30344834217863e) (w 0x312e26c84ef1422 0x1f2218dc31b15fd 0x26405d4aff8f1e 0x6dc15040bb824e)) (q (w 0x313e6068900989b 0x31462dd84410b6d 0x2472629c14f0a75 0x3e42934c558bf2) (w 0x121c31f869a98af 0x18fe1888be4890f 0x27aa62bc54718ad 0x2cf442787b1110a)))) (q (q (q (w 0x314e6298532910b 0x31661d583f1079d 0x2fea62dc8b10a75 0x1e2c4004bfb8622) (w 0x2a6615c8a9898bb 0x16e25f6c08917d9 0x1a7262fc089010a 0x2b7a12fc25f0c9e)) (q (w 0x2a9459e4c61857a 0x3196326869a98c7 0x1d32633c7650ed5 0x11241e74c698322) (w 0x5841c94c6b875a 0xecc5c94c6d8586 0x193e32786fa98df 0xc8437e431f863e))) (q (q (w 0x193437c45578aae 0xc7c2ab87670aaa 0x15561888c08863f 0x155e15f82b71315) (w 0x17622a4c5490961 0x2442e84c098c76 0x2c142e94c71811a 0x2c16638808d0122)) (q (w 0x173a638c80f0bb5 0x31ce046809100a6 0x2d3e2fe8193169d 0x215256fc2b915bd) (w 0x191c4f54c758ef6 0x31e635e89a898ef 0x31ee0bc821503ed 0xca63ec16d01e5)))))) (q (q (q (q (q (w 0x102a63fc00b001a 0x1ec41464c818086 0xa3a641c3270572 0x5045104c858142) (w 0x52c06a414188ce 0x321e3998ba088cf 0x322618e854b185d 0x502568cad1099d)) (q (w 0x1bea0a0c02f0e9a 0x28c2645c32d0ca6 0x112c0324a31831a 0x323629b853d026e) (w 0x236400580091089 0xf0e21e83c2991f 0x5ba648c3730609 0x5741ca4c938292))) (q (q (w 0x31a43f54c958656 0x2034417448d891a 0x176464bcb9918d3 0x31c264cc5fd0cde) (w 0x181c34f4c9b8326 0x8941864c9d84c6 0xeac1f34c9f860e 0x328e24f840c9943)) (q (w 0x138405687f50969 0x32962a08c128feb 0x199a653c60d081d 0x176a654c06100be) (w 0xca43814cab832a 0x5240b946538ca6 0x32be1f184d6995b 0x28ca658c4730a75)))) (q (q (q (w 0x21c2659c3c10772 0x183c30687d31666 0x32d600380050006 0xc65bc6d70fc9) (w 0x32e643b8007000a 0x16da65dc72d0e35 0x2bc60b08af1155a 0x98c63887cb0719)) (q (w 0x2b8a65ec1930bfa 0x1b443f24ae3877e 0x21fa660c88f197f 0x22441474cb5996a) (w 0x8c0108c389123 0x331636888829987 0x33263958cc7911e 0x183c3f28b630fa5))) (q (q (w 0x2d8e00380050006 0x7940f482430501 0x332e02d8021004a 0x2c860c98b210521) (w 0x333634386850101 0x216a667c27b03d1 0x1b3443b4cd19986 0x33562ca808099a7)) (q (w 0x103a66bc593148d 0x946674cd9893e 0x1b2c3f24ccf8042 0x1b244474cdb906e) (w 0x337e365888299bb 0xd941534ce1906e 0x162438d4ce3836a 0x95c23f86a099cb))))) (q (q (q (q (w 0x33a628884d099cf 0x309a675c7250e2d 0x91c13f4c2786ae 0x32260568c8899db) (w 0x43c29e862d0619 0x33c61d4841e99df 0x31f6011802118f9 0x1fd2679c5590df1)) (q (w 0x21dc3fc8871077e 0xc285851d0a32 0x31f23fac007000a 0x1d443e04cf585d6) (w 0x38c245803e8ea3 0xb9c63e47c18b7a 0x193e196864e99ef 0x305a667c60f199d))) (q (q (w 0x18343794cf98326 0x147467a4cfb8e72 0x2c860568b2099eb 0x30ba25cc4f50971) (w 0xc9c056855109e2 0x9c01184c899fb 0x843088cd899ff 0xc946114cd9804e)) (q (w 0x3406106830a9847 0x340e10383750619 0x18c2682c2530709 0x319c01e4d078492) (w 0x34263658836807b 0x1342685c2070619 0x1d12686c0eb195a 0x154459e4d0f8cfe)))) (q (q (q (w 0xa3410c838c9a23 0xdd41824d138646 0x63e191818e9a2b 0x98c68bc48b0d3d) (w 0x346e2a584b29a33 0x335268ec54b0df9 0x154437e4cd58b26 0x34863238aea9a3f)) (q (w 0x11862de8461091d 0x13942758cf710c1 0x1c002800310ee 0xda438c44e589b2) (w 0x6e41544cf78e62 0x349654287c89a47 0x2e72693c72d1995 0x6e2694c263064e))) (q (q (w 0x93c0dc4d2b84a2 0x3342868a969a5b 0x1c7c352871a9a5f 0x34ce12282809a63) (w 0x34d6344859d0e3d 0x34de299847b0c5d 0x2e3469cc36919b9 0x347e1878d1e9a77)) (q (w 0xae42d08cbb10ad 0x33406987f90102 0xc00386bf0ff6 0xa840da82a3000a) (w 0x349a65dcb8d0556 0x1b5c43b4d278e52 0x143f28cbb1a7b 0x5ca65dc0070006))))))) (q (q (q (q (q (q (w 0x15442584d3f8a3a 0x34ae0028d2a9a83 0x1fe415e8cbb10c5 0xc00386bf0ff6) (w 0x32ee5c68369000a 0xa8c65d80cd1971 0x337c4458b8d06d2 0x33469e4cbb8556)) (q (w 0x34ca6a1cb8d0546 0x940f081e50c1e 0x3ba699c05b0042 0x34cc14f80e91a7e) (w 0x164011802106f6 0x184c3ff4d33971a 0x1f946998d429a7f 0xadc15c886310c2))) (q (q (w 0x1afc3fd8cbb10de 0x1c1558cdf1116 0x330a65dc0050006 0x32ec6604d338a26) (w 0x32ee00380050006 0x2e32660c6d1111d 0x1cb46604d339a66 0x3516391871a9a87)) (q (w 0x1c001800519c1 0x352666988369a8f 0x351a6a5c3730e31 0x228438d4d478d7a) (w 0x353e35d88469a9b 0x21cc4378cbb19fa 0x1c35f87fb1a8e 0x32e26a8c0050006)))) (q (q (q (w 0x32e66a888611a66 0xa8438d825119a9 0x33565c683730e32 0x203c3f28b1b1a7d) (w 0x224c5148863109e 0x1fd43798cb5002a 0x21fc3958cd510da 0x1c35f87fb064e)) (q (w 0x21ec66380050006 0x21bc6a388731972 0x140018d4f1976 0x140018cdb000e) (w 0x58406e47f5800e 0x32e61a8871e996b 0x2d02595cb2b10fd 0x223c4068369105e))) (q (q (w 0x21cc32386d11636 0x350c35d86bd108e 0x1f9400a82570bd6 0xc0128ccf03d2) (w 0x2e340108007000a 0x28fc5954b4190fe 0x15445b647f38fe6 0x2d043e981930c06)) (q (w 0x1aec42386bf0ff6 0xefc0018005000e 0x21fc3fa86bd10e6 0x2b43f984b49657) (w 0x2cac43d8cf50ff2 0x180c35e8873077e 0x1afc3fd8b410fa6 0x140018cdf1116))))) (q (q (q (q (w 0x21c43fa887f000e 0x2cae58d8d4e8fe7 0xefc5b180150fca 0x1fec35e887310fe) (w 0x1c00180050d7e 0x21cc1df80ad14ee 0x21c467a87f90d7a 0xc00386bf0ff6)) (q (w 0x1fe25a0c87f000a 0xf6442d8d3315fa 0x204c3ad87df07d6 0xc00386bf0ff6) (w 0x2cac43f83bf000a 0x333c3f280150916 0x21ec0028003000e 0x33e443f43d990fe))) (q (q (w 0x12c42a88d4e87d7 0x1f4c1f588130eb6 0x1fec2f283bf07b2 0x1400180070d7e) (w 0x21621ecc87b10fe 0x2d041ec83eb8d7a 0x1fd400380050006 0x18521ecc7f310e2)) (q (w 0x35223efc71b0e62 0x1c002800307b2 0x18bc23c80809027 0x14b42978249099e) (w 0xc1c1828809022a 0x1be418786390c82 0x14fc43f80590dfa 0x1c360884719fe)))) (q (q (q (w 0xa840698003000a 0x2cf43e3835f1542 0x33fc29f86c1108e 0x1c36287fb171a) (w 0x3372297c0050006 0x2e3415184cb0fbe 0x1c0018005106e 0x2e344098d390a5e)) (q (w 0x1b8441c8a850fea 0x1400183d9106e 0x32ec3f985e5000e 0x20dc69d87f48a5f) (w 0x1f7e00380050006 0x223a409c2511a0d 0x33429086c9190e 0x1fd45c687df0546))) (q (q (w 0x1400183d9106e 0x321a3efc52f000e 0x2d065c68b2b86d2 0x12e414b80ad0ff5) (w 0xc01285511a3e 0x21fc0118007000a 0x34aa012ca8514de 0x1c9c38c83a303aa)) (q (w 0x21ec0b88025108e 0xa8c15080d31682 0x1fe45c6805906d2 0x33740038003000a) (w 0x1fd45c687df1986 0xf6441b86e11072 0x179400380050006 0x14bc4398cbb0fe6)))))) (q (q (q (q (q (w 0xf6441b8cd310e2 0x9600380050006 0x35321ecc8130371 0x184c6938abf176e) (w 0x940018cdf1116 0x331444783690546 0x1c62012cb8d0fea 0xa8439681b904a2)) (q (w 0x33840028b8d06d2 0x1c0028003004a 0x963fa8cc5111e 0x14be19780a90525) (w 0x34223efc0d30551 0x1fce00380050006 0x1403d80d31a45 0xb5c68447f5971a))) (q (q (w 0x2e3400380050006 0x2aac1494813804a 0x1af43fc8873015a 0x2e340c987f305ba) (w 0x1f4c0128cbb10fe 0x1fce00380050006 0x2e34438c2d11a11 0xc0038005004a)) (q (w 0x2b468d8d4e9557 0xb7435e87f910e6 0x1d6c41c86e11116 0x1fec3f987b50f5e) (w 0x9465d8b8d1556 0x1efc43f87d30bda 0x1fd408a8007000a 0x219a3f9c00300b2)))) (q (q (q (w 0xdcc660487190e2 0x21723f9cb8d0fe6 0x1b0c4234aab8622 0x1c0028003062e) (w 0x2d8e6448d4e9683 0x1af43fd87f910e6 0x1b2c44582d105ba 0x2e3400380050006)) (q (w 0x2d0443347fb90da 0x1fcc3fd4b418622 0xc0128cbb0f7e 0x283a3dfc007000a) (w 0x166429b84d10296 0x1b44259888f0a7e 0x2b459987ff0a1e 0xb7435e87f910e6))) (q (q (w 0x1d6c41c86e11116 0xc5fb87b50f5e 0x164003800500ba 0x9465d885f00b6) (w 0x2d045c6887f0bda 0x166409886f10da 0x221c3fa8ccd0e3d 0x88c1c7826306a2)) (q (w 0x1400187d302c2 0x164438405d800e 0x1400187d3004a 0x1663df8b8d000e) (w 0x14001872b1a11 0x1c8442347f3800e 0x1b845cc888b0c8e 0x1f2c3e68a931066))))) (q (q (q (q (w 0x21fc00380050006 0x34d410647cd9976 0xc3c648824d0102 0x1fcc43d87cd00ba) (w 0x5415480cd0ff2 0x1c7c3358ccd1a56 0xdcc2cc87f50e36 0x204c4378cbb00b6)) (q (w 0x1400187d30bda 0x1645c6887f000e 0x64c53c40598f7e 0x16602c8cc080b7) (w 0x1ffc443849f194d 0x28fc1338a610c8e 0x211c19382930f66 0x1400186bb0dda))) (q (q (w 0x17b40138021000e 0x2b82013c87f0326 0x16469e405d909e 0x16416d8d0880b3) (w 0x140018b8d004a 0x29dc67c4025800e 0x17e43704059877e 0x17e62fe8c9a8103)) (q (w 0x1c623d9c14b01ad 0x9444147bf8e46 0x1f366318a62804b 0x140018d4710b1) (w 0x9c3f247d3800e 0xb5c3fc886f015a 0x1c002800305ba 0x2182013c7d3171a)))) (q (q (q (w 0xc27a84dd19a2 0x13645c68007000a 0x224c66a87c68fe7 0x18346628015111e) (w 0x332437987f30ffe 0xc01386bb108e 0x9426c8007000a 0x34ca013c7d310fe)) (q (w 0x136c430885b05ba 0x1c002800309e2 0x350c37947f5971a 0x1ffc66c86131996) (w 0x218c16d87e50fe6 0xc3fa887b004e 0x13645c68007000a 0xc68487d3004a))) (q (q (w 0x9e4418007000a 0x218c4308c3909c9 0xaec15f82c110ae 0x8400380050006) (w 0xaac26c8b8d0046 0x218c5d5885689cb 0xaf415c87ff10f6 0x21cc3fc87f30fea)) (q (w 0x1400186bd1a66 0x222c15584d9000e 0x13841f547d389ca 0x222c00380050006) (w 0xfae3e9887709ca 0x218c66c86131995 0x21ec63e886f056e 0x21cc3f987f50ffe))))))))) (q (q (q (q (q (q (q (q (w 0x222c1f588610d7a 0xc01382ab09ca 0x9426c8007000a 0x218461c885a804f) (w 0x20dc43984f709be 0x1400186bf0d8a 0x2e340118021000e 0x9c433802509b2)) (q (w 0x13dc36288588043 0xb4416788370ff2 0x9401388670042 0x2e3400380050006) (w 0x1630786f28007 0x162003c0d30545 0x6341484021815a 0x6440c48a328047))) (q (q (w 0xee451840258bb6 0xc9c38140278782 0x64632385da8313 0x216a1f5c20f0465) (w 0x4a408944e5996e 0x1f4e28b80ea8e07 0x2c8a226c44d086d 0x197a3f9c091011a)) (q (w 0xc032465f8006 0x1fd60018a3c80cb 0x2f522b7c0030add 0xc51d47fb8006) (w 0xde00180369027 0xd242fc0031685 0xc03c40358006 0xce001803280f3)))) (q (q (q (w 0x1da03ac00300e9 0xc5f740778006 0x218e0018c2090c3 0x3232433c00318fd) (w 0x9843b440038006 0xf361ff83cc90db 0x21be36d86d91379 0x21c638d88a10551)) (q (w 0x2c00680090ff1 0x32c429b47f99182 0x144413865490e7 0x7c00e85de8cab) (w 0x24006884c8bbf 0x1c62413c8c70016 0xdb438d484d86d6 0x19463288b0890ef))) (q (q (w 0x21ee24f85150b91 0x21fe22c813700c9 0x220e2cd810d0a6d 0x18c2443c63b15d1) (w 0x222e103830504a6 0x223e1ba868b0e3d 0x18a41178a391025 0x20ae3a9882a9143)) (q (w 0xce619c833b00c9 0xa8a507c2090c69 0x25e2518c2a51a5a 0xcf41824a398da2) (w 0x68c0e4839a9477 0xc141838181024a 0xd7c16582970542 0x49c51541a380be))))) (q (q (q (q (w 0x103a0d1c35f0346 0x28ca0e4c40d1942 0xc9c4484a33831a 0x23542c78c72947b) (w 0x29e62858b0494ef 0x2382584c6d714ed 0x24404786390c82 0x15442768adc91c3)) (q (w 0x1a6c63485d89647 0x2d5a5a0c48b077e 0x2e542a8882f150a 0x2e36088853a9687) (w 0x2d5a443c5fb110d 0x34941c74bab8aa2 0x2fbe3208b2297ab 0x2c32610c54b0df1))) (q (q (w 0x191c50e4b0d8c7a 0x23642c488d6943b 0x1bc03985510a96 0x1fac2474c3980e2) (w 0x31ce1df88cc98c7 0xc2a63ec6410bb5 0x75c1514c7f8222 0x1c9457741d78552)) (q (w 0x32360c988c4990f 0x328657786cd14ed 0x2c142858b1711a9 0x2c5c58488de962f) (w 0x2c2465088e69613 0x2c5e21985329613 0x2c2439a8c8711cd 0xca6194838c990f)))) (q (q (q (w 0x2bba650c3170df5 0x34844714cb194ee 0x2bbc64388e90e5e 0x17fc3708839101a) (w 0x2342e58509119a 0x32c402988d50122 0x163c5774cb189ee 0x29da658c8d51962)) (q (w 0xb1c4658aef0e66 0x32c646088db1962 0x32c44738b3714f1 0x2b41494a7991aa) (w 0x32de5af8a789963 0x29e265dc1810619 0x13845944cc18da6 0xc3c54f88c89653))) (q (q (w 0x149c68e87a101ea 0x1fb43f8878b109e 0x15e461c88d71652 0x173c3f988cd1196) (w 0x231c58185191692 0x23b436686db11ce 0x1cc65b8b051982 0x244046807100de)) (q (w 0x29e44608c8711d2 0x29dc28e8ae68fdb 0x172a3f9c7ed160a 0x23446a80530b1e) (w 0x235428680538122 0x21b612d886c811b 0x1fb43f98b5f0119 0x1b545af8acc811b)))))) (q (q (q (q (q (w 0x1fb406d851d160a 0x23b458c808d11da 0xeec258408d811a 0x156c37e43bb8ab2) (w 0x2d7c584432b8656 0x23604687488fdb 0x2343f6805315dd 0x23659b8b0880a7)) (q (w 0x14e046805311cd 0x69a046c3af07c5 0x1d260f481e702fa 0x16f23f6c2b919f9) (w 0xe52221c4450886 0x20210dc21b043e 0xda4569408189fa 0x19f6415867c8fe7))) (q (q (w 0xefc415c5511439 0x231e32386f89183 0x230a464c613081d 0x1cc30986bf191a) (w 0x2bec46ac07100de 0x644048808b081e 0x2c8c46685d90766 0x23a446f85e70c8e)) (q (w 0x29de02988d915ee 0x23140f482671185 0x2bcc35f86ed11aa 0x234459188cd14ee) (w 0x22c038806f00e6 0x191c02988d9011e 0x237c2f38191030a 0x22e57a8af711d2)))) (q (q (q (w 0x23c35b867f00a9 0x15659a88ed0122 0x17943068c730bb1 0x2bcc39488e100aa) (w 0x238c59a88ed11d2 0x2bd457b88d10116 0xe5411c808680ab 0x28a44624087871e)) (q (w 0x1cb447188cb0d7e 0x23a436588e70e52 0x23b4038806f00e6 0x28fc42888df166a) (w 0x1c8457d406f80aa 0x237c59a88ed00de 0x191c47088e280df 0x2342038cb3511da))) (q (q (w 0x214437c85510d7a 0x15451f86cb11ce 0x1c402988d911be 0x14e0378af711d2) (w 0xcc202ac1b30541 0xc7437d406f8ea2 0x1ce18e889080e3 0xa92045c0110225)) (q (w 0xa82047c0cd059e 0xab4146409186e6 0x8e62a88b928323 0x236a198c7790fed) (w 0x1b044fb405380a6 0xa3419389ab0ea3 0x1ebc41f86e109de 0xa40e3879f0eb2))))) (q (q (q (q (w 0x218a461c2b707d2 0x14c54d48638016 0x258435d895e9197 0x1b5c35d89f6919b) (w 0x52c53980d691a3 0x23561b983070552 0x1b3436b88d113e9 0x1ece04d87b291a3)) (q (w 0x236636686d713e9 0x215a46dcad71211 0x14c0058009001a 0x237e15b889290af) (w 0x1f92470c2b71665 0x14c0058009001a 0x136415c8c8891c7 0x14f43798901139a))) (q (q (w 0x3d416d8abf0c26 0x2fdc17d8999123e 0x203c3d8875f110e 0x27cc514884f1092) (w 0x1a2423a868513e2 0x26ac1a887110e2a 0xdcc4b789e50d7a 0x24f41b48985064e)) (q (w 0xdec1bc88e30d7e 0x102c235840e91cf 0x23b61d9804311d3 0x2cb45c989011332) (w 0x27642a884db1532 0xd4439586e30dca 0xde447186bd1356 0x2fdc48f87f106f6)))) (q (q (q (w 0x2344514884f0f62 0xda44c2837312de 0x24f44f286db12b2 0x27c2539c6d70d7e) (w 0x273431b855115b2 0x164c2ce847313b2 0x7ac53987170af2 0x21243af878b05f2)) (q (w 0x220445783511452 0x279435e89ab11ba 0x2614193837312de 0x238c35f893d06d2) (w 0x2564473837b06f2 0x29ce36b88d10db6 0xefc48f8abf1331 0x1fc43d88b9317ee))) (q (q (w 0x344454c884f1202 0x1ca42c989d90aa2 0x239c53989f314a2 0xdcc4c2896f11c6) (w 0x24f41bd836906f2 0xd444ac89ab13ca 0x1af446886d70db6 0x31bc20248e78d7e)) (q (w 0x2cb442789990fe2 0x27cc2a884db1452 0x11dc23689d9130a 0x1cb437187290dca) (w 0x234438c871f0e56 0x279435e89ab11ce 0x29ce36b86bf127a 0x266453bc3b30809))))))) (q (q (q (q (q (q (w 0x154426d8b2d161a 0x1cac37186e513b2 0x1a144f8871b13e6 0x1a2423c847b08de) (w 0x26ac47388d114e6 0x29ce36b89e50d7a 0x232233c09b08cd 0x924618408d88e2)) (q (w 0xf0e1d483c294f3 0x312254dc2d319c5 0x11ec5e24acd8bda 0x63e15b818e95cf) (w 0x1d5a555c2b71555 0x22046084757858e 0x2bce27e8b7a95df 0x9a57ac4f11895))) (q (q (w 0x180c590401d803a 0x23062fd88c0804f 0x2d0257bc2b71979 0x2242464afb8bf6) (w 0x1a3403f868e8113 0x19163228caa891b 0x2bca346c4fd0ead 0x12ac57a468f858a)) (q (w 0x2bce31d8c988eaf 0x238a013c2bd004d 0x1fb412889010192 0x27644c282a10546) (w 0x24f4395872d0dce 0x2bd635e89ab0d7e 0xb742ed85e50de5 0x2bc480801d0a3e)))) (q (q (q (w 0x12cc6198c131726 0x1be4427880f0fe2 0x23042a884db1332 0x237445786db12b2) (w 0x34a2581c6470dae 0xb5c48f89850bfa 0x238c12882a105b6 0x191c58189d90b2a)) (q (w 0x1af44d586bf127a 0x2bd438d866b13ca 0x234453986db12b2 0x1fb44c24b038dae) (w 0xb7416b8b059202 0x16540a989d90546 0x2c0c4f9868711c6 0x29cc4688af50e36))) (q (q (w 0x1af44d586bf127a 0x2c0e36d86d712b2 0x238c0da85f9123d 0x28a43238153109e) (w 0x26144f982a10546 0x1c7c39687290dce 0x25644f28b030e32 0x1b5c4688a73127a)) (q (w 0x2ac22fcc6bf0db6 0x6140c9891f0086 0x1ec460389590322 0x1fb44cc884f1202) (w 0x238c4608a29064e 0x168c4ec898513e6 0x1cb439486e30dce 0x24f438c871f0e56))))) (q (q (q (q (w 0x26f435e89ab0d7e 0x279435d89f70bf2 0x29ce0c28bc891a3 0x31c3f2819111c6) (w 0x24041ee87b10196 0xc9c3f68999109e 0x133c4ac88c11452 0x27644c289f309a2)) (q (w 0x1ca4372870f15ea 0x1afc49e872b0e5a 0x17e44de86bd1356 0x23444f286bb13ee) (w 0x25bc07a830c9563 0x21243c58b670a4e 0x9344f888990df2 0x238c4e6868b0d0e))) (q (q (w 0x15e42d185990aa2 0x2ac45d0871b13b2 0x23744fb88d10cd6 0x26ac4de8881115e) (w 0x23462fc86bd0d76 0x2fa44a9809b0551 0xc1407a81290a4e 0x243a558c579061a)) (q (w 0x24b413382a105b6 0x2bd635f896d1292 0x272c49b82671231 0xaac16d886516ce) (w 0x203c42486bf0542 0x254a432c84f0f62 0x1b64432886916ce 0x300c15048659092)))) (q (q (q (w 0x1afc49f895b1826 0x22ac2f385e290d3 0x2192016c02f005a 0x2ac457a886918be) (w 0x22642bc86d90aa2 0x1e2c3f8880f0d2e 0xb442988071092 0x246a017c84f1032)) (q (w 0x24e4150826705b6 0x21a635f895513ae 0x26b4467886512cd 0x21a43ba802f1562) (w 0x203c40c878b005a 0x1b6435e884f1092 0xb634b88990af2 0x3012017c7750df1))) (q (q (w 0x275c49c82a11452 0x2264016802f12aa 0x1afc345824d04a2 0x1c6433586d90d7a) (w 0x1a5c38d85991742 0xd401982a8805b 0x2fcc0058009104e 0x2b5a017c0530b46)) (q (w 0x248c48288198bda 0x257415082db05ba 0x22644f489af1282 0x1b6435e86bf005a) (w 0x1c6412886870d16 0xb7446d8926805b 0x179c150863b05b6 0x25144b089ff140a)))))) (q (q (q (q (q (w 0x94401689ed1366 0x1afc017868b0d0e 0x1c6436c86bd0d76 0x1a1c44c402d8e36) (w 0x17b40048ad70d16 0x54c48b887111f6 0xa8415482db05ba 0x25444dd871b0e32)) (q (w 0x271435e89a30db2 0x1afc01689350d76 0x19fc4e0486580a6 0x21a63208647137e) (w 0x23ea431c05310c5 0xb6c16e89171032 0x21a443181530546 0x271449a886504a2))) (q (q (w 0xb44dd89511346 0x1aec35f87190e36 0x23ea016c6d90d7a 0x25fc15180c90fda) (w 0x25444d189351372 0x21963f688f29033 0x24ac4aa894f1296 0x206426880d30196)) (q (w 0x21c606984d09033 0x206640c89c512c2 0x79a455c25110c5 0x253448688f30086) (w 0x230469482470fda 0x209c4a585e70c8e 0x25544ae88cd129e 0x22ac15089571256)))) (q (q (q (w 0x1b74335870f1032 0x1b6435e86bb0d7e 0x1b8c394872d0e56 0x91e01686e50dce) (w 0x2a3c48681851429 0x23cc427880f1936 0x23043f68189129a 0x252c2a885e70c8e)) (q (w 0x25544ae88cd129e 0x1b6415089571256 0x61402181e88e1f 0x203c64d8a8f121a) (w 0x90c4a688f3109e 0x191c46087ed0312 0x252c01785510bce 0x25444aa895d129e))) (q (q (w 0x206636c89571256 0xc9c32382b710b9 0x26ec4bf89c1122e 0x246c3f688ee919b) (w 0x99c63088fe919f 0x289c427880f0f62 0xf6444c48db864e 0x236c63c49178c72)) (q (w 0x289c427880f04ce 0x236c467891491b7 0x179c56b48cf8d7a 0x23d44c4898312fa) (w 0x233460388cf1222 0xecc20548cf8d7a 0x15440228a1d1262 0x301c26685e71182))))) (q (q (q (q (w 0x250449c893b1266 0x6d448b88cf126a 0xa8c0a98863036e 0x91c38f86e51032) (w 0x1ca437186e70e1e 0x17e4016872b0e5a 0x1b7435f86bd11a2 0x64c53a481980a6)) (q (w 0x24242a089270586 0xbc60389d3036a 0x25144b0898d0b32 0x27b44e289e11366) (w 0x91c38f870f1032 0x1cb439486e30dce 0x234436c802d0e56 0x1af435d86bf0dba))) (q (q (w 0x11e4267402d8bf2 0x168438d871f0dca 0x264c53b8a1c805f 0x2bec2a88ac9048f) (w 0x11bc43489b91382 0x1b8c372866b08f2 0x1c6c38f872b0e52 0x271435e89a31376)) (q (w 0x17e435d802d005e 0x2b2446082468e1f 0x1ca437186e51382 0x11b44dc87190aa2) (w 0x1c3c2c9847708f6 0xbc4dd89a3138a 0x1af435d85f9005a 0x2b6431b89be805b)))) (q (q (q (w 0x1d7c3c582f903d6 0x26dc2a88d111092 0x167438a84731372 0x21d41a885790b26) (w 0xbe19388d31146 0x28744c988ed11f5 0x2b2446085510fda 0x1b944e088cd1372)) (q (w 0x1c5c528872b0dc6 0xdcc4b4802f1376 0x1b644a8836912fe 0x268c35f8935137a) (w 0xbe01688e70d7a 0x101447d87ed159d 0x264c1d98abf0c26 0x213c40788870bb2))) (q (q (w 0x27044668ac91452 0x11bc4348711137e 0xbc344868508f2 0x24d435e89a31376) (w 0x25441b4897f0d7e 0xb447389bd0db2 0x34004885a805f 0xdec1bc802f0016)) (q (w 0x239c4de86d912a2 0xa92017c053005a 0x2442f88670dda 0xde4465800b001a) (w 0x2552123c05306f6 0x17e6285851310ca 0x5442d1894b09a2 0x2c6c4ae470f86da)))))))) (q (q (q (q (q (q (q (w 0x1bcc5db860f129a 0x78c0c28a8e9033 0x206439486e312ba 0x1ec45fb890d05da) (w 0x3444479884f101e 0x253c2fc89570fda 0x17e635f892b0d7a 0x25542c7872b0e2d)) (q (w 0xdd44a589490bf2 0x209c1b58253048a 0x24ac4a7870f1196 0x91c35e86bf0db2) (w 0x1c3e0a88a528bf3 0x163c2688717099e 0x266240cc0530a16 0xbb45db84b109da))) (q (q (w 0x64c053891f003a 0x1ec40c8828f1846 0x2b84480884f0fe2 0x20644ec85510fda) (w 0x237445786bd1356 0x2564156832713ca 0xbc2fc893d048e 0x79a0c8c6bf005a)) (q (w 0x238c0218865848a 0x240448f89991196 0x191c57b88c102a2 0x27644f984d10fda) (w 0x1c4c37186e70dca 0xc9c0c8872b0e52 0x26ac35f893d06a2 0xbc2fc89e50d7a)))) (q (q (q (w 0xdac4714191805a 0x17e40c8898506da 0x27ca0c8c02f005a 0x276434289991182) (w 0x2b4440c87170a1e 0x6442d0802d0e5a 0x279435e89ab005e 0x144c48045f980a6)) (q (w 0x276423c87ed099e 0x168401688190e2e 0x1afc49e802f0322 0x17e44c286bd1356) (w 0x23041ef89988bf3 0x1b944ec89f3099e 0x27942fc872b0e52 0x6442d086bd1356))) (q (q (w 0x303447b45f9805e 0x25ec4a689310fda 0x18e431788988dcf 0x1fb460688fe90d3) (w 0x2c8c49d898312ae 0x1d745f246e78dce 0x3034193885511f2 0x253c499897d1452)) (q (w 0x1b9e37389a9135e 0x26545138a1b1635 0x275c49c898113ba 0xf7c43486e7134e) (w 0x1c4437284cf08e2 0x1afc395872d0e52 0x1b9e2d083510d7a 0x14fc2a585331391))))) (q (q (q (q (w 0x269c4eb8acf15ba 0x25ea388c4d90d7a 0x24c447b83690fda 0x2d0c4f34869929a) (w 0x21a456e89e910eb 0x28a2434c8990aa2 0x2e544be882f150a 0x24cc4c889ad06d2)) (q (w 0x21a44d489af129e 0x1364289850f0e22 0x11e423a8899099e 0x206438b86890d0a) (w 0x16842fc86d90dce 0x1af435f802f0322 0x2422017c02d11ce 0x26cc28981919532))) (q (q (w 0x1afc35d89450d7a 0x17e460681908bf3 0x1aec4a286bd1366 0x20620c8c5a10d7e) (w 0x25dc0c889e10e56 0xda41b98247131a 0x27144fb86d912c2 0xb41a888e7005e)) (q (w 0x20645d0402d8d76 0x113c1e9402f8e56 0x211a0c8c40b081a 0x14c005800d0012) (w 0x17e61ef84ce848f 0x94c34846e78b42 0x206634587188e23 0x1684434c6890e2d)))) (q (q (q (w 0x228e1bc8818910f 0x204a467c133069d 0x3ba409c053040e 0x5cc0ba812d0086) (w 0x2b415c8cb482eb 0x234e0da82a091a3 0x15da46dc4f115e1 0x14f4299812b08aa)) (q (w 0x111c25148e78692 0x80c182444788d2 0x269c2a589c891db 0x2c144ec47758eea) (w 0x24664d58917927a 0x24c6029800910cd 0x24de2f585e71335 0x17ec1df84ed16b5))) (q (q (w 0x24ec57089829297 0xd4c622493b8c8e 0x1c3c38b42b38566 0x44a387c0530e36) (w 0x17c2bb49538136 0x10141d783e692ab 0x14cc095811292b7 0x5441be495d8a7a)) (q (w 0x25b40c9890e936f 0x25bc36c8948921f 0x272626d8b1e9293 0x251a50ac44b086d) (w 0x137456e4a77805a 0x10341d584a89563 0xbac1748045194e 0x127c28c8cfb0b92)))))) (q (q (q (q (q (w 0x1da564c0530c1a 0x42408880651142 0x228602984330856 0x29da567c22d0609) (w 0x1afc53bc93d0da2 0xc842d7812295a3 0x107c07e80a518ae 0x1e8c3d2874b03ea)) (q (w 0x120c11b8bed1442 0x1a741dc8179042a 0x287432185db0d36 0x213c40788530c82) (w 0x295c424878b1066 0x2b94428882114b2 0x1b4449e40a58aa2 0x107e28584ce8247))) (q (q (w 0x1e96067810d0139 0x232091c123128d 0x6d45694af18a1e 0x54c0aa82a295eb) (w 0x2c0e419869c95ef 0x272582c4dd1659 0x184435c4b0982a2 0x2c7e34287169633)) (q (w 0x1b2c49e4b218b26 0x2cd60b685d09653 0x2b44594cb291285 0x2d06084830a966f) (w 0x2d260aa814d0a6d 0xaa24a9c14b12a5 0x40c29b4b5b81a2 0x14c21580650ac6)))) (q (q (q (w 0x4c217820c96bf 0x11c41d78434885f 0xba439c8004886b 0x2400687c6800b) (w 0x82a5bdc0530016 0x82e31a862f049a 0x17f4350843f0bb1 0x5545eb46a184c6)) (q (w 0xc14126871e978b 0x4ac4a94bd786ea 0x14f4534853317d3 0x1b82602c4751807) (w 0x26644808605058e 0x304626c85090a1a 0x3102611c6cd1379 0x352618c053001a))) (q (q (w 0x30e626784d70a22 0xa5a620c55115c9 0xce2624c231045e 0x1144141433980a6) (w 0xaa2141c5cd0ba2 0x20da625c7191156 0x168c2d0800b17e6 0x190456e4c5f80a6)) (q (w 0x168c2d0800898df 0x2de262fc05318be 0x2de6029859d0b3e 0x30fe029800d187d) (w 0x3212639c72f1741 0xb646034c878572 0x32660948114991b 0x24c45eb824d061a))))) (q (q (q (q (w 0x34c38f84cf08f2 0x29fc2c7850101a2 0x32de11681a6996b 0x32f63b580f70eed) (w 0x14c2b4856500c9 0x20ee16c883a9983 0xc1c100810900c9 0x27aa661c053060a)) (q (w 0x197a662c9ed0d76 0x14c032465f80a6 0x294e0298a5280cb 0x112020c0530081) (w 0x14c3fa404580a6 0x15be029856e8feb 0x2fca3fdc0530ff5 0x14c0064bf380a6))) (q (q (w 0x260298008801b 0x2182005c0530015 0x14c433486180a6 0xe029800290cf) (w 0x247a029c05310fd 0x279243fc5e90c02 0x17d643f891d0bea 0x2d3243fc1fd0609)) (q (w 0x1da2663cb070c82 0xcd40324cc9882e 0x8140054ccb866e 0x31b61318c6c840b) (w 0x2722666ca850f71 0x30062a083bf1802 0xc3c1888a9f12dd 0x174c64985c8999f)))) (q (q (q (w 0x1b2c36789589927 0x334e3928ba099a3 0x11266ac505099d 0x19266cc2dd05b6) (w 0x14dc29981090856 0xd0c1a0806499bb 0x1c6434289308683 0x2dc44f24cdf9712)) (q (w 0x162e2c58b5e99c3 0x26f25afc3730e3d 0x27e41678373180e 0x338e36586c90d9a) (w 0x33d636586c913f1 0x4940b985c70e2d 0x1aca2e3c0ef01d2 0x1c5c3a2834b1892))) (q (q (w 0x74c14b81290d86 0x11e42e381d9039a 0x303426b850d08d6 0x26f451885a1013a) (w 0xa94151837b1196 0x3c06280b11506 0xb3c36586cd0dba 0x5ca058ccf519c6)) (q (w 0x3a614b80e9025e 0x14fc2a085351399 0x27c05b84b30226 0x1b8441c8a6f01d2) (w 0x247c02382c50c16 0x276401a81b302fa 0x14341f0808d1332 0x303426b84d90a22))))))) (q (q (q (q (q (q (w 0x33404780b119c6 0x303c4d58369130a 0xdec1bc88e30b42 0x26f467a82cf180e) (w 0x1b82058c6cb0d9a 0x2fcc26b40b79522 0x7363a2871681d3 0x37a0e9c6cb1845)) (q (w 0xb2401d86e1152a 0xb165428bc083b3 0x1c7a1a5c2cd11a5 0x8a4140460b8d12) (w 0x27da140c1e703ca 0x98c361838d062e 0x210c3ae8281123e 0x25bc4c282c716c2))) (q (q (w 0xdcc1b4829d053e 0x1814058890106a2 0x2a4603f86cb13e6 0x2a4426784790e3d) (w 0x1b144d54a918b1e 0x2d8441c880d15d6 0x27dc48f86470592 0x24c41bc8cd30696)) (q (w 0x18144f286151522 0x74c36e89990082 0x1b2c4f980b11202 0xc3c5eb896e9523) (w 0x22254ac6fb1942 0x2da45cc8c9508c6 0x203c419875d0d42 0x2a54427885110aa)))) (q (q (q (w 0x181c365888104c6 0x1c72044c6470592 0xb2c39982a11156 0xde4455871e88c7) (w 0x2244f246a19262 0x27dc48f8463130a 0x24c41bc8cd30696 0x163c2d680b11202)) (q (w 0xfa436589f303a6 0x74c54886e71522 0x61418782968113 0x7640e3838d013e) (w 0x20fc3ac803b04c6 0xb1c5b088430eba 0x185414041d98c0a 0xa7c4c281d9123e))) (q (q (w 0xd441bc8369053a 0x27cc48080c10dba 0x14ca0ecc0411332 0x14fc2a589cd085a) (w 0x6cc01989e5165a 0xb341a582a110ce 0x27dc4d589990b1e 0x142428081d919a6)) (q (w 0x2c4068808909b2 0x118e36589f303a6 0x20e44068d2113c9 0x118c48f82c916c2) (w 0x18140ec8cd313ee 0x142428089991356 0x74c4f9808909b2 0x22605886cb1202))))) (q (q (q (q (w 0x766343868510cd 0x163c044872f0e2e 0x1f22044c1d301a2 0x118e18b8c45199a) (w 0x118c373c6c313ed 0x1c5c23a8c03139a 0x219c2d0896f0e1e 0x2a463658985058e)) (q (w 0x21042f7c5ef0dc1 0x1b0c3a24a958f12 0x30b2596c6dd15d7 0x1e3c3d082fb0a7e) (w 0x118c3e489cd150a 0x291c4fb8317188a 0x16841638a91165a 0xda44b78867130a))) (q (q (w 0x3441a8837306f2 0x2764058890103a6 0x1c7a548c6cb0112 0x2a4c2f74b2d83b2) (w 0x181c05b8c6c9847 0x1d1438d40b789fa 0x16845968c2d8d86 0x2240e980d10dba)) (q (w 0x27da596c3891522 0x2ecc4e684630f7e 0x247c05b89f303b2 0x34459689310696) (w 0x2764058890103a6 0x1b2c4b78a910112 0x1ee42a28c3c965b 0x1c8c4fb8317187b)))) (q (q (q (w 0x25bc38f87190af2 0x13f40ec8bb3139a 0x176a624c1610d96 0x20e40f9880d032e) (w 0x284c040863b14b2 0x27c43cb866b13ca 0x16843058a210e3e 0x247c1a5886708ba)) (q (w 0xa1436e826304c2 0x237445781d301a2 0x308c40f89f31522 0x240404489d909fa) (w 0x2bba040c6cb0162 0x16ec2de857d0a86 0xe54189831517da 0x308c3e588050102))) (q (q (w 0x31244f988af1102 0x25bc596835706aa 0x5840e980d11522 0x2764058890109fa) (w 0x30b2040c6cb0112 0x312404089cd0b32 0x74c06886dd0712 0x2c4480808913b2)) (q (w 0x2732040c6cb1522 0x182c60189f1179a 0x1c7c455847908ea 0x117c1d384208627) (w 0xcc5ab85b50c9a 0x6dc2a28bc10a4a 0x16842cc8931139a 0xc7c3f083130af2)))))) (q (q (q (q (w 0x21045428791100e 0x237444080d11072 0x74c4f985ef12de 0xa8448089d909fa) (w 0x261416586c313ee 0x2c40448a910102 0xd0c0b8431f8d96 0x24c4121839d0746)) (q (w 0x1cc40ec871d0b42 0x261416582a1063e 0x34405886cb0102 0x206548808903a6) (w 0xc7e39881d90e39 0x8dc0f785811735 0x151434e862316ce 0x21244e688331042))) (q (q (w 0x11d41898c0310a2 0x27cc31e871f0cd6 0x182c1f089f1063e 0x219c019845d0b42) (w 0x1b0c1a581b313ee 0xb241508985123e 0x20415586df058e 0x2c448081d301a2)) (q (w 0x276446e88af1102 0x1b2c4b78a910112 0x8345f9860a8103 0x924110803310ce) (w 0x2ec41828bc30736 0xb2c51583330542 0x764575431381a2 0x32421a1c71b16be)))) (q (q (q (w 0x24c4124830d1932 0xa841a185a10b32 0x30f44fb434381a2 0x149a210c30f067a) (w 0x1b9a2a1c5b718ba 0xc1c07a85430a8a 0x15e42cc89cd0842 0x110c10d806e8a87)) (q (w 0xe5434e80dd0242 0x1f2c40288310f12 0x1bd43708c231082 0x27cc3a2860704c6) (w 0x1c6c5af866b03b2 0xd0c166891f0a86 0xc4c4c282c702c2 0x13f4548808105ea))) (q (q (w 0x220446e808913b2 0x3040e980d11202 0x2c414286cb0dba 0x86c18a8bec80df) (w 0x32741ca835706aa 0x20cc3ae896f0d3a 0x60441f88431476 0x181c13181b90dc2)) (w 0x27cc3358251016e 0x22bc4408d450e3e 0x20627e8161123e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(1,999919526484476058),(2,1121528812863496361),(3,968378385838825631),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,106663500726277),(14,2048733840631423137338152290746374),(16,30528623955072463600427033),(17,11363649243757330849812),(18,3969679664602973421370283956984697224433811460),(19,30528955996465790372356121),(20,145140366901257),(21,10256777044239291965458),(22,2089209),(23,140204444491991),(24,106663500726409),(25,106663500767378),(26,106663836401810),(27,109414427410578),(30,188180185631259202587132502020),(31,145140367032329),(32,13423018121),(34,11275534473),(35,13423149193),(36,12080996517),(40,15089778950057228369924),(41,130306960498860),(42,855785096552456355),(43,1715904447135522836),(44,30528623955072463600427028),(45,15385039451826013151252),(46,1891580569146892341),(50,13691617436),(54,14942214005766452543494),(55,9408663735840086876281),(56,1711436585125765173),(57,4612172439626495467540),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,23295503691431194044924015188505142364505773637657),(65,106663500726289),(67,6491123774564741343056225133461536),(69,878304192523108507),(70,13624737991),(71,968374537346662553),(72,1148520721666203814),(82,1393950400817067627923708945881330515504578564),(88,100617461899385),(91,299615645240427258163824500761),(93,98966449619093),(94,954862087519248530),(95,954862087519273109),(97,10773348923201055662114),(106,819742003801809042),(107,963857191877664914),(108,963870386419851410),(116,9408807860376494784662),(145,17047126068),(160,1927017100693637863179502787624964),(177,10625756950164884652056),(183,864779649745649816),(184,1008894837821505688),(185,1008911880453079196),(186,4543794602070552273357612181078166),(189,1860009738398629923),(191,98967523492005),(196,14020088505352482988085),(199,1387144422915153961),(200,70125667485961969869537416),(203,10773132750418941878306),(204,10773348927599370608674),(205,11215908654132681343016),(208,9298240007917838893258),(209,7121289991998452179101),(210,98967322140834),(211,98967590576290),(212,98967590600869),(220,95668787273890),(221,100067236446375),(222,100067236438178),(224,792313361843764245699521486885),(228,70125667494973017951903880),(230,631425591512845717163984273600),(233,1753209),(235,1049443179064270998),(236,9408924976504311570578),(237,65289669010055928265121957),(250,1342104578082299938),(258,1058459173606678686),(261,8707921659766498492578),(265,1080969475564880040),(267,14020939695025891532845),(270,11806208971939237896224),(273,96717644530287597978984473),(275,130857655943341),(284,12544348973408069525572),(291,1135020367473262716),(303,111225787599531549472956457),(306,1148550411030372527),(307,13134568225872584024105),(318,864788446912544936),(319,1080961229026328744),(320,594281343638898662748470952072),(321,633897843965326329546490314912),(344,864790092622274615),(345,96718677692073663307112473),(346,1008923977697927257),(354,1878069771338784859),(396,11363460092572981370921),(397,11363460092572981239833),(399,631422266007399389525661900946),(404,96718677547956825762431021),(405,1711436583582310429),(408,2793753),(412,112162871140533),(416,112163139592373),(418,923343489412317364),(419,1135012671898730676),(420,14228742341),(421,855784546662473897),(447,1144019871287689398),(448,17047404646),(459,1157531219791372454),(477,12544348968460132917321),(481,1459212463790161989),(486,8597178153177540239554),(487,112163609419970),(488,116561655931074),(489,116561924366530),(490,116561924391109),(492,1062978715951358114),(497,113263121064130),(498,117661167575234),(499,117661570228418),(501,4787228079226556281432398798028962),(506,999917328803635350),(527,1121520017173307590),(528,3833838459372515352602696678572064),(535,7637866384454172639403),(538,119860459299015),(545,12986998773583127879712),(547,131956429430987),(550,1067481768373346498),(560,58492846981491014125376546817803092000),(561,309514329630070912962005499929),(563,100065961246871),(579,111225344864161332294426697),(582,139654084813034),(583,12396716465226540220488),(592,1008921229322191048),(593,1080987069898670284),(594,1080987069898653896),(595,1080987069898670280),(596,121510263562434),(604,102762421323924269040869396),(626,117660764618898),(628,7084369445960928378933),(636,106389936747113295601434697),(663,93091900048575592447320089),(676,12544195846072802320452),(679,12544240887017079742541),(682,792315779695403474408115183657),(683,1116998264529788969),(695,1067481769648562348),(696,631421359313030172756741046430),(709,8670983144969795371167),(738,633898146602654643770208157857),(739,347127563295402190582034979524597169422472),(751,1603340847951945733),(762,11275280489),(764,999917878962151625),(773,1148547112495603902),(799,96717644530288698228908057),(801,13134563722822712729677),(802,13134563722822712467501),(807,1711436585461260333),(808,13134644787616005333065),(809,14020088501504192290861),(810,2271899778577775211282198008299524),(815,139104127639708),(816,2271830445472209030955562512285702),(817,138554573168874),(818,954869236425367636),(830,2555858464789129534723152861593606),(838,36573843403010711197589529),(839,299612018463099035158772523033),(848,77077212282643476689174679),(897,851282594758877330),(903,1153061707239186583),(904,1080995317913600191),(931,14351864145614343290884),(932,70124486750212318741995656),(933,14499438098204019703812),(934,14499483139698522718212),(935,14647012050793696116740),(936,14295203942),(937,15089787958356128956422),(938,37783101322573159686963280),(939,74961665957351759811387477),(940,3481897),(941,3514709),(942,3547457),(943,3383611),(946,3252489),(947,14315015698961427202052),(948,1582216129875072045039775274549252),(949,14610163604140780027908),(950,14794640053176776130566),(951,14942204997467551956996),(952,126940605530679197676290068),(953,14351918195407746891782),(954,1008926177526521949),(955,14610172612439680614406),(956,3547417),(957,3547451),(958,1148554810352296158),(959,3186967),(960,3252503),(962,3449113),(964,3514649),(965,3383643),(966,3186971),(967,3416379),(968,3416411),(970,3186987),(972,3252517),(974,3350821),(976,1711436584052072507),(977,3219755),(978,986406526565646483),(983,3416373),(984,3449141),(985,117658147291287),(987,3547445),(988,1711436584387829820),(989,3318091),(991,1148557009375576254),(992,3925312315059157137364978002224064579938492436),(995,873800593164091450),(998,4612100382032457539620),(1000,70730351788226115544826010),(1001,64382716206256697879199880),(1006,3481929),(1007,968378385771577503),(1009,106663500726372),(1010,106663500726374),(1014,4612122914324849532953),(1015,1878051628054650948),(1016,3449173),(1017,1148524020133863590),(1018,139103053766828),(1020,927837191354384408),(1021,132507057873052),(1023,900826588974825544),(1027,3514721),(1028,1053948976305422442),(1030,3416421),(1031,3449189),(1032,2924885),(1033,1071985916682657967),(1035,2941237),(1036,1153061708111528111),(1037,3383659),(1038,3416427),(1040,3481963),(1043,927841590474686518),(1044,1144020968852832382),(1045,37783101295547713162223684),(1049,3481969),(1050,71939757236704607144108230),(1051,1116999371088609400),(1053,65289927183393321821347976),(1054,65289410679062857581273236),(1058,1008912980031717472),(1059,1135013769598091388),(1061,1053937981860438183),(1062,1153061708312879279),(1067,927847088032825408),(1068,954869784503271508),(1069,963876983758012502),(1070,32644797613770723356483625),(1071,972895730032459922),(1072,1071985916682657955),(1073,113261375971486),(1074,70124745022643199228035208),(1075,927837191354376338),(1076,1153061708111790287),(1077,1058466322244468931),(1078,18776927656597554358921924727409786884),(1079,1753143),(1080,999917878961954975),(1081,120960977592474),(1082,579393721486849012216569176137),(1083,1153061707239137439),(1084,11363649248705603084329),(1085,77380144799411771899814089),(1087,855787295844180131),(1089,990912328974459027),(1090,614056042845044514807037206569),(1091,1153061708111732943),(1093,1062978717293699247),(1094,923340188796805266),(1095,1148547112495440047),(1096,4612172440176251281428),(1097,37783101282013821784203305),(1098,14020336212679246708795),(1099,968378385838825619),(1100,131957099831405),(1101,136347026006057),(1102,1053965465691218016),(1103,65289853509026811628535944),(1104,586854611093760847591421329563),(1105,1153061708111470767),(1106,139650191573095),(1107,17047142526),(1108,13134644789265474297924),(1109,131405465313438),(1110,107603769945603031427776580),(1112,1004404981955256466),(1113,13355951675504417628234),(1114,1144042956669296749),(1116,12214853686),(1117,1491071),(1119,65289927250954462923260050),(1120,4612194980717128228937),(1121,2943971973335729748622058580226808751736520728),(1122,927840490963058740),(1123,1711436585461653596),(1124,75263602201309745218134152),(1125,113262516822174),(1126,594275903472638312380682125365),(1127,9298023808193998979221),(1128,693275741697948407379888644118),(1129,855785096552505513),(1130,77076917053675704140742808),(1131,981897980142665818),(1132,2031703),(1133,29319919527918514207105049),(1135,37783101282017120520413225),(1136,30528513220560428238020649),(1137,113261375897702),(1139,9298167941526634266821),(1140,8560262141533687939208),(1142,855787295844196515),(1159,837761893560393765),(1163,67706930258875042451210325),(1164,67707668182696581336637542),(1176,113261375897751),(1179,1080973868778971237),(1181,114855037223830736052527196),(1188,12483739706),(1189,99136086627477145067790406),(1193,102265051635863),(1194,9298167940976408625325),(1197,574469468118818963062131335364),(1198,8191340768108593004690),(1208,8633941019887496151101),(1234,1711436585461702716),(1243,7084410014100092207255),(1252,106389051208818866363474000),(1287,1062978718233223331),(1288,1117015867253227609),(1289,16644964457),(1290,1053963822665654466),(1291,972895730301067417),(1292,1071986469458452675),(1293,3121509),(1294,4612194982366664163396),(1295,82473237307413),(1296,14462598659850004201478),(1297,1582191371073917402547305542893572),(1298,986402131338100931),(1299,1711436585125814325),(1300,14020088508101866037301),(1301,869299194237984922),(1302,1148538865957069002),(1303,1148547112361484495),(1304,828762948025729174),(1305,137486705240789364724719626792226586148868),(1306,1062978719374139562),(1307,1148557009912316094),(1308,139650459820090),(1309,1139515171880214698),(1310,4612172442925030350868),(1311,3481957),(1312,999920078253678739),(1313,1148548761293119647),(1314,1148557009375576286),(1315,1148557009375445199),(1316,3121521),(1317,7010609527555657932954),(1318,1067474072664383642),(1319,106389051217826614904102937),(1320,1148554810352320734),(1321,131404995747998),(1322,3121515),(1323,13356005719799457685578),(1324,13355951676603929239594),(1325,1071985917487964323),(1326,2711877),(1327,1121518367436087446),(1328,13134550210373489336356),(1329,11363757331797856657444),(1330,1121496924677259414),(1331,968391031363518614),(1332,1148538315932745878),(1333,1607818056078630948),(1334,1391669466240679972),(1335,3416405),(1336,2292167331389503088785119655829574),(1337,131403384905765),(1338,29319845709401078253256729),(1339,16711581748),(1340,102266125508775),(1341,75264524646595421894131848),(1342,1013431976647631002),(1343,1148541614467752086),(1344,9408708772936610529430),(1345,1148524020133961878),(1346,3416445),(1347,1715937985461682232),(1348,7121298996997744017558),(1349,1058466323385409690),(1350,1139515171880214682),(1351,13134644792563942072356),(1353,3449209),(1354,1265643444807335992),(1355,1013430327178879126),(1356,29319587364915352709799961),(1357,869295345141883030),(1358,2531609),(1359,1148521271623344282),(1360,869297544769233046),(1361,3121493),(1362,3121461),(1363,169882935853116),(1364,37783101322573159686864956),(1365,32644797613773472336879657),(1366,2892117),(1367,11585118262331840045082),(1368,32644797613788317623165001),(1369,828762948092846230),(1370,9445818463007429755055),(1371,968391031162069145),(1372,77379554490082916455153817),(1373,1153061707239137463),(1374,77380661380308926490812592),(1375,1153058407294771353),(1376,109962437927013),(1377,9372067505057135509588),(1378,693273021061307823869334331412),(1379,1144024264971460649),(1380,633900564638729786918658711745),(1381,1715930838636208164),(1382,13134644787066249257001),(1383,855786745148817573),(1384,2039860),(1385,869299193969451174),(1386,11363649259700249501721),(1387,32644834507272614469509145),(1388,57491281268285738268900803298793144324),(1389,1607835650412421188),(1390,32644797613788317690273865),(1391,11363577191111565156377),(1392,1711436584052072501),(1393,32644834507274265884696596),(1394,1711436585059000412),(1395,1058468521871622306),(1396,13134568226422340100169),(1398,4612194980716792586276),(1399,30830486434547406045691932),(1400,1121515618656936135),(1401,38387564218865824685367337),(1402,869299193969500329),(1403,122607896027295),(1404,11363739320698083385380),(1405,34156213174253781890277449),(1406,12544182333623511719961),(1407,2629947),(1408,84628054292744129894096918),(1409,15680241429891399876656),(1410,37783101282031965806698569),(1411,1711436585059000380),(1412,860274950338150547),(1413,1535786853541388356),(1414,37783101309053563638030404),(1415,111225344855152483302449200),(1416,111225344864161882050404425),(1417,1607853793696514108),(1418,1535796199658586172),(1419,1058467972988494019),(1420,77380144848943669944123561),(1421,107599010140683813457141833),(1422,1121496923871953046),(1423,1153061708514443471),(1424,1153061708514468047),(1425,37782916823603376439337033),(1426,111225344864161882050142249),(1427,106389051217826615239647257),(1428,16644472884),(1429,1148541614467588279),(1431,208919893876828),(1432,7221300421399992418324907028815908),(1433,30528513220557679190515753),(1434,77379554490087314971697305),(1435,1474612),(1436,106389641527148872808964169),(1437,1603411766451937348),(1438,1711436584052023349),(1439,13134568226422339837993),(1440,986391685037899933),(1441,37783101309059611555962953),(1442,37782510954696409776357408),(1443,76775645045663051680399534),(1444,120960977461407),(1445,13134644792564009181252),(1446,1715931938416320554),(1447,13134590746069744132137),(1448,13134590746619634556996),(1449,1148550411903025342),(1450,70730351788226115544768659),(1451,1711436585461702748),(1452,1148557008100139191),(1453,968378385771577491),(1454,70730351788226115544473747),(1455,1148548761762881719),(1456,13872496536163998695449),(1457,338953474518264355608790372071172473266201),(1458,14056963976901094211609),(1459,562164749229097569010686127702842412154884),(1460,111225344855152482161532969),(1461,1148520721598955670),(1462,31435797966662797806305316),(1463,631425591512845717163984273595),(1464,14362140772),(1465,128656686538949),(1466,14227791956),(1467,999917328065355935),(1468,9408956492909703970936),(1469,927843789497942074),(1470,1153061706769293471),(1471,12214657124),(1472,1153061707239055519),(1473,257522056942901639629588832297),(1474,12544240887017348177993),(1475,77380661380308926557708457),(1476,1153061708514156719),(1477,100066833260584),(1478,990912328102273171),(1479,12215287860),(1480,869295895434485913),(1481,12544222869869724082244),(1482,111225787599529900138831945),(1483,17047404726),(1484,111225344864161881848815657),(1486,37783101322573159686701104),(1487,72846562326919315621159088),(1488,1153061707440644286),(1489,9445818463007429746864),(1490,1058459725174702275),(1491,37783101322570960462118960),(1492,9445854480807251869865),(1493,14020088508102268952661),(1494,117661972095060),(1495,14228119636),(1496,123156108107928),(1497,1148548761561784510),(1498,1058450378654703779),(1499,9445854480257496055977),(1500,1067481766225600674),(1501,9445818460807802511536),(1502,1062978719374237866),(1503,140202632265839),(1504,1711436585126076507),(1505,855787295844130979),(1506,122608164495519),(1507,116560313409685),(1508,131403384914083),(1509,1058450378654703791),(1510,14020088508102268952667),(1511,122060489179229),(1512,11363757330148387692569),(1513,1711436584387518493),(1514,14056711752231344865312),(1515,1148539963388158127),(1516,77378373754336014710841499),(1517,1071986469458632911),(1518,1058467972988494031),(1519,65289410679062857581273238),(1520,9298082356639026282652),(1521,76170591772478738653487284),(1522,96717644530288698296016921),(1523,1008928922883293336),(1524,121508518387863),(1525,1116999372430917778),(1526,2292152470062705267505270049783812),(1527,37782879930115229020233801),(1528,8560293671679284551816),(1529,1148540514955976878),(1530,9150593986731625611357),(1531,11363649248705535975465),(1532,12544240884268300673101),(1533,96718234826099056934559785),(1534,12544222869320035377172),(1535,1008922878186037335),(1536,250093207744476256303917432905),(1537,77077212341207866380173498),(1538,631421661544606689548570247354),(1539,968378385838825625),(1540,13134590746069945851972),(1541,106390084249006641569701961),(1542,999917878961954969),(1543,999917329071923353),(1544,930998919626814558053086314561),(1545,12544222869869589602329),(1546,106389641527148872808865817),(1547,13134536690777708634148),(1548,29319845709399428180508697),(1549,1116958683990401093),(1550,128657827389637),(1551,111225344864159682825822285),(1552,1711436585126027349),(1554,11363577187812761837597),(1555,96717644530287048760139807),(1556,1071986469458256035),(1557,75264192528649149941842056),(1559,27808540860932401333182484),(1560,7600842277073078861864),(1561,12544200349672429494291),(1562,1121518367435841689),(1563,28134754036781940612997284530088870303296359809028),(1564,67103315993896003271114898),(1565,196271215050812),(1566,37782510954695860020543520),(1567,9150512897751291936888),(1568,14020088504803331416149),(1569,13134545706772720853028),(1570,792319407653467451461401509913),(1571,1008921229322182856),(1573,77380661222659848177696918),(1574,855785096552505507),(1575,8191327264456334688280),(1576,12986944728738331992096),(1577,120960977551519),(1578,756671265435885608),(1579,12765583799854018551837),(1580,128106796474565),(1581,67405731997307390244651154),(1583,9408956492909435535480),(1584,11363577188362316226585),(1585,14462751801482010001480),(1586,111225787599531549473243213),(1587,9777116656828877504516),(1588,3023205),(1589,13624737989),(1590,96718234970215894479085593),(1591,309517352387503953385177653321),(1592,1896074823731028004),(1593,1148550411231879358),(1594,3121467),(1595,1116961435118608493),(1596,16710926420),(1597,1342130966160039973),(1598,13134644789265474297892),(1599,986391685037899923),(1600,70125667436420724566597785),(1601,15532721495754548740121),(1602,11363464596172608577555),(1603,11363487116369768685587),(1604,309512516130751096919064748057),(1605,1711436584655953965),(1606,968378385771602073),(1607,8265069193209423577184),(1608,1148521271623344298),(1609,633893310309008307953239031960),(1611,107900798860221651618373673),(1613,15532644956004581548073),(1614,111225640025578958186094633),(1615,104466155413658),(1616,1711436585125814331),(1617,72846340934460285912662152),(1618,12544222869319833788441),(1619,75264524574546076341141640),(1620,138554371817629),(1621,13134568226422339837997),(1622,1008928924963709084),(1623,8191322755910046597270),(1624,93090424327065744601022489),(1625,16783227622449898147299546207893897220),(1626,631417430156646070257620312247),(1627,103915929772194),(1628,140203706269759),(1629,855786744746107034),(1630,65798368007487139863547262943834980356),(1631,106663500726399),(1632,121510733455532),(1633,8670956115124821655739),(1634,8322482276),(1635,4612181473217049231402),(1636,145655974592827369775372087065332959723524),(1637,112163139592379),(1639,77075773202374009654059061),(1640,1491065),(1641,1148557008301646014),(1642,1121518367436087494),(1643,1148557009375469775),(1644,136901614297225),(1645,136352462291090),(1646,8670969634721742938284),(1647,77380661380285835404099735),(1648,1753188),(1650,1153061707440677054),(1651,13577744987886713667688),(1652,999917328266371222),(1653,1148557009174143198),(1654,1080995314088116392),(1655,72241988691608263229661343),(1656,12175256455500821782597),(1657,1711436585125978189),(1658,2080889),(1659,1148550412104114359),(1661,9187564034978299257016),(1664,70729097265496320885670042),(1665,1148547110146531482),(1666,9372022455321329320094),(1669,1058450378587496602),(1670,4543794606301792515899227894874248),(1671,636378258511961931172651204800),(1672,14020088499304699224117),(1673,96725429056287803458363437),(1674,1148521271623278762),(1675,111225344864159682557190192),(1676,911158025127196119508502192169),(1677,12544348970109601751060),(1678,1711436583985127484),(1682,3121473),(1687,1013430327111508121),(1688,1148550411768807614),(1690,1148547112294277310),(1691,8707921669664318021834),(1696,12544348973408136634436),(1698,1148557009375445182),(1701,1153061708312830135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2464782,get4 s2464782 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2464782 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7c3a286851155 0x25401540898e36 0x1ddc07080e30f02 0x16dc1ca857d0386) (w 0x2a4c403875d0dc2 0x213c42988550f0a 0x118c3dc835706aa 0x2374457896f062e)) (q (w 0x2562a284fd02c2 0x26144ec80810111 0x2c436586dd1202 0xb3415582a91506) (w 0x2fb2044c06f0546 0x1d740e285bb043a 0x210c2a38759100e 0x1b84346883f1082))) (q (q (w 0x2dc303826306ae 0x1c8c51d89f312de 0x58427e88af1102 0x2542108304816f) (w 0x1b3438c80b713ee 0x58427e86cb0d9e 0x22ac4e682350492 0x27642d0859910c6)) (q (w 0x24044de8985123e 0x1b2c36680890af2 0xaa40d58a830162 0x1bc15182cd0556) (w 0x20fc31e8b028113 0x98c30586e113e2 0x27cc33588ab0c0e 0x27dc27b8c730e3e)))) (q (q (q (w 0x163c53f8cd31356 0x24044de8985123e 0x2c404486cb0d9a 0xb3415582a91506) (w 0x216a044c06f0546 0x2de00680090016 0x29a43d08471179d 0x118c3e489cd150a)) (q (w 0x168436189f7188a 0x27644b788e3058e 0x1b3448089bd130a 0x1bc54180b10d96) (w 0x2241bc837306a2 0x273407a853481c3 0x1e8468e82fb0a7e 0x48618b8a850f1e))) (q (q (w 0x17944f9872f0d6d 0xe343708c1104ae 0xc5c09087c91072 0x26ac268858f0d96) (w 0x163c67589f714fe 0x294c23584710d96 0xb1c27b84d706a2 0x26144b788e31356)) (q (w 0x29fc2c786cb1202 0xdcc0378a830162 0x1be070808906f2 0x111411b81590ed1) (w 0xbe41c6838f023e 0x1d743d08ca1042e 0x20e44218a850f1e 0x1bc4de4089862e))))) (q (q (q (q (w 0x1c7a037c6cb0d9a 0x1b3404a40e186f6 0x1b2c4fb86cb0d9e 0x351406982a30556) (w 0x1bc1bd81d30b46 0x17d45438b06812b 0x27dc4f8831713ca 0x2732090cbb30cfe)) (q (w 0x168c6a28121012a 0x34c15182ab059a 0x1b2c037837b03a6 0x25bc05886cb1202) (w 0xa545e140958d96 0xb34154807b0372 0xdec0e980d30546 0x2544ec412180de))) (q (q (w 0x134204ac6cb0242 0x168c639809509b2 0x1bc1bd81d301a6 0xa8c16686cb123e) (w 0x1bc1bd81d301a6 0x240404089d8812b 0xaac15485a319a6 0xdec06982a3059a)) (q (w 0x6643cc876a8103 0x1a740e2864d0c8e 0x20cc3ac832b04be 0x1b8441c883f150a) (w 0x181c131817709ee 0x247c0dc89f31356 0x29fc480888111ba 0x1c6c38f87450cd6)))) (q (q (q (w 0x1b7404a808113ee 0x1ec05882850d96 0xaa40d58a830b46 0x34c15182cd0556) (w 0x2614037837b03a6 0x1bc0e980d31506 0x24c4152406f8d96 0x232c16583650103)) (q (w 0x34426b409586ce 0x554129800a8163 0x34414412188f6 0x11ec12981998012) (w 0x1bc4fc41c382aa 0xc1a037c6cb0d92 0x4840e141d386be 0xa3c50f82fa8243))) (q (q (w 0x85e1bd87de8387 0x86e27b84f311ed 0x97e05885a10011 0x236a163c63d1479) (w 0x24044ec89850a82 0x14242bc8a9b139a 0x135c0748a690a22 0x26f467a83dd09a6)) (q (w 0x2d6a189c6cd0d96 0x97a195c379036a 0x1d821a1c00907be 0x3743e0802b0efe) (w 0x1fdc53787791006 0x2732015c0ad1826 0xac29f85411106 0x1fb44fb8d4513e6)))))) (q (q (q (q (q (w 0xb4c27b898502c2 0x1b3c64688971202 0x168c09c8093037e 0x1b3436589bd19ea) (w 0x134428489d906f6 0x33d419583430b46 0xae36686cb137a 0x27343ad8bfd13b1)) (q (w 0x135453487b50a12 0xf7c27b80ad051e 0x2c48083110b42 0xdcc1bc82d912de) (w 0x85c15482a5130a 0xac3f281b31502 0x1b2c4de8cf50626 0x2a64480402b8d9a))) (q (q (w 0xd441b982d912de 0x2a0415482a5130a 0xf8407440938366 0x15044e64313801a) (w 0x13442bc859911b6 0x261416c89010a42 0xde40da8a9b054e 0x276404987e50626)) (q (w 0x26f42558cf50dba 0x27c2049c6cd0d96 0x1c7c4f9868b058e 0x24044fb80ad18e6) (w 0x2a6c2868cd3130a 0x163c18984d106f2 0x1b3436589bd19ea 0x12d41df89e48627)))) (q (q (q (w 0x2b414787b50eb6 0xb644b789010622 0xaa4152898506e6 0xc4c3f281b31502) (w 0x26642798cf50126 0x1b82049c6cb0056 0x20e4189c9e50bfe 0x27dc193828f0f5e)) (q (w 0x14844c280ad19a6 0xa8c64682d31202 0x24c1bd85a309a2 0x26f42558cf50dba) (w 0xac4cc84f30d9a 0x170c38b40938d96 0x25bc64489cd0a66 0x24046758b5f13ee))) (q (q (w 0xf8c046850d08f2 0x442c780b109a2 0xe3411b8aee8687 0x309468982f9184e) (w 0x1ec43af875d0776 0x212442a89850fe2 0x2cf41a88369109e 0x14844b78c8d063a)) (q (w 0x168423c84d116be 0x12ac36e83e308ba 0xd0c4ec85510022 0xac4cc84f30126) (w 0x1b2c67a86cd137a 0x2c42d1825e846f 0x1ebc3c781c284bf 0xc4430286e11072))))) (q (q (q (q (w 0x1c7c4c289f306a2 0x2d7c5ac8a4712de 0x8dc2d0847913ee 0x44195825f07c6) (w 0xac4cc84f30126 0x1b3436589bd19ea 0x276454a88d08057 0x26f41b98cd31a8a)) (q (w 0x2d644c284f70d9a 0x24c2049c6cb19ea 0x1c941bc85cf08de 0x27640ab8cd319d6) (w 0x12cc46880dd0a7e 0xa3c3da875b0f12 0x2614049896f0622 0x34c0608cf516b2))) (q (q (w 0x33448080ad09ee 0x24e36586cd137a 0xe4169826f03c1 0x1de446880df130a) (w 0x12cc53a87f7030a 0x238c4e681b50a82 0x163c2d0859913b2 0x182c45540dd815a)) (q (w 0x17944f8871f03ca 0x37c3708b570072 0x6143bc8839109e 0x29d43fb8a6f0fe2) (w 0x13dc36585510966 0x17544f24039815a 0x1d6c41c84b50dc2 0xa3c44887b50f5e)))) (q (q (q (w 0x2b45958985064e 0x34c06e809313ee 0x33448084f70182 0x33d436689bd0056) (w 0xe44f940df8d96 0x26141b482d3063e 0x27dc06f89d90fda 0x240427b80dd0126)) (q (w 0x30406680d301a2 0x1b2c36689bd0056 0xda4646402b99ea 0x1b344de89851202) (w 0xb0415d8cf50d96 0x1bc365893d0056 0xe62c98cea8057 0x2fcc06ec1b5054d))) (q (q (w 0x37e0668c0f05b2 0x55e1bc837b0019 0x28ca0e1c18d0e8d 0x322c18d8a63190a) (w 0x203454287af0ca2 0x17fc1608b611072 0x6d41544237863a 0x55c2668bf3063f)) (q (w 0x34c455432b87c2 0xd0e1698ad31542 0xc9c64281c30519 0xcac38f8343130a) (w 0x19446458bd10ece 0x25bc4068a850f5e 0x17fc5b082371072 0xb0436089e513ee))))))) (q (q (q (q (q (q (w 0x26640ab80df1202 0x24f467a83e107ba 0x220436689bd00de 0xac4d588dd115e) (w 0x1d120e1c3a70d96 0x133c069850103b2 0x8de26b871f0e36 0x273427e81611879)) (q (w 0x15e42c7859913b2 0x1b744fb8327046e 0x70c008806f127a 0xac4d580df1202) (w 0x1b2c67a86cd137a 0x1eac043432b8712 0xe54054876f0d32 0x1b8462885bb043a))) (q (q (w 0x201c3ae828f051a 0x214c42a87b11526 0x58427e82c1109e 0xeee36089aa8687) (w 0xac4d586c10655 0x9d4106432b8d96 0x341cd871f0d12 0x6d40698bb117e6)) (q (w 0x2446488aa1060e 0x1b044fb831d12de 0xb4c06f8013061e 0x191c4f244219656) (w 0x2a1429ac6fb09e7 0x26643028b611072 0x34c0ec850313e6 0x4426b871f099e)))) (q (q (q (w 0x37c48082c10386 0x26ac19589850842 0x26f4037893d0056 0x10863658cf50d9a) (w 0x2fcc2a1c1b50fe5 0x26f419589850842 0x1d443658cf50d9a 0xcae365802b1356)) (q (w 0x1b840c285e503c9 0x1f2c3d88a93051a 0x140c4ec80410c7e 0xaec48084d90a02) (w 0x303c267829d053e 0x2fcc07489850622 0xdcc1bc836912de 0x33d40e1832b06a2))) (q (q (w 0x1b344de806f127a 0x70e365802b1356 0x27dc3b78443144d 0x27cc0618a470f36) (w 0x237444086050bfe 0x140c2fc40c38d96 0x30e10a80c28577 0x2c0414686e105f2)) (q (w 0x2a4c542878f100e 0x1f243e787850f62 0xb040b0863f0f96 0xc4a195c4ff0622) (w 0x276401c89f70112 0x3443f281770656 0x133c2688a530182 0x23744578881037e))))) (q (q (q (q (w 0x1bc49e82c10386 0x26141b9896f06a2 0x266427f845d06d2 0xdec1bc88e30576) (w 0x26ac607890119ea 0x1b2c36689bd0056 0xbe40bc80c28113 0x201c146831b0dc2)) (q (w 0x1ec45498a850f1e 0x18fc3e587c90f9e 0x22428089d902c2 0xc4415d899909fe) (w 0xdec4b788e3130a 0xd441b9837906d2 0x240416081bf19ea 0x26f401589ab181e))) (q (q (w 0x1bc365893d0d9a 0x8742428aee8113 0x16041aa831b0b7a 0x118c3d888070eba) (w 0x214c42a834302c2 0x1ee44c287cd109e 0x2734398831d0a8a 0x291c5d9871d13ee)) (q (w 0x220436689bd0d0a 0x13fc16086cb11ba 0x19ac24340c388ba 0x8741aa871f15de) (w 0x58457c863f184e 0x1b2c30589f108ba 0x210c3ae883f1066 0x2d8441c87af0636)))) (q (q (q (w 0x26920bbc2c10c0a 0x26145ac89f7063a 0x2d8441c8a8502ee 0x6fc06189f30c0a) (w 0x26ac60789010582 0x24f436689bd0056 0x22430589f100de 0x2792061c6cb19ea)) (q (w 0x20fc419869b0c76 0x27cc302848b16c2 0x25bc5af866b0d0a 0x303c48082c10186) (w 0x1b344de802b1356 0x182c4f8806f127a 0x1b2c4ec8cf50112 0x26943028b648187))) (q (q (w 0x1cbc4c28ccf13e6 0x1c745af87f3022e 0x1f9423c81b31766 0x334c06884cf13ee) (w 0x27c40618a7f0a02 0xb040e18cf50c16 0xac4d58c0f1202 0x1b2c49e86cd137a)) (q (w 0x8da061c08900de 0x2c40448cf50dba 0x1b344de802b1356 0x6d43f986c10d96) (w 0x33d406183e311c6 0xac4d583e90386 0x34c65740b18d96 0x26f41f480b100fa)))))) (q (q (q (q (q (w 0x2c60e186cd0d96 0x213c3d88a730519 0x1a1c4f889f3134a 0x1c7c19386cb0d16) (w 0x1fcc4c286c113ee 0x34447186a10fca 0x140c15d84d101a6 0xb0404480b11332)) (q (w 0x24f467a8c0f1202 0xac4d589bd00de 0x2260e186cd0d96 0xc9c2a283430df9) (w 0x1fcc48089850ea2 0x27341bc81b5191a 0x16842cc89d911c6 0x2242bc858f0b46))) (q (q (w 0x26f444088dd1356 0x1b340df802b127a 0xae67a806f0d96 0x2734044c5410775) (w 0x26f42c789d90b32 0x2c667a86cb0d9a 0x247c058868f13c9 0x27644c285790056)) (q (w 0x1b344de8cf50b1e 0x17d437040b18d96 0x45e34387be8187 0x16d408d813b17d9) (w 0x201c0c785270b6e 0x20e442087af0f22 0x5de30382bf0dc2 0x333c0bcc87913c9)))) (q (q (q (w 0x1ebc3c8852701ea 0x70e2cc89cd0af2 0xc1411bc2490551 0xb06187831112de) (w 0x149430f84650cf9 0x1eb464e8b690f16 0xe540bc813d0b66 0x70c3e4882f071a)) (q (w 0x22bc44086c902ee 0x27342bc82bf11ba 0x276430382350b32 0x45c4f982630b1e) (w 0x334160802b123e 0xde44c280b11202 0x26f42d085a311c6 0x1bc49e8cf50d9a))) (q (q (w 0x163c4ec80890d96 0x1b344de8599139a 0xa9a044c6cb19ea 0x2792058c0cd05aa) (w 0x1b8441c880d169e 0x22ac058890109fa 0x1c9c451871913e2 0x45c4f986070112)) (q (w 0x24f4015891f057e 0xde42c789d900de 0x26f42d085a311c6 0x22667a86cb0d9a) (w 0xc3c4b780f5153d 0x1e4437e8b3d0a4e 0x9cc35b4177950a 0x26144f986870e62))))) (q (q (q (q (w 0x58423f85e50c0e 0x13f42db85b50dc2 0xb0616a8c068387 0x1ddc57784150e9d) (w 0xc4e46e88af1102 0xc4c20c8413186d 0x23744578881184e 0x25bc11b830c8627)) (q (w 0x4740c380f50626 0xa342938525012e 0x1ec43c5818f051e 0xc9c570884f1092) (w 0x240406682c1130a 0x1f2440188390386 0x2244fb854502ee 0x238c4e6823506f2))) (q (q (w 0x168c2d0859913b2 0x26f467a85790b1e 0xac48f82bf0d9a 0x22603786cb127a) (w 0x61e26c84fd189d 0x30dc3b3878d01fd 0x2d644c28ccf031e 0x10fc07a813b0752)) (q (w 0x27dc2db85b5023a 0x30cc25885270a4a 0x1e440bb88070966 0x20e44208a6f0f5e) (w 0x303c4d585f50dc2 0x2374457888119ea 0x24f4015891f057e 0x26f4044818700de)))) (q (q (q (w 0x261207fc6cb0d9a 0x27dc2db8b5902c2 0x20e44208177100e 0x291c1bd88e28277) (w 0x4ec06141779a8a 0xafc67a80ff1202 0x1bc49e802b123e 0x1b344de8089030e)) (q (w 0xaec34840ff8d96 0x195c259861d1356 0x20940e281930516 0xc945f6876f047a) (w 0x122c1ca83931332 0x327434e84890b5e 0x220436689bd0cd6 0x29bc13188dd115e))) (q (q (w 0x1d7441f87591066 0x20e43d7818f1086 0x1b2c4f986070dc2 0x2fec4b7413b857e) (w 0x4ec38f8b5f06a2 0x181c37088430eba 0x247c15f817713e6 0x61c037893d0056)) (q (w 0x2d644c286cd137a 0x1b2c0448cf513ee 0x16bc19283948277 0x1d740c78c9d17da) (w 0x20fc42187af1066 0x181c13186e11072 0x351438f89f30cd6 0x261409d823506f2)))))))) (q (q (q (q (q (q (q (w 0x22bc44089f716b2 0x24f4015891f057e 0x1b344de818700de 0x4ee3658cf50112) (w 0x2b844278a930185 0x24f4015891f057e 0x1b344de818700de 0x8de36580890387)) (q (w 0x2aec39884f313e5 0x8dc4c28a851782 0x22407f85810276 0x30a07fc6cb19ea) (w 0x26f40c380ff1072 0xac48f82bf0d9a 0x22403786cb127a 0x1ec463089aa8187))) (q (q (w 0x1c5c1bd8a5281ff 0x33428684d51742 0x5e63d88178846f 0x8f61938ae1109e) (w 0x26f467a8b2b130a 0x24f4015891f0d9a 0x30c4ec806f0d96 0x1b0407f428b8d96)) (q (w 0xc444f985550f96 0x26144b781771202 0xd441b98379046e 0x27dc669872516b2) (w 0x1b344de8cf50516 0x24f4015891f057e 0x30c4ec808900de 0x11d447140c38d96)))) (q (q (q (w 0x33ac5a483790a66 0x27da07fccd30ac2 0x2cac4c280ff047a 0xac48f86cd137a) (w 0x2734044806f127a 0x3fe67a86cb0186 0x22407f81c313b1 0x43c47141c38d96)) (q (w 0x27c41838bd70c16 0x1bf45ab896f061e 0x1b8441c8a85167a 0x2aec39889f30c0e) (w 0xafc0e1898506d2 0x1bc49e802b123e 0x26f40c380c3139a 0x22407f89d90d9a))) (q (q (w 0x26aa0e1c6cb19ea 0x135c29980930ace 0x43c471847908ea 0xc444b78b5f17ae) (w 0x247c15f830f199e 0x2734037893d0056 0x261436689bd0186 0x33d40e189f716b2)) (q (w 0x2662049c6cb0112 0x303409d851109f2 0xe341ca8901027a 0x210c403875d0446) (w 0x181c13186e11082 0x24f4015891f057e 0x1b344de818700de 0x2d644c280ff13b2))))) (q (q (q (q (w 0x22467a81c313ee 0x5da049c0930d96 0x27cc061cd4506f2 0x1b2c0e189f70126) (w 0x230a049c08919ea 0x1d8c4f2819315aa 0xc94360874d1356 0x16c424583951332)) (q (w 0x1d740c78c9d0882 0x20fc42187af1066 0x19ac0c386e11072 0x26f4669871f13b2) (w 0xafc46e88810d9a 0x181c049806f127a 0x247c06189f304c6 0x33d45ac89850056))) (q (q (w 0xeea07fc6cb0112 0x2a4c14786e1095a 0xc445fd87cb0f62 0x3fc1a8837312de) (w 0x261406189f30c0e 0x247c15f8cf516b2 0x1bc365893d0056 0x2792061c0930112)) (q (w 0x3fe1b9896f1126 0xc9c0158179123d 0x1b2c49e80c313ee 0x36c179413b80de) (w 0x16b406981630546 0x1e4c345874511c6 0x182c3a6871f0e36 0x4f408f89f1088a)))) (q (q (q (w 0xe544d28a270c9e 0x4ec3e5884f071a 0x1b741c4832704c6 0x237444086cd137a) (w 0x3fc34b80930112 0x247c15f80c313ee 0x33d4037893d0056 0x18b44f840db8d96)) (q (w 0x1bdc4b786211922 0x19ac29a830f063a 0x2ecc542881d0822 0x1b844e688390a66) (w 0x2cac4ec81870a8a 0x181c07f80db130a 0xafc36689bd19ea 0x1bc49e802b123e))) (q (q (w 0x27dc049853f0112 0x273206dc6cb0186 0x238c4ec8545145e 0x1c5c1bc837b0e5e) (w 0x3fe29f867f0e3e 0x1c408fcc7505f5 0xdcc4b7813b863a 0x2144513413d86a2)) (q (w 0x1cc431089851042 0x4f438f871b0cd6 0x14cc29b841101ea 0xdec06881d8827b) (w 0x1cbc6398a7f0e2e 0x15142a589d91356 0xa340e086e082c7 0x1ec454987c909b2)))))) (q (q (q (q (q (w 0x11c43de878f099e 0x25bc4c288e305f6 0xdcc1bc836906f6 0xac48f82bf06a2) (w 0x27c409e86f70a66 0x3d4037893d01fe 0x27cc0b189cd0a6e 0x26f406189f701b6)) (q (w 0x14fc3658cf50d9a 0xa8a07fc0890126 0x26ac0698c0f05e6 0x1a14398855111c6) (w 0x1c7c38d89d90d0e 0x1bc36e80ff18e6 0x1b344de802b19ea 0x30c4fb80930112))) (q (q (w 0xae36580db13e6 0x832037c54b15c1 0x53c1868bc5044a 0x2d3c31d8c968113) (w 0xdec2ca871e8127 0x36e2d088628187 0x36a07fc72f0e2d 0xac66840db8b46)) (q (w 0x4f62c787168057 0xd6a0b1c7c506b9 0xf20bbc06d0f8a 0x2ae201ec15f02c2) (w 0x1a0c4984179893e 0x2dcc29d41878d02 0xd941d1418f90e6 0x113c22a85d28383)))) (q (q (q (w 0x66600581988387 0xd32112c5910b1a 0xc3211ec06100c6 0x18ba145c1510296) (w 0x1b041e942c188b2 0x77c0ee82328627 0x1940b780ef05de 0xc0c08485cb01b2)) (q (w 0x133c36284c70802 0xd241e788730a2a 0x14cc211847108d2 0x1f4009800f0e8a) (w 0x7762ce836306e6 0xac4af86db1385 0xcae0158a0883bf 0x167429984750e2d))) (q (q (w 0xbfc43941dd83ba 0x108c18941dd83ba 0x1b5c4ac43138a66 0x2c321a1c86f12a2) (w 0x268c4e089bf0aa2 0x13c447d435b9372 0x23f21c9c9b91346 0x269a1cac4db09c2)) (q (w 0xe4c1ca88f909ce 0xe561a485328727 0xc4c0ee86bd0b3a 0x27020eec0130b3a) (w 0x2e5a189ca070da6 0x275a1d4c1830366 0x67c36343bb8aa2 0x77a1d4c6170752))))) (q (q (q (q (w 0xea4385874306be 0x165c2c3830305fe 0x7741a485330a76 0x8cc0ea81828753) (w 0xf2c0328617033a 0xbfc08483030c2a 0x277a1d4c3a910e6 0x11f2209c9c30b06)) (q (w 0x27ca20aca0f091a 0x1b5c1c044198da2 0x278c11c89b48843 0xd6e210835a8473) (w 0x2834220c6d113ed 0x8e611c89c6888b 0x3c41c9835b0889 0xa7c14d8cad0d76))) (q (q (w 0x1fc0c181bb06be 0x6ec35f81a88377 0x165c507853b0606 0x1b441c041bb8b0e) (w 0x184c0dd84148537 0x113c1ff840107e2 0xd241e8806100c6 0x77400983b307a6)) (q (w 0x1b5c4fc41bb8752 0x271436b89f683bb 0xe060ee89c686b7 0xe4e4fb86d912c1) (w 0x27e44568c691729 0xa6c4f189a11402 0x6ea189c35b0626 0x282a0ddc3a90d7a)))) (q (q (q (w 0x105614d83a98056 0xd2429985970b3a 0x121430683d0890b 0x77a242c1bb0026) (w 0xf3c1ff84cf06e6 0x1674516842308e2 0x1b444fa44878026 0xf3c15d8414895b)) (q (w 0x121c29984230026 0x165c20a4485890a 0x12162428487098f 0x1086210829b138d) (w 0x22a449f81931241 0x1b444f244878bba 0x13ce2cb842089cf 0x112451684f98a66))) (q (q (w 0x4c242860d079e 0x13cc29c41bb8376 0x14d62ce8538890b 0x12121ddc3bb1351) (w 0xd2403081130a6a 0x1f4009800f07a6 0xfc426744858376 0xda40e6453587fe)) (q (w 0xac46c89c28a8f 0x24f431f89008aab 0x160e4ec896f130a 0x3bc078812d0179) (w 0x16be00983ce825b 0x133c2d8c6bd0aa9 0x108c23885af07fe 0x108e242859d0a66))))))) (q (q (q (q (q (q (w 0xf3c030811310e5 0x1f40dd8013001e 0x270c27189de8377 0x44a15ac2b5133a) (w 0x133c2104127824e 0xffc1f884f3090b 0x2a0ddc4230376 0x14e2211c37b06f2)) (q (w 0xd0a271c155029a 0x161421045398b32 0x12b62568a0a8b5f 0x22ec45345b38056) (w 0x19b418b8ba68bab 0x28044c78a0704c6 0x28344f789f912f2 0x44c29d45dd9252))) (q (q (w 0xd242718061001e 0x18c22f7c01307a6 0x26122fac2530496 0x17fe4f989f115e6) (w 0x18164ff863b1409 0xdd4303c36f0ba9 0x14cc0aa800b0c17 0x17be2f781bb0692)) (q (w 0x187e1ba83770015 0x77a327c2030305 0x2dcc29985990d7a 0x17d40dd84230bde) (w 0xac36a895e8847 0x18144f646578752 0x108c2d946059132 0x19f61b285d48847)))) (q (q (q (w 0x98c4c145dd8bba 0x17bc35e84228d1b 0x17be36589f68847 0x25bc2c18aff155d) (w 0x1a3e36b89c48b07 0x6ec5a484230015 0xfc41d583d08377 0x1a6622786b48847)) (q (w 0x1a861fe844f07a9 0xf441ea80111119 0x22d459189e28d6f 0x26d44d08a0d13f2) (w 0x9c48046c993de 0x27944cc893d13b2 0x1b3e36889ab123e 0x226437d46df8d92))) (q (q (w 0x27fc6048a048dc3 0x18342d946e793da 0x94c35086b50e26 0x1bde03d86b7048a) (w 0x160a29cc3790a71 0x2b4406684410da2 0xd442d486bf09a6 0x16bc1bf807b00fe)) (q (w 0x17942d986130bba 0x1adc1ff80f50846 0x14ec299853900f6 0x26409344418692) (w 0x14e433e8440824f 0xd2429d85330dee 0x4a404583d28883 0x1c4c38586c3068a))))) (q (q (q (q (w 0x14cc2d9807b06d6 0x1aec1a4853b0882 0x23044f1408b8882 0x26845068a07068b) (w 0xf4a220c9ef136a 0x14e60068009111a 0x14ea2c1cadb1151 0xd24516867d8a72)) (q (w 0x1bde1a4853a8d6f 0x1adc37b84f90a71 0x22e045834909c6 0x13a227cc585172d) (w 0xab44c542b18562 0x22a158c2b112be 0x1b6c05b44e98c16 0x209c4988a690a73))) (q (q (w 0x138c2118373145a 0xac61f460b8692 0x131c37bc0090d6f 0x182c1a484e30a66) (w 0x1c2e65f8828898f 0x44437580331461 0xd241e886130a76 0x1d3e27689b88e87)) (q (w 0x1d0c3a8c4f30019 0x131c1ca834909c6 0x6ec30585d50c16 0x8ca045c4e90116) (w 0xd1c1194395834a 0x1ab43088731034a 0x171c16c8616898f 0xda42a385cb02de)))) (q (q (q (w 0x131c0ef814d024e 0x19436286bd0e2e 0x100404d8107099e 0xf3c03c820f07fe) (w 0xeb4234807f08e2 0x14cc5b9844908ea 0x1006045818f0376 0xff61fe844f0941)) (q (w 0x25ba263c8990275 0x3284274c9690dae 0x22642ec8a3f10a2 0x25fc36b89848b8f) (w 0x1ad41ad8ce10b8e 0xecc2f2824506d6 0x1b145578b368b8f 0x19042ec880b0ebe))) (q (q (w 0x2dec12388090fc6 0xff42e3800d0012 0x1c5438985890b32 0x3d40a684010b3a) (w 0xd441d985e5031e 0x27da200c08b0376 0x35a2e3c9ff0cee 0x2dcc29940d78136)) (q (w 0x1af439f460b80fe 0x1fc2d783fd0d6a 0xe0c305824504a6 0x1ab60458b490802) (w 0x1ce4ba80731285 0xf1c53380d100ed 0x1af430a474387e2 0x1d0e03f85a90e86)))))) (q (q (q (q (q (w 0x16143acc6bd0829 0xdfc30586ad0e86 0x22c5a481bb0706 0xf8401b437f8802) (w 0x24c43a1c0d10d5b 0x1d86268875b899e 0x16cc3068c6b0a65 0x34004885e8ec7)) (q (w 0x10843b7c5970ed3 0x165c28286f68eef 0x1ddc210877986ca 0x2d240dd83650ec6) (w 0x1d8e1bf84010116 0xff435a87390cad 0xe1c03f8253048a 0xdfc2008b490ec6))) (q (q (w 0xe1c27c860a8eef 0x10045a487770ec6 0x131e263894289f3 0x280c4a1863b00e1) (w 0x27ac4ba89fd1412 0xffc28286148c17 0xd945a484210ec2 0xd943bc876e8ec7)) (q (w 0x1de6487892c8eef 0x1d8c5a487770eb1 0xdfc27c86bd0cae 0x1b0404581bb0802) (w 0xeb403c437f8116 0x165c35b440196e6 0x2da27cc6bd082a 0xdcc27c47598da6)))) (q (q (q (w 0x14e441344f986de 0x14cc1ba8a2d0b32 0x1cfc35a86148a73 0x2e5c2c283fd0d7a) (w 0x1fc1228077078e 0x13e429c83851a0a 0x100429986c11692 0xdfc0dd818f0222)) (q (w 0x1b54413408b8116 0xd8c5cb85970332 0x14cc045836106be 0xdfc0c781110802) (w 0xdf2045c1bb1692 0x1b444c2437f80fe 0x3ac14e80f287fb 0x13e618882fa81d7))) (q (q (w 0x271a29ccb751345 0x25d239fc9a109ba 0x131c4ba476385f6 0x13443a184ce898f) (w 0x1cfe39f89b48e87 0x135c267851308cd 0x27e45a189e28eef 0x28344da89a1140e)) (q (w 0x11cc5c6477f9402 0x100429947818012 0x94c31744019482 0x19f61a4867c8f13) (w 0x1e2433e8ae70a65 0x22a33ec34909c6 0x1b5c471478d8bea 0xdc534878f816e))))) (q (q (q (q (w 0x28bc00680091262 0x1e340dd808b1692 0x44c02f820a8f27 0x20a2105cc6b0a76) (w 0xf1c3b780790eb2 0x2d243c9820b07fe 0x1e340dd808b0cfa 0xe1c3b084148417)) (q (w 0x82c5738008870f 0x1e4c35e84bf070e 0x6ec045867d1692 0x2f74004420b8f1a) (w 0x94c50c8076870f 0x1adc3068694897f 0x11ec00683d100f2 0x14cc25f862f0e2a))) (q (q (w 0x6ec1a484e3171a 0xd0a25fc20b0116 0xffc26a84e386e6 0x290458b80370066) (w 0x19f60dd808b0416 0x19f438ac6d31051 0x31ac1ff84d510b6 0x29042998033006e)) (q (w 0x82c04581bb162e 0x209c36c88e28cfb 0x1e5e36888e28eb3 0x31ac317847b0242) (w 0x1e0442f41219692 0x1e6c38a885a8f37 0x6ec09083ff078e 0x19f43c687810116)))) (q (q (q (w 0x1e4c25f8b490416 0x4ac0a681128117 0x2a1437c86e68243 0x55c1a141bb901a) (w 0x14f40abc5990b3a 0x1214105c0110242 0x108c25483d507fe 0x121604584550692)) (q (w 0xd9448f85ff13c9 0x184c2ee85d50da2 0x1d442f285b30c1a 0xecc105848502aa) (w 0x11541ea84a90692 0x55c2d9420b8116 0x484105853d0d76 0x22c1a484a90022))) (q (q (w 0x282450e8a0282af 0x2dcc29e420b93d6 0x14f2242c07d029a 0x18140dd41218242) (w 0x22c26081568377 0x486008812082af 0x133a25fc02b0415 0x177622a83d50976)) (q (w 0x31642ee83ff099d 0xf3a2eec08b08aa 0x3449883d314ce 0x55429585970f12) (w 0x22c22a8c590bba 0x1e844c145dd82ae 0x48425445ff92da 0x28743f141218692))))))))) (q (q (q (q (q (q (q (q (w 0x19f61238009002a 0x1c5618e8317125d 0x1d464e286cd1411 0x1e3659e8c7505f1) (w 0x48604584c10241 0x1e4e0ff8bbd0015 0x12a40098ae70019 0x1eb630685548f37)) (q (w 0x55429f859d0cf9 0xf3c3d684210ace 0x177422a83b30bca 0x5543cd8cc10f26) (w 0x22c090852b0f12 0x11ec00645dd82ae 0x1e242ee8a190cfb 0x55c09081550a56))) (q (q (w 0x1ccc59a41218116 0x13dc26f88fa82af 0x17760c1807689bf 0x26d23c4c2530e2d) (w 0x2d0c4e04793975e 0x264c4dc89bf137a 0x1eb62b180648f37 0x1ed64ba8b3d1285)) (q (w 0xf323c6c7150f19 0x11ec34a43cd8976 0x24c23dcc52b0c5e 0x10c434a47bd82a2) (w 0x133a3dfc6310c6a 0x1a2441a47c18b32 0x1f040ef47c58b3a 0x115462c87cf86e6)))) (q (q (q (w 0x1f7e0458121079a 0x16643e08a530e2d 0x1f96005876e8fc3 0x1fde1b884cf0b2e) (w 0xe140a8815509a9 0xdbc62c84150fee 0x4843ef83cd0cae 0x12121c2c08b08aa)) (q (w 0xd7c32b43cd82aa 0xe163ef8121070a 0x11f220ac611079d 0xddc006859d0d0a) (w 0xeac35085b306ea 0x12160908385075a 0x121232bc2010c69 0x32242c08b0982))) (q (q (w 0x16ca3efc3750b3a 0xe141d581210f9e 0x22c22a83d507fe 0x14f40aa867c870b) (w 0x18d42fa8a190606 0x159c25f467d875a 0xecc2f28485070a 0x34021c2c08b0a7e)) (q (w 0x18341e7448586de 0x115426083d2897f 0x1e5c0cc47cf8116 0x1fde1b8836f0f2f) (w 0x19411986bf0349 0x14f4095830305fe 0xdd41b187df0426 0x12142ea42ff8026))))) (q (q (q (q (w 0x12160328109026e 0x342c3c58708f9 0x17c35d85770c0e 0x184c17f848d090a) (w 0x11541ea86a10c1a 0xeb400983850116 0x1f3c33e83cd0756 0x22e04584c10242)) (q (w 0x4864f9867713f5 0x484338866f13e1 0x1bf457289708243 0x16642aa42ff8bfe) (w 0xf3c22a8533070b 0x1f042aa43cf98d6 0x17fe1ff83f1090b 0x157425443cf879e))) (q (q (w 0x181e00481128953 0x19be4bb83591319 0x277c48384f11361 0xf3e1e785b28cef) (w 0x2443388630551 0x1f3e0a781268cfb 0xa8401981b71261 0x30a403a47df8546)) (q (w 0x14cc3e7853a9013 0x43440480648f9f 0x81431848098206 0x209623a8b729017) (w 0x14ca414c585099d 0x35a418c71f104a 0x6d415082a905b2 0x20d650d807081af)))) (q (q (q (w 0x18c206bc0d70cf9 0x18520fdc68b03f6 0xb9c0b9467d8bfe 0x60a41cc7d301de) (w 0x202c03b483f833a 0x18bc12686349017 0x21062a889d88c6b 0x257a421c3850b65)) (q (w 0x1a3448e48678db6 0x21be0db82a88d1b 0x2592439c12917b1 0x7ec0324881864e) (w 0x7da441c009020e 0x7de17e82fb0476 0x137c4d184eb11f1 0x26c4270890689bf))) (q (q (w 0x1f6226fc4df1386 0x2dca17bc2f70ebe 0x13ae29b853b0b3a 0x18c445585dd0d29) (w 0xcc01a8a888bbb 0x81610285dc8fb3 0x34da135c26b0465 0x104c505488d8862)) (q (w 0x25bc1ac89848827 0x25ac2a8896686b3 0x26c019489392ee 0x22b62c285349133) (w 0x230e4318931054d 0x39615080e50551 0x24b246dc5850a65 0x2592440c7151102)))))) (q (q (q (q (q (w 0x1bf438a892d15c2 0x23ee5f38aba91bb 0x27da487c72b19c9 0x15444ee48419082) (w 0x21044d54921940a 0x264c3a789a2925b 0x98c5d3474f97fe 0x246c4c0889d062e)) (q (w 0x1a7244ec9e113ae 0x19b4406892f905e 0x26344ff86e704c6 0x248444e8551124e) (w 0x2602373c6051082 0x275c48d893911be 0x29b45fb489d93c2 0x249c4c689450326))) (q (q (w 0x248444e855113da 0x24fe3238aaa91bf 0x26bc48a897d1266 0x237c4d489b31356) (w 0x237e48788930d7e 0x27724a8c4db16d9 0x28744e0489d913a 0x213c3f88b931376)) (q (w 0x64c4a8496191ba 0x27b449389c5128a 0x26ba44ec89d12c2 0x22744d489b3143a) (w 0x259c4a88968913b 0x22744b6877912d6 0x237c44ec6bf0ef3 0xbac0b848df921e)))) (q (q (q (w 0x167c676839d0742 0x1afc38d8719047a 0x184c3e088df0e5a 0x18403183ff0c1a) (w 0x17941e983d10846 0x22c1e7890f0766 0x258636b896891bf 0x24f24b2ca1b0bb1)) (q (w 0x279448f898517ee 0xf3c35e88de92cf 0x237c35d83ce91bf 0x18d44468b4691bf) (w 0x2dcc03e812692d3 0x278a0c7c7cf031e 0x283450389b51056 0x22b421047cf93de))) (q (q (w 0x2872415c3d111be 0x27cc4f289ab1082 0x20ac3e784450da2 0xecc2f283d10c1a) (w 0x263a415c8df079e 0x22b64948947127e 0x20ae1e786bd1055 0x20aa46fc0cd0ba9)) (q (w 0x1a521e7c3cf0d76 0x2a415c62f0c6a 0x2104586464f8c9e 0x21064f989ab13e2) (w 0x193a211c4230909 0x2c1a242c00b036e 0x16ca327c8a91436 0x2c2c6a044238846))))) (q (q (q (q (w 0x211442d864709b6 0x21643f18015108e 0x98c0dd892e908b 0x260c4f383bb0cda) (w 0x27944f689e9123a 0x15444d641bb8c0a 0x26343368b9890b7 0x249c4fb8a0513fe)) (q (w 0x2034428882f0dc2 0x18140dd85d9147e 0x108e35f84229153 0x1b1421183ff07a1) (w 0x24be104830c8847 0x952490c921135d 0x2f2434841cf839e 0x24fe38d87190b3a))) (q (q (w 0x25b631e8b4d1349 0x336a4b8c1fd0305 0x424032497f971a 0x26b629985370892) (w 0xf3c2008c1d12fd 0x282432789ea92ff 0x17fc30d49af93fa 0x6c413882548bff)) (q (w 0x28b400586870406 0x19f42ff861118d6 0xf3c04584eb021e 0x28322ffc5b312fe) (w 0x19f64f78a010c9e 0x22c30b8b530b65 0x223c35b497f8bfe 0x290411685dd021e)))) (q (q (q (w 0x10541828201021e 0x1124218820112fe 0x22c299853719ba 0x1e0220ac5ff079e) (w 0x17762cf81111a06 0x24ba20ac8430829 0x1c2a2ffca0f0a62 0x18346358781971a)) (q (w 0x1c62447c415079e 0x105444787290cfe 0x25fe04583cf176a 0x2ed43c08531060d) (w 0x21124ddc08b079e 0x243c2cc85dd0d7a 0x10541d985e51376 0x25fc04583cf176a))) (q (q (w 0x14cc2248cc2908b 0xf3c04586bb108a 0x19fc4474845882a 0x31ac29d83010c66) (w 0x211420a83cf0c1a 0xd2635e83488603 0xf3c2ff8781082a 0x30ec2ec488f8116)) (q (w 0x5442387e30c8e 0xecc2f2888f0bba 0x17fc1808845061e 0x105435d808b079e) (w 0x10c4102870a8603 0x1c6a102c449097e 0x43c11682050dc6 0x2904299853719ba))))))) (q (q (q (q (q (q (w 0xf3c04588450602 0x30743c04205882a 0x80c279800a8603 0x30746298301060a) (w 0x1394476800a897f 0x314c25f859d0b32 0x26b225fcc1d171a 0x22c25f840110fe)) (q (w 0x1392200c205079e 0x30745c683010b32 0x27c432789e48603 0x12fe33e84450da2) (w 0x81418783b30bca 0x1ca45c444e58802 0xf4430981a889e7 0x1b8c49f86bd045a))) (q (q (w 0x13942ce800b09e6 0x1054211808b0602 0x10041028c1d18a6 0x139c4f74205879e) (w 0xf3e15085d48603 0x81620a86bb0409 0x105410283490a65 0x223431a800c840b)) (q (w 0x1a64032434998a6 0x1ad21e8c1f9049a 0xf42200c46d08f6 0x73c11943d18482) (w 0x6d412a41cf83f2 0x9ae0fc826a84ab 0x64c48a4415866a 0x210c29944239266)))) (q (q (q (w 0x16ba272c205075a 0x19f6272808b121e 0x265c4d484f511fd 0x1674279800c8d33) (w 0x1e0635e84e489e7 0xf3a14dc29b0d91 0x9cc37586b51156 0x1ce414d8597001a)) (q (w 0x314c27986a10116 0x8141d683490f02 0xa6e33e84e50c1a 0x1afc1e8834f0609) (w 0x10842cb800d0dc6 0x14ec084808b0536 0x8141d68c5309e6 0x18343c083d500c6))) (q (q (w 0xa6e27286bb09ca 0x1e041ea806118b5 0xa6c272860d0022 0x19214dc205075a) (w 0xf3e665826b84d6 0x12fc1e2830f04d5 0x9ae1d985e50c32 0xf4618282410739)) (q (w 0x9ae35f81a504d5 0x12340e7830f097d 0xf24032861904d2 0x73e1d985e5078e) (w 0x9a619982e107a1 0xb5c170c1b90541 0xc4a1e4c013172e 0x165c1e483138c26))))) (q (q (q (q (w 0xf261d985e5001a 0x9aa1e8c85b13b5 0x1b8c1ce426b8026 0xba413784bf061e) (w 0xecc2f283c904d6 0xa6c1a484e50116 0xeb429d810918a6 0xf3a135c67d040a)) (q (w 0x4c0d28619078a 0x1e6c36b8840834b 0x184c332874f06b6 0x3413486bd034a) (w 0x9ac2ce85990e5a 0xd24272808b0766 0x14ec0848c530536 0x69633e8205075a))) (q (q (w 0x4c5cb86eb05c1 0xeb4629800d0b2e 0x179400685970626 0x9a61d68c530766) (w 0xc1406a82490541 0x134c05e834f01e6 0x18c37486eb0d7e 0xc1205ec3d5008e)) (q (w 0x19445481f9061e 0x179405e80f3878a 0x32b41d580110766 0x234a05ec07f0b52) (w 0x73c05e85d505b6 0xd24272808b04d2 0x14ec0848c530536 0x69433e8205075a)))) (q (q (q (w 0x27840138908817b 0x267c4d9892713da 0x17940798618839f 0x35c1a140f38766) (w 0x166400686bd01e6 0x22c0d280bd0b3a 0x314c14d834909ca 0x8141d6853b0212)) (q (w 0x11ec34940bd8cfa 0x165c2cd800c81af 0x25bc18e893c81e7 0x12fc35f84450da2) (w 0x1af42d781a58f9e 0xd2427283b30bca 0x2f414d8205075a 0x9ae35e83d484d3))) (q (q (w 0x9be27588b100c2 0x1cb41d08ced0e31 0x24cc555897c85c3 0x224c3738967122a) (w 0x176440a87b70ef2 0xb8435f86050376 0x49413783c70c26 0x1664458870300be)) (q (w 0x9a448784eb0b3e 0x22c1d985e5017a 0xeb41a484e50022 0x251205ec29b040a) (w 0x14d421041bb839e 0x1aec05e8532839f 0x2f610283ad09ca 0x8162aa87c10b65)))))) (q (q (q (q (q (w 0x9aa134c33f1495 0x210c05e84550c1a 0x9be35e884284d7 0x184c17083071139) (w 0x17c098813707aa 0xecc2f2826f0aee 0x2f429684550a7e 0x22c421890f04d6)) (q (w 0xa6e42186bb0842 0x9bc05e845507a9 0x15dc09b830685c3 0xc4c13487f48627) (w 0x9a435d81a484d3 0xfc426989311056 0x166c13782e107fe 0xa6c2c285990b2e))) (q (q (w 0x22c1d985e504d6 0x2f4296852b08aa 0xcc26a41a59086 0x130405e4269806e) (w 0x2e842e187c084d7 0x27d436c895e84df 0xc9c4a1429b8056 0xc4e4d782e19316)) (q (w 0x239c2d9826f0aa9 0x115462c81a50116 0xf5219fc26b017a 0x9ac05e8455039e) (w 0x243c47341cf834a 0x694045833f039e 0x3164102433f84d6 0x2f422a83d507fe)))) (q (q (q (w 0x28dc0e740bd84d6 0x694045833f017a 0x34087853c8117 0x7e401b83e1017b) (w 0x69629e811103fa 0x8320e7c22d069d 0xce4183830b0496 0x25520fec53d0896)) (q (w 0x10b4006420580c6 0x10c4340862e84d7 0x344988cae8673 0xd263418812867f) (w 0xd221d6c08d09ad 0x157c3d643c98bea 0xfc60048c3e879f 0xc1a1ffca2500f1))) (q (q (w 0x2f0c4b840038006 0x327c00144bf866a 0x4dc22585768007 0xc1c29e8cc1079e) (w 0x13060888a41193e 0x139629f84110a65 0x14cc084842700c9 0xf741d844eb8a6e)) (q (w 0x4440fe8a4089e7 0x18c4128869483fb 0x283c10481830862 0x18bc23c882a8a57) (w 0x2a296c4330762 0x1c7229ac37106de 0x167458f45af8d0a 0xdd41bb86b68c33))))) (q (q (q (q (w 0x26442a889948ccb 0xdd400486648cfb 0x19f44cf466586ee 0x1a4e66085368cfb) (w 0x23c2350c817051d 0xbe215fc2bf0592 0x6041ec42c9863a 0x135c1fc84d08d6b)) (q (w 0x1ad40db87be87f3 0x31401946b587b2 0x1ade04a82a2818b 0x86c47c84ff1321) (w 0x3441ee80368437 0x2b942728a5689ff 0x31f2272c81d150a 0x157443d46d98326))) (q (q (w 0x1bae092816e8dcf 0x22a381c16d02f1 0x1d3e2f283b31676 0x337212ec25d0651) (w 0x225c3ef43298fea 0xb2c1ef83dd012a 0x1de60048c30812b 0x126c1e5856508b5)) (q (w 0x13ca3c0c65b0856 0x330466e44f38866 0x123c0ad85b88f37 0x81c004448f9442) (w 0x1304545830d0b36 0x1fac24745b98222 0x1eb6084853c891f 0x1ede2608b090011)))) (q (q (q (w 0x1efe4b787a11309 0x8ca3e7c433044d 0x10da0ffc19d03fe 0x286c645423380f2) (w 0x332c66146458c8a 0x15444b87d88fd7 0x34647481585a6 0x20ae0fc8304902f)) (q (w 0x2d04084824b060d 0x157c24c85c89083 0x225c02a870a8933 0x1e6e113879a9087) (w 0x301c2cb859b1195 0x101a422cc0d011e 0x44403c44078946 0x13f427b89a6908f))) (q (q (w 0x176c00e85d889ef 0x216e5378c1289fb 0x21ee64385530039 0x1eae67887bb0f55) (w 0xca3ddc0a70039 0x166438b487f818e 0x223e38a86fa911b 0x21861ba886100ed)) (q (w 0xeb244ec2e70745 0x31044c043ad87f2 0xf443208ca112fa 0xbfe17f88930776) (w 0x5440a683ad0a79 0xdec12343ad8b32 0x224e1bc8718848f 0x18643438509067d)))))))) (q (q (q (q (q (q (w 0x2e8444683ad0fc2 0xeb419f48a98b12 0x223430c8d310d0e 0x343e848b18b32) (w 0x1a1c3de48ed8c0e 0x22341fc86191a62 0xf461e889fe8f7b 0x1ef62cc87bd1161)) (q (w 0x1f8a458c3731a61 0x312a478c00b001a 0xfc248ac37319be 0x1e6465e493386f2) (w 0xfc435583388f33 0x65a49fc37b06f2 0x8540f881f30f32 0x31f417d82f90c7e))) (q (q (w 0x2154407875f0eba 0x2c1c1de884f1092 0x6fc49f89fd135e 0x303c30d899d120e) (w 0x22dc44485e50576 0x262c18b89eb11ca 0x1ef44ef89751412 0xde41f8845d06a2)) (q (w 0x15542cc8d3106f6 0x85601585b30536 0x249404b811d0049 0x1d7c30884b305f6) (w 0xf044ce880f0fe2 0x31bc42788490772 0x27f417f89af0c82 0x26c45ed85510eae)))) (q (q (q (w 0xdec1bc83f1042a 0x34c435586a506a2 0x155414d85990f7a 0x22242d985e513be) (w 0x27ac4fa88e5116e 0x25d4504898b062e 0x22a42aa40258056 0x962d980250e5e)) (q (w 0x155204bc7fb0671 0x94398811d8f7a 0x19fc38b40258b66 0x1c8c08e42158e46) (w 0x1e6a012c5b3004a 0x22c414d411d8862 0x16cc1c280250b66 0xbe6225853c804b))) (q (q (w 0xbfe0a181250c0d 0x1a961bb84c100e9 0x1322355c4590a65 0x157453e8515024e) (w 0x60c0ea81fe8f33 0x1b1403a8347033a 0x22c3cc858b021a 0x2c5c53e86290c5a)) (q (w 0x1f420cec55d0a66 0xfe43e0895307ba 0x7fe21582c083ab 0x27cc4f2892d118d) (w 0x14dc0a583f88583 0x294c60289308b17 0x18a612983ad07f2 0x91a316c4310341))))) (q (q (q (q (w 0x1c7a123c71b04a6 0x10c411345478a8e 0x1e6e1ef87c08f33 0x30123e0c4111165) (w 0x1a245ed47d188f2 0x22c62e18a969153 0x2aea463c73310ed 0x1ec348493f8e66)) (q (w 0x11d4348495580fa 0x25fe393871692e3 0x2656279803307f1 0xfe44ca80cf1261) (w 0x10b4089853c932b 0x1c7a4cfc07d0022 0x2d7406a49ad86f2 0x7561fc81d50a22))) (q (q (w 0x7521bfc07d06fd 0x1eac0cd41d58fa2 0x1c6a0cdc45f03e2 0x1c9429984750e22) (w 0x10da2b0cceb0ac2 0x19d45d347ab88ea 0x24cc38f49bb84b6 0x30e2a380c31267)) (q (w 0xc5c6508353023d 0x151e061829a823f 0x27161b5836d07e1 0x7fe0ff862d0a8d) (w 0x47c1f8836b1315 0x30c07a814d12be 0x1c7c0ff8a2f0a6e 0x282432389750b66)))) (q (q (q (w 0xac4f580251406 0x16cc382871683ff 0x24ca0ffc1ff0a8f 0x7fc517829b01c2) (w 0x4ea070c02b0b66 0x1d4c0cb835701ee 0x33c43f3879d00a2 0x1a6c459843f08be)) (q (w 0x20cc41081f3151e 0x25b44dd8261101e 0x2e9c4278851135e 0x22245048ca1062e) (w 0x27d433688e5116e 0x3de4f589fd0c76 0x65e34e881b1059 0x3844c5854701ed))) (q (q (w 0x280c4ba8617037e 0xac29185e5004a 0x151e361894283ff 0x22cc411877b09f2) (w 0x14dc29980f50822 0x27f431d89f503fe 0x262c07b8cb913d6 0x280c30b81bf01c2)) (q (w 0xac4ba85230bca 0x1eea0ffc5b3004a 0x1d4e259862d815e 0x22cc52c82190335) (w 0x21444078821151e 0x82c5ab843f109e 0x18ec34e869b1412 0x280c4fe866d13d6)))))) (q (q (q (w 0xdb40a1839a8337 0xb7c1878297024e 0x2a3c30589a5030a 0x207c410880f10a2) (w 0x14dc299841114ae 0x1a7412b819b0a7e 0x6fc29184e5105e 0x27f431d866d12ea)) (q (w 0x28241c489eb1406 0x7fc4bf89f50287 0x185c2d985e501c2 0x1552070c02b004a) (w 0x1b1c1668055132a 0xdec4f5880f0e9e 0x16cc345868907e2 0xdec38d8745033a))) (q (w 0x191c650884f0536 0x185c4ba8a031412 0x262c4f580250c2a 0x16cc345868907e2) (w 0xcdc02b01c2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14942159955973048942596),(1,999919526551707802),(2,1121528812863496361),(3,968378385838825631),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,106663500726277),(14,2048733840631423137338152290746374),(16,30528623955072463600427033),(17,11363649243757330849812),(18,136355616989403),(19,30528955996465790372356121),(20,145140366901257),(21,121),(22,2089209),(23,140204444491991),(24,106663500726409),(25,106663500767378),(26,106663836401810),(27,109414427410578),(28,1148557009174143183),(30,1967581918086851471303006681636868),(31,145140367032329),(32,13423018121),(34,11275534473),(35,13423149193),(36,12080996517),(40,15089778950057228369924),(41,130306960498860),(42,855785096552456355),(43,1715904447135522836),(44,30528623955072463600427028),(45,15385039451826013151252),(46,1891580569146892341),(50,13691617436),(54,14942214005766452543494),(55,14020088496006164389941),(56,1711436585125765173),(57,614074481177551579073395228692),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,7600887321316763680926),(65,106663500726289),(67,6491123774564741343056225133461536),(68,70730388551099426396192927),(69,129758010237125),(70,13624737991),(71,968374537346662553),(72,1148520721666203814),(73,34156213169750180115161129),(74,64987179291726390381420702),(75,1085496717511090332),(82,1393950400817067627923708945881330515504578564),(88,7932969250889076621465),(91,963883581633183830),(93,98966449619093),(94,67103463590368790980288686),(95,954862087519273109),(97,5172638445673232115006258583887992),(98,873798943896707223),(106,819742003801809042),(107,9372026984762365960366),(108,963870386419851410),(109,1148540514955804839),(110,7010591510958125162646),(111,631414407657539508310186991769),(112,9150657045379256377530),(114,855784545655660693),(116,9408807860376494784662),(117,65289041739672835490742408),(121,1004423127856865454),(123,41875712484198765940314053347172114472),(127,1148550412104376542),(139,1148557009375183023),(142,71939757236704607479652539),(143,4612172442925231693850),(144,131957099847791),(145,17047126068),(147,102265185853589),(150,534854176828936405283429826696),(157,4612172441275964235802),(158,1153061708313141463),(160,1927017100693637863179502787624964),(161,23295492576456269689465122581516332024997346082919),(171,77077323035183657678020761),(177,122106156644342787438133278),(183,864779649745649816),(184,1008894837821505688),(185,1008911880453079196),(186,4543794602070552273357612181078166),(187,2555776748051376639547262783062022),(188,77380144799411770624311449),(189,1860009738398629923),(191,98967523492005),(195,1085498917607686295),(196,14020088505352482988085),(199,8634067138823836876949),(200,70125667485961969869537416),(203,13392845164751415476272),(204,1144027566728003710),(205,623996741871666940975146074298),(208,9298240007917838893258),(209,7121289991998452179101),(210,549711574064342531236320092331),(211,98967590576290),(212,98967590600869),(220,95668787273890),(221,623989487468050383928588173436),(222,100067236438178),(224,77378373727311667630825632),(225,9445746394416463519904),(228,70125667494973017951903880),(230,631425591512845717163984273600),(231,9298023808193998921884),(233,869298094726373530),(234,23295347602555503374949492751434109912611237904540),(235,1049443179064270998),(236,9408924976504311570578),(237,65289669010055928265121957),(238,17046683735),(239,16644751542),(250,1342104578082299938),(251,777516413555760094552778883098),(253,1148547663123570861),(254,579423041849062757504434585747),(258,1135030266232471725),(265,1080969475564880040),(266,1148557009375551710),(267,1148536114761744543),(269,954873082366861401),(270,11806208971939237896224),(273,96717644530287597978984473),(274,9371959421970586910846),(275,130857655943341),(281,8633995072433504403602),(283,77380661308245835431469209),(284,841876001768709347782824009796),(286,1135019818724311220),(291,633902378433350628878411292796),(298,71938096854073946102120617),(302,96718677547956825762406441),(303,9408807860375689478291),(306,1148550411030372527),(307,13134568225872584024105),(308,8191327264457073377426),(309,986399931912011934),(311,77077323030681707787894974),(318,864788446912544936),(319,1080961229026328744),(320,594281343638898662748470952072),(321,633897843965326329546490314912),(325,102815747006615),(333,2031798),(344,9150449851756030926901),(345,96718677692073663307112473),(346,1117015867253129305),(349,999917329072120009),(351,810731503931039785),(352,114857251103389991310434406),(354,1878069771338784859),(355,37783101309038718083309588),(356,11585118262331840045098),(368,9150449850652828827709),(379,12138236856667090534426),(380,999920628009640090),(383,927843789497966747),(384,2080868),(393,5111781309108951303347828935163972),(396,11363460092572981370921),(397,11363460092572981239833),(399,855784546259771542),(404,9335110969269954240684),(405,16913465468),(408,2793753),(412,1085497268340744399),(415,8191322755910046433438),(416,112163139592373),(417,1753270),(418,628941244452014117539952631881),(419,1135012671898730676),(420,1085496715564769455),(421,855784546662473897),(428,864793391560179775),(429,16913186940),(447,932350688801276086),(448,17047404670),(450,140204377366747),(451,71032583247640517277892755),(457,16912924796),(458,584364524697841972512619298978),(459,1157531219791372454),(468,17047683198),(470,9408888936716001861791),(477,1008922873152962653),(481,1459212463790161989),(484,1085497268340482223),(486,1053962722549948575),(487,123709890977964),(488,9298212978621948969053),(489,116561924366530),(490,116561924391109),(492,1062978715951358114),(497,113263121064130),(498,117661167575234),(499,117661570228418),(501,4787228079226556281432398798028962),(504,1117005968963780728),(506,999917328803635350),(508,1049460773398061206),(510,12885942336),(511,8080606259921722556562),(512,9445818463006825767088),(515,4868332967303595988703677077029000),(521,9372063005311704694879),(522,8707732500335073534116),(524,16107167856),(527,1121520017173307590),(528,2080982),(529,7822230227551531991077),(535,7637866384454172639403),(538,119860459299015),(544,76776087785529172307804286),(545,12986998773583127879712),(546,17047715964),(547,131956429430987),(550,1067481768373346498),(560,58492846981491014125376546817803092000),(561,309514329630070912962005499929),(563,100065961246871),(578,7600900832114974679198),(579,881484036773222751534190469188),(582,139654084813034),(583,35810715198224682062466819711858944584239661842438),(588,77379554490088964776108233),(592,1008921229322191048),(593,1080987069898670284),(594,1080987069898653896),(595,1080987069898670280),(596,1013431426891686082),(598,17047683192),(604,102762421323924269040869396),(607,7121298999197035692195),(608,9298158932676165722259),(611,5030631863653494694638757029068826),(623,1117010369560379481),(625,140202095403195),(626,126038708035550863757762661),(627,1040484),(628,14362820666),(629,8191345281054673428652),(633,8670956121172873871555),(635,1008922872884437017),(636,11584848046354197815322),(638,59152836570188007409114765756538683398),(639,7933005284633897877655),(661,628946084214071726511651848355),(662,76775645045663052552765635),(663,93091900048575592447320089),(666,927846539149631651),(668,14363033684),(673,1148524020133912745),(675,139104864895028),(676,12544195846072802320452),(679,12544240887017079742541),(682,2031830),(683,1116998264529788969),(688,77078356133926475451318491),(695,1067481769648562348),(696,631421359313030172756741046430),(705,309517352424397441532596756548),(707,71939388288306286689861830),(709,70428120337833205442355359),(727,9445881516150320914622),(728,1753301),(729,2081016),(732,76170997591842810142089363),(738,633898146602654643770208157857),(739,1135035757481656431),(746,2080950),(750,77077691974570931257827475),(751,1603340847951945733),(759,16912449657),(762,129758144225455),(764,999917878962151625),(767,71335294331400890976002211),(770,138554573144173),(771,7600896323567142273179),(773,940910601334190783687191593080),(780,1153061708514418895),(783,1148531167496462499),(788,5172606254698074703205356711436474),(790,250089580155203019694128889862),(794,129758144315567),(799,96717644530288698228908057),(801,13134563722822712729677),(802,4612167960768899620909),(807,4612167960768899743804),(808,13134644787616005333065),(809,14020088501504192290861),(810,2271899778577775211282198008299524),(811,1062978718233223341),(815,139104127639708),(816,2271830445472209030955562512285702),(817,138554573168874),(818,1148554258247311547),(823,9298023806541174374463),(827,9150593983434902667353),(830,9298167936027800084552),(838,864783495015989297),(839,138552827412583),(841,999919528095088794),(844,954873082366689369),(848,1616825255333371924),(850,631425590553520425547173478559),(853,1067475172176011466),(854,968387732694122642),(858,628946084214071726511383445671),(859,7600927854263769931926),(868,76776087758507574543581310),(871,67707668218725379429564543),(876,107599010113662765448470569),(879,5152356031837749663015063830986904),(880,1711499815500619836),(883,77380144799411771832705225),(885,864779649745641624),(891,136353267695774),(897,77380144799411770624581785),(901,139650997174418),(903,1153061707239186583),(904,1080995317913600191),(906,864790092890742843),(927,9371909876326364856409),(929,8191327264457945964706),(931,14351864145614343290884),(932,70124486750212318741995656),(933,14499438098204019703812),(934,14499483139698522718212),(936,138555109851260),(937,56494238572036460149923381202030559238),(938,37783101322573159686963280),(939,74961665957351759811387477),(940,113261912899742),(941,549710667369892238125945831575),(942,3547457),(943,3383611),(944,67103352950426298599358622),(945,94909827262544455701856282),(946,3252489),(947,14315015698961427202052),(948,7969961827023786885278),(949,14610163604140780027908),(950,14794640053176776130566),(951,67405695090315589963759774),(952,126940605530679197676290068),(953,14351918195407746891782),(954,1008926177526521949),(955,9187478466035421986971),(956,927837192025522216),(957,3547451),(958,1148554810352296158),(959,628949711139100022139682095230),(960,8892389109851255054537),(962,3449113),(964,1153061707239121071),(965,3383643),(966,475423381359569067556051787818),(967,117661570023582),(968,3416411),(969,17047388244),(970,3186987),(971,139651802579102),(972,1071985918628978861),(973,9408825884671951364297),(976,1711436584052072507),(977,3219755),(978,986406526565646483),(981,1076488967493869762),(982,999919527357014173),(983,3416373),(984,3449141),(985,117658147291287),(986,114857103286218826661691484),(987,5111716931693953180404876351537299),(988,628946084214071728712957255854),(990,9445881516151059210455),(991,14020390289410685190236),(992,13356357002219727183975),(994,9408897943914786971846),(995,873800593164091450),(998,4612100382032457539620),(999,1071985918628880557),(1000,77077839544019371282784442),(1001,64382716206256697879199880),(1004,58640023550306512717234322),(1006,3481929),(1007,62266837902639098355761298),(1008,77380661281220939132428446),(1009,106663500726372),(1010,67405695090315592111341726),(1013,8670956115125022998715),(1014,4612122914324849532953),(1015,1878051628054650948),(1016,3449173),(1017,1148524020133863590),(1018,139103053766828),(1019,1144027567869092023),(1020,927837191354384408),(1021,132507057873052),(1023,900826588974825544),(1027,3514721),(1028,589330793994154389098380648603),(1029,589330793994095836804391616658),(1030,3416421),(1031,3449189),(1032,2924885),(1033,1071985916682657967),(1034,7932973756138441334953),(1035,1008919577906888800),(1036,1153061708111528111),(1038,3416427),(1040,3481963),(1042,131407344656581),(1043,927841590474686518),(1044,1013430327178879174),(1045,855787295844196525),(1048,77077655076579184211435710),(1049,3481969),(1050,1607853793696243765),(1051,1116999371088609400),(1052,304928894237698004548296326711805285138568),(1053,65289927183393321821347976),(1054,65289410679062857581273236),(1055,779216205366214819),(1056,986391685037940893),(1057,76774722519283441365082281),(1058,66196658585715877078278297),(1059,8080606256072827879579),(1061,1053937981860438183),(1062,1153061708312879279),(1067,927847088032825408),(1068,954869784503271508),(1069,15385021457220860551193),(1070,32644797613770723356483625),(1071,972895730032459922),(1072,77077802709064273244840082),(1073,113261375971486),(1074,70124745022643199228035208),(1075,136351656640599),(1076,1153061708111790287),(1077,1058466322244468931),(1078,18776927656597554358921924727409786884),(1079,855784546259722390),(1080,999917878961954975),(1081,9445602264933326889115),(1082,579393721486849012216569176137),(1083,1153061707239137439),(1084,11363649248705603084329),(1085,28135032838297419336840375737444856562379145740294),(1087,968380583385440407),(1088,864793395117137981),(1089,5172598827662191161713734290989203),(1090,614056042845044514807037206569),(1091,1153061708111732943),(1093,1062978717293699247),(1094,1153061708313092311),(1095,14020390286112150356027),(1096,4612172440176251281428),(1097,1153061708312797359),(1098,14020336212679246708795),(1099,968378385838825619),(1100,106663500800151),(1101,136347026006057),(1102,77378373754329416634466457),(1103,65289853509026811628535944),(1104,586854611093760847591421329563),(1105,1153061708111470767),(1106,139650191573095),(1107,17047142526),(1108,1148547663123931343),(1109,131405465313438),(1110,42206883534524173761720504082718564411),(1112,9482639885313601364118),(1113,13355951675504417628234),(1114,1144042956669296749),(1116,12214853686),(1117,1491071),(1119,65289927250954462923260050),(1120,4612194980717128228937),(1121,7600914343464887763102),(1122,927840490963058740),(1123,1148541614937350303),(1124,75263602201309745218134152),(1125,113262516822174),(1126,594275903472638312380682125365),(1127,9298023808193998979221),(1128,693275741697948407379888644118),(1129,855785096552505513),(1130,77076917053675704140742808),(1131,981897980142665818),(1132,2031703),(1133,1013430877136019658),(1134,14020390289414376366172),(1135,139652406386839),(1136,30528513220560428238020649),(1137,113261375897702),(1139,9298167941526634266821),(1140,8560262141533687939208),(1142,4746633558828223189341617905713308),(1144,927837191354335332),(1149,633902377400125773724320497816),(1159,1148554809278423230),(1162,77380661380294631497326750),(1163,67706930258875042451210325),(1164,67707668182696581336637542),(1168,9298240000219713241181),(1174,1135030265627590749),(1175,1058450378587398298),(1176,113261375897751),(1179,1080973868778971237),(1181,114855037223830736052527196),(1183,1148541614937350327),(1188,12483739706),(1189,99136086627477145067790406),(1192,257522057127387095865510887460),(1193,102265051635863),(1194,131957436268703),(1197,574469468118818963062131335364),(1198,8191340768108593004690),(1200,117660227264570),(1202,1715930838636208196),(1203,11364059139500860555323),(1204,76775645045663052620062922),(1206,4612194985665601437738),(1208,1080995317913575598),(1215,1148557009174118593),(1231,8191340770857976283292),(1234,1711436585461702716),(1238,1148548761762848943),(1243,7084410014100092207255),(1250,9408956483562110443640),(1252,106389051208818866363474000),(1287,1062978718233223331),(1288,1117015867253227609),(1289,16644964457),(1290,1053963822665654466),(1291,972895730301067417),(1293,3121509),(1294,4612194982366664163396),(1296,14462598659850004201478),(1297,1582191371073917402547305542893572),(1300,14020088508101866037301),(1301,869299194237984922),(1302,1148538865957069002),(1303,1148547112361484495),(1304,828762948025729174),(1306,1062978719374139562),(1308,139650459820090),(1311,3481957),(1312,999920078253678739),(1313,1148548761293119647),(1314,1148557009375576286),(1315,1148557009375445199),(1316,3121521),(1318,1067474072664383642),(1319,106389051217826614904102937),(1320,1148554810352320734),(1321,131404995747998),(1322,3121515),(1323,13356005719799457685578),(1325,1071985917487964323),(1326,2711877),(1327,1121518367436087446),(1328,13134550210373489336356),(1329,11363757331797856657444),(1330,1121496924677259414),(1332,1148538315932745878),(1333,1607818056078630948),(1335,3416405),(1336,2292167331389503088785119655829574),(1338,29319845709401078253256729),(1339,16711581748),(1340,102266125508775),(1341,75264524646595421894131848),(1342,1013431976647631002),(1343,1148541614467752086),(1345,1148524020133961878),(1346,3416445),(1349,1058466323385409690),(1350,1139515171880214682),(1351,13134644792563942072356),(1355,1013430327178879126),(1356,29319587364915352709799961),(1357,869295345141883030),(1358,2531609),(1359,1148521271623344282),(1360,869297544769233046),(1361,3121493),(1362,3121461),(1363,169882935853116),(1364,37783101322573159686864956),(1365,32644797613773472336879657),(1366,2892117),(1368,32644797613788317623165001),(1369,828762948092846230),(1370,9445818463007429755055),(1371,968391031162069145),(1373,1153061707239137463),(1374,77380661380308926490812592),(1375,1153058407294771353),(1376,109962437927013),(1377,9372067505057135509588),(1378,693273021061307823869334331412),(1379,1144024264971460649),(1380,633900564638729786918658711745),(1381,1715930838636208164),(1382,13134644787066249257001),(1383,855786745148817573),(1384,2039860),(1387,32644834507272614469509145),(1388,57491281268285738268900803298793144324),(1390,32644797613788317690273865),(1391,11363577191111565156377),(1392,1711436584052072501),(1393,32644834507274265884696596),(1396,13134568226422340100169),(1398,4612194980716792586276),(1399,30830486434547406045691932),(1400,1121515618656936135),(1402,869299193969500329),(1403,122607896027295),(1405,34156213174253781890277449),(1406,12544182333623511719961),(1407,2629947),(1410,37783101282031965806698569),(1415,111225344855152483302449200),(1416,111225344864161882050404425),(1417,1607853793696514108),(1418,1535796199658586172),(1419,1058467972988494019),(1420,77380144848943669944123561),(1421,107599010140683813457141833),(1422,1121496923871953046),(1423,1153061708514443471),(1424,1153061708514468047),(1425,37782916823603376439337033),(1426,111225344864161882050142249),(1427,106389051217826615239647257),(1428,16644472884),(1429,1148541614467588279),(1431,208919893876828),(1432,7221300421399992418324907028815908),(1433,30528513220557679190515753),(1435,1474612),(1436,106389641527148872808964169),(1438,1711436584052023349),(1439,13134568226422339837993),(1442,37782510954696409776357408),(1445,13134644792564009181252),(1447,13134590746069744132137),(1448,13134590746619634556996),(1450,70730351788226115544768659),(1451,1711436585461702748),(1452,1148557008100139191),(1453,968378385771577491),(1455,1148548761762881719),(1457,338953474518264355608790372071172473266201),(1459,562164749229097569010686127702842412154884),(1460,111225344855152482161532969),(1461,1148520721598955670),(1463,631425591512845717163984273595),(1464,14362140772),(1465,128656686538949),(1467,999917328065355935),(1468,9408956492909703970936),(1470,1153061706769293471),(1471,12214657124),(1472,1153061707239055519),(1473,257522056942901639629588832297),(1474,12544240887017348177993),(1475,77380661380308926557708457),(1476,1153061708514156719),(1477,100066833260584),(1479,12215287860),(1480,869295895434485913),(1482,111225787599529900138831945),(1483,17047404726),(1486,37783101322573159686701104),(1487,72846562326919315621159088),(1488,1153061707440644286),(1489,9445818463007429746864),(1490,1058459725174702275),(1492,9445854480807251869865),(1493,14020088508102268952661),(1494,117661972095060),(1495,14228119636),(1496,123156108107928),(1497,1148548761561784510),(1498,1058450378654703779),(1499,9445854480257496055977),(1500,1067481766225600674),(1501,9445818460807802511536),(1503,140202632265839),(1504,1711436585126076507),(1505,855787295844130979),(1506,122608164495519),(1507,116560313409685),(1509,1058450378654703791),(1510,14020088508102268952667),(1512,11363757330148387692569),(1513,1711436584387518493),(1514,14056711752231344865312),(1515,1148539963388158127),(1519,65289410679062857581273238),(1520,9298082356639026282652),(1521,76170591772478738653487284),(1522,96717644530288698296016921),(1524,121508518387863),(1525,1116999372430917778),(1526,2292152470062705267505270049783812),(1527,37782879930115229020233801),(1528,8560293671679284551816),(1529,1148540514955976878),(1530,9150593986731625611357),(1531,11363649248705535975465),(1532,12544240884268300673101),(1534,12544222869320035377172),(1536,250093207744476256303917432905),(1537,77077212341207866380173498),(1539,968378385838825625),(1541,106390084249006641569701961),(1542,999917878961954969),(1543,999917329071923353),(1545,12544222869869589602329),(1546,106389641527148872808865817),(1547,13134536690777708634148),(1548,29319845709399428180508697),(1549,1116958683990401093),(1551,111225344864159682825822285),(1552,1711436585126027349),(1554,11363577187812761837597),(1556,1071986469458256035),(1557,75264192528649149941842056),(1559,27808540860932401333182484),(1561,12544200349672429494291),(1562,1121518367435841689),(1564,67103315993896003271114898),(1568,14020088504803331416149),(1569,13134545706772720853028),(1570,792319407653467451461401509913),(1571,1008921229322182856),(1573,77380661222659848177696918),(1574,855785096552505507),(1577,120960977551519),(1578,756671265435885608),(1579,12765583799854018551837),(1583,9408956492909435535480),(1585,14462751801482010001480),(1586,111225787599531549473243213),(1587,9777116656828877504516),(1590,96718234970215894479085593),(1591,309517352387503953385177653321),(1592,1896074823731028004),(1593,1148550411231879358),(1595,1116961435118608493),(1596,16710926420),(1597,1342130966160039973),(1598,13134644789265474297892),(1599,986391685037899923),(1600,70125667436420724566597785),(1601,15532721495754548740121),(1603,11363487116369768685587),(1608,1148521271623344298),(1609,633893310309008307953239031960),(1611,107900798860221651618373673),(1613,15532644956004581548073),(1615,104466155413658),(1616,1711436585125814331),(1617,72846340934460285912662152),(1618,12544222869319833788441),(1619,75264524574546076341141640),(1620,138554371817629),(1621,13134568226422339837997),(1624,93090424327065744601022489),(1625,16783227622449898147299546207893897220),(1626,631417430156646070257620312247),(1627,103915929772194),(1629,855786744746107034),(1632,121510733455532),(1633,8670956115124821655739),(1634,8322482276),(1635,4612181473217049231402),(1636,145655974592827369775372087065332959723524),(1637,112163139592379),(1641,1148557008301646014),(1642,1121518367436087494),(1643,1148557009375469775),(1644,136901614297225),(1645,136352462291090),(1646,8670969634721742938284),(1648,1753188),(1651,13577744987886713667688),(1652,999917328266371222),(1654,1080995314088116392),(1655,72241988691608263229661343),(1656,12175256455500821782597),(1657,1711436585125978189),(1659,1148550412104114359),(1661,9187564034978299257016),(1665,1148547110146531482),(1669,1058450378587496602),(1670,4543794606301792515899227894874248),(1671,636378258511961931172651204800),(1672,14020088499304699224117),(1674,1148521271623278762),(1675,111225344864159682557190192),(1676,911158025127196119508502192169),(1677,12544348970109601751060),(1678,1711436583985127484),(1682,3121473),(1687,1013430327111508121),(1690,1148547112294277310),(1698,1148557009375445182),(1701,1153061708312830135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2464782 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c44af83531531 0x159c069890713be 0x162c1fc80cb19a6 0xac4ba85b30c52) (w 0x155407080250c2a 0x1a241f8819b1286 0x262c07085b30d16 0x66e0cd86c30056)) (q (w 0x241c42d878311a1 0x15541fc80c1019a 0x14fc4ef86150eae 0x6fc07b85671362) (w 0x17940128a030c2e 0x7542aa419d8a46 0x255430a8943033a 0x15ac2d9856101c2))) (q (q (w 0x262c0cd80f70ada 0x280c4ba8617037e 0x148c2f2802b004a 0x6fc4c580f70d86) (w 0xac50189750c2e 0x940cd85230bca 0xe2c6128bec833b 0x8642a384f906ae)) (q (w 0x20bc2ed869d0d36 0x8d440787b10ef6 0x1a4440f8823103a 0x104423a89b11166) (w 0x14dc29986c101ea 0x27d445b8889033a 0x27f431d80e10cd6 0x3dc2b089df13d6)))) (q (q (q (w 0x25d430b81bf1316 0x66c29185e51406 0x3de01585b3004a 0xfe40cdc0d30535) (w 0x1a2c1f886150aaa 0x9407085b30d12 0x1c9c38d40e18056 0x16cc5ac829a833b)) (q (w 0x3dc070814301ee 0x942d985e50c2e 0x14f2070c02b13ea 0x22c407bc53317d2) (w 0x1f44388414391b6 0x75652383f0837f 0x6fe38b81bf0e35 0x1e3a0ffc6d7016d))) (q (q (w 0x1ef438d834306f6 0x1ca438b86870c32 0x23407b420b81c2 0x2a5c14bc4cf0433) (w 0xe2e21082df8a16 0x10fe10580e10c1a 0x121a2b0c50b0841 0x1b443644487877e)) (q (w 0x38421f820b0c1a 0x15b64b28c408ad7 0x26644fb8641077e 0x27944ec89f11356) (w 0x38430685e50ad6 0x86466a443f887e 0x183410cc42114be 0x82e21f820b01c2))))) (q (q (q (q (w 0x38214bc29709a1 0x30d44b1443f8d7e 0x254448582af138e 0xc740c980271666) (w 0x278c2a8843f128e 0x25e430789290bca 0x26844da83bf141a 0x1df436889ef0c1a)) (q (w 0x18341c580e10416 0x864070820b0efa 0x82c070877d0c1a 0xa5c28986ce855f) (w 0x183421f842105be 0x82c3be89f90c1e 0x1df410c82af01c2 0x82e070860d0416))) (q (q (w 0x2c8a10cc72d1575 0x26e44c989a30c8e 0x23c2157c6d71382 0xabc5b8456b8012) (w 0x162e1df89a0855f 0xcfa314c6d10efd 0x1c5c1d6888704a6 0xa5c377871b037e)) (q (w 0xa5c37781be875b 0x19b4500474f81c2 0x1e4203477b8242 0x1dc4764407806e) (w 0x242a3bfc07500f2 0x251c61a864715ae 0x281c4da89ef1252 0x179422286d10842)))) (q (q (q (w 0x175421f820b01c2 0x268458289c68f3b 0x1b4450389b513de 0x116433447bb8d1e) (w 0x25143378a988f7b 0x28344f08909131a 0x2832337c9771366 0x27ba3f3ca050ce2)) (q (w 0x11145038979115a 0xd144da481b8da2 0x19f449086d10776 0x1dda1a2c7bb0d1e) (w 0x19f629b8533011a 0x82c1a286e9052d 0xe2c070879d0c26 0xd16070879d0c26))) (q (q (w 0x1f32157c2af0d1d 0x25044c48193056e 0xe2e4b989231242 0x1dde36b88cd1269) (w 0xabe157868f0c26 0x228c443837b067d 0x1d3c14b86ef0e36 0xde462646ef81c2)) (q (w 0x1c3c49882690de2 0x34c26783df07ba 0x1bbc1fc850f01a2 0x193c4df46ef81c2) (w 0x2dc4c98689077e 0x2eb44b087150dae 0x1a3c1bd837916e2 0x2aac34486048d1f)))))) (q (q (q (q (q (w 0x249c4a2898d048e 0x184c3bb897713da 0x243c39587170d1e 0x179410c86ef055e) (w 0xd14070843f0416 0x382157c343048f 0x99c5c543ad875a 0x191c447884f101e)) (q (w 0x2dfc5c789490716 0x1c3c395872d0726 0x184c1fc850f099e 0xd1412382af075a) (w 0x91e21f820b01c2 0x91a157cc350ba9 0x4b2123c0e10d7a 0x247a1a2c9310012))) (q (q (w 0x30d4480438b967e 0x213c407838a875b 0xe2e4f9864700e2 0xe2c3098ae91331) (w 0x191c038884f101e 0x82c4f980e10bca 0x279412389f712de 0x26ac21f893d048e)) (q (w 0x82e07086bd048e 0x251c4d08b831251 0x24a4013890a848f 0xe2e4a380279342) (w 0x82a1fcc0d11461 0x2472070c0e10d76 0x114435c420b8bee 0x4dc09883a4887f)))) (q (q (q (w 0x10fe22c843e826f 0x4de21f81370aed 0x24043df8d251889 0x27e44ec898506b2) (w 0x27ba1acc96f13ee 0x1b3c4da89e3004e 0x1bcc09b850f04f6 0x10842ea8c3505ae)) (q (w 0x9e56886bf01c2 0x278c09bc7ed1215 0x1b444da898f087f 0x11142ea8c351232) (w 0x1afc56880270842 0x1bbe2f68c7c804f 0x278c4858c13128d 0x1fc448c86d1136a))) (q (q (w 0x30d435f88dd109e 0x1ce421084450baa 0x1aba013c53f004e 0x10c423a84690cce) (w 0x17c43983651262 0x135c069895300c2 0x14dc299867d011a 0x38439c86f30a1e)) (q (w 0x1752013c0270842 0x9e013846985ae 0x26d44c78137128d 0x11142ea86d1186a) (w 0x1bc621086bf004e 0x24f43f682af1201 0x1bc44fb89ab130a 0x9e01386bf0842))))) (q (q (q (q (w 0xabe4ec86d113c5 0x2a8c44a4027804e 0x251c48585511826 0x28e461a89b5140e) (w 0x11142ea86d10d7e 0xeb2378c0270842 0x24f421085d51826 0xb0442787f10d7e)) (q (w 0x1bc44fb89ab125a 0x14da013c2af004e 0x1eac030844b0226 0xb06004800d12ba) (w 0xaca013c02d004d 0xd0a159c8550eba 0x38439b86f30a16 0xdec16043ad804e))) (q (q (w 0x1df4528861906f2 0x1bc62108737121e 0x38439b86f30a16 0x17121d6c027075a) (w 0x32dc0d383a5045e 0x9ec0f381e902fa 0x10341d584a88b8b 0x5e42e480e7194e)) (q (w 0x9a0bcc737093e 0x5ba254c3430de2 0x17442e48131028a 0x134416f849f02f2) (w 0x1cdc07084a90a16 0xd0a0a2c3ad004e 0x51416b8ac905be 0x5160138737075a)))) (q (q (q (w 0x1bcc35f82db0eed 0x206a0bcc14501c2 0x1082168c2db05a2 0xd0c0bc83ad8e56) (w 0x259a0bcc0270a32 0x12a637986bf05b6 0x1ec436d8959075a 0x191c18b86fb109e)) (q (w 0x5e44f98985137a 0x9c28c814501c2 0x243c347871682f3 0xeb421086bf004e) (w 0x5140138343126e 0x259465043ad82f2 0x266432385fb077e 0x5e41d689f3130a))) (q (q (w 0x33842748539028a 0xd0c10c842082f3 0xbac379417982f2 0x175210cc73b0a3a) (w 0x384379802f05a2 0x5e4013850b028a 0x172c3758536875b 0x79c41f83f7079e)) (q (w 0x6dc122824b1036 0x9a43cb87df0d7e 0x30d416880d101a6 0x3841d6872b0baa) (w 0xf7c28584d1028a 0x5e4013841f07ba 0x12a401785d4836f 0x2b7c568402f8a16))))))) (q (q (q (q (q (q (w 0x1cac2ea8c351202 0x328442787b1005e 0x26ac4c28647062e 0x51407081b713e6) (w 0x9c16f8179004e 0x1cac387402f82f2 0x6de4b78a39028b 0x142c2688145083d)) (q (w 0x6dc0178300828b 0x51420f850b09a2 0x1bca017c02702f2 0x514017873b08d2) (w 0x9c07081790a16 0x11120bcc35b005f 0x9c0178179028a 0x147417686f2804f))) (q (q (w 0x251c21f8a0c805f 0x1b4448c4179931e 0x5e60bc89b4836f 0x2b416341b7836e) (w 0x1ae45d184a0858f 0xb7e31d8afa85a3 0x133a180c38b13dd 0xd6e28784d109fe)) (q (w 0xe2e2688af109ad 0x27cc4f882df1331 0x1aec01343ad93b2 0xfde3398a20804f) (w 0x14a21fc15b0b6d 0x10f467840538462 0x10be03f842e8953 0xac2112c58f0449)))) (q (q (q (w 0x16140a242b1850a 0x8de2c78236828b 0x2902274c5011051 0x165446344ff8bba) (w 0x177634588608a73 0x1d5a347c2cf1089 0xdcc65a45ad8b5a 0x16662cc8c028db7)) (q (w 0x2342375c5411391 0x13d401046f189e2 0x63e261818e8043 0x2282261c7391591) (w 0x1ec044462b8c56 0xf600c803c8113 0x101a38ac8a91105 0x145c41c44078062))) (q (q (w 0x1cb608887b68e57 0x68a2e2c73d0b89 0x1a5c3bd41a38676 0x2260aa80888677) (w 0x1dba01ec0850079 0x3c1fc40858b36 0x1d3e142878c87f3 0x300238ac10d0e29)) (q (w 0x10c395475789b6 0x1dbe3258caa8e57 0x13e23bbc0af0965 0x11bc38b44f986ae) (w 0x13f661984fc8ef7 0x24006800b0ffd 0xb7e33682de8efb 0x10823c6c6870e31))))) (q (q (q (q (w 0x147c67d479d805a 0xdac40c47b785d6 0x183424f8ab48f77 0x171400247bf8e6e) (w 0x1140e445c585d2 0x1ffe1748ba88f9b 0x155206ec2d901b9 0x90c0de48198f3a)) (q (w 0x27120dec1e903ca 0x207e398871b0c32 0x18645bc89c50f19 0x1d23c6c731103e) (w 0x83240fc4330412 0x1cb440f84370026 0x8142bb830b026a 0x14dc29e844b17c6))) (q (q (w 0x210209ac07b021e 0x2102185c173025e 0x19743fd8cdd17c6 0x1eb404b444b8792) (w 0x8143de40978862 0x1ef418186328e5b 0x1a24516853d040a 0x1eb62ce8d350862)) (q (w 0x177440fc4330c6d 0x2f22eec68b040e 0x167c35280bd8866 0x1a96087892f00f6) (w 0x17762ee81111a05 0x1a72411c3770d49 0x325c133425b84b6 0x167c1bb871a9053)))) (q (q (q (w 0x20e6084830c905b 0x2106245886d0d3d 0x83209bc1371419 0x2dac4134845993e) (w 0x345a430c8631262 0x1ee447348838be2 0x10cc4b4852d0c6a 0x19a43de8a4c8a5b)) (q (w 0x2c30f86a48f73 0x21d44cb461f8bba 0x27a44f289d713da 0x98c3368b9c8f7b) (w 0x24744f689e70be6 0x1bf243ac9e51306 0x4bc0b8488f80ae 0xf8a0b8c3a3073a))) (q (q (w 0x31c08884d31516 0x225635d8444818f 0xd601980350549 0x28c2450c8cb0549) (w 0xb7460385970a6a 0x16e2454cc35019a 0x1c2c1ad808506de 0x8b444548ad8a1e)) (q (w 0x18c40d484310d2a 0x22b4104852b141e 0x212116c8190a5a 0x144c61a8c0706de) (w 0x31e063870a810b 0x1334435845707a9 0x3cc5e3830b01da 0x1cb458b853b18a6)))))) (q (q (q (q (q (w 0x2aca185c4330a5a 0x17fc26743d5819a 0x10c4046869504a6 0x22b61048a0f0c62) (w 0xc2c06383d50ba9 0x1bd440c851305da 0x8c43dc40c7912a 0xc2e10385f518fe)) (q (w 0x133c269859b1262 0x16e40888a8b07c6 0x8c41a748b18e16 0x94c463c305069f) (w 0x3cc08482070c6e 0x14b43968b170a76 0xa92296c6f50866 0x3441b7837110c6))) (q (q (w 0x12465b8c7e8a77 0x1bb4374853b037a 0x22c42dc81111516 0x165c66e48cd8e16) (w 0x210c0d98535107e 0x22fa468c20905b6 0x19f42cb859b07c6 0x2064456872d11a2)) (q (w 0xdbc14048bf801e 0x1ba42ea88430366 0x14b446688bf0dda 0x1bd440c80c70082) (w 0x4dc4c740c7912a 0x1cb44458930826f 0x1344520813517c6 0x22140c1111516)))) (q (q (q (w 0x2a2c140859b0616 0x352140c5b90222 0xc2e26885f9026a 0x76a2ffc5f50bfd) (w 0x17fc334845308ae 0x2c0d8883f0306 0x82418585970b36 0xb6c296828110be)) (q (w 0x31c2878abf176e 0x225437a87411032 0x22542968818818f 0x133c046853283b7) (w 0x121411781a88617 0xc2c229c5970b36 0x22c4456872d0baa 0x225437a881903b6))) (q (q (w 0x14ec2ea45ff818e 0x16e40888a8b0dda 0x206444a85ff0dea 0x10c412986948a77) (w 0x1ad450786310542 0x18ac19f45b98412 0x14dc299810f0862 0x81433e46958e5a)) (q (w 0x1a5429585b90352 0x14d43ef45b99032 0x16e42cb859b0baa 0x14b429d870b0dda) (w 0x225437a88190bfe 0x18ac498452d818e 0x17e4299853701a6 0x8b4396845309a2))))) (q (q (q (q (w 0x1c2c2ea88190a1e 0x14b4287828103b6 0x31c44a86f51032 0x119c29e40c78d7e) (w 0x133c26883af03b7 0xa0654e86f0845b 0x2741838133017d 0x44445480d106de)) (q (w 0x4ce19d8092817f 0x234a19dc9291402 0x166c3f2445386de 0x218c58e452d8b2e) (w 0x14ee2cb859b0996 0x1ef431481210759 0x2eda1d6c7930882 0x24c493444185b6))) (q (q (w 0x27fc4a2898d140a 0x24c36889168127 0x251a049c12109ce 0x281c4948a010266) (w 0x24c4fc898f13de 0x1e4c1d684411152 0x1aec3a088190d7e 0x14da049c5d5018e)) (q (w 0x119c063c53d142a 0x26d418089e28267 0xfe409643018d9e 0x4b634780cd05ba) (w 0x78411785310f71 0x91412985f50c6e 0x33402082a10496 0x1e5c1d681b5054a)))) (q (q (q (w 0x166c2cb82db0882 0x1d0440c8093004e 0x4b4180424b8d76 0x92c02388190d7e) (w 0x92c35f8300808f 0x11e40c80470a26 0x4b426983fb0de5 0x4b628780cd05ba)) (q (w 0x1114096881b1231 0x1d0412580470d7e 0x175404988190d76 0x102c22784a2808f) (w 0x2340ed4093881a 0x23e2096c4cf09a2 0x23da125c4ed09f6 0x92e125899109e2))) (q (q (w 0x134411683df0265 0xf540424133899e 0x31bc47f408585b6 0x14ea116c8f71206) (w 0x27da129c2db08a6 0x240449e83018fda 0x1b444d589d9130a 0x25c09a833e87ab)) (q (w 0x114c129852c812f 0x444356425385b6 0x6cc29e83711196 0x2c7426b838b0546) (w 0x24021c5c25305b6 0x26ac4ec89850602 0x21435d8ad10da2 0x69c0de40859032)))))))) (q (q (q (q (q (q (q (w 0x25e2258096837b 0x25ec4c18bef130d 0x19041dd43019302 0xeee37e86fb07a2) (w 0x662042c0850ba9 0x25c1e483390b36 0x2c8c31c86c91032 0x26d44f789f91342)) (q (w 0x1aec0428a0d13c6 0x24c2042c6bf008e 0x114c2fc833981a6 0x143c16d82530716) (w 0x134409a89308717 0x17521e4c44b0bf2 0x21640c80850716 0xd21a4c36f0691))) (q (q (w 0x3cc00580090dda 0x165c2cd83490a5a 0x1afc35d8819012e 0x15443f6822c812f) (w 0x23e42118c8281e7 0x8b635f8ad118f2 0x99a079c24b01e5 0x246c4ed89d70c82)) (q (w 0x203c48c822d01e6 0x2b4419383bb109e 0x3ce35f86bb0376 0x3cc4be83011309) (w 0x206445481bb012e 0x1aec35f8085008e 0x17b432740978baa 0xd2429683c881e7)))) (q (q (q (w 0x12456781a88377 0x17e409a8535090a 0x1afc35d850f06b6 0x217c266886e826b) (w 0xc9c07941a98322 0x24a45068a0113de 0xecc1ea89f9131e 0x2fc0d483dd0816)) (q (w 0x6ec09a852d06de 0x143c04288a9008a 0x11c04b860d1032 0x175435d86bf15a2) (w 0x2160db866e808f 0x240449682c306b1 0x79a04bc985123e 0x230a05fc271036a))) (q (q (w 0x33404240f38706 0xb6c07981b5054a 0x11c013859b0b2e 0x21635d86bf1032) (w 0x33416e88a1180d 0x5e4368809681e7 0x166c2cb808501e6 0x1afc40c8047004e)) (q (w 0x1ae2023c5d50d76 0x123439c827b0c1e 0x115422c847d10d6 0x42435d857708a2) (w 0x10b41f0853d0a66 0x114c02a88630fb2 0xd7c44b82a104a6 0x11c16b8aa101a6))))) (q (q (q (q (w 0x1b4448040859032 0xf6209ac90b012f 0x10ac66e8459141e 0x2a0bcc7eb00c6) (w 0x143c1ad85f9189a 0xa840bc86de8353 0x301c55080d30352 0xd7c35d82d71032)) (q (w 0xeb2042c085008e 0xec41d183c50e72 0xc3466585311762 0x90c1248813060a) (w 0x133446188ab0fbe 0xa8460380850b2e 0xb5c55080d3112e 0x11c1af86bb1032))) (q (q (w 0x135a042c5d50d7e 0x5c2019c0370066 0x207a0bcc27306ca 0xa843ef824904a2) (w 0xeb42ea8365112e 0x165c02384690f2e 0x206404280270b36 0x218c04041a98d76)) (q (w 0xb5c07981790103 0x6a40bcc5d50e72 0x9c2cd8597008e 0x5c20d4c819010a) (w 0x90c02280930dc6 0xa8c15084cd036a 0x175428780f306ca 0x6a40bc84690f2e)))) (q (q (q (w 0x21401385970b36 0x2552023c819008e 0x1f452183770d4a 0x24e1b1871a810b) (w 0x27a2023c02d008d 0x2f20b8c60510ea 0x1d205ec07b00fa 0x2f408784c1125e)) (q (w 0x5e6156888e817b 0x195a0d4c8b912c5 0x10cc58b83cf00a6 0x6ee1e78cdc836f) (w 0xb6c58e88cb0545 0x7e427580768487 0x69a0fcca410406 0x82c4f2424b845e))) (q (q (w 0x171401780408417 0x265a129c7370c1e 0x73a105cac10416 0x2d42156c17f1072) (w 0x9ac2c343019022 0x249a1a4c49307b6 0x28144c689451052 0x2c921acc9f713da)) (q (w 0xd243cb43838be6 0x19425f84150e16 0x8643e640498092 0xd2639d85190ffe) (w 0x61e0c387fb0c65 0xeb6031855f19b9 0xd3c0e7852b0e15 0x13040848cc3036e)))))) (q (q (q (q (q (w 0xd620dbc3ad0006 0x73e3028a0d0b8e 0x281c4c7833b13dd 0x11c4202433b93f2) (w 0xd6616d8452869f 0xbe39b860f005d 0x90e1ac89310485 0x1221acc3ad0fd5)) (q (w 0x43c084848d0cc6 0xc2608359060a 0xf8442140499996 0x244a1acc2db0486) (w 0x82c0b884871936 0x1bfc427880f06b2 0x6dc1878605088a 0x14fc35f8ad1060a))) (q (q (w 0x142c18583cf034a 0x107c046853d021e 0x139a0b8c6bb0b0a 0x73c19d86f91596) (w 0x20fc30281850416 0xa7c3a182270306 0x1e4c0b887f714a6 0x134435f8ad10d76)) (q (w 0xc2c1e781a50a7e 0x23429e810f0a16 0x11c2108585083e 0x60e368899882e3) (w 0x213c40784e7090e 0x24a20dbc20b0dfa 0x26844c789ef11c2 0x8b402e41b7836e)))) (q (q (q (w 0xc3c22281b712fa 0xcfc121836f060a 0x1cdc0c385d1092e 0x1aec61a816f02e2) (w 0x14fc26886bf15a2 0xc2c1e781a50ac6 0x23429e810f0a16 0x11c2108585083e)) (q (w 0xab4182405d8baa 0x34c29a848502fe 0x1afc35d835b0716 0x43c0a8800282e3) (w 0x13440b885d48007 0x142c2c2805d0bf2 0x174202ec421008e 0x4b419f816d08d6))) (q (q (w 0x694182835f06c2 0x2342af83cf1996 0x161426880030616 0x24c41b08048825b) (w 0x4b42fc84c30932 0x1344001805d0e76 0x10842c2850b083e 0xe35f86bb008e)) (q (w 0xc3ce8585004d 0x5142714003808e 0xc2c48027121e 0x844f74003808e) (w 0x26844a389291216 0x2c0194027936a 0xbe45aa4047801a 0x1760308be08093))))) (q (q (q (q (w 0x12608880491481 0x146420687ff0089 0x266a096c2190e76 0x27a448289230042) (w 0x5c60738044828b 0x26820bfc8450619 0x61e50389ef0bf6 0x5fa0d2c7f517c5)) (q (w 0x6de087837700f6 0x14f4299812b133d 0x73e4b3896e8257 0xdfc1be88cb10c9) (w 0x8662fe8a1c8417 0x622113c66d1551 0x34018405780ae 0x1a2408e41898012))) (q (q (w 0x203c547411d8b3a 0x83e1078394845b 0x254a02bc32700ad 0x3dc21b80c700c2) (w 0xbe636680b6855b 0x282219dc02b13bd 0xcfe4fe89eb0c82 0x1d121acc4a10d65)) (q (w 0x83a1adc71706d6 0x2822107c00f068e 0x267450189eb15da 0x262c08f895e86c3) (w 0xe5608680c68717 0x3721d6c6bd0709 0x9b41ac40dd86f2 0x1a1c1ba871e84db)))) (q (q (q (w 0xe5e1cb8c9086b3 0x1c6a1ddc00b17d5 0x43c43043c98e62 0x2d7c64f86870d0a) (w 0xd8c1e443cf8532 0x135c28381da86c7 0x1c4452987e108ea 0x2dbc042871b06e6)) (q (w 0xf3a042c6bd0e8a 0x1d140df43cf86e6 0x119c0ec8b5e87a3 0x234087850709ae) (w 0x14cc29b8a410616 0x33041e7829a8617 0x1b041d680850616 0x2f92042c5b10d7a))) (q (q (w 0xc2e4a1876315fe 0x7645d983510d8a 0x3d426b814b0136 0x241c2998537011a) (w 0x12f435e82970a0e 0xa5c4ba83d1062e 0x277c1d6898b010a 0x1af401586c11412)) (q (w 0x13944f540858b62 0x280c3368b95105e 0x1b0450480850f1a 0x26744fe89df13ea) (w 0x2161d686bd0056 0x1c7a04dcbd712e1 0x270a0ecc955029a 0x1ccc04943d18dae))))))) (q (q (q (q (q (q (w 0x23427485b087ab 0xeb4042855d0a66 0x311c12086b2810b 0x1aca1ecc6350c62) (w 0x7321edc6330442 0x2ecc1b581cd8d82 0xeb4042868b0d7a 0xf9425287c487f3)) (q (w 0x28bc218812b0aca 0x29a2095c3ad010a 0x2c5c29b83e30296 0x1c5c1b6874487cb) (w 0x199438f43fb9766 0x40c3fd8808882b 0x2c5c29985370856 0x108e41183f0883f))) (q (q (w 0x1af42ee811d0d82 0x1c7a225c02b010a 0x1552227c1cd06d6 0x1af401583f107f2) (w 0xd44323813a87f3 0x2ecc50480f51286 0x4ac2b3853d0d8a 0xfe451786890862)) (q (w 0x25d41d6808513d6 0xac35e8a030896 0x2141f283d08257 0x27d4095807d075a) (w 0xbf21fcc6bd0056 0x16f463d83210236 0x288415a87a30e9a 0x19d43af880707f6)))) (q (q (q (w 0x2124429866b0ce6 0xd8437c8755077a 0x8445048647143a 0xfe429f8cc10ace) (w 0xeb4042861d13d6 0x25d447288b71112 0x122c4fa85f10896 0xac4ce8a0313be)) (q (w 0x46e09581390d7a 0x1c5c08f87331315 0x112c4ba89eb0c8e 0x282453e80f51406) (w 0xeb436080c312be 0x21408d855d145e 0xfc434586bd0056 0x157451786bd0056))) (q (q (w 0x1552061c11b010a 0x28bc06186bd07ca 0xeb408d80850aba 0x18e41a8813a8187) (w 0x1b141ec871f1286 0x28bc29b83f101ea 0x19fc225897501c2 0xeb406182151412)) (q (w 0x46e35e802b010a 0x1d3a095c26d07e1 0x7ac3c68d3506a2 0x10c436286331286) (w 0x33042b287fb0256 0x38408d853f0ad2 0x282433f844b12ea 0x2141d680c3042a))))) (q (q (q (q (w 0x249208dc6bd0056 0x9dc4c5812b97ee 0x1abc35987b10e62 0x1ed43fd84a1109e) (w 0x15a466085651286 0x1f420f86c50a7e 0x25d407089eb0236 0x854504867f0896)) (q (w 0xac04283ad0186 0xeb407f411b8d7a 0x46c04280c30cfe 0x2cc28b84c8810b) (w 0x185c02284088187 0xf0c52e84a881ff 0x214441088b28237 0x2954370413b8c7a))) (q (q (w 0x2d7c0ef42118c42 0x208408d8a5684db 0x46e5ab8a1d10a2 0x844187809b16dd) (w 0x46c29f85330822 0x1394417869b0906 0x282450989f50cda 0x277c4f5863b0d82)) (q (w 0x148c01589fd1406 0x2141f486bd0956 0x34203409b875a 0x7e60fc8d1484ef) (w 0x44a17ec3751055 0xc86030842700ea 0x19411981030019 0x2f7a119c3ff0642)))) (q (q (q (w 0x2efc108432185ce 0x25d4263831d06a2 0xac4fe89431412 0x104407a86c10c0a) (w 0xeb435e85330a6e 0xebc06343618136 0x117c08d43bd88e2 0x27d433688b3044e)) (q (w 0xc7442888211426 0x250c50489750c16 0xac4fe8a0313d6 0xd8429f85670c0a) (w 0xfa435e84ab0a46 0x26e362809b010a 0x27d4170866d0421 0xac4fe8a031412))) (q (q (w 0x1af4360860507aa 0x162429986c50822 0x49a08dc09b0aba 0x1454264811b03b2) (w 0x16242ae808514fa 0xac189411b8136 0x8465098b5f0726 0x84c108820f0225)) (q (w 0x5bc03286c50086 0x172c2068733024a 0x1fc24984710b92 0x20945b9808b00fa) (w 0x198c08d83b30796 0x145453e86c10a66 0x1af404d855d0b12 0xde418f408b810a)))))) (q (q (q (q (q (w 0x19a4219880a8137 0x46e030805f0342 0x1012107c68b089d 0x254c26880e107ce) (w 0x132420380b90c3e 0x2c5c51785170186 0x14cc223808b0856 0x30e04285370d82)) (q (w 0x2ec26485030b61 0x2141d685370186 0x1ec2ee81128187 0x30e36280c28423) (w 0x84e345835b0e3d 0x89e04585670d7a 0x47430f882304ed 0x257213bc08b010a))) (q (q (w 0x22189c07d0862 0x2a18fc11d1046 0x13cc13484d10336 0x21413b83130b62) (w 0x12f411385670aca 0x1af404583ad0186 0x1e641b680088337 0x22c35e81cd0e3e)) (q (w 0x10143d283e6839b 0x73434484a30012 0x66c008831f01c2 0x21411384bd098a) (w 0x30c2b385651982 0x2d42061c08b075a 0x27ac50489f5106a 0x66e501894312ea)))) (q (q (q (w 0x191c0cd41cd8056 0x66e50189eb1412 0x336a113c11d0625 0xac0cd42698016) (w 0x1b0410782691046 0x22c35e83ad044e 0x21406183c70766 0x83e30089228187)) (q (w 0x1a4a0e4c0430391 0x220fdc71503f6 0x140c26880cf0426 0x1af436085b10576) (w 0xeb4061808b010a 0x46c10840c38d8a 0x1552067c07b0d16 0x1af437b814b14fe))) (q (q (w 0x1b042ae8a2f019e 0x22c061858914fa 0x7ec31c81cc819f 0x132430386c50766) (w 0x41c27f8099021a 0x29f45178515019e 0x10ac35e80850d82 0x30c2c4855d0a66)) (q (w 0x9c412a408b8116 0x6f40d881e68133 0x17c65486b30806 0xbbc07640c384e2) (w 0x10c05f40cf8e56 0x10c17740bf85b2 0x21ba08dc0ed0fa6 0xcfc1c541b186f2))))) (q (q (q (q (w 0x6f601589751412 0x262c4fa8aab1249 0xcfc4a1897513d6 0x113435941cd8056) (w 0x82c08984030022 0x145c17881cd0186 0xde41ba81270992 0x14cc29b871f048a)) (q (w 0x1af404280250d82 0x994343807b00fe 0x15a061c3ad0116 0x282419f898b0562) (w 0xeb41ac40579286 0x145c64041fb8116 0x35453481de8417 0x99436081cd0416))) (q (q (w 0x15a408983bd135a 0x1ec1d681fb12ba 0x22c01286870186 0x33a061c6bd010a) (w 0x4ca067c1730a2e 0x6f206ac0850a06 0x30c00880c701ea 0x1a1c13281fb135a)) (q (w 0x22c36083ad00fe 0x12541a740c38d7a 0x62424d889e8227 0x44c0058437006e) (w 0x14dc520810f04d6 0x341dd41338a66 0x15e01580568313 0xbbc04f80d901d9)))) (q (q (q (w 0x103c02180570576 0x145c0b98189092a 0x27e1bb871e80af 0x15a429f86c100ad) (w 0x145c0998cc1079e 0x21435e80250186 0x14f202bc3ad0116 0x36602481110226)) (q (w 0x1c6c1de86a70809 0x43c1bb809f0a7a 0x9428b80d900ae 0xeb435e80850116) (w 0x4cc281826c80af 0x1af401283ad0186 0x324206cc0850116 0x1740058189041a))) (q (q (w 0x3643d5847500c6 0x14dc520810f04d6 0xeb435e86c10a66 0x3540ef40d98186) (w 0x33041e7805701ab 0x1af404583ad01b2 0x15e1d6808b06c6 0x1c6c38f86a712b5)) (q (w 0x49c4a9814d09a2 0x145c26481130172 0x3d436081bc8173 0xeb429b86bd00ae) (w 0xb84185890681b3 0x277c50480ed9316 0x1b0438f83510056 0x15c29980b901ea))))))))) (q (q (q (q (q (q (q (q (w 0x21404586bd004a 0x8ca089c3ad0a6e 0xbcc0d981cb07d6 0xaa415186a30d52) (w 0xb04086814d0e36 0x1ecc06c81130d0a 0x2e405d84c90a06 0x21401285330a6e)) (q (w 0xd1c06183ad0d7a 0x2e602b808b0d82 0x14f206cc3ad0e3d 0x3640a6810d877a) (w 0x1b042b881cd0416 0xeb435e808b004a 0x36604280570186 0x1c3c0a384c50fa5))) (q (q (w 0x10c20786a70e36 0x1a140e688ed0416 0x22c01286c101b2 0x15c06183ad0d7a) (w 0x145c05c85650ad2 0x10c0e640d9810a 0x49e24a840f0227 0x1c6c35381c90399)) (q (w 0x49c476837b0e3e 0x9436080d9181e 0x30c1d686bd0116 0x2e42b2856900ae) (w 0x35206cc0850a2e 0x18fa06ac6bd075a 0x262c48387b51a4a 0x277c4a189751412)))) (q (q (q (w 0x4ce1a8802b024f 0x14fc06c86bd0d82 0x21c20c4c0570172 0x1a1447685550a06) (w 0x1af406a81890e3e 0x30c1d6808b010a 0x2e42b2856900ae 0xe5447640b981b2)) (q (w 0x22c398871681b3 0xf240a682c08313 0x6f604586850a6e 0x15a42b2887711d9) (w 0x1cc40c48685037a 0x22c06180570172 0x1af414d4057875a 0x30e1d68b5f0173))) (q (q (w 0x330408783cf0775 0x1a14299853d0092 0x1af406188250d0e 0x15c1e383ad0116) (w 0x44c2064049810a 0x1b0435e80250a2e 0x22c24a84710092 0xeb402b853316e6)) (q (w 0x3b44ef40c3810a 0x20c41a887510056 0x2dcc07a82bb0186 0x1af41d685330a6e) (w 0x15c02486c1010a 0xdfc15680ce8187 0x33c08980ea819f 0x1b0438f83cd02e6))))) (q (q (q (q (w 0x2141e383ad0d7a 0x12ec2b48049031e 0x1c7a067c0570186 0x30c29f80cf0266) (w 0x12435e86c1075a 0x33e02187d28187 0x33c06a81b30551 0x73406c83cd0efe)) (q (w 0x3dc17f85690c0e 0x1a1c34285330a7a 0x1240c780c3104a 0xeb404586c10d7a) (w 0x21402b83cb078e 0x30e1b1808a8093 0x2af435782790ccd 0x1cc44128b73092a))) (q (q (w 0x181c1e6871a819f 0x15a46608279157a 0x30c06785330a7a 0xf2c02482650e62) (w 0x22c01286c100ae 0x1b141d686bd010a 0x15e13c86b08093 0x22c33f89ad0171)) (q (w 0xbe205cc049075a 0x2c498803714d2 0x107c1f88387162e 0x2e41d6808b0cfe) (w 0x30e0248a2f0d7a 0x19fc35e811d0829 0x10c41ed40cf8116 0xcc17c40d5892a)))) (q (q (q (w 0x30a43e783f10012 0x33042b487fb01aa 0xeb405c80c30cfe 0x1af4042808b004a) (w 0x2cc08d40338092 0xdec4db81270a2e 0xac38f8351028e 0x1b04067803300ea)) (q (w 0x2e41d686bd010a 0x1fec61487cf0a7e 0x22c024867f0ad2 0x1c7a05cc0c31982) (w 0x202405a809d02a2 0x1e0405c803300ea 0x30a43e783ad010a 0x12433f85690ff6))) (q (q (w 0xce0618cc10116 0x1fec019873100ad 0x9406185691982 0x22c024867f0d7a) (w 0x162439786e6804b 0x96042808b004a 0xce01280030709 0x27f2024c02b12e9)) (q (w 0x282419f83bf0ada 0xd3202bc9df133a 0x332c1a08231025e 0x1fd2042c39d0746) (w 0x22e19e81f905fa 0x67204ec6871489 0xf7461c40b586ea 0xab40d880768173)))))) (q (q (q (q (q (w 0x21ec2ed40c380fe 0x20343d7885b0bb2 0x27ac50987830c76 0x30406689070de2) (w 0xa6c64882a9061e 0x250c4c588ab049a 0x22c05a89fd0e3e 0x1ec03f85dd06ea)) (q (w 0x26c44ef88e5116e 0x280c46c89c3004a 0x22e0158033013a 0x2b7a05ac0110171) (w 0xd2c4a183110502 0x241c2908409008a 0x29a426780c1019a 0x30c2238b73075e))) (q (q (w 0x22ac0708b5b12ba 0xa6c4d683790d16 0x277c03d807f1316 0x23644e180251362) (w 0x22c4ba8033013a 0xdac0ce408b8056 0x1d12045c0330116 0x27638d871f0d0e)) (q (w 0xcc04e83790535 0x2d6c4ae409d8116 0x22cc208829b072e 0x2eac31e88511042) (w 0x1a2c455824d13fa 0x1c6c38f8a0313ea 0x282404e836b0f1a 0x277c4e189b10116)))) (q (q (q (w 0xcc01288d90056 0x94001807b00fe 0x27660d899c8117 0x2e644d8c551249) (w 0x2e4501820f13d1 0xf601e83ee8173 0x30e2a788110c85 0xfc2067c0ab0965)) (q (w 0x75206ac691013e 0x1a4206cc723105a 0x2d7c1b980eb9a8a 0x24e393809281db) (w 0xca438382010c65 0x1a2438b8431145a 0x34d405e886081ef 0x27a05ec29906e6))) (q (q (w 0x3dc1f8837719de 0x1c7c687871a813f 0x6dc00980c681ef 0x240234013821e) (w 0x5340868a68808f 0x32c67440c782a2 0x23e427788fc8227 0x11d4446411b89ee)) (q (w 0x119c520853d0e0a 0x1c14299411d9872 0x1f441bf8bb28267 0x7f40d28c7e82e7) (w 0x1e45208205041a 0x6260458033004a 0x26720c7c7fb1469 0x27d406a82df07be))))) (q (q (q (q (w 0x27c4fe80251362 0x207431240d59406 0xc2437881eb0f06 0x241c20887091286) (w 0x19ac29e8537151a 0x290c087882d0196 0x262c01289b106ee 0x472049c0c10126)) (q (w 0x27d416f899d0a22 0x29a4267809307e2 0x26c4501863b01aa 0x27c4fe89eb004a) (w 0x1554045803301b2 0x30e2049c02b13be 0x43c08883f108f2 0x267452b84110a7a))) (q (q (w 0x280c5b788c10cd6 0x20842aa808b0066 0x28244ef8c4110a2 0x9401589b10126) (w 0xcc00983f08183 0x15a009c02b0116 0xf7c4fa899d0bd6 0x3c0c4405793d6)) (q (w 0x2b744ce80b51872 0x15c26784d913ea 0x3043c6801300fa 0x155401989fd067e) (w 0x26c40498a090aa2 0xac4f589df004a 0xc0c0c7883680af 0x1eb452d81090222)))) (q (q (q (w 0x1a242188a8b1a6a 0x22c01280570846 0x15e049802b0aaa 0x27c07684750265) (w 0x24e1b9871b16be 0xac04980bd0025 0x4e019808b00ae 0x32441998c131285)) (q (w 0x1fc4410862303d6 0x3344278851120e 0x1d145348bab0c7a 0x4c34284791406) (w 0x282405e855113fa 0x2d7c38d866b0126 0x22c019805706e6 0xac4d889df0aaa))) (q (q (w 0x3ac5d94013804a 0x22c01983f1018e 0x4ca02bc02b0aaa 0x24e3e8871708e2) (w 0x3344838a990a8d 0x262c0b9809314d2 0x2ecc38b83510e4e 0x155401980570fa2)) (q (w 0x25d401289b113be 0x29c202bc02b0026 0x26741f2848b0a7e 0x26c42d682151406) (w 0xf5c4fa89df004a 0x178a049c0d314d2 0xaac18880ad0d42 0x85c15189430356))))))) (q (q (q (q (q (q (w 0x24c08989070d86 0x944d889eb1426 0x2d644c5821512ea 0x34c53483d713ea) (w 0xa6c1bd8bb30cd6 0x1554045803307e2 0x24e02b80130056 0x26740f582f71295)) (q (w 0xf7c319831113d6 0x1c1c4a1898b07ae 0xd444bf859901ea 0x221c5458a2f0d86) (w 0x24c69a86890862 0xcc02b82151406 0x944d889df0aaa 0x15e015801312ea))) (q (q (w 0x1d7c17d80f50219 0x1e8418b83531092 0x1544348878d1316 0x944d880571412) (w 0xfc40638bb313be 0x25d42aa80330116 0x1e82049c02b0026 0x1a443c6898b0566)) (q (w 0x24c53480cb120e 0x28242a8801312ea 0x277c01289b100ae 0xac1f880c71766) (w 0x24e2aa80330116 0x16f421c845f0cc1 0x814081816100ca 0x44c299853d120e)))) (q (q (q (w 0x295c4ce81f10822 0x15540198c6f198e 0xc5c09c88e5116e 0x214c40388511042) (w 0x154400989750f42 0xac4ef89b11412 0x262c4f5802500ae 0x27d434886970f1a)) (q (w 0x19ac049895f0b5a 0xcc1f880c71766 0x26c44ef85550116 0x24e01589fd004a) (w 0x27d426c8c6f13d5 0x15441ef8297133a 0x944d880571412 0x24c01589fd13be))) (q (q (w 0x27e2aa80330026 0x78a05ec13b1755 0xb0c12b8925033e 0x1d740b08c450722) (w 0x215441b8907024e 0x97c066829d053e 0x262c0b987a1062e 0x38405e8a030f1a)) (q (w 0x1664208842d13ea 0x2ecc1a8809f14d2 0xcc4fe80930fa2 0x4c4ba85550116) (w 0x26c402b8a090aa2 0x24e01589df004a 0x27ac0cd8753151d 0x16b44fa88e5116e))))) (q (q (q (q (w 0x250c5d9867f1406 0x1ed442787f1101e 0x24c1bd80f71506 0xfc42aa80d30066) (w 0x1544009829b0116 0x944d880571412 0x18ba045c02b13be 0xc4c08385770d56)) (q (w 0x1a242188a8b145e 0x24c009808b004a 0x4e2aa803300ae 0x4c019c0250005) (w 0x15e34388928027 0x2272045c59f1701 0xc3c0fc409382ca 0x16245ab89a50a7e))) (q (q (w 0x170c267409f8026 0x4c2c48537021a 0xd2c1638942817b 0xa841c182ab124a) (w 0x19ac1288833120e 0x2ecc4fa88511a5e 0x26c41ba809f0536 0x18f4399898b004a)) (q (w 0x28243978a0313fa 0x155400987250056 0x22cc208895c804b 0x26b412889f516b6) (w 0x21444af882106f2 0x944ba8ca1023e 0x262c31e80bd01ea 0xac4fe8a091406)))) (q (q (q (w 0x1cbc39987250aaa 0x9603d80130b12 0x155404fc7891741 0x960098589004a) (w 0x11d423c826f11b5 0x33ca060c37316be 0x162406040d58c9a 0x1e6c14b40c18026)) (q (w 0x1c6a06cc0130b12 0x14340ed40e186e6 0x76405e40eb94d2 0x4c2c4872f0aaa) (w 0x2f6012802b07e2 0xfc405e808b03bd 0x2e82045c02b004a 0xfc405e808b018e))) (q (q (w 0xac01280130b12 0x22e23f8b68804b 0x170c41087c111b5 0x32844fa80d910a2) (w 0x155414d80c112ea 0x280c4c58a090c7a 0x4c39787330e4a 0x2f6012802b13fa)) (q (w 0x11d423c80e101d5 0x2e8438b81bf0fc2 0x4c2c486970aaa 0x30601280bd00fa) (w 0xac06086191405 0xf8a012c0bd004a 0x29a428485c3162e 0x2f60098589152e)))))) (q (q (q (q (q (w 0x11a060c68b1359 0x162406080bd01a6 0x1f3c42340bd8026 0x162452d81bb0a7a) (w 0x31e21886890026 0x36600985890285 0x29a429e85090119 0x11c0a8814d152e)) (q (w 0x4c2c48ba1013e 0xa6c05e8554808f 0xdec433409f804a 0x1c5c38d868b07e2) (w 0x162401280471386 0x11e015809f0026 0x31c38b80d90aa9 0x9402386890862))) (q (q (w 0x4e01980130b12 0x27ba012c09d1361 0x2832019c9b50b16 0x242c3f680478d76) (w 0x5e204ec947131e 0x1aec50683270a96 0x2b4174898f13aa 0xb6c4b182ed1216)) (q (w 0xc1718947136a 0x2f62d084ce813f 0x31e2d280130b51 0x79c0f28275034d) (w 0x3ae0a980c681b3 0xa8c2c8858d1195 0x26ca076cc0d054a 0x1dd44e989e10a82)))) (q (q (q (w 0x1ec456f89b481ef 0x27bc0c98a8e8207 0x191c638410793f2 0x12d2084c1930bfa) (w 0xbc48580ad09ea 0x17ac53081931252 0x4364da87f1101e 0x27bc5038b1b13f1)) (q (w 0x4344fc410f936a 0x4361f4803313de 0x4464da84ed13c6 0x44435d810f1419) (w 0x2d2c506410f901e 0x203c50381870d76 0x4341f4803313de 0x12c42a88046821b))) (q (q (w 0xcc087810d13c6 0xea43f889b507d2 0x327c4678306821b 0x38e19880e2821f) (w 0x4462c8850b09a1 0x1ffa08ec8b51419 0x188208fc73b0a32 0x5ba093c41b0cf2)) (q (w 0x4ce2e485d10262 0x4ee4da85511419 0x15aa0a1c5e90ad5 0x6420a6c8e30bd6) (w 0xdc01885e50d7a 0x1364005800d0012 0xfc20a6c14d0efa 0x50e471814d0286))))) (q (q (q (q (w 0x1364004800b10bd 0x1834651414d801a 0x20343d78b3082a3 0x64c0d681c50f3e) (w 0x1de413187e311c6 0xbb442b8827118a 0xaac17582dd05ca 0x5427087f90286)) (q (w 0x205c26e877d02a2 0x21640a680b709b6 0xc401b84d90dee 0x50e0058009001a) (w 0x1fe40a186bf0689 0x21640a680b709c2 0x2c00680090062 0x1bdc35e86f709b2))) (q (q (w 0x2416e80348287 0x1f1a0a6c00d0016 0x1ca448a88d716c6 0x3400580090026) (w 0x5343fc82b90286 0x218c53288c510ae 0x14640a841539262 0x54c369819882a3)) (q (w 0x2c006800910b2 0x1df402c856a82df 0x218c53288c50286 0x2442c87791262) (w 0x133a02cc00b001a 0x1640a8850f0b4e 0xc40b780b70006 0x5343fc80ad006e)))) (q (q (q (w 0x24c44318a65118a 0x21640a9808105b6 0xc6005800d0012 0x1e3c01bc50510bd) (w 0x24005800d0062 0xa9c1b487968063 0x24c4431803105ae 0x1663078a7a8063)) (q (w 0x1da2018c0310eb1 0xc940a040818016 0x16ec221821f047e 0x34641f6822318da) (w 0x1f743e58805161e 0x2b143c387851066 0x584131803b0c12 0xb5c16d88570ef2))) (q (q (w 0x122c0a18083002e 0xc400a850f0efa 0x2314056850b102e 0x2164498886314ca) (w 0x2c0068009006e 0xd404085130ff2 0x1d64005800d0012 0x2e7a004c8e303fe)) (q (w 0x1bda005c27b0c22 0x150453a40098012 0x560ae8086801b 0x5e0b084fb0b79) (w 0x2322018c6471781 0x122c3ab40358086 0xee1df88f6806f 0x2bf2040c37b0011)))))))) (q (q (q (q (q (q (w 0x282a041c4f5077e 0x1cec37940878e32 0x242c98868816f 0x122c2a287548283) (w 0x168c2d080088287 0x20ec0a48174829b 0x5260218c0d019a 0x1c720a9c78b1091)) (q (w 0x301a0b7c72f0b1e 0x88413f4173859e 0x27b42fe892682eb 0x26c42a589d082f3) (w 0xce01982388313 0x1d403c80770011 0x1de0aa8b7680eb 0x1e668d854b1629))) (q (q (w 0x241c4d884f51339 0x46c33b418f8436 0x6463978b208237 0x6666108aa31a35) (w 0x13f200bc48b002d 0x27320cdc80d14de 0x1af44da419d8da2 0x6962a089d4833f)) (q (w 0x2a820d6c36f1a15 0xc9c65841b785a6 0x1d2c1db874c8377 0x16e15b805a837b) (w 0x6fe34086830011 0x9fa0e4c5950011 0x72e1cf83a5048a 0x7220e6c47b018d)))) (q (q (q (w 0x9f435941c98b26 0x76e0aa80c683ab 0x221c4518b7d0011 0x7ee2c9800883f3) (w 0x7ea01dc03b11f1 0x7020fdcabb0a72 0x1a145af41c184e6 0x7fe368891e83fb)) (q (w 0xe8a102c1cd0e31 0x7ea105c27306d6 0x844bd420f80ae 0x1082108c8f51222) (w 0xdb41d042138a1e 0x1c640aa8716842b 0x45c0e48d44842f 0x45c02b8080822f))) (q (q (w 0x844a6411799ae 0x24ac486894f11e6 0x86e5c880088043 0x3322041c08311dd) (w 0x36c06b421f8836 0x2764652893c81af 0x5a06dc901139a 0x6944da4017955a)) (q (w 0x1a243458008834b 0x89e31e81428447 0x213a118c5a1163d 0x22084ca290212) (w 0x774561423386ee 0x844ab42558956 0x1af400140218daa 0x69c03182d084bf))))) (q (q (q (q (w 0x41c49441a78496 0x41e3098a070246 0x1440fa858118ad 0x1f543eb87950ee6) (w 0x48e20c8a0680a3 0xc9c5708aa510f1 0x280a134c54503eb 0x9ae091802b005a)) (q (w 0x3b2136caa70519 0x15403a40ed819a 0x4ec4f1426f912e 0x228c1bd81408277) (w 0x9c65f984ce8283 0x7ea06dc0db1355 0x10fa0fdc7331146 0x144426a42738a82))) (q (q (w 0x3c08a427587be 0x460088114801f 0x1d2059c0b300e9 0x42c03a40d181a2) (w 0x1d608280748217 0x1dba082c0130db5 0xae40dd41158bce 0x7660a781d88377)) (q (w 0x12ca123c73f048d 0x143460640e381c6 0x17640c681bc84ef 0x72438d41bd8bb6) (w 0x1c940a088a304f3 0xa06053829084fb 0x52616c85110291 0x303423b81550b4d)))) (q (q (q (w 0x334603800309a6 0xa4635e82dd0a26 0xa5e1b482d30739 0x9843f7882f161d) (w 0x13b42fd83bf0c96 0xa762c784ce84c3 0xa7e0b682d50745 0xa9e4b7802d1471)) (q (w 0x2da0edc47303b5 0xa9c02440b785ae 0x8560b482148093 0xab644c814b0021) (w 0xab6156814b001d 0xb2c1af8aa11456 0x72438e41a38346 0xd941b380088563))) (q (q (w 0x279432089f08567 0x2208ec11d0da2 0x1c5a160c58d0b22 0x1cbc5c482c78392) (w 0x9ec24f8b1885a3 0x2cc07742df8e7a 0x127422a8c9281df 0x2f5437e42e580c2)) (q (w 0xbbe2c8887085d7 0x1bd4015802d067d 0x1c6a08ec6f5023a 0x224c00442338466) (w 0x72201cc039042e 0xa9a10bc7171126 0xbc6187831d060a 0x24a217bc67507ed)))))) (q (q (q (q (w 0x152c50e42f98212 0xbf601685d485f7 0x263c4f782f9140d 0x42448f42f9941a) (w 0x72411941098da2 0xc0e2a88a7485ff 0x224a05dc0bb021d 0xe7c115827f19da)) (q (w 0xda416a816d053e 0x8ae3f389f6821f 0x484336802d13f1 0x9fc0168a0084ff) (w 0x2b8a090c26b0242 0xc4ea427f815a 0x18f425586f90a96 0x16aa184ca01140e))) (q (q (w 0x174c11281550926 0x18c02f85750b9a 0xe941cf81cb048a 0x55635f894680c7) (w 0x11a0e5c4f504fd 0x278a112c19f0612 0x27ba122ca071622 0x894427880f169e)) (q (w 0x1afc4a38a01140e 0xc2614885d484ff 0x1bac1d9847f0069 0x147c18489c70472) (w 0x97c4ea8ca51216 0x201c42787f1136a 0x251c506822510a6 0x9fc49489e30d7e)))) (q (q (q (w 0x61c122427f8d7a 0x20cc090827f1342 0x283431e822510a2 0x251a090ca01140e) (w 0xc9c081410d821a 0x2d3c494811f131e 0x251c407890b13de 0x17520c3ca07141a)) (q (w 0x24a404f824581da 0x27bc2858a07169e 0x203c08689a1030e 0x1afc4a38225109e) (w 0xe0435e81211402 0x1af41e9410d8d76 0x103c1d582e50243 0x183428c804502a2))) (q (q (w 0xbf20a8c49f0e6e 0x1bcc0a8818785ba 0x54630687370a32 0x2431a88bb0219) (w 0x39c0b38bf105ba 0x11240e185c91926 0x1bcc0a8802d08aa 0x1752030c0610a32)) (w 0xb4030840f19b2 0x30c5190de6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14942159955973048942596),(1,16711901396),(2,1121528812863496361),(3,968378385838825631),(4,13825851550),(5,8892402623947866644649),(6,29319808815912930834153497),(7,981874339568910491),(8,981891931754954907),(9,2089179),(10,53175285961234361082316596293316878361),(11,103065095523207541791662105),(14,2048733840631423137338152290746374),(16,64080447956958929583538303),(17,11363649243757330849812),(18,1117009269243183173),(19,76774611865835098239860862),(20,145140366901257),(21,121),(22,2089209),(23,1121528813467279513),(24,14020088508101866299483),(25,841876001768709347787790073981),(26,75263602201309745218134169),(27,34155881083315360988045385),(28,9445881522748464570551),(29,7822320290747986255896),(30,3657463786142335804643263436271428078085144609),(31,145140367032329),(32,13423018121),(34,11275534473),(35,139654687867004),(36,1523770),(40,258937625890162415602954175163537931741801187295412228),(41,15906611389),(42,855785096552456355),(43,1153061708514123951),(44,9187564022331767832712),(45,15385039456773815476244),(46,1135019818925662388),(48,42540346769486441741066221644284428456),(49,1569465522232928983897554618347239888309218304404755841150),(50,13691617436),(54,14942214005766452543494),(55,14020088496006164389941),(56,1711436585125765173),(57,614074481177551579073395228692),(58,873801142919995547),(59,118210789105823),(60,37782916769553033279799316),(64,1148531167496429742),(65,841850007206747510060953804840),(66,633901471185425953764293410992),(67,9445849989301513732216),(68,1053964920901877919),(69,111228886652534833166164009),(70,13624737991),(71,968374537346662553),(72,1148520721666203814),(73,77378373754329416634458265),(74,64987179291726390381420702),(75,10201587736),(76,72846562137745039782396073),(77,1148518522038853782),(78,628948802673604646123615297621),(79,9372067502312316543102),(82,1393950400817067627923708945881330515504578564),(88,7932969250889076621465),(89,959373384130699413),(90,8191322753160931885214),(91,9187523507530461880503),(92,136355549347945),(93,76169411041232688092741781),(94,1148536666665377990),(95,72846340826355751168843929),(96,1148547112495407279),(97,32342603052375556594769997),(98,873798943896707223),(99,1008928926440472734),(103,12544200349672429297689),(104,968380584794800279),(106,1711436585461522509),(107,72544367774509906429067431),(108,574462515688425413388788842632),(109,102766959790489780809302118),(110,9408663732542290206870),(111,631414407657539508310186991769),(112,1153061707239088311),(113,227807566732740204126902845448),(114,855784545655660693),(116,9408807860376494784662),(117,1008928926440472727),(118,8302007728898659770521),(119,534854479429344209761427701896),(121,9187446935889221238937),(123,1135030266031145053),(127,614090802709476361153528791192),(129,1042422287689822696961709875225),(130,9408852905719825391799),(131,7221166767704439401720143099707517),(132,50779570459821230170578997),(133,873801142920011931),(135,633902377990565704770136637593),(136,1121520016703086742),(137,999917328266420377),(138,13134590743870720876589),(139,9445881522748665897143),(141,1117015867118518361),(142,15704498285),(143,1121520015763841193),(144,136902889480386),(145,17047617648),(147,13355929156956256428111),(149,762646023799256852598085869621),(150,75264192573685146215563457),(153,633893310382795284248077254808),(154,17046896664),(155,628949709367843242010332536885),(157,9372081019710080008285),(158,1153061708313141463),(160,9445881512851987226807),(161,309519166034519324155938824265),(162,72542928631195542101860405),(164,67707778903700019390783641),(166,140202699579566),(168,9187564039926101573800),(169,3121499),(170,139654687866932),(171,77077323035183657678020761),(177,122106156644342787438133278),(183,9408924975959052574910),(184,101716101177481),(185,968378385771700377),(186,1080961229026320552),(187,2555776748051376639547262783062022),(188,1134999473396523113),(189,1860009738398629923),(191,8633932013241286017178),(193,13422813256),(195,16711622809),(196,9150566961835326505053),(199,1117009269243445337),(200,140203907621071),(203,13392845164751415476272),(204,4612172457220829257748),(205,567608934711689143897443278426098081333254),(206,14630772826),(207,139654687866964),(208,9298240007917838893258),(209,981890834189705397),(210,9371927890719908044893),(211,5192893615759725761635405052289186),(212,17047142454),(214,1058448729051619482),(216,1148518522038804630),(219,869297544702009494),(220,95668787273890),(221,93091900179186579851739161),(222,4382581011548450427458792370138170240649969668),(223,132507192090782),(224,77380144655275690619691168),(228,140202833862830),(229,32644834507272615811784729),(230,1076483471210889374),(231,11364059142800201285734),(233,869298094726373530),(234,4888650045273935996549749370355880),(235,1049443179064270998),(236,1148549862079586459),(237,1008928926440448191),(238,17046683735),(239,16644751542),(250,4612140932571649712169),(251,777516413555760094552778883098),(252,1153061708111732919),(253,1148547112696815799),(254,9408924967161751363767),(255,11275329576),(258,77380661303742785492861086),(261,77380661380287484470354080),(263,9445881516150522126519),(264,495234050352284223600847224885),(265,139654688612553),(266,77380661308229890700869791),(267,1153061708313141431),(268,4612194980716792545321),(269,7600927854263769874585),(270,11806208971939237896224),(271,17780270328602092265278209970992627716),(273,140203773485214),(275,309519166034514820556311453769),(277,1144052859924349039),(278,15532721522146183782436),(280,1153061708514386127),(281,9445881505703886545070),(283,9445881507353757933721),(284,841876001768709347782824009796),(286,1135019818724311220),(289,9187406393047214530718),(290,9371959418122296295577),(291,345762445940926791776117616154129627578453),(293,130304208838818),(297,75264524615074074403963049),(298,1144051209114132606),(301,111225344864161882050142255),(302,96718677547956825762406441),(303,2040027),(304,279804977834523939713378164781),(306,1148550411030372527),(307,13134568225872584024105),(308,37782658542159247035506729),(309,1966192),(310,4612100382582213353508),(311,7932973754488771240105),(312,9408812373322172489902),(313,871539107576431130094172905503),(314,8191322756459869184150),(315,1013431976378949785),(316,1153061707440439470),(318,1148557008972816567),(320,11363577186163292930067),(321,633897843965326329546490314912),(325,102815747006615),(328,9372067508911399690393),(331,77380661164111953510400169),(333,2031798),(334,1148541614534877382),(335,77379554359468630448930969),(339,16711630906),(342,119857237680279),(343,17047486560),(344,9445881514501254660270),(345,113262651236535),(346,1117015867253129305),(349,999917329072120009),(351,810731503931039785),(352,123710025162926),(354,1878069771338784859),(355,1153061708313141422),(356,11585118262331840045098),(360,1148550412104376507),(367,8892393616748611903657),(368,9150449850652828827709),(373,37782326356634788933599264),(375,1013428677844066463),(376,9187334326103434567733),(379,118478899786350502980222982),(380,76776087785511577168363573),(381,37783101295547712759570500),(382,2039990),(383,9445881507353153986734),(384,12581188424408348008516),(385,37782510914144219571716121),(388,1144051209583911065),(396,11363460092572981370921),(397,11363460092572981239833),(400,65289410719595254227607702),(405,16913465468),(412,968387181864665239),(413,16644833376),(415,1135043461243666541),(417,1753270),(420,616564265563655743244487696577),(421,855784546662473897),(448,17047404670),(449,111225344864161881983033385),(481,1459212463790161989),(488,136353804124263),(497,113263121064130),(506,999917328803635350),(510,12885942336),(512,9445818463006825767088),(521,9372063005311704694879),(524,16107167856),(528,2080982),(535,932356736383549611),(538,119860459299015),(544,9445854480257496047785),(546,17047715964),(553,842274297670394025),(560,58492846981491014125376546817803092000),(561,309514329630070912962005499929),(583,35810715198224682062466819711858944584239661842438),(595,1080987069898670280),(598,17047683192),(604,102762421323924269040869396),(609,75264524615086170307109057),(623,1117010369560379481),(627,1040484),(636,11584848044704527540250),(663,93091900048575592447320089),(668,140202833617055),(673,1148524020133912745),(676,12544195846072802320452),(682,2031830),(683,1116998264529788969),(688,139654688678105),(694,309517654766546325379436159044),(695,1067481769648562348),(705,309517352424397441532596756548),(727,9445881516150320914622),(729,2081016),(746,2080950),(751,1603340847951945733),(759,16912449657),(762,129758144225455),(764,999917878962151625),(773,940910601334190783687191593080),(790,250089580155203019694128889862),(794,129758144315567),(802,4612167960768899620909),(807,4612167960768899743804),(808,13134644787616005333065),(809,14020088501504192290861),(810,2271899778577775211282198008299524),(815,139104127639708),(838,864783495015989297),(844,954873082366689369),(859,7600927854263769931926),(876,107599010113662765448470569),(885,12986944727088997507152),(887,107599010113662215692558372),(897,77380144799411770624581785),(903,1153061707239186583),(931,14351864145614343290884),(932,70124486750212318741995656),(933,14499438098204019703812),(934,14499483139698522718212),(938,37783101322573159686963280),(941,549710667369892238125945831575),(942,3547457),(943,3383611),(944,67103352950426298599358622),(946,3252489),(947,14315015698961427202052),(949,14610163604140780027908),(950,14794640053176776130566),(952,126940605530679197676290068),(953,14351918195407746891782),(955,12544200349672429494301),(957,1153061707239268559),(965,3383643),(968,3416411),(969,17047388244),(974,2040022),(976,1711436584052072507),(983,3416373),(984,3449141),(987,1121528811856863385),(989,1153061708111552687),(991,9187564045975026213039),(1014,4612122914324849532953),(1016,3449173),(1017,1148524020133863590),(1021,132507057873052),(1027,3514721),(1030,3416421),(1031,3449189),(1033,1071985916682657967),(1034,7932973756138441334953),(1036,214),(1038,3416427),(1040,3481963),(1049,3481969),(1054,65289410679062857581273236),(1056,275380615581335613240420343180608564062020228350001156),(1061,1053937981860438183),(1062,1153061708312879279),(1070,32644797613770723356483625),(1078,18776927656597554358921924727409786884),(1081,9445602264933326889115),(1083,1153061707239137439),(1087,968380583385440407),(1088,864793395117137981),(1089,111225344864159132801376304),(1090,614056042845044514807037206569),(1095,4612100382582213353492),(1096,4612172440176251281428),(1097,1153061708312797359),(1105,1153061708111470767),(1106,139650191573095),(1107,17047142526),(1109,131405465313438),(1113,13355951675504417628234),(1120,4612194980717128228937),(1123,623993415739049336377846349980),(1130,77076917053675704140742808),(1134,14020390289414376366172),(1135,139652406386839),(1140,8560262141533687939208),(1149,633902377400125773724320497816),(1175,1058450378587398298),(1181,114855037223830736052527196),(1183,1148541614937350327),(1194,131957436268703),(1206,4612194985665601437738),(1288,1117015867253227609),(1289,16644964457),(1291,972895730301067417),(1293,3121509),(1294,4612194982366664163396),(1296,14462598659850004201478),(1297,1582191371073917402547305542893572),(1311,3481957),(1314,1148557009375576286),(1315,1148557009375445199),(1316,3121521),(1319,106389051217826614904102937),(1323,13356005719799457685578),(1329,11363757331797856657444),(1333,1607818056078630948),(1335,3416405),(1339,16711581748),(1340,102266125508775),(1343,1148541614467752086),(1345,1148524020133961878),(1346,3416445),(1351,13134644792563942072356),(1357,869295345141883030),(1359,1148521271623344282),(1360,869297544769233046),(1362,3121461),(1365,32644797613773472336879657),(1368,32644797613788317623165001),(1371,968391031162069145),(1373,1153061707239137463),(1379,1144024264971460649),(1382,13134644787066249257001),(1384,2039860),(1387,32644834507272614469509145),(1388,57491281268285738268900803298793144324),(1390,32644797613788317690273865),(1391,11363577191111565156377),(1392,1711436584052072501),(1399,30830486434547406045691932),(1402,869299193969500329),(1403,122607896027295),(1415,111225344855152483302449200),(1417,1607853793696514108),(1425,37782916823603376439337033),(1427,106389051217826615239647257),(1428,16644472884),(1429,1148541614467588279),(1431,208919893876828),(1435,1474612),(1436,106389641527148872808964169),(1438,1711436584052023349),(1439,13134568226422339837993),(1442,37782510954696409776357408),(1448,13134590746619634556996),(1452,1148557008100139191),(1455,1148548761762881719),(1459,562164749229097569010686127702842412154884),(1460,111225344855152482161532969),(1473,257522056942901639629588832297),(1474,12544240887017348177993),(1475,77380661380308926557708457),(1476,1153061708514156719),(1483,17047404726),(1486,37783101322573159686701104),(1490,1058459725174702275),(1495,14228119636),(1498,1058450378654703779),(1500,1067481766225600674),(1501,9445818460807802511536),(1504,1711436585126076507),(1505,855787295844130979),(1506,122608164495519),(1507,116560313409685),(1509,1058450378654703791),(1510,14020088508102268952667),(1512,11363757330148387692569),(1513,1711436584387518493),(1530,9150593986731625611357),(1532,12544240884268300673101),(1534,12544222869320035377172),(1539,968378385838825625),(1541,106390084249006641569701961),(1542,999917878961954969),(1543,999917329071923353),(1545,12544222869869589602329),(1546,106389641527148872808865817),(1547,13134536690777708634148),(1548,29319845709399428180508697),(1551,111225344864159682825822285),(1552,1711436585126027349),(1557,75264192528649149941842056),(1559,27808540860932401333182484),(1561,12544200349672429494291),(1569,13134545706772720853028),(1573,77380661222659848177696918),(1583,9408956492909435535480),(1585,14462751801482010001480),(1586,111225787599531549473243213),(1587,9777116656828877504516),(1592,1896074823731028004),(1593,1148550411231879358),(1595,1116961435118608493),(1601,15532721495754548740121),(1603,11363487116369768685587),(1608,1148521271623344298),(1616,1711436585125814331),(1618,12544222869319833788441),(1620,138554371817629),(1625,16783227622449898147299546207893897220),(1629,855786744746107034),(1634,8322482276),(1635,4612181473217049231402),(1641,1148557008301646014),(1644,136901614297225),(1651,13577744987886713667688),(1659,1148550412104114359),(1665,1148547110146531482),(1670,4543794606301792515899227894874248),(1672,14020088499304699224117),(1677,12544348970109601751060),(1678,1711436583985127484),(1698,1148557009375445182),(1701,1153061708312830135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2464782 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103c20683ab0241 0xbf2086c51901cf 0x1464379810d19b2 0x115c086406180c2) (w 0x1bcc2e98171081e 0x61c37941218a32 0x11407341718a32 0x184090845902e2)) (q (w 0xdbc00440618a32 0x1a7a073c30506e2 0x19c42f98d1d1492 0x279448e868d1396) (w 0x6ea090c3270212 0x273c0c98d1d154a 0xc9c090892313d2 0x1a7c02d882e8243))) (q (q (w 0x8ac662817904c6 0xff40908a05124e 0x1e4c09a80ad05f2 0x2b4435e86dd0006) (w 0x54401681710d76 0x139a030c06108fe 0x2dc45241098212 0x1864fc851900c2)) (q (w 0x5ac55082ad03a5 0xc3c18e8063054e 0x26d44ea854b0e02 0x1af416b88510006) (w 0x41c4538647147e 0x281c28c86bb141a 0x27bc14280610c1a 0x18c35d82f880c7)))) (q (q (q (w 0x1860aa80610c1a 0x1cd439d82f915a1 0x442030c0610e6e 0xb7407640638196) (w 0x158403080270baa 0x91c4da40278d7e 0x27bc4d089290bee 0x27542a586bf004e)) (q (w 0x283403089f90006 0x9e35e89b50d76 0x26842768b8302a9 0x9c35d813b13c6) (w 0x24a456389ef0956 0x8b44274061833e 0x242c15e8302816f 0x7d44c781930f6e))) (q (q (w 0x26d44f18003034a 0x2de05b8030820f 0x64c05b8107140d 0x278c00189d513f2) (w 0x251c0138061008e 0x1af449489ef0d7e 0x11e2c08272804f 0x186241857d0b69)) (q (w 0x73a083c6d111d5 0x2732088c2f50da2 0xc7436889ab1a3a 0x48635e8003150a) (w 0x5ae307809f0de5 0xb44ea8d1d1369 0x97c0908a85063a 0xac5fa41218d7a))))) (q (q (q (q (w 0x484542831d0dfa 0xac4e841718026 0x61e1b582c682f3 0x1c620cfc12103bd) (w 0x22245114187830e 0x152c4e541a5916e 0x4f40cf41c39352 0x5c4397867f042e)) (q (w 0x5c65428071023a 0x220cfc20b0391 0x1ccc0c385390d12 0x280a0c3c7330f76) (w 0x5c4090807118ee 0x16ca038c02b150a 0x278a038c0710242 0x2764da8285013a))) (q (q (w 0x274090c5130701 0x5f40d3409d95a2 0x183c02c86bf03d2 0x166174873904f6) (w 0x27bc02c88c1140d 0x28344d089e3004e 0x1aec020809d136a 0x16612a82130242)) (q (w 0xecc23f80350065 0x278c4e382390dd6 0x27544da86bb141a 0x16401386bd0006) (w 0x214c403884f0fe2 0x263c5068ae10612 0x9c35d813b000a 0xce0aa86bd00b2)))) (q (q (q (w 0x26d4019813702a9 0x9c35d80050d7a 0xc2002c05913c6 0x1aec3f88a0d109e) (w 0xc4ea8ca513de 0x26d40028a0713c6 0xe02002c90b02aa 0x1635e80050612)) (q (w 0x14013873702d5 0x1aec3238a0c8067 0xbb44a3890b0396 0x26d44d0802705c6) (w 0x91448540598d7a 0x2b4450686470396 0xcc50380590d76 0x17ac0ee89c70a16))) (q (q (w 0x26d44d0800513f2 0x7a202cc9ef0d7a 0xecc0c2803519ce 0x27e42f38b51151e) (w 0x184c04f89ef0c8e 0x2144419880f140e 0x213c081890b0086 0x26d400189d51a3a)) (q (w 0x55419385190066 0x47c4c786bb141a 0x16401386bd000a 0x9e23085b6800b) (w 0x41a019c8730559 0x12c0278aef005a 0x19c034804d00d6 0x13c3658aee806b)))))) (q (q (q (q (q (w 0x1a4026806b0096 0xd601a88e500ce 0xbfa025c07500c9 0x1cbc1688b890d0a) (w 0x85402985ce809b 0x9ec342800902d2 0x2e1c0e4800b05be 0x22027c611093e)) (q (w 0x2eec2e44053892e 0x319c01f4059892e 0x2fe200cc0350032 0x24ec37c403f8ab2) (w 0x404214806480cf 0x1a610482010216 0x116c25383f507a1 0x267401b89c280d7))) (q (q (w 0x1ac1d583c501d2 0x1c1436089eb1362 0x280c4e889f513be 0x52c009807b00fa) (w 0x1c8433f820100ca 0x18bc5e2871b0e4a 0x2ed408581010cbe 0xddc183830500d2)) (q (w 0x14340ab40378056 0xb436888bc80d7 0x1d436588b680eb 0x1f62d085ae80eb) (w 0x2aec04ec0570299 0x1c5c2fa814c813f 0x1d445740e98e32 0x406132800880eb)))) (q (q (q (w 0x1ccc0b6819f0e05 0x41e12081748207 0x40639882310201 0x19fc45181410561) (w 0x27d458986ee8217 0x27ac50489fd067e 0x1edc0a84121924a 0xd456c402f805e)) (q (w 0xd43b3413780ea 0x50601a874c8277 0x1b20aac0350ed5 0x1db2036c075006a) (w 0x1dca0abc075006a 0x28820b5c03500ea 0x1d1a0b8c075006a 0x1d43a5417580ea))) (q (q (w 0x603a800082fb 0x7603a80350039 0x67e03a803516cd 0x29601a80750149) (w 0x5de01a807502ed 0x69e03a8035091d 0x73e01a80750c59 0x77603a803510d9)) (q (w 0x82e03a80351081 0x84e03a80351965 0x66e03a80350335 0x6f601a80750379) (w 0x85601a8075043d 0x14603a803500a1 0x1d603a803505ed 0x69210bc0350ca9))))) (q (q (q (q (w 0x5ac09d4035806a 0x87e0ba813a834b 0x104c2bd801313a1 0x96a112c9df1386) (w 0x37462f422b8cea 0x47437c40dd819a 0x2061bc8080845b 0x117c27d8141034d)) (q (w 0x58452785b70876 0x1fc34281d4834f 0x8e62d082ba83ab 0x8560f881ef0429) (w 0x90603f807b018d 0x76e38c81db0c5d 0x676016819d0009 0x2a841af803303a5))) (q (q (w 0x4a40d6403385ae 0x5e60ce8178848b 0x91e1e58491081d 0x7960f2822903cd) (w 0x7940d980c501dd 0x91c03288e9078e 0xf0a032c04305b2 0x188c60f869d00a2)) (q (w 0x2e92028c66d1166 0xdb404940c587c2 0x3be09482ac8127 0x280c4fa866d12d9) (w 0x11120f2ca0913fa 0x12bc02d41e7805a 0x16342fc405b9886 0x79e35d81e68453)))) (q (q (q (w 0x107420b81ef043d 0x20e041891283df 0x5e2a080171709 0xa123c0030339) (w 0xb415742558956 0x21f459c821684b7 0x191c59f4217932e 0x85c41e88fe84bf)) (q (w 0x1fc44018107194a 0x4943fe87910736 0x2f1c15686e50a4e 0x74c01982f101ea) (w 0x35416b8aa106be 0x1be435f80670062 0x1bf4196830f17a6 0x15fc2a8822d0c3a))) (q (q (w 0x34441538003033a 0x1409184ab15a2 0x36c148842080cf 0x1fc400286d10d7e) (w 0x17540338003109e 0x4d2033c4ab04b6 0x304c06ac4210522 0x1544688884f0fe2)) (q (w 0x36e56885d504b6 0x1ce44278b2f0065 0x1fb465289850fe2 0x142a886d101aa) (w 0x2b4403385d504b6 0x36c1538003033a 0x812033c02d0956 0x8ca06ac71b15ee))))))) (q (q (q (q (q (q (w 0x36e5c48231029a 0x6e00f801b096d 0xab418682491095 0xa8c1508335066e) (w 0x175416b835f0066 0x1cec2558003005a 0x6b40dc401f80ce 0xa8419b82ad125e)) (q (w 0xb5c1af80330546 0xb439d801f0baa 0x7e03384ab0006 0x4244f481f51245) (w 0xb4002801f07fa 0x12ac001819d0a96 0xbbc121401f95a2 0x7c11486d50352))) (q (q (w 0x19c28c802d000a 0x110416b8150803f 0x146430687370de6 0x41e033802d0baa) (w 0x43400484570f7d 0x7e083801e8213 0x130c09684770691 0x1082086c60d093e)) (q (w 0x6a200fc02d003e 0x25c36a82ed01da 0x213c3d883fd15be 0x1afc44080051a3a) (w 0xc0ce802d0a32 0x2b4403384ab0f3a 0x213c3d88111003e 0xa9c00288811a3a)))) (q (q (q (w 0x67401686bf003e 0x97a076c4ab0006 0x7fc40789e50bfa 0x347420c884f0da2) (w 0x3b408f8a77063a 0x1435f8003033a 0xa9c03384ab005a 0x424615401f803e)) (q (w 0x434022858d0b22 0x127c017811f0986 0x41c00f402f8c1a 0xbc0a882db172e) (w 0x7c39b860d0de6 0x19c28c802d0956 0xc3c0198210803f 0x2cf45708d1d054e))) (q (q (w 0xbe0ce854b003e 0xa9c18780030065 0x2b442558b3d0dfa 0xcc00181c28067) (w 0x1bc12340338956 0x12ac568884f1306 0x1cec019802081db 0xb4002884f01da)) (q (w 0xce00f84ab00ce 0xcc3f88d1b048d 0x12ac47f8699015a 0x23da019cad1003e) (w 0x84a076c193182e 0xa4c140852f065a 0x2b415e84b70046 0x6c041819301da))))) (q (q (q (q (w 0x6e40787f10f62 0x51439b802f0041 0x6c4278c210c8e 0xcc12a819d0a96) (w 0x12ac033802d000a 0x25a00dcad1003e 0x2b440168005015a 0x191c12989048043)) (q (w 0x213c0378c2111ea 0x19c01d84b70fe2 0x6742a58ad1003e 0x84255801b0006) (w 0x48c12983fc8047 0x19c037802d000a 0xc0ce8ad1003e 0x25ea017c6470956))) (q (q (w 0x266c2eb82530376 0x1fc43d884b9096e 0x19c323802f109e 0x6742a58ad1003e) (w 0x60a017c4ab0006 0x8c017819909ea 0x7c01680050042 0x12ac00d8003033a)) (q (w 0xe016800509ce 0x13442c680f30ba9 0xc031851d005a 0xc01688df00ce) (w 0x59c06480f08007 0xe001879c8037 0x7e004858d0265 0x4ea001c6bf0005)))) (q (q (q (w 0x6340ba87a9002a 0x320c32883b5032a 0x21543ae85eb0bb2 0x321c15c880f04ce) (w 0x56193884f0f62 0xb40028003175d 0x2fc00440038d7a 0xc0f3402180ca)) (q (w 0x22465d82a88007 0xb609380508047 0x792017c06d02c5 0x4c0bc403385c2) (w 0x3ac0a780228077 0x8e1b98685039a 0x1466a28a470101 0x1d12031c0ef0609))) (q (q (w 0xa1c37d40658392 0x184401040678bb6 0x10bc02540218a2e 0x8040348009084a) (w 0x3bc186404b840e 0x4ca036c0e700d3 0x3a037c49f0a12 0x81c0a6400f8252)) (q (w 0x402041cc9116be 0x213204bc73110ee 0x1cc404b814d0d0e 0x3262448c64812f) (w 0x2205ac0b510fd 0x168413a40e787be 0x3ae0b98081019a 0x87a076c14118c5)))))) (q (q (q (q (q (w 0x282a077c41d082e 0xa9c4ba4005800a 0x24e4193898081e3 0x2f0a079cbc10df6) (w 0x3ba034c18100d2 0x8543104101831a 0x224c0a641078c46 0x9440a641098e2e)) (q (w 0x35438d81090542 0xae423140d586d2 0x262c48389431412 0x3ba086c00313be) (w 0x25d44fe80fd01f2 0x15d2088c0031112 0x103c09884550042 0x72400d85d10b92))) (q (q (w 0xb64009849f0a36 0x2200dc0430c22 0x860b7807d0d0e 0x26203ec0030655) (w 0x1c7a04cc20706de 0x196001871900ca 0x3e182800f0619 0x17c156411f8516)) (q (w 0x1aca02fc17f041a 0x286c36c412388da 0x24944ef8943179a 0xc50489fd13d6) (w 0x8ec093802e824b 0x58442882eb1042 0x2fd448386fb198e 0xcfc4fa898b13be)))) (q (q (q (w 0x1c3450489fd13d6 0xb84001801302f2 0x2409c807d0056 0xa645af866b0d0a) (w 0xb6416682ab05ea 0x6dc02683730546 0x2ee4463402f8006 0x48c063412d9952)) (q (w 0xbc044814d0046 0x4b40e881d7009a 0xb340db82a90366 0x18a011c3730546) (w 0x193a017c17f00be 0x28244fe89eb05c2 0x5342aa405f8006 0x934036406396be))) (q (q (w 0xdcc0098d4b1896 0xca044c07b00fe 0xfcc26440338056 0x163c1f18d0d0ae6) (w 0x48e0098ab70a0e 0xecc02fc02b00bd 0x16fc2e08a130992 0x2cc0918241009a)) (q (w 0xbcc02e86c70022 0xc341cc82950252 0x9441248b5f060a 0x1ec04481b10136) (w 0xa8c154801300fe 0x1552008c00306e6 0x2423c847b09ae 0x6dc01181d900ca))))) (q (q (q (q (w 0xdcc154817f0372 0x482008c0030022 0x2fd449289430326 0x13403e802b13d6) (w 0x3c187829503b2 0x6045e181b3061a 0xa8c15480130022 0x1d12007c00306e6)) (q (w 0x4c0bc81250346 0x460018a030172 0xec2011c11d01e5 0x54208899d078e) (w 0x250c4c589070c4e 0x22244fe89eb13ea 0x33426688210056 0x8c120885101a2))) (q (q (w 0x1cc45af81eb0406 0x1fc044868700da 0x1a5c1b9801302f2 0x56001811d009a) (w 0x3c363807d00c6 0x34c2aa40238006 0x5401186850012 0xc00786c700fa)) (q (w 0x5340fe8008802b 0xa5454f88d50296 0xbc0348091059e 0x2c9a011c3730026) (w 0x241c4d882c51006 0x282419f89df1316 0x15e412080cd0056 0x3dc011868716be)))) (q (q (q (w 0x13400a81a30d8a 0xc007801302f2 0x1fcc0158010802b 0x22400a858f0e8a) (w 0x1b4124824d16be 0x4c007837300fe 0x5401940118006 0x44120873303d6)) (q (w 0x1fc036824d16be 0x224009800f06e6 0x39405d40238006 0x8c2f781e48067) (w 0x7ac00a88d5061e 0x1fc03680110492 0xc009800f06e6 0xb6405c805e8047))) (q (q (w 0xcc26483b30046 0x92404880150d8e 0x90439985c10b7e 0x1b41268b5f0022) (w 0x4c007837300fe 0x2352011c0030112 0x4401182cf052a 0x1fc03682490122)) (q (w 0x4600783730026 0x280c0c480250431 0x1f401589eb124a 0x11e405e87450a12) (w 0x52c0a6800901c2 0xa540328a9f11aa 0x68c36282cf059a 0xbc0348091002a)))))))) (q (q (q (q (q (q (q (w 0x4c1b9800f0022 0x19ac4b640238006 0xc501806505c2 0x1760e4893e8067) (w 0x1fcc02e80b90249 0x5e44fe8a030066 0x47c0f58069002a 0xdcc0078011005e)) (q (w 0xac00180230026 0x432007c0030656 0x1c5c1a889750e5e 0x4c0bc871f16be) (w 0x1bf2008c00319ee 0x1c4078804d17ea 0x560018013150a 0x1492011c72f0215))) (q (q (w 0xd54136821d034e 0xae40b0831b0af2 0x5e44838011021a 0x262c4ef88890d2e) (w 0x1ec400a88030f92 0x1bf4424878b109e 0xb84009802317ea 0x1c8c33f8cf71412)) (q (w 0x2212008c0031286 0x5cc60389430556 0x28241ef8bf50102 0x52439184d3124a) (w 0x4c40c81f9019a 0x1364011867f19ee 0x2aac4f5402f8006 0x249431a89430c72)))) (q (q (q (w 0x3744fa808d02e6 0x26c4607814d0e26 0x7e406684ed09a6 0x136401782b5133a) (w 0x33dc4c5802313be 0x972017c0030cfe 0x4ec3e1831906ba 0x16d4240816b02ae)) (q (w 0x1f2440187b11816 0x54427815f02b6 0xb8437e8b45056e 0x8d40b989251286) (w 0x15e40a6871301ba 0x25c4c5870d1112 0x7e43918a090532 0x9425840158006))) (q (q (w 0xc5c37e884f0fe2 0x2d7c60789751362 0x1c8c5048bf5002a 0x4c4ce89df03f2) (w 0xc04b898b0cfe 0x28245fa8524802b 0xc0098179044a 0x26c455889ea8067)) (q (w 0x17600189c3133a 0x8c397813d03bd 0x76a011c0030cfe 0x8c33f8a4501d2) (w 0x77a02fc6590e46 0xac4c58cf7012e 0x532031c0030cfe 0x1965af8083048a))))) (q (q (q (q (w 0x1a60a687131795 0x1fec33f80650535 0x19600185550006 0x1b66508bc112d5) (w 0x241a03dc0030535 0x277c504897508c6 0x1b144d8407f8006 0x241c0088b270107)) (q (w 0xac044c00300c6 0x5e42a282c51006 0x19fc38f85790026 0x18e403d81f90656) (w 0x124001835100be 0xc19d404980ca 0x1fa412c816a811b 0xfc2be802701da))) (q (q (w 0x16dc2de8b23008e 0xe44362811b1362 0x241c008831702c2 0x22244f5897513ea) (w 0x1fc4403875d0056 0x1514427885310aa 0x1fec08c869700da 0x234024807b03f2)) (q (w 0x8c031863900ca 0xcac001801302f2 0x135a024c00300be 0x1c4c53c8637086a) (w 0x7e40098173011e 0x204154406d819a 0x524492409187be 0xbc4a180151556)))) (q (q (q (w 0xe24011867f00da 0x197432d863900c6 0xc032897513d6 0x12401589f50536) (w 0x12600185550006 0x1fa032c07706f9 0xc49289070586 0x135c1a880cd0056)) (q (w 0x8c031801302f2 0x19433f871f00be 0x53438f80630712 0x2d7c14d40658cfe) (w 0x19fc0a6806500db 0x8840ea40658006 0x11ac30d86330d66 0xe2433f83df08e2))) (q (q (w 0x1de001804900c6 0x19403b808100f5 0x19633f814d0e3e 0x1de03280490be9) (w 0x17c04685450655 0xc00981790046 0x27ac0958974811b 0x237442787b10056)) (q (w 0x2ca4001838900fa 0x201c044409b8006 0x28244ba87a110a6 0x26c0b987190056) (w 0x1c7c2bc807b011a 0x1dc33f805f00c6 0xc011833b0006 0x19fc03280771026)))))) (q (q (q (q (q (w 0x10440a9852880cb 0xc3c31980f50dfa 0x53403482071a06 0x2fd4036801302f2) (w 0x4c011805f1412 0xc33f804901b6 0x1242bc806c8093 0x5ea024c0030cfe)) (q (w 0x5d40f6818b035e 0x15f43f480ed02d6 0x2ac05180270b7a 0x346c0b08b270772) (w 0x241c023803f0962 0x26c414d81490236 0x21244fa88890712 0x214c403884f0fe2))) (q (q (w 0xfa44ef89750f42 0x2fd436280698006 0x20a036c0031412 0x1fc4036899d170a) (w 0x1244ba87a1109e 0x19403181790d2e 0x28245fa89eb13be 0xc009802300be)) (q (w 0x4406e8c0e8093 0x1944ba807b03f2 0x532036c0030092 0x19433f8b5f0132) (w 0x1a4017801480ef 0x1dc4ba806d0022 0x2fd4024807b03f2 0x5e434b8a0913d6)))) (q (q (q (w 0x17c01180630026 0x46015800300ca 0x4e3298a1b1599 0x4600180110aa9) (w 0x284a00ac0030b66 0xc30b40238006 0x12600189ea805f 0x27d202fc0030c29)) (q (w 0xc48340658006 0x1b6001894280d3 0x284203bc0031361 0xc4e140838006) (w 0x236001899c8113 0x282204cc0030e89 0xc501409b8006 0x2ce00189fc8147))) (q (q (w 0x222205dc0031315 0xc4ef40bd8006 0x386001892481b7 0x137a072c0030aad) (w 0xc30540e98006 0x3ce00184ac81db 0xb8207ac0030b65 0xc19f40f78006)) (q (w 0x3fe00180fe8217 0x21a012c0030049 0xc03940878006 0x436001811a80e7) (w 0xd208cc003031d 0xc06e40358006 0x46e00181e481bb 0x2e208ec0030449))))) (q (q (q (q (w 0x220c04640038006 0x2e605180db00ca 0x47e06682d90549 0x184405f872f0035) (w 0xb040da811e8037 0x18c007411f84ee 0x48601580e080c7 0x2f208bc723022d)) (q (w 0x1c9401c41238056 0x12e104804a8073 0x2fa092c5090451 0x15045c240bf8c22) (w 0x4ae398820e8253 0x1ada06bc25101ad 0x1cc4027412d8596 0x27e398809e809f))) (q (q (w 0x2bd2098c7311575 0x1ccc087413586ca 0x4e6320856c821f 0x6f209ec2d50435) (w 0x180c5c141458bbe 0x53e01d80f48297 0x5462f8866d044e 0x5ca0a9c2c104ed)) (q (w 0x22047c08f049e 0x34c3ad4125824a 0x2740284157829a 0x18f405140518e46) (w 0x18ec024409d8166 0x1ea0b1c0b30146 0x59e40c805180a2 0x692085c10b02c6)))) (q (q (q (w 0x33a0adc15f02b6 0xaf403440cf8aa6 0x42e08580f482c7 0x303426881130169) (w 0x1a44040871e816b 0x33405a82750362 0x35c05840b58a22 0x1c9c5ac83690212)) (q (w 0x35e06e8c0e8163 0x64402b808104f1 0x142404640578e5e 0x44e0408cd28213) (w 0x32e06585110641 0x19e4068a8500cd 0x18443a4822f03d1 0x59406540438086))) (q (q (w 0x78c30880408197 0x7bc311416583c2 0x187408580bd0c42 0x5760ae81dc82df) (w 0x5ce020805f03d1 0x5e6268870f099d 0xe341c7815902b9 0x14042c7817882b3)) (q (w 0x5160a2817082bb 0x20620b8c0fb09f1 0xae4070806901ae 0x5ee1e0854882f3) (w 0x38202dc19300b5 0xae40728069023e 0x15343bb411f8176 0x2fe05f815282ff))))))) (q (q (q (q (q (q (w 0x60608381dd032d 0x33c05587f10ee1 0x602055c54101f2 0x6062a0804700c2) (w 0x20740cf8581020d 0x15040c088031002 0x23c0a680b48303 0x57c18a80ab00d2)) (q (w 0x2cc33680c30302 0x23405180bb017a 0x36c2a0806515ba 0x424099408f8076) (w 0x44c034846f0396 0x1b0c59b858f046e 0x255436080770e4a 0x9f408581170072))) (q (q (w 0x45c011881901ea 0x3d4015804900f6 0x122c130803c8073 0x30ba01ec3bf0296) (w 0x18ba055c0af064a 0x324401b804b0446 0xc3c18880f1153e 0x7431c810b051a)) (q (w 0x5fc61984b10336 0x1dc2a08a6f0f5e 0xe406d802300f6 0x2cdc01580bb0092) (w 0x3d4360803b0d86 0x8740c98018803b 0x2b4006801701c6 0x29aa00bc54102c2)))) (q (q (q (w 0x6608a81950646 0x19241e0830102f5 0x3840c981c6806f 0x82c05c80290292) (w 0x504034876500ea 0x77400c801702aa 0x11c0328037017a 0xec2a080610176)) (q (w 0x206405580db0146 0x1e7c3e48803105e 0x1ec03b8541003a 0x12401c80db0046) (w 0x1b0c59b802b0176 0x5e36080f50076 0x4a404681491031 0x1ec03b8a6f0033))) (q (q (w 0xec024803901b6 0x1a407281210d82 0x2cdc05d80170572 0x7601580f50d86) (w 0x234245803d0b79 0x1f6c40188190292 0xae40908069003a 0x1ec01b801701ca)) (q (w 0x1b0c59b80a30046 0x1b0403b85410176 0x3d401d803901b6 0x59c015804900ca) (w 0x16c070401781ea 0x2cdc406807b0292 0x234041810d0176 0x19406d807709da))))) (q (q (q (q (w 0x6ac04884d2803b 0x3940c98263038a 0x1ec0a480cd01c2 0x28c011801d0f3e) (w 0x136402480bb166e 0x13b40468083021a 0x20c02880db00ee 0x1b0401c802b002e)) (q (w 0x285a00bc0f50d86 0x2a6c073401d8a22 0x76066801d0196 0x352014c187002d) (w 0xde00b872705a6 0xe60b483670745 0x3d401ecb2b00f5 0xdc03d404b802e))) (q (q (w 0xde40c804b01ea 0x1dc03485411831 0x38445186c1027a 0x11ec01d80db006e) (w 0x2d6439383690e32 0x20c5fe404b802e 0x3d2028c0db00ee 0x340a7405b82ce)) (q (w 0xdc07082bd01b6 0x3d2006c02b00da 0x2b5c085800d0052 0x1240c9805b0006) (w 0xac036803701c2 0xc36080768007 0x12c05840038056 0x3d403d8819021e)))) (q (q (q (w 0x16c0158037002e 0x1240c9800300d2 0xac036803701c2 0x2bc44740038d86) (w 0x10a006c32f0ab6 0x206200bc27b05ce 0x1340784029846e 0xa60148068806f)) (q (w 0x3c418e8079015a 0x1cbc085807b001e 0x26c07a803b0022 0xc015807700da) (w 0x5e00b82de8087 0x6d445582c10bf1 0x1cf4169803902ca 0x1c02025c27b0016))) (q (q (w 0xda026c28f154a 0x42c04d885d063a 0x1ea01bc0030022 0x2b440c8069017e) (w 0x152c02780f7009a 0x42c04d80770076 0x136001806d0022 0x46402e823700f5)) (q (w 0x42c01b80e1009a 0xec008872f0a96 0x1b4024809b01ea 0x10c015806500ee) (w 0x16415940378006 0x8bc0df80550ade 0x3a402580390496 0x5c16f800b04f6)))))) (q (q (q (q (q (w 0xaac02184d90c22 0x2e39e803700f6 0xaf407a810300d1 0xac036800b01c2) (w 0x1082005c0370556 0x38403480bf0036 0x2c05d80e50572 0xdc03d802b00da)) (q (w 0x7040a9400b8006 0x22408f873d02da 0x2c046811909ba 0x10c01b82ab00f6) (w 0x2e015806d00ee 0x3d403d809f1031 0x3840a48088802f 0x99c36985d5011a))) (q (q (w 0x12400280651646 0x1a440780150216 0x1544570884f0fda 0x36c04d806d00ee) (w 0xc01580bb0016 0x295c2f08064800b 0x6340ca813901de 0x223c13680a7039e)) (q (w 0x2084002803b001a 0x5457080b310a2 0x2f400b80bb01ee 0x36c2a8806d0092) (w 0xac04d80770016 0x8fc0bb400d8006 0x149c23282c901f6 0x4740198137033e)))) (q (q (q (w 0x21243af878b013e 0x2cc078831d0e02 0xec00880630216 0x2f41c480f50e1a) (w 0x2c06d855100da 0xa64015809b00ee 0x6200ac00300f6 0xec034884f0fe2)) (q (w 0x1415c8ae101c2 0x1ec00a80bb01ca 0x1dc06d8551001a 0xac04d804900da) (w 0x31c2002c0030016 0x534606400b832a 0x114c0fd8051021a 0x346c26c82d3001e))) (q (q (w 0xc04d803b00ee 0x3407b8890801b 0x73c070807300f6 0x203c3f88a8f04ce) (w 0x1b450e86f9109e 0xec2a580650c8e 0x28c001809b00ee 0x4341ee829c801b)) (q (w 0x13641b4801d04de 0x37413b8148802b 0x5405d82b900d2 0xa2407088191a36) (w 0x203c3f88a8f04ce 0x287437c8025109e 0x152c02480650c8e 0xaac04d80770076))))) (q (q (q (q (w 0x8c006807b0006 0x12403680a301e6 0x262002c0050056 0xc04d400d8006) (w 0x6600181a0802b 0x3b200dc0030479 0xc03e401d8006 0xe60018084806f)) (q (w 0x3a021c0030235 0xc019400f8006 0xe001807e8067 0x12e0db81350671) (w 0x7dc03a813f0a49 0x4ec3d380c9087a 0x2840ba817d0002 0x12c0788073063a))) (q (q (w 0x1a41d380c517a2 0x1ec06b8369102a 0x151403680bd00ca 0x28c30e80150076) (w 0x63440c83b30022 0x1e2c59f85db01c2 0x1ec400588330ebe 0x213c4288849101e)) (q (w 0x28c3238031143a 0xec2a2806d0022 0x7c40784001802a 0x19b4007802d0c46) (w 0x2f4032807b02a2 0x2cc085803b002a 0x191425580970146 0x6342ec80150166)))) (q (q (q (w 0x1b4000810b0bb6 0x20cc410878b1032 0x213c4288849101e 0x1240028001045a) (w 0x5407a803b0a8a 0x1ea000c02b01b6 0x44006881903f2 0xd541ab81448017)) (q (w 0xc0788c8717a2 0x49c06b800f00d2 0x9a4070806500f6 0x208442787b1101e) (w 0xec2a28ae110a2 0x2cc085801501b6 0xec2a2826d032a 0x442001c01501b6))) (q (q (w 0xd0c0198527001e 0x1e2c0058003023a 0x9b44248195031a 0x405d80f715c2) (w 0x15140368049000a 0x36c00a80f50076 0x4401140018056 0x2e04b80228007)) (q (w 0x3e407e81950201 0x149c00780f114c6 0x2f408e83430066 0x36c00a803b0a8a) (w 0x321c01a402d8166 0x1a40f8841d02e2 0x35c3118a5701e2 0x1ec09385e1001e))))))))) (q (q (q (q (q (q (w 0x42c01d801500ca 0x9b4070818d0166 0x2c05d80f704d2 0x20843af878b005a) (w 0x213c42888490f62 0x140008003045a 0xec2a2806d0092 0xac06d801501ea)) (q (w 0xde4029801e8003 0x8dc177802106d2 0x1cbc40c807b0a02 0xe002800101ea) (w 0x2e2c885090ba1 0x1bc005814718e5 0xacc40a400b893e 0x31a00fc3dd07be))) (q (q (w 0x27c09880930802 0xe447d827b0e62 0xa5c1d1801b025e 0x203c13380e104f6) (w 0x151418e8701109e 0x36c08580f10092 0xda4015801500ca 0x2cdc01d82ab0e62)) (q (w 0x1ec07a8011001e 0x5e405d401b8006 0x1400d802b01ca 0x3d459b800300f6) (w 0x3d4095807a8037 0xae401440218036 0x1cbc010802b0176 0x1ec07a8b370036)))) (q (q (q (w 0x58c03640038006 0x37c002401b857e 0x9c2010c369102a 0x7ec00740298a86) (w 0x142400f84ce805b 0x1be42a589a68067 0x95c58740359782 0x3d401e80008073)) (q (w 0x7c014403d9032 0xda4155826f0a06 0x5ca00fc03d00f6 0x8400f808d0072) (w 0x1401e807b0556 0x3840c286470046 0x5403280b70326 0x12400180a30076))) (q (q (w 0x20bc40c802b00da 0x124011864700ce 0xc01e80a300da 0xac06d801501ea) (w 0xa7c12b8b9c803f 0xda402486470046 0x7ec059866d0e66 0x3c418e80a300ca)) (q (w 0x7c00180f3005a 0xac00a806d00f6 0x20642c780328043 0x8400d80e1003e) (w 0xf403d802b01e6 0x140417787608053 0x36404481b50b1e 0xa402f80410dae))))) (q (q (q (q (w 0x8400d80e100aa 0xc00280f306d2 0x7c01e807b0556 0x6200dc02b00ca) (w 0x11c41a881590872 0x88c004871f08ba 0x29fc06980030182 0x262c78501099e)) (q (w 0x284054882102dd 0x1cc33681f310a2 0x2740598043003a 0x1c403487c90012) (w 0x4142c780f1181e 0x3d459b803b0002 0x6c07b80bb017a 0x19400180a3002a))) (q (q (w 0x35c03440018056 0x407282b901c2 0xac05d80f5166e 0x1ec40c80050036) (w 0x163c397800a8003 0x1607580008007 0xa0a004c6c50001 0x163c286806b0ef6)) (q (w 0x4b2005c16d0e66 0xa8a00ac0010672 0x20402a834b02ae 0x3a200cc0010472) (w 0xe08681190006 0x200dc2cd0001 0x2a0c000401d8596 0x861a58000803f)))) (q (q (q (w 0x2014c0950001 0x140c00c4001811e 0x19ec0b540198036 0x11c01381070fd2) (w 0xc0b080cf007e 0x1fc405d869700d2 0x49c4298807109e 0x151437c88511042)) (q (w 0x1dc591803b0166 0x12406d80170012 0x3d4008810b00ca 0xe01580370246) (w 0x3c400180051031 0x1dc591808d001e 0x19402480db0012 0xdc07a80110216))) (q (q (w 0x1ea001c07b0056 0xe07a800300ae 0x4601b854b0b05 0x5200bc00304d5) (w 0x15440c80d1018a 0x7c1b4801d0a86 0x36c2a28a1d0766 0x12407a803b03f6)) (q (w 0xdc001802b0046 0x102c0464015802e 0x15e426684cb182a 0x1a402282230e3e) (w 0xec2a280cd01a6 0x206401b80170056 0x201c1d98015005e 0x8c0188853143a)))))) (q (q (q (q (w 0x15141b4801f0092 0x3d401d81fb01b6 0x5c001802b006e 0x16040cf401580f6) (w 0x36c01a80a51092 0x34c03b81250a96 0x7c09a801901e2 0x2cc04e803b001e)) (q (w 0xc01b80170246 0x19b407a807b0056 0x12403280150166 0x5c001802b0046) (w 0x9408c8010803b 0x2cc07a803b00ee 0xac0118049002a 0x1ccc005815d0006))) (q (q (w 0x2e046814301b6 0x19b404e803b003a 0x8c03280150166 0x5c015800301ea) (w 0xecc07f4011806e 0x15143aa821908fe 0x27407a803b01b6 0x19400a80b30cda)) (q (w 0xc07080230092 0x2cac0158017006e 0x7c00280d30052 0x2c03d801101ea) (w 0x19b404e80f50076 0x8c03280150166 0xdc00b80030056 0x4078400b9032)))) (q (q (q (w 0x7e403b810d001e 0x8c07980050032 0x2c00680490c8e 0xdc00b80030056) (w 0xde401040019032 0x4941bd8006801f 0x440c800f0036 0xe42000c02b01e6)) (q (w 0x56c1a880f1062e 0x19cc24480871a96 0xe0c1158b690cd6 0x214442a88330eba) (w 0x342a280310026 0x1b44323802301b6 0x3cc01d80650092 0xdc00580bb04c6))) (q (q (w 0xc00b81230056 0x20cc045840e800f 0x1be450e88510766 0x11400480770a96) (w 0x2c05d80050a12 0xec02486470046 0x384003802f01e6 0xac01b80170002)) (q (w 0xbea000c8190006 0x5c0248077004a 0x4004802b006e 0xac01180f30076) (w 0x7b0006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  intro h58 h59 h64 h114 h115 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464782 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1039,Z4161,Z1039,Z1039⟩,Z1841,Z2662⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3927 u115 115),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1213,Z2016,Z2835⟩,⟨⟨Z609,(R Z4026 u115 115),Z609,Z609⟩,Z1462,Z2250,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u65 Z830 65),Z4094,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1583,Z2386,Z3425⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3806,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1086 70),(R Z1875 u5 5),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z424,Z3958,Z424,Z424⟩,(R (R Z1370 u89 89) u123 123),Z2059,(R Z2885 u64 64)⟩,⟨⟨(R u6 Z650 6),Z4043,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1491,Z2275,Z3291⟩,⟨⟨Z892,Z4112,Z892,Z892⟩,Z1637,Z2425,Z3512⟩⟩,⟨⟨⟨Z164,Z3863,Z164,Z164⟩,(R u71 Z1139 71),(R u6 Z1920 6),Z2758⟩,⟨⟨Z474,Z3980,Z474,Z474⟩,Z1391,(R u122 Z2160 122),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u7 Z706 7),Z4059,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1518,Z2330,Z3314⟩,⟨⟨Z964,Z4128,Z964,Z964⟩,Z1710,Z2467,Z3602⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3904,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1178,(R u7 Z1967 7),Z2788⟩,⟨⟨Z552,Z4006,Z552,Z552⟩,Z1414,Z2227,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z758,Z4075,Z758,Z758⟩,Z1562,Z2358,Z3351⟩,⟨⟨Z998,Z4145,Z998,Z998⟩,Z1783,(R u59 Z2599 59),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1048,Z4165,Z1048,Z1048⟩,Z1848,Z2666⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3933,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1283,Z2025,Z2846⟩,⟨⟨Z616,Z4030,Z616,Z616⟩,(R Z1478 u125 125),Z2254,Z3200⟩,⟨⟨Z849,Z4098,Z849,Z849⟩,Z1587,Z2411,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1095 70),Z1884,Z2729⟩,⟨⟨Z433,Z3964,Z433,Z433⟩,(R (R Z1374 u89 89) u123 123),Z2063,Z2894⟩,⟨⟨(R u70 Z667 70),Z4047,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1496,(R Z2300 u61 61),Z3295⟩,⟨⟨(R Z897 u114 114),(R Z4116 u114 114),(R Z897 u114 114),(R Z897 u114 114)⟩,(R u1 Z1647 1),Z2433,Z3545⟩⟩,⟨⟨⟨Z190,Z3873,Z190,Z190⟩,(R u71 Z1148 71),(R u70 Z1938 70),Z2765⟩,⟨⟨Z506,Z3988,Z506,Z506⟩,Z1395,(R Z2165 u105 105),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R u71 Z721 71),Z4063,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1530,Z2334,Z3318⟩,⟨⟨Z978,Z4132,Z978,Z978⟩,Z1724,Z2482,Z3615⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3909,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1190,(R u71 Z1988 71),(R Z2805 u114 114)⟩,⟨⟨Z574,Z4012,Z574,Z574⟩,Z1419,Z2231,(R u122 Z3092 122)⟩,⟨⟨Z775,Z4080,Z775,Z775⟩,Z1567,Z2362,Z3373⟩,⟨⟨Z1003,(R Z4149 u114 114),Z1003,Z1003⟩,Z1799,Z2649,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,Z1852,Z2692⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3941,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1293 u25 25) u58 58),Z2038,(R Z2855 u115 115)⟩,⟨⟨Z625,Z4035,Z625,Z625⟩,Z1482,Z2258,Z3246⟩,⟨⟨Z858,Z4102,Z858,Z858⟩,(R Z1611 u64 64),Z2415,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3828,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1103 70),Z1892,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z450,(R Z3968 u115 115),Z450,Z450⟩,Z1379,(R (R Z2138 u41 41) u58 58),Z2907⟩,⟨⟨(R u70 Z674 70),Z4051,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1506,Z2317,Z3299⟩,⟨⟨Z925,Z4120,Z925,Z925⟩,(R (R Z1687 u105 105) u113 113),Z2450,Z3566⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3877,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1155 71),(R u70 Z1946 70),Z2770⟩,⟨⟨Z516,Z3994,Z516,Z516⟩,Z1405,(R (R Z2219 u105 105) u123 123),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R u71 Z729 71),Z4067,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,Z2341,Z3325⟩,⟨⟨Z982,Z4137,Z982,Z982⟩,(R Z1743 u114 114),Z2486,Z3619⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3916,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1196,(R u71 Z1997 71),Z2811⟩,⟨⟨Z578,Z4016,Z578,Z578⟩,Z1424,Z2236,Z3096⟩,⟨⟨Z787,Z4085,Z787,Z787⟩,Z1572,Z2377,Z3380⟩,⟨⟨Z1019,(R Z4153 u115 115),Z1019,Z1019⟩,Z1828,Z2653,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3787,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1069 6),Z1863,(R (R Z2696 u114 114) u115 115)⟩,⟨⟨(R u65 Z399 65),Z3950,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1322,Z2048,Z2878⟩,⟨⟨Z633,Z4039,Z633,Z633⟩,Z1486,Z2266,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z868,(R Z4107 u115 115),Z868,Z868⟩,Z1626,Z2420,Z3491⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,(R u7 Z1118 7),Z1905,Z2753⟩,⟨⟨Z460,Z3974,Z460,Z460⟩,Z1387,(R Z2143 u58 58),Z2911⟩,⟨⟨Z686,Z4055,Z686,Z686⟩,Z1512,(R Z2326 u125 125),Z3308⟩,⟨⟨(R Z947 u115 115),Z4124,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1701,(R Z2459 u64 64),Z3589⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3896,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1165,(R u70 Z1951 70),Z2781⟩,⟨⟨Z526,Z4000,Z526,Z526⟩,Z1409,Z2223,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z745,(R Z4071 u115 115),Z745,Z745⟩,Z1538,Z2346,Z3335⟩,⟨⟨Z987,(R Z4141 u115 115),Z987,Z987⟩,Z1754,(R (R Z2562 u49 49) u58 58),Z3652⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3922,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1204,(R u71 Z2003 71),Z2818⟩,⟨⟨Z590,Z4021,Z590,Z590⟩,(R (R Z1450 u25 25) u61 61),Z2240,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4089,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1578,Z2382,Z3386⟩,⟨⟨Z1032,(R Z4157 u115 115),Z1032,Z1032⟩,Z1833,Z2658,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,Z4162,Z1041,Z1041⟩,Z1843,Z2663⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3928 u115 115),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1214,Z2019,Z2836⟩,⟨⟨Z610,Z4027,Z610,Z610⟩,Z1468,Z2251,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4095 u114 114),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1584,Z2388,Z3433⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3809,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1089 70),Z1880,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z425,Z3959,Z425,Z425⟩,(R (R Z1371 u89 89) u123 123),Z2060,Z2887⟩,⟨⟨Z656,Z4044,Z656,Z656⟩,Z1492,Z2276,Z3292⟩,⟨⟨(R Z894 u114 114),Z4113,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1638,Z2427,Z3517⟩⟩,⟨⟨⟨Z187,Z3864,Z187,Z187⟩,(R u71 Z1142 71),(R u6 Z1921 6),Z2759⟩,⟨⟨Z500,Z3982,Z500,Z500⟩,Z1392,Z2161,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z714 71),Z4060,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1519,Z2331,Z3315⟩,⟨⟨Z970,Z4129,Z970,Z970⟩,Z1715,Z2473,Z3610⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3906,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1181,(R u7 Z1968 7),(R Z2800 u114 114)⟩,⟨⟨Z553,Z4008,Z553,Z553⟩,Z1416,Z2228,(R u122 Z3089 122)⟩,⟨⟨Z761,Z4076,Z761,Z761⟩,Z1564,Z2359,Z3352⟩,⟨⟨Z999,Z4146,Z999,Z999⟩,(R Z1795 u115 115),(R Z2617 u49 49),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3775,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1051 u69 69),Z4166,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1849,Z2667⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3934,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1286,Z2028,Z2847⟩,⟨⟨Z618,Z4031,Z618,Z618⟩,(R (R Z1479 u89 89) u125 125),Z2255,(R Z3208 u125 125)⟩,⟨⟨Z852,Z4099,Z852,Z852⟩,Z1592,Z2412,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1097 70),Z1886,Z2736⟩,⟨⟨Z434,(R Z3965 u114 114),Z434,Z434⟩,Z1375,Z2117,Z2896⟩,⟨⟨(R u70 Z668 70),Z4048,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1497,Z2304,Z3296⟩,⟨⟨Z898,(R Z4117 u115 115),Z898,Z898⟩,(R u65 Z1670 65),Z2434,Z3550⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3874,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1150 71),(R u70 Z1940 70),Z2766⟩,⟨⟨Z507,Z3990,Z507,Z507⟩,Z1402,Z2203,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u71 Z723 71),Z4064,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1531,Z2335,Z3319⟩,⟨⟨Z979,(R Z4133 u114 114),Z979,Z979⟩,Z1730,Z2483,Z3616⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3910,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1191,(R u71 Z1991 71),Z2806⟩,⟨⟨Z575,Z4013,Z575,Z575⟩,Z1420,Z2233,(R u122 Z3093 122)⟩,⟨⟨Z781,Z4082,Z781,Z781⟩,Z1569,Z2363,Z3375⟩,⟨⟨Z1004,(R Z4150 u114 114),Z1004,Z1004⟩,Z1820,Z2650,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3782,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1060 6),Z1854,Z2693⟩,⟨⟨Z368,Z3944,Z368,Z368⟩,(R Z1295 u58 58),Z2042,Z2856⟩,⟨⟨(R Z627 u69 69),Z4036,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1483,Z2259,Z3247⟩,⟨⟨Z860,Z4103,Z860,Z860⟩,(R Z1612 u64 64),Z2416,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,Z1895,(R Z2750 u125 125)⟩,⟨⟨Z451,Z3970,Z451,Z451⟩,Z1381,(R (R Z2140 u41 41) u58 58),Z2908⟩,⟨⟨(R u70 Z676 70),Z4052,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1508,(R (R Z2323 u105 105) u125 125),Z3300⟩,⟨⟨Z926,Z4121,Z926,Z926⟩,Z1693,Z2453,Z3568⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3878,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1156 71),(R u70 Z1947 70),Z2771⟩,⟨⟨Z519,Z3995,Z519,Z519⟩,Z1406,(R (R Z2220 u105 105) u123 123),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R u71 Z730 71),Z4068,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1535,Z2342,Z3328⟩,⟨⟨Z983,Z4138,Z983,Z983⟩,(R Z1744 u114 114),Z2487,Z3620⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3918,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1198,(R u71 Z1999 71),Z2812⟩,⟨⟨Z579,Z4017,Z579,Z579⟩,Z1427,Z2237,(R Z3103 u123 123)⟩,⟨⟨Z789,Z4086,Z789,Z789⟩,Z1573,Z2379,Z3382⟩,⟨⟨Z1022,(R Z4154 u115 115),Z1022,Z1022⟩,Z1829,Z2654,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3801,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1073 6),Z1866,(R (R Z2697 u114 114) u115 115)⟩,⟨⟨(R u65 Z405 65),Z3952,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1353,Z2049,(R Z2880 u64 64)⟩,⟨⟨(R u6 Z635 6),Z4040,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1487,Z2267,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z870,Z4109,Z870,Z870⟩,Z1634,Z2421,Z3495⟩⟩,⟨⟨⟨Z161,Z3860,Z161,Z161⟩,(R u7 Z1124 7),(R u6 Z1909 6),Z2754⟩,⟨⟨Z468,Z3976,Z468,Z468⟩,Z1388,Z2154,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u7 Z688 7),(R Z4056 u114 114),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1513,(R (R Z2327 u105 105) u125 125),Z3309⟩,⟨⟨(R Z949 u115 115),(R Z4125 u114 114),(R Z949 u115 115),(R Z949 u115 115)⟩,Z1704,(R Z2460 u64 64),Z3591⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3898,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1172,Z1952,Z2782⟩,⟨⟨Z527,(R Z4002 u114 114),Z527,Z527⟩,Z1410,Z2224,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z749,Z4072,Z749,Z749⟩,Z1559,Z2348,Z3337⟩,⟨⟨Z991,Z4142,Z991,Z991⟩,Z1773,(R (R Z2563 u49 49) u58 58),Z3653⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3924,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1207,(R u71 Z2004 71),Z2819⟩,⟨⟨Z596,Z4022,Z596,Z596⟩,(R (R Z1451 u25 25) u61 61),Z2241,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4090,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1579,Z2383,Z3388⟩,⟨⟨Z1034,Z4158,Z1034,Z1034⟩,Z1835,Z2659,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1043,Z4163,Z1043,Z1043⟩,Z1846,Z2664⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3930,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1269,Z2022,Z2840⟩,⟨⟨Z612,Z4028,Z612,Z612⟩,(R (R Z1476 u89 89) u125 125),Z2252,(R u122 Z3196 122)⟩,⟨⟨Z845,(R Z4096 u115 115),Z845,Z845⟩,Z1585,Z2409,Z3434⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3816,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1091 70),Z1881,(R Z2724 u61 61)⟩,⟨⟨Z428,Z3960,Z428,Z428⟩,(R (R Z1372 u89 89) u123 123),Z2061,Z2890⟩,⟨⟨(R u70 Z661 70),Z4045,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1493,(R (R Z2297 u41 41) u61 61),Z3293⟩,⟨⟨(R Z895 u114 114),Z4114,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1639,Z2430,Z3519⟩⟩,⟨⟨⟨Z188,Z3866,Z188,Z188⟩,(R u71 Z1144 71),(R u6 Z1925 6),Z2760⟩,⟨⟨Z503,Z3984,Z503,Z503⟩,Z1393,(R u122 Z2162 122),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u71 Z717 71),Z4061,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1528,Z2332,Z3316⟩,⟨⟨Z973,Z4130,Z973,Z973⟩,Z1720,Z2479,Z3611⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3907,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1184,(R u7 Z1974 7),(R Z2801 u114 114)⟩,⟨⟨Z556,Z4009,Z556,Z556⟩,Z1417,Z2229,(R u122 Z3090 122)⟩,⟨⟨Z771,Z4077,Z771,Z771⟩,Z1565,Z2360,Z3353⟩,⟨⟨Z1001,(R (R Z4147 u114 114) u115 115),Z1001,Z1001⟩,(R Z1796 u115 115),Z2647,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1053 u69 69),Z4167,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1850,Z2690⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3936,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1291 u25 25) u58 58),Z2033,(R Z2853 u115 115)⟩,⟨⟨Z619,Z4033,Z619,Z619⟩,(R (R Z1480 u89 89) u125 125),Z2256,Z3211⟩,⟨⟨Z854,Z4100,Z854,Z854⟩,(R Z1609 u64 64),Z2413,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3826,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1100 70),Z1889,Z2742⟩,⟨⟨Z437,(R Z3966 u114 114),Z437,Z437⟩,Z1376,Z2130,Z2903⟩,⟨⟨(R u70 Z670 70),Z4049,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1499,Z2306,Z3297⟩,⟨⟨Z907,Z4118,Z907,Z907⟩,(R u65 Z1673 65),Z2435,Z3563⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3875,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1152 71),(R u70 Z1941 70),Z2767⟩,⟨⟨Z510,Z3992,Z510,Z510⟩,Z1403,Z2214,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u71 Z726 71),Z4065,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1532,Z2336,Z3320⟩,⟨⟨Z980,(R Z4134 u115 115),Z980,Z980⟩,Z1741,Z2484,Z3617⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3912,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1193,(R u71 Z1993 71),Z2807⟩,⟨⟨Z576,Z4014,Z576,Z576⟩,Z1421,Z2234,(R u122 Z3094 122)⟩,⟨⟨Z784,(R Z4083 u114 114),Z784,Z784⟩,Z1570,Z2365,Z3376⟩,⟨⟨Z1006,(R Z4151 u114 114),Z1006,Z1006⟩,Z1824,Z2651,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3783,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1063 6),Z1857,(R (R Z2694 u114 114) u115 115)⟩,⟨⟨(R u1 Z370 1),Z3946,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u122 Z1308 122),Z2043,(R Z2857 u115 115)⟩,⟨⟨(R Z628 u69 69),Z4037,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1484,Z2260,Z3257⟩,⟨⟨Z863,Z4105,Z863,Z863⟩,(R Z1613 u64 64),Z2418,Z3477⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1110,(R Z1900 u69 69),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z457,Z3972,Z457,Z457⟩,Z1382,(R (R Z2141 u41 41) u58 58),Z2909⟩,⟨⟨(R u70 Z677 70),Z4053,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1509,(R Z2324 u105 105),Z3302⟩,⟨⟨Z929,Z4122,Z929,Z929⟩,Z1696,(R Z2456 u64 64),Z3569⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3879,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1158,(R u70 Z1949 70),Z2776⟩,⟨⟨Z521,Z3996,Z521,Z521⟩,Z1407,(R Z2221 u123 123),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R u71 Z732 71),Z4069,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1536,Z2343,Z3331⟩,⟨⟨Z984,Z4139,Z984,Z984⟩,(R Z1745 u114 114),Z2553,Z3632⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3919,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1200,(R u71 Z2000 71),Z2813⟩,⟨⟨Z580,Z4019,Z580,Z580⟩,Z1428,Z2238,Z3158⟩,⟨⟨Z790,Z4087,Z790,Z790⟩,Z1575,Z2380,Z3384⟩,⟨⟨(R Z1025 u5 5),(R Z4155 u115 115),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1830,Z2656,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3803,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1074 6),Z1869,Z2700⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3954,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1354,Z2051,(R Z2881 u64 64)⟩,⟨⟨(R u6 Z638 6),(R Z4041 u114 114),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1488,Z2268,(R Z3262 u123 123)⟩,⟨⟨Z872,Z4110,Z872,Z872⟩,Z1635,Z2422,Z3496⟩⟩,⟨⟨⟨Z162,Z3861,Z162,Z162⟩,(R u7 Z1127 7),(R u6 Z1912 6),Z2755⟩,⟨⟨Z472,Z3977,Z472,Z472⟩,Z1389,(R u122 Z2155 122),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u7 Z694 7),(R Z4057 u115 115),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1514,(R (R Z2328 u105 105) u125 125),Z3310⟩,⟨⟨(R Z950 u115 115),(R Z4126 u115 115),(R Z950 u115 115),(R Z950 u115 115)⟩,Z1705,(R Z2461 u64 64),Z3593⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3901,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1174,Z1958,Z2783⟩,⟨⟨Z550,(R Z4003 u115 115),Z550,Z550⟩,Z1411,Z2225,Z3052⟩,⟨⟨Z751,Z4073,Z751,Z751⟩,Z1560,Z2356,Z3339⟩,⟨⟨Z992,Z4143,Z992,Z992⟩,Z1774,(R (R Z2565 u49 49) u58 58),Z3656⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3925 u114 114),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1210,Z2005,Z2832⟩,⟨⟨Z599,Z4024,Z599,Z599⟩,(R (R Z1453 u25 25) u61 61),Z2242,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4091,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1581,Z2384,Z3390⟩,⟨⟨Z1035,Z4159,Z1035,Z1035⟩,Z1837,Z2660,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1045,Z4164,Z1045,Z1045⟩,Z1847,Z2665⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3932,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1280,Z2023,Z2841⟩,⟨⟨Z613,Z4029,Z613,Z613⟩,(R (R Z1477 u89 89) u125 125),Z2253,Z3198⟩,⟨⟨Z847,Z4097,Z847,Z847⟩,Z1586,Z2410,Z3436⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3817,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1093 70),Z1883,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z431,Z3962,Z431,Z431⟩,(R Z1373 u123 123),Z2062,Z2893⟩,⟨⟨(R u70 Z664 70),Z4046,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1494,(R (R Z2299 u41 41) u61 61),Z3294⟩,⟨⟨(R Z896 u114 114),Z4115,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1640,Z2432,Z3524⟩⟩,⟨⟨⟨Z189,Z3868,Z189,Z189⟩,(R u71 Z1146 71),(R u70 Z1935 70),Z2764⟩,⟨⟨Z504,Z3986,Z504,Z504⟩,Z1394,(R u122 Z2163 122),(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨(R u71 Z720 71),Z4062,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1529,Z2333,Z3317⟩,⟨⟨Z977,Z4131,Z977,Z977⟩,Z1721,Z2480,Z3613⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3908,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1186,(R u7 Z1976 7),(R Z2804 u114 114)⟩,⟨⟨Z570,Z4010,Z570,Z570⟩,Z1418,Z2230,(R u122 Z3091 122)⟩,⟨⟨Z772,Z4079,Z772,Z772⟩,Z1566,Z2361,Z3372⟩,⟨⟨Z1002,(R Z4148 u114 114),Z1002,Z1002⟩,(R Z1798 u115 115),Z2648,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1056 u69 69),Z1851,Z2691⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3938,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1292 u25 25) u58 58),Z2034,(R Z2854 u115 115)⟩,⟨⟨Z622,Z4034,Z622,Z622⟩,Z1481,Z2257,Z3245⟩,⟨⟨Z856,Z4101,Z856,Z856⟩,(R Z1610 u64 64),Z2414,Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1102 70),Z1890,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z440,(R Z3967 u115 115),Z440,Z440⟩,Z1377,Z2132,Z2906⟩,⟨⟨(R u70 Z673 70),Z4050,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1500,Z2311,Z3298⟩,⟨⟨Z911,Z4119,Z911,Z911⟩,(R u65 Z1679 65),Z2444,Z3564⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3876,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1153 71),(R u70 Z1944 70),Z2768⟩,⟨⟨Z513,Z3993,Z513,Z513⟩,Z1404,(R (R Z2217 u105 105) u123 123),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R u71 Z727 71),Z4066,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1533,Z2340,Z3321⟩,⟨⟨Z981,Z4136,Z981,Z981⟩,(R Z1742 u114 114),Z2485,Z3618⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3914,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1194,(R u71 Z1994 71),Z2808⟩,⟨⟨Z577,Z4015,Z577,Z577⟩,Z1423,Z2235,Z3095⟩,⟨⟨Z786,(R Z4084 u115 115),Z786,Z786⟩,Z1571,Z2371,Z3378⟩,⟨⟨Z1013,(R Z4152 u114 114),Z1013,Z1013⟩,Z1825,Z2652,Z3708⟩⟩⟩,⟨⟨⟨⟨Z35,Z3784,Z35,Z35⟩,(R u6 Z1067 6),Z1860,(R (R Z2695 u114 114) u115 115)⟩,⟨⟨(R u1 Z373 1),Z3948,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1316 u89 89),Z2045,Z2859⟩,⟨⟨(R Z632 u69 69),Z4038,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1485,Z2264,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z866,(R Z4106 u114 114),Z866,Z866⟩,Z1617,Z2419,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1113 7),(R Z1901 u69 69),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z459,Z3973,Z459,Z459⟩,Z1386,(R (R Z2142 u41 41) u58 58),Z2910⟩,⟨⟨(R u70 Z679 70),Z4054,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1510,(R (R Z2325 u105 105) u125 125),Z3307⟩,⟨⟨Z935,Z4123,Z935,Z935⟩,Z1699,(R Z2458 u64 64),Z3570⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3881,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1163,(R u70 Z1950 70),Z2778⟩,⟨⟨Z522,Z3998,Z522,Z522⟩,Z1408,(R (R Z2222 u105 105) u123 123),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z739,(R Z4070 u114 114),Z739,Z739⟩,Z1537,Z2345,Z3333⟩,⟨⟨Z986,(R Z4140 u114 114),Z986,Z986⟩,Z1746,Z2560,Z3641⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3920,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1202,(R u71 Z2002 71),Z2817⟩,⟨⟨Z583,Z4020,Z583,Z583⟩,(R Z1449 u25 25),Z2239,Z3178⟩,⟨⟨Z792,Z4088,Z792,Z792⟩,Z1576,Z2381,Z3385⟩,⟨⟨(R Z1027 u5 5),(R Z4156 u115 115),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1832,Z2657,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3805,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1077 6),(R Z1874 u5 5),Z2703⟩,⟨⟨Z421,Z3956,Z421,Z421⟩,Z1365,Z2054,(R Z2884 u64 64)⟩,⟨⟨(R u6 Z648 6),(R Z4042 u115 115),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1490,Z2269,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z873,Z4111,Z873,Z873⟩,Z1636,Z2424,Z3509⟩⟩,⟨⟨⟨Z163,Z3862,Z163,Z163⟩,(R u7 Z1130 7),(R u6 Z1918 6),Z2756⟩,⟨⟨Z473,Z3978,Z473,Z473⟩,Z1390,(R u122 Z2157 122),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u7 Z701 7),Z4058,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1516,Z2329,Z3313⟩,⟨⟨Z951,Z4127,Z951,Z951⟩,Z1707,Z2464,Z3596⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3902,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1176,(R u7 Z1962 7),Z2787⟩,⟨⟨Z551,(R Z4004 u115 115),Z551,Z551⟩,Z1412,Z2226,(R u59 Z3061 59)⟩,⟨⟨Z755,Z4074,Z755,Z755⟩,Z1561,Z2357,Z3341⟩,⟨⟨Z995,Z4144,Z995,Z995⟩,Z1777,(R Z2567 u58 58),Z3658⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3926 u114 114),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1212,Z2011,Z2834⟩,⟨⟨(R Z601 u5 5),(R Z4025 u114 114),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1457,Z2243,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4092,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1582,Z2385,Z3422⟩,⟨⟨Z1037,Z4160,Z1037,Z1037⟩,Z1839,Z2661,Z3756⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
