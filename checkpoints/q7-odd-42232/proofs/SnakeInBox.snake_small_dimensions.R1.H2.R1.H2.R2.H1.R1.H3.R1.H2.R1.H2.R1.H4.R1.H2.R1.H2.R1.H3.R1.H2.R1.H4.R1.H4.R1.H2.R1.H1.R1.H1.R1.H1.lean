import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s1835596 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 7449862223) (lf 1917034) (lf 141841429446674)) (node (lf 14966595743) (lf 1144036915530023070) (lf 14966595743) (lf 14966595743)) (node (lf 97318524526761) (lf 8855513644349823500462) (lf 97318524526761) (lf 97318524526761)) (node (lf 69823350956079) (lf 3490135) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 1695903) (lf 14430134419) (lf 1695903) (lf 1695903)) (node (lf 1351717) (lf 1044962122311188646) (lf 1351717) (lf 1351717)) (node (lf 101167016476820) (lf 17181769912) (lf 101167016476820) (lf 101167016476820)) (node (lf 11806208975238511067168) (lf 3187075) (lf 11806208975238511067168) (lf 11806208975238511067168))) (node (node (lf 47830836387863) (lf 999917878962176198) (lf 47830836387863) (lf 47830836387863)) (node (lf 89464347826477860678565896) (lf 16175145129) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1515703) (lf 140754603065566) (lf 1515703) (lf 1515703)) (node (lf 1630279) (lf 139648178307096) (lf 1630279) (lf 1630279))) (node (node (lf 120407194820755) (lf 999920078253867162) (lf 120407194820755) (lf 120407194820755)) (node (lf 11879686309) (lf 15906726061) (lf 11879686309) (lf 11879686309)) (node (lf 1548349) (lf 3211535) (lf 1548349) (lf 1548349)) (node (lf 58829979607107) (lf 109963645616186) (lf 58829979607107) (lf 58829979607107)))) (node (node (node (lf 13020446866) (lf 16040714443) (lf 131956831289446) (lf 13020446866)) (node (lf 12819095703) (lf 15504007331) (lf 12819095703) (lf 12819095703)) (node (lf 1532083) (lf 13577312605488510992432) (lf 1532083) (lf 1532083)) (node (lf 140200686117023) (lf 3359079) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 10403094675) (lf 14832672917) (lf 10403094675) (lf 10403094675)) (node (lf 1368103) (lf 7584161895) (lf 1368103) (lf 1368103)) (node (lf 1396149973103861798) (lf 17248919741) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 9445602264933595545760) (lf 3383707) (lf 9445602264933595545760) (lf 9445602264933595545760))) (node (node (lf 118209782210711) (lf 1777753) (lf 118209782210711) (lf 118209782210711)) (node (lf 8560118009301034107016) (lf 1630363545496281130) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1581241) (lf 17249067201) (lf 1581241) (lf 1581241)) (node (lf 127008023060679) (lf 1376296) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 981871590655615122) (lf 14832853149) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 15906218149) (lf 1957999) (lf 15906218149) (lf 15906218149)) (node (lf 1548475) (lf 3457321) (lf 1548475) (lf 1548475)) (node (lf 981897982156300482) (lf 1572928) (lf 981897982156300482) (lf 981897982156300482)))) (node (node (node (lf 13423149193) (lf 62127843418185) (lf 139654083887216) (lf 13423149193)) (node (lf 35736342749209) (lf 1892455) (lf 35736342749209) (lf 35736342749209)) (node (lf 12282388643) (lf 1859763) (lf 12282388643) (lf 12282388643)) (node (lf 140200551833759) (lf 3506535) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 12013756563) (lf 120960373522580) (lf 12013756563) (lf 12013756563)) (node (lf 127004935774371) (lf 7584161865) (lf 127004935774371) (lf 127004935774371)) (node (lf 855785096552530070) (lf 17181671612) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 15235326147) (lf 3539327) (lf 15235326147) (lf 15235326147))) (node (node (lf 963870386419851410) (lf 14564384921) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 102815948431523) (lf 1071986469458493610) (lf 102815948431523) (lf 102815948431523)) (node (lf 12953526425) (lf 2105537) (lf 12953526425) (lf 12953526425)) (node (lf 1035941177416278210) (lf 102266795671606) (lf 1035941177416278210) (lf 1035941177416278210))) (node (node (lf 14832345243) (lf 69825364451415) (lf 14832345243) (lf 14832345243)) (node (lf 11745452199) (lf 69826572574767) (lf 11745452199) (lf 11745452199)) (node (lf 12953559213) (lf 3506487) (lf 12953559213) (lf 12953559213)) (node (lf 15906480331) (lf 139650862661696) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 1679533) (lf 1728707) (lf 1679533) (lf 1679533)) (node (lf 11476967587) (lf 128108608643271) (lf 11476967587) (lf 11476967587)) (node (lf 12685041813) (lf 17248886969) (lf 12685041813) (lf 12685041813)) (node (lf 9371810785588751483038) (lf 3441009) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 1253525) (lf 1540279456911376406) (lf 1253525) (lf 1253525)) (node (lf 127005875298467) (lf 16175145191) (lf 127005875298467) (lf 127005875298467)) (node (lf 35737953558553) (lf 210015244632126) (lf 35737953558553) (lf 35737953558553)) (node (lf 13490495683) (lf 105563317338136) (lf 13490495683) (lf 13490495683))) (node (node (lf 7969822190145161560200) (lf 14564270233) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1053937981860438178) (lf 7584194667) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 105016045559963) (lf 3547567) (lf 105016045559963) (lf 105016045559963)) (node (lf 7969930299079227113608) (lf 128655075131446) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 14832345237) (lf 140202699579551) (lf 14832345237) (lf 14832345237)) (node (lf 16040583343) (lf 131407411994831) (lf 16040583343) (lf 16040583343)) (node (lf 1564735) (lf 3522881) (lf 1564735) (lf 1564735)) (node (lf 15906480325) (lf 131955757547606) (lf 15906480325) (lf 15906480325))))) (node (node (node (node (lf 1335443) (lf 14966989007) (lf 1966192) (lf 1335443)) (node (lf 10671579287) (lf 1144036915261587614) (lf 10671579287) (lf 10671579287)) (node (lf 1080961229026328744) (lf 9372026984762365821102) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 69823350956063) (lf 3539287) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 1695919) (lf 14698569923) (lf 1695919) (lf 1695919)) (node (lf 11342749859) (lf 1071984270166769830) (lf 11342749859) (lf 11342749859)) (node (lf 103366039732372) (lf 17181638840) (lf 103366039732372) (lf 103366039732372)) (node (lf 141300197744829) (lf 3219847) (lf 141300197744829) (lf 141300197744829))) (node (node (lf 47832447000599) (lf 999917878962176150) (lf 47832447000599) (lf 47832447000599)) (node (lf 6789194545579406164104) (lf 15638012073) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12953526455) (lf 140754603065534) (lf 12953526455) (lf 12953526455)) (node (lf 56630687899719) (lf 100066832859176) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 120409073901723) (lf 990912328639266970) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685025453) (lf 16175177933) (lf 12685025453) (lf 12685025453)) (node (lf 35738222026797) (lf 3522841) (lf 35738222026797) (lf 35738222026797)) (node (lf 120410282221763) (lf 1523770) (lf 120410282221763) (lf 120410282221763)))) (node (node (node (lf 40134926082057) (lf 14966972615) (lf 139653412798566) (lf 40134926082057)) (node (lf 14966579351) (lf 15772442787) (lf 14966579351) (lf 14966579351)) (node (lf 1466531) (lf 13577312605488242360368) (lf 1466531) (lf 1466531)) (node (lf 105015911309471) (lf 3408231) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 10403111059) (lf 120960776290500) (lf 10403111059) (lf 10403111059)) (node (lf 56628003282983) (lf 7047274569) (lf 56628003282983) (lf 56628003282983)) (node (lf 1396149973103861782) (lf 17248788669) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 9445602263833815416992) (lf 3408255) (lf 9445602263833815416992) (lf 9445602263833815416992))) (node (node (lf 819742003801809042) (lf 48934106505241) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 58827831894059) (lf 130307900137643) (lf 58827831894059) (lf 58827831894059)) (node (lf 12416524441) (lf 17249067249) (lf 12416524441) (lf 12416524441)) (node (lf 127007486173379) (lf 126455112319016) (lf 127007486173379) (lf 127007486173379))) (node (node (lf 4093911069) (lf 1810637) (lf 4093911069) (lf 4093911069)) (node (lf 15906349229) (lf 62129856929895) (lf 15906349229) (lf 15906349229)) (node (lf 12685107373) (lf 3359031) (lf 12685107373) (lf 12685107373)) (node (lf 1053955576194228418) (lf 126456722931776) (lf 1053955576194228418) (lf 1053955576194228418)))) (node (node (node (lf 147339658756124) (lf 131955422773452) (lf 147339658756124) (lf 147339658756124)) (node (lf 88521290514584) (lf 1612349146718330950) (lf 88521290514584) (lf 88521290514584)) (node (lf 12282388627) (lf 1728691) (lf 12282388627) (lf 12282388627)) (node (lf 7084410014100092207262) (lf 3539303) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 14161240211) (lf 120960776175764) (lf 14161240211) (lf 14161240211)) (node (lf 127005338443943) (lf 7584161833) (lf 127005338443943) (lf 127005338443943)) (node (lf 828762948696850582) (lf 15839494332) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 13624729795) (lf 92369177608216) (lf 13624729795) (lf 13624729795))) (node (node (lf 1253401) (lf 14564384969) (lf 1253401) (lf 1253401)) (node (lf 129205167038635) (lf 1062978719843958954) (lf 129205167038635) (lf 129205167038635)) (node (lf 12416524441) (lf 3195139) (lf 12416524441) (lf 12416524441)) (node (lf 1035945575865442498) (lf 105565330604086) (lf 1035945575865442498) (lf 1035945575865442498))) (node (node (lf 12684894365) (lf 69825364418591) (lf 12684894365) (lf 12684894365)) (node (lf 12819226795) (lf 69826438324327) (lf 12819226795) (lf 12819226795)) (node (lf 12953559197) (lf 3522871) (lf 12953559197) (lf 12953559197)) (node (lf 14027432133) (lf 1638472) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 13691617436) (lf 1728659) (lf 13691617436) (lf 13691617436)) (node (lf 15235063971) (lf 131407277777095) (lf 15235063971) (lf 15235063971)) (node (lf 12684927125) (lf 17248755897) (lf 12684927125) (lf 12684927125)) (node (lf 9371810785588483047582) (lf 3457393) (lf 9371810785588483047582) (lf 9371810785588483047582))) (node (node (lf 1286293) (lf 122610110881991) (lf 1286293) (lf 1286293)) (node (lf 1035927981531652258) (lf 15638257865) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 31339772715033) (lf 210015244501054) (lf 31339772715033) (lf 31339772715033)) (node (lf 13758931139) (lf 1245208) (lf 13758931139) (lf 13758931139))) (node (node (lf 1269787) (lf 1777817) (lf 1269787) (lf 1269787)) (node (lf 11879686315) (lf 7584194637) (lf 11879686315) (lf 11879686315)) (node (lf 855787295844221098) (lf 3178765) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8560262138234951729288) (lf 131953610063926) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 14832607389) (lf 1144036915530088654) (lf 14832607389) (lf 14832607389)) (node (lf 62126769446959) (lf 131407411994799) (lf 62126769446959) (lf 62126769446959)) (node (lf 35738356244535) (lf 3547567) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906611405) (lf 139652339056726) (lf 15906611405) (lf 15906611405))))) (node (node (node (node (lf 1597587) (lf 13893198023) (lf 2080894) (lf 1597587)) (node (lf 12819095707) (lf 15772475619) (lf 12819095707) (lf 12819095707)) (node (lf 1080969475564880044) (lf 9372026984762097385646) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 69823216705591) (lf 3514795) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 13825851550) (lf 14698569875) (lf 13825851550) (lf 13825851550)) (node (lf 11611218085) (lf 1071983720075411622) (lf 11611218085) (lf 11611218085)) (node (lf 103366442385556) (lf 15571026104) (lf 103366442385556) (lf 103366442385556)) (node (lf 141300197744801) (lf 3416479) (lf 141300197744801) (lf 141300197744801))) (node (node (lf 118208171548823) (lf 972895731106496662) (lf 118208171548823) (lf 118208171548823)) (node (lf 8560118005452542083208) (lf 1080992019110232232) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12416639145) (lf 140754602934462) (lf 12416639145) (lf 12416639145)) (node (lf 127007083520195) (lf 105564391079976) (lf 127007083520195) (lf 127007083520195))) (node (node (lf 120409073868947) (lf 1810651) (lf 120409073868947) (lf 120409073868947)) (node (lf 15906250925) (lf 16175177901) (lf 15906250925) (lf 15906250925)) (node (lf 12685107373) (lf 3375401) (lf 12685107373) (lf 12685107373)) (node (lf 129207314784459) (lf 131953878499386) (lf 129207314784459) (lf 129207314784459)))) (node (node (node (lf 11275534473) (lf 16040714439) (lf 131957099724906) (lf 11275534473)) (node (lf 14966841503) (lf 1053968771877191842) (lf 14966841503) (lf 14966841503)) (node (lf 1466515) (lf 13577312604388730732592) (lf 1466515) (lf 1466515)) (node (lf 140200551866543) (lf 3424615) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 12013723795) (lf 120960776290452) (lf 12013723795) (lf 12013723795)) (node (lf 56628540153895) (lf 7047274537) (lf 56628540153895) (lf 56628540153895)) (node (lf 105015777091751) (lf 17181802716) (lf 105015777091751) (lf 105015777091751)) (node (lf 13356277955) (lf 3441023) (lf 13356277955) (lf 13356277955))) (node (node (lf 963857191877664914) (lf 14564384969) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 58827831861283) (lf 1071986469458690250) (lf 58827831861283) (lf 58827831861283)) (node (lf 1515689) (lf 17249067201) (lf 1515689) (lf 1515689)) (node (lf 127008023044291) (lf 131952670539816) (lf 127008023044291) (lf 127008023044291))) (node (node (lf 10537361557) (lf 1810589) (lf 10537361557) (lf 10537361557)) (node (lf 11879702699) (lf 69826572574827) (lf 11879702699) (lf 11879702699)) (node (lf 12685107357) (lf 3424567) (lf 12685107357) (lf 12685107357)) (node (lf 13758980293) (lf 128655746220096) (lf 13758980293) (lf 13758980293)))) (node (node (node (lf 1417373) (lf 1761491) (lf 1417373) (lf 1417373)) (node (lf 105563922088092) (lf 1612349146718330918) (lf 105563922088092) (lf 105563922088092)) (node (lf 12550824083) (lf 15168323762) (lf 12550824083) (lf 12550824083)) (node (lf 9371810785588751548590) (lf 3391851) (lf 9371810785588751548590) (lf 9371810785588751548590))) (node (node (lf 1220629) (lf 1540282755513507910) (lf 1220629) (lf 1220629)) (node (lf 127005875314855) (lf 7047028777) (lf 127005875314855) (lf 127005875314855)) (node (lf 855785096552431766) (lf 2089087) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8338874188302428700867) (lf 100065759117336) (lf 8338874188302428700867) (lf 8338874188302428700867))) (node (node (lf 84628054252196339615170568) (lf 14564384921) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 129205167022243) (lf 1071985919098699946) (lf 129205167022243) (lf 129205167022243)) (node (lf 1531963) (lf 3219847) (lf 1531963) (lf 1531963)) (node (lf 128106595147973) (lf 1490998) (lf 128106595147973) (lf 128106595147973))) (node (node (lf 14832378013) (lf 140202699612375) (lf 14832378013) (lf 14832378013)) (node (lf 12819226791) (lf 69826438291503) (lf 12819226791) (lf 12819226791)) (node (lf 1548461) (lf 3391803) (lf 1548461) (lf 1548461)) (node (lf 15906513101) (lf 131954818023496) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 148439304618014) (lf 14698602707) (lf 148439304618014) (lf 148439304618014)) (node (lf 11476983971) (lf 1071984270166999238) (lf 11476983971) (lf 11476983971)) (node (lf 103366442500260) (lf 15638143161) (lf 103366442500260) (lf 103366442500260)) (node (lf 1581121) (lf 3482023) (lf 1581121) (lf 1581121))) (node (node (lf 1237015) (lf 122609976631495) (lf 1237015) (lf 1237015)) (node (lf 89464347826477860678582308) (lf 15638257833) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 35737953443865) (lf 1720444884026638398) (lf 35737953443865) (lf 35737953443865)) (node (lf 13758963909) (lf 126454038577176) (lf 13758963909) (lf 13758963909))) (node (node (lf 120409073885339) (lf 14564270233) (lf 120409073885339) (lf 120409073885339)) (node (lf 11611234469) (lf 7584194605) (lf 11611234469) (lf 11611234469)) (node (lf 855787295844221082) (lf 3195149) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8560262142083443769480) (lf 139650191573046) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 10805829783) (lf 1004422578034032798) (lf 10805829783) (lf 10805829783)) (node (lf 62126769446957) (lf 140203773452495) (lf 62126769446957) (lf 62126769446957)) (node (lf 69823350956091) (lf 3424599) (lf 69823350956091) (lf 69823350956091)) (node (lf 1695823) (lf 1785946) (lf 1695823) (lf 1695823))))) (node (node (node (node (lf 1597603) (lf 14966972619) (lf 128658296356966) (lf 1597603)) (node (lf 14966579355) (lf 15504007363) (lf 14966579355) (lf 14966579355)) (node (lf 1499315) (lf 1974385) (lf 1499315) (lf 1499315)) (node (lf 140200686117039) (lf 3424613) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 10134659219) (lf 14832787605) (lf 10134659219) (lf 10134659219)) (node (lf 94569275629730) (lf 1908841) (lf 94569275629730) (lf 94569275629730)) (node (lf 1499191) (lf 17248919773) (lf 1499191) (lf 1499191)) (node (lf 9445602264933595545776) (lf 3359103) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 118209782145171) (lf 999917878962077846) (lf 118209782145171) (lf 118209782145171)) (node (lf 8560118009301034123400) (lf 1630363545496281162) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12416639129) (lf 2105599) (lf 12416639129) (lf 12416639129)) (node (lf 127007486189767) (lf 109962437656616) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 837756402579759250) (lf 14832853197) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12684992677) (lf 1080994218401956012) (lf 12684992677) (lf 12684992677)) (node (lf 12685107357) (lf 3424553) (lf 12685107357) (lf 12685107357)) (node (lf 129207314768067) (lf 139650460008506) (lf 129207314768067) (lf 129207314768067)))) (node (node (node (lf 13423018121) (lf 16040845519) (lf 139653681234026) (lf 13423018121)) (node (lf 8191210140627843104918) (lf 1603340847951675428) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12550856883) (lf 1859795) (lf 12550856883) (lf 12550856883)) (node (lf 140200551833775) (lf 3457383) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 14161207443) (lf 118761350267028) (lf 14161207443) (lf 14161207443)) (node (lf 100616656707747) (lf 62129454243881) (lf 100616656707747) (lf 100616656707747)) (node (lf 855785096552530086) (lf 17181802684) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 13624713411) (lf 3473791) (lf 13624713411) (lf 13624713411))) (node (node (lf 963870386017198226) (lf 1777879) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 129204361732267) (lf 1071986469458690218) (lf 129204361732267) (lf 129204361732267)) (node (lf 1515673) (lf 2105585) (lf 1515673) (lf 1515673)) (node (lf 963883583378350274) (lf 139649252048936) (lf 963883583378350274) (lf 963883583378350274))) (node (node (lf 12684861595) (lf 1826911) (lf 12684861595) (lf 12684861595)) (node (lf 12819243183) (lf 69826572574823) (lf 12819243183) (lf 12819243183)) (node (lf 1581245) (lf 3473719) (lf 1581245) (lf 1581245)) (node (lf 14832738507) (lf 131954281152576) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 1679517) (lf 1794259) (lf 1679517) (lf 1679517)) (node (lf 105563922071704) (lf 1612345848116068390) (lf 105563922071704) (lf 105563922071704)) (node (lf 12416606357) (lf 17248887001) (lf 12416606357) (lf 12416606357)) (node (lf 9371810785588751548574) (lf 3375473) (lf 9371810785588751548574) (lf 9371810785588751548574))) (node (node (lf 1220755) (lf 1540282755513507862) (lf 1220755) (lf 1220755)) (node (lf 127005338427555) (lf 62129453998121) (lf 127005338427555) (lf 127005338427555)) (node (lf 35737953558569) (lf 210015244632158) (lf 35737953558569) (lf 35737953558569)) (node (lf 1613893) (lf 102264782405656) (lf 1613893) (lf 1613893))) (node (node (lf 7969822186296669536392) (lf 1777865) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 837765199746654370) (lf 1941613) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1414164371881811994) (lf 3482023) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 128107668906181) (lf 126456051843126) (lf 128107668906181) (lf 128107668906181))) (node (node (lf 12684861589) (lf 140202699579599) (lf 12684861589) (lf 12684861589)) (node (lf 16040452263) (lf 140203773485287) (lf 16040452263) (lf 16040452263)) (node (lf 1548445) (lf 3440961) (lf 1548445) (lf 1548445)) (node (lf 14832738501) (lf 1753174) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 1433759) (lf 14430134467) (lf 1433759) (lf 1433759)) (node (lf 15235080355) (lf 1071984270166999206) (lf 15235080355) (lf 15235080355)) (node (lf 103366442500244) (lf 17181769944) (lf 103366442500244) (lf 103366442500244)) (node (lf 11806208975238779568176) (lf 3449251) (lf 11806208975238779568176) (lf 11806208975238779568176))) (node (node (lf 47830433718291) (lf 122609976631447) (lf 47830433718291) (lf 47830433718291)) (node (lf 89464347826477860678582280) (lf 128108608430249) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12416639145) (lf 141304358756543) (lf 12416639145) (lf 12416639145)) (node (lf 112163609419970) (lf 128653061865496) (lf 112163609419970) (lf 112163609419970))) (node (node (lf 102815008776339) (lf 999920078253867210) (lf 102815008776339) (lf 102815008776339)) (node (lf 15906218155) (lf 15906726093) (lf 15906218155) (lf 15906218155)) (node (lf 846779546229620890) (lf 3162383) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8560262142083443753096) (lf 105565599039546) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 12819112095) (lf 1144036915530088606) (lf 12819112095) (lf 12819112095)) (node (lf 62126769446953) (lf 140203773452463) (lf 62126769446953) (lf 62126769446953)) (node (lf 69823350956087) (lf 3473751) (lf 69823350956087) (lf 69823350956087)) (node (lf 5436465223) (lf 1884262) (lf 5436465223) (lf 5436465223))))))
set_option maxRecDepth 65536 in
private def p1835596 : Prog := (q (q (q (q (q (q (q (q (w 0xb32209c0b50541 0x7220ac1b1035e 0xe8c1b0441786c2 0x6000801d06a6) (w 0xce21a9c1c90481 0xc4420943a3830a 0xb8416f801a8827 0xdae1d4836a8833)) (q (w 0xd7220dc2eb0529 0xd841aac01306aa 0xd86133801a86bb 0x98220ec0ad0251) (w 0xe741c7441f80ca 0xcb2210c36f071f 0xbac1ff442383e2 0x109e07c8024884b))) (q (q (w 0x109a164c2d90591 0x93c1214427841a 0x7bc2114243842a 0x41c0a0813283df) (w 0x85412682448847 0x10ae1cf83ac8853 0x50c191437d86fa 0x10b60a683248287)) (q (w 0x6a217c13f0265 0x524190417182e2 0x10ce12783228863 0x5721abc35706d1) (w 0x4240ae436982d2 0x10d60bf812882bb 0x80619d82010671 0xce221bc2c30859)))) (q (q (q (w 0xdac1b2442b8856 0xb96172801a8873 0x9221dc1410645 0xbf41a0443d81ea) (w 0x70c11a443f84ee 0x110e17782928883 0xd9a172c2e305c9 0x5bc1984367873e)) (q (w 0x111e0a08324888b 0x6a224c1ad03a1 0x70c14942e385c6 0x5dc0ba82e28897) (w 0x30607f80c085c7 0x8d2226c14f0645 0x5fc19d423586fa 0x1146142829c889f))) (q (q (w 0xa72229c14f0641 0x9a41b041c7838e 0xfd415a83cc86c3 0xfee12783fa856b) (w 0xad415882b3078d 0x5c60b98170856b 0xb920b9c02d0095 0xb96198832f04da)) (q (w 0x4a1e3c21704c1 0xd7400e401386b6 0x4a4215836c86b7 0xd3c190435d82fe) (w 0x5ec09544558572 0x41c08e44578086 0xbcc14944598282 0xd661ac837888b7))))) (q (q (q (q (w 0xc821bcc0b90549 0xbb419b445d829a 0xc2607f830888bf 0x2fa230c043046d) (w 0x1414640bf81fe 0xe141b844638006 0xe7c1c643718702 0xdb2233c3ad08cb)) (q (w 0x2b414a436d873e 0x95612a844c88d3 0x48a231c4630629 0xbac149446b806e) (w 0xe5e1d4839688db 0x8541a943a7874e 0xea60be833886a7 0xe6a237c2150481))) (q (q (w 0x5a40c9439b873a 0x11c61c7837e873b 0xd4a1b9c37b06e5 0xe7c1c3424d849a) (w 0xe1e17b834086a7 0xd02186c0ff0619 0x6bc0f5439f868e 0xd7e1d0835e83d7)) (q (w 0x8b21d0c06f04c5 0xa8a239c215049e 0x4a211dc23b087a 0x11d609b812982f6) (w 0x6621cec16f0739 0x9ac00d4477811a 0x2c1f9447984da 0xe3202ac0550792)))) (q (q (q (w 0x9cc19d438d8856 0x65c00f819484e7 0x1bc0f7801a832b 0xcc41e3825f01d6) (w 0xb9a0cbc21704ca 0xf4a215c017002a 0xe8c19c847b82fa 0x11fe0c2815688fb)) (q (w 0x4ba240c2b30611 0xcc2314483816a 0xe261cb83888067 0x56a19bc2f3066d) (w 0x37c06c439781ba 0x761af801c88c7 0x98a1afc3a50729 0xe9c19c42cb8596))) (q (q (w 0x36e06d8104872b 0xda20f5c1ed03d5 0xc401943698212 0xce1c283808063) (w 0xdd21b1c37b06c5 0x3b406d4375874a 0x3b6154844281b7 0xdee16680df05a9)) (q (w 0x95c1c0c2bb0649 0x47c07380a6870b 0x43401b83a58242 0x1e411543a78006) (w 0x4dc1da4443845e 0x4e41d943b5827a 0x4721d9c3b50786 0xed608583150136)))))) (q (q (q (q (q (w 0xa721e1c4250801 0x6e40ec4425850e 0x121e045804c890b 0x9ee13f802104f5) (w 0x9fe145810b0629 0x912244c01f0505 0x7c04583050536 0x9ee13d820f0502)) (q (w 0xf4214dc1850675 0x19a245c3df089e 0xbac163448d810e 0xcec14d847a858f) (w 0x5f40c283d288f7 0x11ee23d848a830b 0xdee16a837b01ad 0xa92245c023040e))) (q (q (w 0x20404940b7816e 0x80c10581dc8103 0x9dc13c80248407 0x33e06782d0891f) (w 0x10141fe827107ed 0x5460a883228923 0x542249c2bb063d 0x51c191415184b6)) (q (w 0xae4190414784b6 0x125610681ce8573 0x100a24bc24f063d 0xe8224cc3ff05de) (w 0x7e40df801b035e 0x994116823104ae 0x12321d0c0eb042e 0x6c0f782630052)))) (q (q (q (w 0x85c0cb83a100ee 0x994198832d01d6 0x7be10381ea832f 0x124a1d0c419065d) (w 0x5ec1ee449b84a6 0xbb4200449d87e2 0x854117449f8806 0x128e04382628943)) (q (w 0x44c08881e70011 0x85c132831504be 0x128c12f41e7850a 0x6b40ea81be8947) (w 0x12960be833a83ab 0x98a1c0c25d0701 0x99411644a783da 0x7b40df44a9842e))) (q (q (w 0x11220d7c1af0957 0xdea256c2450416 0xa24004437b8622 0x20c02544af850e) (w 0x12ce0a0812e8963 0x4bc013818b0099 0x118a0c5c1410846 0x5760ae815f01e6)) (q (w 0x6a0e9c1ad03a5 0x5dc00d44b583f2 0x11c414b417582ea 0x12de01c811e88e3) (w 0x81c13144b9829e 0x15c03e8094840f 0x54c19144bb80b2 0x1160228094897b))))) (q (q (q (q (w 0x1ae0d0806b033d 0x99404ac2170461 0x12fe15e83248463 0xce2028c07d00a1) (w 0x3e40cd407d85da 0x128612884a08983 0x8da261c2710675 0x20c026423784e2)) (q (w 0x131617b83428107 0x47c091814d014d 0x132614282a4898f 0x24a038c07100d1) (w 0x1d419844cb80ea 0x1bc03344cd82de 0x133e0fc81be80df 0x13207ec0fd06b5))) (q (q (w 0xbc243435b8112 0x85c10383c6890f 0xdc01d8068840f 0xbfc0c3834289a3) (w 0x2cc14f44d38692 0x10640bb83308167 0x135e08484b689ab 0x1ee0fd807b0035)) (q (w 0x136610a824f0455 0x136e0a6814f0019 0x6a26ec0eb0035 0x4740b3c16502ce) (w 0x1dc26e44df8212 0x12aa26ec121023a 0x4240ad44ab882a 0x51419044e182d2)))) (q (q (q (w 0x7740e981de89c7 0xbc016831489cb 0x139e0d884ce805f 0x98a0d8c1b1037d) (w 0x1940af44e980ca 0x2c09e80c080cb 0x89420f40c1856e 0x3ee07d80fc856f)) (q (w 0x120207ec1b303a1 0x10d20e8c2ed072a 0x2b414a839306e6 0x4a09bc137055a) (w 0x41c259401385ba 0xe4e083831485bb 0x8cc1168219037d 0xd261a48444872b))) (q (q (w 0xcca057c0af025d 0x264053441f82d2 0x20e0158082814f 0x12c20e3c1c70049) (w 0x81407e402b8056 0x10d617b84c881fb 0xce205bc289016d 0x83c24544b185e6)) (q (w 0x43e087818a8917 0x109a0c5c06d0035 0x3e418044278112 0xab415483cc8967) (w 0xaa41fa44c98526 0xbcc09b44eb8556 0x13b602e815e826f 0x7a2277c0050099))))))) (q (q (q (q (q (q (w 0xcb2278c2050366 0x5d41d044d589aa 0x35a133c26704d2 0xb34168828b01e6) (w 0x9a6013804a81af 0x4cc1508427053d 0x13ce20c82ce884f 0x4aa27ac2210095)) (q (w 0xffa095c46d0842 0xfba236c3d5015a 0x48a27bc41102fe 0x13e60ba832f01d2) (w 0x1d425b83130459 0x1c2039c03900e6 0x1c60af815b010a 0x12de0af808500d1))) (q (q (w 0x125614f84950541 0x5d2051c0a30239 0x13ee197832d04d6 0xc92171c2e505c6) (w 0xb961618257028a 0xb12237c24f08dd 0x1136229844d04ba 0x11cc26c80770969)) (q (w 0x114e05a813280ef 0x31c06280e10209 0xbec17c802481c3 0xafc0e28412820b) (w 0x63c0c88024896b 0x128601c84a089fb 0x11e40ba80a50249 0x128401c822d03ee)))) (q (q (q (w 0xc44090412584a2 0x81c0f5826284a3 0x3d40cd44a1842e 0x13b60b384ec81eb) (w 0x28a27fc2890629 0x56419940a3829a 0xf22281c2070a03 0x75c116446d88da)) (q (w 0x5c03382068a0b 0x140c0038003037e 0x1b403345078042 0xc103822d00db) (w 0x141c0eb8021042e 0x3cc16742078a06 0x126419c42cf81f2 0x5c28281be8a07))) (q (q (w 0xc250806700da 0x5e00f8217000e 0x5c033c28b059d 0x23404283c6802f) (w 0xa2c00b80248517 0x14042504017840e 0x940338017078f 0x1b200bc2070516)) (q (w 0x89400440678052 0x2b420d406d8446 0x4860838120840f 0xcb403383170951) (w 0xf1e1e3828b0942 0xf2220dc0230325 0xffc20083d5040e 0x43423545018806))))) (q (q (q (q (w 0x13a611284e888d7 0x35a233c4670961 0x8b2067c0f9019e 0x12ac00481d7006e) (w 0x85c07c80cf082a 0x141200bc017078e 0x97c13081af00ce 0xcfc0cc40cf842e)) (q (w 0xccc19680cf0346 0x6a00bc28b002e 0x5ac0b68159094e 0x5e00b82170666) (w 0x5a067c1670245 0x3e41a0401784ca 0x42c086800881af 0x33e08480ce81f3))) (q (q (w 0x43620482f30819 0x43417782ed080d 0xe9c0288056821b 0x21c033405180b2) (w 0x22043c25f04c6 0x5fc1e84027804e 0x29408e415987be 0x186030800882d7)) (q (w 0x5b61ff844b07e5 0x4fe083813f0239 0x11d20d1c49d07cd 0x26c1d241d7815a) (w 0x41c0a08121062a 0x7ac01080668137 0x19e10b80870942 0x7ae10b80870459)))) (q (q (q (w 0x7aa131c0230911 0xc5c199817503da 0x107c0f5c265065a 0x59c1cb80ce83db) (w 0x7b40fb822906c2 0x5e0f580170212 0x7ae1f5817f07ad 0xfb20f6c4f707b5)) (q (w 0xf62145c3d902fe 0x7b2176c3ed089e 0x7b619d82ed08be 0xc0a0b3c16702b5) (w 0x10840eb42ed841e 0xfc41ee83e7040e 0xbce20583cf081e 0x33c08480dd02cd))) (q (q (w 0x6160c281a282cf 0x252032c11500c9 0x3740534115806e 0x2ac17a8294814f) (w 0xcfe0ba83328157 0xe5e08484ed0035 0x59405281090239 0x2be08880ae878f)) (q (w 0x13521e8c2170455 0xb2c1cb426784ce 0x824182405d80ba 0x36c08084f305a6) (w 0x38c061410185c2 0x34c03240e381ce 0x7c4043809480cb 0xcb40b4817503f2)))))) (q (q (q (q (q (w 0x25613282170662 0xd0a073c2750681 0x7c1804275831e 0x6d400442cb8042) (w 0xb320dac20d0412 0x8420d41e583ca 0xb4e2158332841b 0xfbc1ed81d70799)) (q (w 0x1402543018812 0x53c12d8050860b 0x9c1d240518072 0x434175840e872f) (w 0xc5404f80e287af 0x4aa071c10b076a 0xb640e8412b8272 0x100409b83d483a3))) (q (q (w 0x4de20283c907d2 0x115a192c1530649 0x50419041398272 0x102c15482f287b3) (w 0x1ee075807a85e7 0xf4211fc23f090d 0x5540c243d184ca 0x6160d284cc82ab)) (q (w 0x1da0d2c28906f1 0x42c051407781d6 0x3ae14883d68147 0x19a085c2150249) (w 0x640b340678452 0x2ae15680aa824b 0x13e20aec10902b9 0xcd40f641678032)))) (q (q (q (w 0x17602e801a83db 0xb5416781f109e1 0x10f4152802501e6 0x131421f834104f2) (w 0x39e17b80e7050a 0x3aa03bc07b00ed 0x52c08540eb860e 0x42e157820681e7)) (q (w 0x84a0a5c2ab0895 0xb0c271420783ea 0x12041c4846884f3 0xdc409c42a98552) (w 0xb0c19242ab88c2 0xb7c02e425d84ba 0x2202ec361083e 0x1760b4805d00ca))) (q (q (w 0xf22032c10d0679 0xb3e201840103a2 0xa2a075c0eb0551 0x1940f58065066e) (w 0xf2c16c848083d7 0x119c22d428b8812 0xfac14584068553 0xebc232839b0992)) (q (w 0x7ae08681eb075a 0x84a145c30107c9 0x76e0ee81db03e6 0xfa41ea81d70791) (w 0xabc18441d787c6 0x824102829c83bb 0x81624f840483e7 0xa8414e80f70605))))) (q (q (q (q (w 0x82c107829c81ef 0x84e0a783808413 0x2d40a284270905 0x2ce17d80b28543) (w 0x12f2157c14d078d 0x95c21b42d584b6 0x74e0e981da85f7 0x38204ac3470129)) (q (w 0x44427f40b5816a 0xae61a582b881c3 0x33c0b280dd02bd 0xd1c18f40cf8212) (w 0xf5409483e882cb 0x1bc169848c8253 0x52c1fb40318062 0xa1415e80b280df))) (q (q (w 0xd540b1819e8297 0x5ec1f440fb81f6 0xe920b1c3e307aa 0x75c1ff417b8512) (w 0x73e0d981ce83af 0x6a169c2bd08b9 0x47c26f803b01d2 0xd4419743018212)) (q (w 0x1cc02c430382de 0x1ce01d814f04b6 0x9f613e80950505 0xa8614282bd0541) (w 0xcac0ba81bd0465 0x13ea0dec4b90072 0xaac1ee431f80f6 0x4e16d80128557)))) (q (q (q (w 0xb06160834f092d 0x8b4002826b037d 0x11ba16dc2690096 0xb6c010808b0892) (w 0x90a192c24f042a 0x5341914335895a 0x85419a4337849e 0x107c0cc4335849e)) (q (w 0x9ac0fc8023015e 0x7540d684490012 0x2bc011847683ab 0x5c20f80090502) (w 0x6a00bc1f90376 0xec00b817502d6 0x754120810708e6 0xaf419a80470092))) (q (q (w 0xd1c1a882c30632 0x5e1278215066e 0x5c23c832b02d5 0xb0c19a8325020e) (w 0x5e15e83370632 0x103c0d1812b07b9 0x11e20883f10816 0xeb4232829307fd)) (q (w 0x11f2057c47b0093 0x11c08683e30092 0xefc0aa82a8808f 0x11c1e083bd076e) (w 0x11bc06181c10202 0x5cc00f808b0176 0xd441a382c1007a 0x38c1578443054e)))))))) (q (q (q (q (q (q (q (w 0x29409f8215001e 0xc64195816b0622 0xaf412782c3066e 0x11e00b84d908f2) (w 0xb34202810d015d 0x9bc13d81c101fa 0xc440238243048a 0xabc052816b027e)) (q (w 0xf4423c832b064e 0x93c10a801709b2 0xa9c1a883470582 0xaf419b83190586) (w 0x22c16d401781e6 0x11e10a82450482 0x5e12780170859 0x1260d1815502b1))) (q (q (w 0x57c0ad80850981 0x240588494814b 0x2be1878223044a 0xf541dd813907c5) (w 0x8a409140bb87d2 0x1641a880448187 0x53c039803900ae 0x7dc2394045849e)) (q (w 0xb7c0f24057845e 0x6ac072810280b3 0x38e0c481870996 0x6a41a280750101) (w 0xd1c22640e381c6 0xc0c0b7834901c6 0x76a071c3470292 0xaec12680f38406)))) (q (q (q (w 0x138207ec24f0392 0x1a400f808501b2 0xdc01d82df02ba 0x28c0b5811f0602) (w 0x7e0848169029a 0xec034c4b709c1 0x47408f83a7014e 0xfa2051c10902d2)) (q (w 0x53c26b410186a2 0x4240b480688257 0x4ae0b4812a80d3 0x42403880df08f1) (w 0x4fe0b4832f0662 0x1e600a8079098d 0x6c0ae802902cd 0x42400180790742))) (q (q (w 0x5a4197833103f6 0x1e4132813e80f3 0xffa03cc1690662 0xc541438137826e) (w 0x48c0048141044e 0x34c06e80d1023a 0x9940388479055e 0xd1c1a8810902d2)) (q (w 0x3ac205407180f2 0x7ac1ee8411079e 0x76c12181c104de 0x6c401184af03a6) (w 0x85c1e8819b062a 0xc6418d80630056 0x1a4080800d0282 0xabc18084e102be))))) (q (q (q (q (w 0x6400a82e101be 0xd44095810902d2 0xb5c03c834f068e 0x62a00ac071083e) (w 0xae115822d03f2 0x139426884cf0465 0x86410a8217053e 0x8c103802b061e)) (q (w 0xc6c052819b01ea 0x2140a084db0632 0xa52015c10902be 0xeb423283ff09d6) (w 0x2a4202810d00ca 0xed4004810f084a 0x95c0cd82ed0416 0x9bc1318283062e))) (q (q (w 0x85c12f84d907a2 0x134416f81f103f2 0x214015811f0602 0x5a4270815f02f2) (w 0xd1c1a8812b0212 0x54038841f069e 0x3c4063402b80f2 0x26405382df01b2)) (q (w 0x95c08e8301001e 0x4240b4831b062e 0xd3c1a880db0256 0xec20c406380f2) (w 0x27423184c700cb 0x1a6084816901e2 0x106416f803b0729 0x111c24a8136810b)))) (q (q (q (w 0xc3c10c80a30632 0x13641e8822b003e 0xd4404282e703f2 0x1e420f834f068e) (w 0x28c18c81de810b 0x7d41e8801f001a 0x7e03c812b03f2 0xb9c01d80d5098d)) (q (w 0x1a4042801f0036 0x4240b4802b00c6 0x1c420f8079069e 0xb441674015802a) (w 0x17c0cd802303d2 0x3a406e80cf014a 0x131c0a681410032 0x42401b846b023e))) (q (q (w 0x131a00cc0050006 0x5a41b48029024a 0x7e00a80030212 0x13a408a805d03dd) (w 0xc10b8265056e 0x1012002c015000a 0x40400f81790032 0x541a7835102d2)) (q (w 0x5603c8347000a 0x8aa00cc141023d 0x11e400d833303f2 0x7e17984108037) (w 0x8341a1820f0689 0x9c411a84c28053 0x130c1be82368057 0x17608480868077)))))) (q (q (q (q (q (w 0x10c202fc2b30791 0x6d407b406386a2 0x10ac1974069853a 0x1e6209845280e3) (w 0x21601080230331 0x266110821f0011 0x1e00382890929 0x6a40d580ef0205)) (q (w 0xb2c107827c813b 0x28e1a383450686 0x2960eb84210a01 0x904123802109e9) (w 0x1c2010c0f303b6 0x5f4167407182ee 0xd6c21140a787c6 0x2341a040c785ba))) (q (q (w 0xd3c17140cf8686 0xf0415583f081a3 0x9a411740d387ce 0x90412280470116) (w 0x70c2388440808f 0x122c10581a481ab 0xe1c046827d0052 0x36614284c505ee)) (q (w 0x17206dc2ef06b9 0x25411880690366 0x1760048287042e 0x1a60028101032d) (w 0xa3c158815707c1 0xdd41d6835305b2 0x11fc1ed40dd8756 0xeac1ba80dd07ca)))) (q (q (q (w 0x34c1fd40dd83da 0x254024824901ba 0x58412880a10802 0xc4427381310666) (w 0x16c0db80d10412 0x96c041831b062e 0x254042826f0942 0x11cc251827d06a2)) (q (w 0x95c0d7825f032e 0x85c00280670952 0x128c12f803104ca 0x128410b80d1035e) (w 0x19c254825704ca 0x29c00f4031800a 0x27c27f80c5018e 0x4640f183150012))) (q (q (w 0xca408d8115067e 0x1a41a880d1012a 0x65c18d831709b2 0x85c0028231010e) (w 0x96c12b800f04ca 0x29200fc03107a2 0x13741da845900ba 0x32415a8351022a)) (q (w 0xb9c074831b01ca 0x85c118808703e2 0xc5c132801f0666 0x96c0078005032e) (w 0x34401883d104ae 0x7e0a284be800b 0x132a018c07d0801 0x1260d581a700fe))))) (q (q (q (q (w 0x16e12d8153097d 0x176198826d0741 0x44028804504a9 0x9417c81c6808b) (w 0x4ec1e940518166 0x19e1d983b9078a 0x1a60a4834d0139 0x132017c02f009d)) (q (w 0xc025404d8006 0x12e08980088007 0x22027c21b0011 0xdc004402d805a) (w 0xde088804a8013 0xda025c219009d 0x874057404f896a 0x20e07c839680fb))) (q (q (w 0x28a042c0d101c5 0xd1c1a1408781a2 0x27e0458104813b 0x28e17881810671) (w 0x82052c18304e5 0x3415d81c9088e 0x1352053c253086e 0xc5202ec05d063e)) (q (w 0x13c15040af81f2 0x2ce12b8492809f 0x132062c27f0011 0x31e09784230112) (w 0x38418a82870011 0x2e406340c9820e 0x13ba05cc141020e 0x41c09784230112)))) (q (q (q (w 0x1cc25d40898282 0xa92039c03904b6 0x8340c9843d05fe 0xc140df822e81a7) (w 0x108420e40dd84d2 0xd0c0c6848e81bf 0x41c00c40e18682 0x26e064809a8033)) (q (w 0xea039c14f00e5 0x12c04d40c98496 0x9410582c5034a 0xe7c1a380cf04ea) (w 0x38c12b843a81c7 0xe4a071c2e9068e 0x22411f804d051a 0xfe2075c107085e))) (q (q (w 0xf0c1fa840901aa 0xc8c12480eb0152 0x38c13c82bd028a 0xe7c247826f054e) (w 0xba41a380cf04ea 0x3561028347028e 0x524024c0e50091 0x204198832f00d2)) (q (w 0x54038839d0052 0x122011c023068e 0x8a024c47900f6 0x33c1cf827d008a) (w 0xba4102809d068e 0x8e15d82bd01aa 0x73411e8299015d 0xaec18e804680d3))))))) (q (q (q (q (q (q (w 0x1a405b809904aa 0x8c247834701aa 0x11e1748205073e 0xaf4023800902f5) (w 0x34c1438311016e 0x38406a80cf00d2 0x8c24784d3068e 0xba4102809d073e)) (q (w 0x8c00b82c48047 0x30c001802c808f 0x7040ec8429090a 0x2b41b7838f052e) (w 0xf0c1e683db0516 0xcc400d80e907fe 0x13ec10a820700ee 0xb0c129800d00e2))) (q (q (w 0x35406782a7008e 0x61c1a380e104ee 0xba404e839f091e 0xfaa001c023040a) (w 0x6e1f783ed05d6 0x8141a382550005 0x67400a820c8007 0xc13e80d5013a)) (q (w 0xba41a380cf073e 0xb540244003840a 0x2140a683490606 0x814001801b068e) (w 0x85404d40038046 0x8e00180628037 0x2614382890011 0x9f2016c439017d)))) (q (q (q (w 0x541ec8029092e 0xd1c1cf80cf00c6 0x127c20882e90006 0x10fc11d40478786) (w 0xd1c1cf809d019e 0xc174820502ca 0x82c1514049808e 0x2341908025025a)) (q (w 0xe7c04e8347031e 0x814023800305d2 0x9f400a80288007 0xe7c04e8347011a) (w 0xba402482050006 0x61404940038046 0x5bc0d381ab00fe 0x2011c3510292))) (q (q (w 0x372000c041007e 0x93c23782450116 0xd440a1403f842a 0x44039404184b6) (w 0xe32008c0450082 0x10605582f50302 0xa94120809f0489 0x8ba022c285039a)) (q (w 0xc4c12c80390372 0xa14028403981f2 0x6440264047857e 0x12a2024c42305ba) (w 0x136132833f00ca 0xfa41f9817f0191 0x33400040518086 0x9ac0b840018196))))) (q (q (q (q (w 0x1e058800680c7 0x9f401280d70689 0xf24005802c804b 0xfcc09483bb07d2) (w 0xf22016c0670806 0x4e41b7839b0612 0x2e4025406587d2 0x39423c404b8136)) (q (w 0xcb2011c023088a 0x33a031c32f00c6 0xd1c06880250966 0x5b41fb4025810e) (w 0xd440a8802280cf 0x6f2011c35100c6 0x95c068844d0072 0x37c085403985f6))) (q (q (w 0x1a608880c680c7 0xb12038c34700b9 0x51c12b824f0096 0xffa039c43b07b2) (w 0x20a037c3f300de 0x114400140778112 0xd2c010407b85d2 0xaec24d82530392)) (q (w 0x1fe0f981ce8043 0xa92014c0290049 0x20614384fd0396 0xfa02bc24f00ad) (w 0x15c11781bf035a 0x18a01fc24f042a 0x15e093840102c6 0xa600a83470051)))) (q (q (q (w 0xd1c06882910899 0x18e1dd834705aa 0xe2041c0e701b1 0x461dd80110426) (w 0x11940374039802e 0x5f424c8503075a 0xf8c1ff8063080a 0x97406883e9002a)) (q (w 0x16c01c83bb0022 0xdea008c3bb0022 0x54174807b00fe 0x2d201cc28501a2) (w 0xc5202dc2bd028a 0xeb403e83a90072 0x2ec028836d07fa 0x3c003805b07aa))) (q (q (w 0x14c1f4801507c6 0xfdc20282bd0022 0x1e0a5828501a2 0x23c1308075012d) (w 0x714058806100da 0xba403d826f053e 0x130c1d484a507fa 0x2ec017836d075a)) (q (w 0x1c0278047032a 0xaf40088053050a 0x541f183e902fa 0x1e06883f7080a) (w 0xac01e81c100f1 0x51400f82490076 0xff41d6836d0176 0x100c00380050062)))))) (q (q (q (q (q (w 0xaf4008805301a2 0x541f183e902fa 0xb4a002c3f7080a 0xa2002c005068e) (w 0x14003c34700ba 0x3c2818404801f 0x58c05d836d075a 0xfdc0088053002a)) (q (w 0xb94037400f800a 0xeb42328499001e 0x10141f4817d0a06 0x7e002801507c6) (w 0xb1c11c81e10001 0xe441af80330592 0x19c16b81fd0716 0x13ec06a8401004a))) (q (q (w 0x541f1840300ba 0xa9c1a3809507fa 0xfdc1ff83f30386 0x9e419083230492) (w 0x3c0a2801f068e 0x5c06880050022 0x108c02480768003 0xd1c0398006800b)) (q (w 0x482007c00101a2 0x15405d80a1006a 0xd5c1b183730182 0x5411c837f0706) (w 0x41e4813d00a6 0xe141f9824b07d2 0x20200bc3f70022 0x4cc27e803705fa)))) (q (q (q (w 0xf402183d5026a 0x1403283d4803f 0x14c00a83e305b2 0x70421a80030802) (w 0x441fb801f002e 0x100c0008385056a 0x2ea002c00f0572 0x2fc1b2836b0096)) (q (w 0xfcc00580050152 0xae41c28403056a 0x14c00a83f7001e 0xfa400083c9027a) (w 0xd1c21940058022 0x400d4005800a 0xfc02280c48017 0x2a4200824f042a))) (q (q (w 0x2c007c02d03a2 0x11540538403056a 0x41e4801100a6 0xfa4002840502fa) (w 0x72005c01507c6 0x1ac00981ff0122 0x3b40ee830b0342 0xec4232839b06b2)) (q (w 0x3fc1d483ad075e 0x10406884030932 0x4f400583ff055a 0x5f400880010792) (w 0xf8c1f48005080a 0x1a4013400b802a 0x2f405484230112 0x58400c84590142))))) (q (q (q (q (w 0xdb41ac80bb033e 0x14c1d683b106ce 0xfdc0be8011027a 0x1420280ff0016) (w 0xfa41e4801507c6 0x2ea00bc00100be 0x44029836d03ce 0x1004183850304de)) (q (w 0x124400083c903a2 0x5f41fb80170676 0x101400a83e307d2 0xfca00cc00b000a) (w 0x4c1868211070a 0xddc1cc806b01f6 0x140c20b801d0032 0x5c0518201014a))) (q (q (w 0x4f418380ff00be 0x5f400880010792 0xfdc00a83e307d2 0x1600284050016) (w 0x1600280d10805 0xf8c07e82b5001d 0x400683c907d2 0x344201801100a6)) (q (w 0x140a0801502c6 0xffc23680da8017 0x100c008813d0016 0x41e483e901a2) (w 0x2e002814107aa 0xfc08b80090629 0x3401082150282 0x50400880530002)))) (q (q (q (w 0x260058405000a 0x241ff807100ad 0x4409e800b080a 0xf241f480d10806) (w 0x140a083d50002 0xc6c0264009802a 0xba4142826700b2 0xe8c01885030922)) (q (w 0xeb40b184050536 0x241fb80bb06da 0x541f1801100a6 0x5041ea80d10806) (w 0xad4032400b800a 0xc27d80b305ae 0x2c1a380070106 0x241fb814107aa))) (w 0x400280d10806 0x8c00a83e30022 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1835596 : (runProg 5 (evenMask 217) (s1835596,get4 s1835596 0) p1835596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h48 h58 h64 h112 h114 h123 h125
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u50 := (R (R (R Z4140 u48 48) u112 112) u114 114)
  have u60 := (R u58 (R u57 (R u50 Z2948 50) 57) 58)
  have u62 := (R u58 (R u57 (R u50 Z2951 50) 57) 58)
  have u42 := (R u58 (R u57 (R u50 Z2954 50) 57) 58)
  have u26 := (R u58 (R u57 (R u50 Z2955 50) 57) 58)
  have u90 := (R (R (R Z4055 u26 26) u48 48) u112 112)
  have u106 := (R (R (R Z4115 u42 42) u48 48) u112 112)
  have u124 := (R (R (R Z4144 u48 48) u60 60) u112 112)
  have u126 := (R (R (R Z4145 u48 48) u62 62) u112 112)
  have good : Claims4 f s1835596 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u7 Z1978 7),(R (R Z4142 u48 48) u112 112),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u71 Z721 71),(R Z2432 u112 112),(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1190,Z2855,Z1190,Z1190⟩,⟨Z1543,Z3722,Z1543,Z1543⟩⟩,⟨⟨(R u71 Z312 71),(R u121 Z2106 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z845,(R Z2644 u123 123),Z845,Z845⟩,⟨(R (R u90 Z1319 90) u122 122),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,⟨(R Z1612 u64 64),Z3866,(R Z1612 u64 64),(R Z1612 u64 64)⟩⟩,⟨⟨Z481,(R Z2217 u123 123),Z481,Z481⟩,⟨Z977,(R u124 Z2691 124),Z977,Z977⟩,⟨(R u124 (R u90 Z1405 90) 124),(R (R Z3258 u123 123) u125 125),(R u124 (R u90 Z1405 90) 124),(R u124 (R u90 Z1405 90) 124)⟩,⟨Z1746,Z4031,Z1746,Z1746⟩⟩,⟨⟨Z619,(R Z2325 u125 125),Z619,Z619⟩,⟨(R u70 Z1095 70),(R u126 Z2788 126),(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1481,Z3384,Z1481,Z1481⟩,⟨Z1869,Z4078,Z1869,Z1869⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u71 Z2000 71),Z4154,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u71 Z729 71),(R u121 Z2529 121),(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u121 (R u90 Z1249 90) 121),(R Z2881 u64 64),(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,⟨Z1570,Z3784,Z1570,Z1570⟩⟩,⟨⟨(R u65 Z399 65),(R u106 Z2161 106),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z898,(R u50 Z2648 50),Z898,Z898⟩,⟨(R (R Z1344 u25 25) u59 59),(R u126 Z3199 126),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,⟨Z1636,Z3881,Z1636,Z1636⟩⟩,⟨⟨Z519,Z2223,Z519,Z519⟩,⟨Z1003,(R (R Z2722 u49 49) u61 61),Z1003,Z1003⟩,⟨(R u124 (R u90 Z1414 90) 124),(R u126 Z3294 126),(R u124 (R u90 Z1414 90) 124),(R u124 (R u90 Z1414 90) 124)⟩,⟨Z1780,(R (R Z4040 u48 48) u112 112),Z1780,Z1780⟩⟩,⟨⟨(R Z628 u69 69),(R u126 Z2365 126),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u70 Z1102 70),Z2806,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R u126 (R u90 Z1514 90) 126),Z3512,(R u126 (R u90 Z1514 90) 126),(R u126 (R u90 Z1514 90) 126)⟩,⟨(R Z1900 u69 69),(R (R Z4094 u48 48) u112 112),(R Z1900 u69 69),(R Z1900 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2023,Z4164,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z745,Z2594,Z745,Z745⟩,⟨(R u121 Z1257 121),(R u121 Z2943 121),(R u121 Z1257 121),(R u121 Z1257 121)⟩,⟨Z1579,Z3791,Z1579,Z1579⟩⟩,⟨⟨(R u65 Z411 65),(R (R u106 Z2168 106) u122 122),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z928,(R u50 Z2659 50),Z928,Z928⟩,⟨(R Z1371 u123 123),(R u126 (R (R Z3207 u122 122) u125 125) 126),(R Z1371 u123 123),(R Z1371 u123 123)⟩,⟨(R u65 Z1676 65),Z3886,(R u65 Z1676 65),(R u65 Z1676 65)⟩⟩,⟨⟨(R Z526 u67 67),(R u106 Z2253 106),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1035,(R Z2750 u125 125),Z1035,Z1035⟩,⟨(R u124 Z1420 124),(R u126 (R u124 Z3303 124) 126),(R u124 Z1420 124),(R u124 Z1420 124)⟩,⟨(R Z1795 u67 67),Z4063,(R Z1795 u67 67),(R Z1795 u67 67)⟩⟩,⟨⟨(R u70 Z668 70),Z2394,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u71 Z1148 71),Z2815,(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨(R u126 Z1522 126),Z3578,(R u126 Z1522 126),(R u126 Z1522 126)⟩,⟨(R u70 Z1941 70),Z4101,(R u70 Z1941 70),(R u70 Z1941 70)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 (R u106 Z2098 106) 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u65 Z824 65),Z2623,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u90 Z1301 90),(R u124 Z3096 124),(R u90 Z1301 90),(R u90 Z1301 90)⟩,⟨Z1584,Z3828,Z1584,Z1584⟩⟩,⟨⟨(R u106 (R u90 Z463 90) 106),(R (R Z2194 u41 41) u59 59),(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨Z939,(R u124 Z2678 124),Z939,Z939⟩,⟨Z1381,(R (R (R Z3233 u59 59) u61 61) u64 64),Z1381,Z1381⟩,⟨(R u106 Z1721 106),Z4019,(R u106 Z1721 106),(R u106 Z1721 106)⟩⟩,⟨⟨Z579,(R u106 Z2264 106),Z579,Z579⟩,⟨(R Z1053 u69 69),(R u50 Z2754 50),(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1457,Z3339,Z1457,Z1457⟩,⟨Z1847,Z4072,Z1847,Z1847⟩⟩,⟨⟨(R u70 Z677 70),Z2427,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u71 Z1156 71),Z2844,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1534,Z3619,Z1534,Z1534⟩,⟨(R u70 Z1950 70),Z4128,(R u70 Z1950 70),(R u70 Z1950 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1993 71),(R (R Z4143 u48 48) u112 112),(R u65 Z31 65)⟩,⟨(R u71 Z723 71),(R Z2433 u112 112),(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1212 u72 72),Z2856,(R Z1212 u72 72),(R Z1212 u72 72)⟩,⟨Z1544,Z3724,Z1544,Z1544⟩⟩,⟨⟨(R u71 Z313 71),(R u121 Z2107 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u90 Z873 90),(R Z2645 u123 123),(R u90 Z873 90),(R u90 Z873 90)⟩,⟨(R (R u90 Z1320 90) u122 122),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,⟨Z1617,Z3868,Z1617,Z1617⟩⟩,⟨⟨Z484,(R Z2219 u123 123),Z484,Z484⟩,⟨Z998,(R u124 Z2693 124),Z998,Z998⟩,⟨(R u124 Z1408 124),(R (R Z3259 u123 123) u125 125),(R u124 Z1408 124),(R u124 Z1408 124)⟩,⟨Z1754,Z4033,Z1754,Z1754⟩⟩,⟨⟨Z622,(R Z2327 u125 125),Z622,Z622⟩,⟨(R u70 Z1097 70),(R u126 Z2793 126),(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1483,Z3439,Z1483,Z1483⟩,⟨Z1883,(R (R Z4082 u48 48) u112 112),Z1883,Z1883⟩⟩⟩,⟨⟨⟨Z161,(R u71 Z2002 71),Z4157,Z161⟩,⟨(R u71 Z730 71),(R u121 Z2532 121),(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u121 (R u90 Z1251 90) 121),(R Z2884 u64 64),(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,⟨Z1572,Z3786,Z1572,Z1572⟩⟩,⟨⟨(R u65 Z405 65),(R (R u106 Z2164 106) u122 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z905,(R u50 Z2650 50),Z905,Z905⟩,⟨(R (R Z1345 u25 25) u59 59),(R u126 Z3200 126),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,⟨Z1639,Z3882,Z1639,Z1639⟩⟩,⟨⟨(R Z521 u67 67),Z2232,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1019,Z2736,Z1019,Z1019⟩,⟨(R u90 Z1415 90),(R u124 Z3295 124),(R u90 Z1415 90),(R u90 Z1415 90)⟩,⟨Z1784,Z4042,Z1784,Z1784⟩⟩,⟨⟨(R u6 Z647 6),(R u126 (R u106 Z2372 106) 126),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u70 Z1103 70),Z2807,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R u126 Z1516 126),Z3572,(R u126 Z1516 126),(R u126 Z1516 126)⟩,⟨(R Z1901 u69 69),Z4096,(R Z1901 u69 69),(R Z1901 u69 69)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z2061 u72 72) u112 112),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R (R Z787 u72 72) u112 112),(R (R Z2615 u49 49) u59 59),(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,⟨(R u121 Z1258 121),(R u121 Z2944 121),(R u121 Z1258 121),(R u121 Z1258 121)⟩,⟨Z1581,Z3792,Z1581,Z1581⟩⟩,⟨⟨(R u65 Z412 65),(R (R u106 Z2169 106) u122 122),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z931,(R u50 Z2660 50),Z931,Z931⟩,⟨(R Z1372 u123 123),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R Z1372 u123 123),(R Z1372 u123 123)⟩,⟨(R u65 Z1679 65),Z4015,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩,⟨⟨Z527,(R u124 Z2257 124),Z527,Z527⟩,⟨Z1039,(R Z2751 u125 125),Z1039,Z1039⟩,⟨(R u124 Z1421 124),Z3319,(R u124 Z1421 124),(R u124 Z1421 124)⟩,⟨(R Z1798 u67 67),Z4064,(R Z1798 u67 67),(R Z1798 u67 67)⟩⟩,⟨⟨(R u70 Z673 70),Z2401,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u71 Z1150 71),Z2817,(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨(R u126 Z1523 126),Z3579,(R u126 Z1523 126),(R u126 Z1523 126)⟩,⟨(R u70 Z1944 70),(R (R Z4105 u48 48) u112 112),(R u70 Z1944 70),(R u70 Z1944 70)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u121 (R u106 Z2100 106) 121),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u65 Z828 65),Z2626,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u90 Z1312 90),(R u124 Z3097 124),(R u90 Z1312 90),(R u90 Z1312 90)⟩,⟨Z1585,Z3829,Z1585,Z1585⟩⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z2201,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨(R Z950 u67 67),(R u124 Z2681 124),(R Z950 u67 67),(R Z950 u67 67)⟩,⟨Z1383,(R (R (R Z3234 u59 59) u61 61) u64 64),Z1383,Z1383⟩,⟨(R u106 Z1724 106),(R (R Z4024 u48 48) u112 112),(R u106 Z1724 106),(R u106 Z1724 106)⟩⟩,⟨⟨Z580,(R u124 (R u106 Z2265 106) 124),Z580,Z580⟩,⟨(R u70 Z1086 70),(R u50 Z2765 50),(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨(R Z1476 u125 125),Z3372,(R Z1476 u125 125),(R Z1476 u125 125)⟩,⟨Z1849,Z4073,Z1849,Z1849⟩⟩,⟨⟨(R u70 Z679 70),(R Z2429 u112 112),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1172,Z2845,Z1172,Z1172⟩,⟨Z1535,Z3620,Z1535,Z1535⟩,⟨(R u70 Z1951 70),Z4131,(R u70 Z1951 70),(R u70 Z1951 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u71 Z1997 71),(R (R Z4146 u48 48) u112 112),(R u65 Z32 65)⟩,⟨(R u71 Z726 71),(R u121 Z2525 121),(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1213 u72 72),Z2857,(R Z1213 u72 72),(R Z1213 u72 72)⟩,⟨Z1547,Z3763,Z1547,Z1547⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u121 Z2109 121),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u90 Z882 90),(R Z2646 u123 123),(R u90 Z882 90),(R u90 Z882 90)⟩,⟨(R (R u90 Z1321 90) u122 122),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,⟨Z1623,Z3875,Z1623,Z1623⟩⟩,⟨⟨Z507,(R Z2220 u123 123),Z507,Z507⟩,⟨Z1001,(R Z2696 u114 114),Z1001,Z1001⟩,⟨(R u124 Z1410 124),(R (R Z3260 u123 123) u125 125),(R u124 Z1410 124),(R u124 Z1410 124)⟩,⟨Z1775,Z4035,Z1775,Z1775⟩⟩,⟨⟨Z625,(R u126 (R u106 Z2361 106) 126),Z625,Z625⟩,⟨(R u70 Z1099 70),(R u126 Z2794 126),(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨(R u90 Z1512 90),Z3508,(R u90 Z1512 90),(R u90 Z1512 90)⟩,⟨Z1886,Z4086,Z1886,Z1886⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u71 Z2003 71),Z4158,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z732 71),(R Z2537 u114 114),(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u121 (R u90 Z1252 90) 121),(R Z2885 u64 64),(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,⟨Z1575,Z3787,Z1575,Z1575⟩⟩,⟨⟨(R u65 Z408 65),(R (R u106 Z2166 106) u122 122),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z907,(R u50 Z2651 50),Z907,Z907⟩,⟨Z1353,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z1353,Z1353⟩,⟨(R u65 Z1670 65),Z3883,(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩,⟨⟨(R Z522 u67 67),(R u106 Z2251 106),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1022,(R Z2747 u125 125),Z1022,Z1022⟩,⟨(R u124 (R u90 Z1416 90) 124),(R u124 Z3297 124),(R u124 (R u90 Z1416 90) 124),(R u124 (R u90 Z1416 90) 124)⟩,⟨Z1786,Z4044,Z1786,Z1786⟩⟩,⟨⟨(R u70 Z664 70),(R u126 (R u106 Z2374 106) 126),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u71 Z1139 71),Z2808,(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨(R u126 Z1517 126),Z3575,(R u126 Z1517 126),(R u126 Z1517 126)⟩,⟨(R u70 Z1938 70),Z4097,(R u70 Z1938 70),(R u70 Z1938 70)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 (R u106 Z2093 106) 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z789 u72 72) u112 112),(R (R Z2616 u49 49) u59 59),(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,⟨(R u121 Z1261 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u121 Z1261 121),(R u121 Z1261 121)⟩,⟨Z1582,Z3803,Z1582,Z1582⟩⟩,⟨⟨Z421,(R (R Z2191 u41 41) u59 59),Z421,Z421⟩,⟨Z933,(R u50 Z2663 50),Z933,Z933⟩,⟨(R Z1373 u123 123),Z3211,(R Z1373 u123 123),(R Z1373 u123 123)⟩,⟨Z1687,Z4017,Z1687,Z1687⟩⟩,⟨⟨Z551,(R u124 Z2259 124),Z551,Z551⟩,⟨Z1048,(R Z2752 u125 125),Z1048,Z1048⟩,⟨Z1428,Z3320,Z1428,Z1428⟩,⟨Z1828,(R (R Z4069 u48 48) u112 112),Z1828,Z1828⟩⟩,⟨⟨(R u70 Z674 70),Z2420,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u71 Z1153 71),Z2824,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R u126 (R u90 Z1525 90) 126),Z3591,(R u126 (R u90 Z1525 90) 126),(R u126 (R u90 Z1525 90) 126)⟩,⟨(R u70 Z1947 70),Z4109,(R u70 Z1947 70),(R u70 Z1947 70)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u121 Z2102 121),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u65 Z830 65),(R Z2641 u123 123),(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R u90 Z1317 90) u122 122),(R u124 Z3098 124),(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,⟨Z1587,Z3830,Z1587,Z1587⟩⟩,⟨⟨Z474,Z2207,Z474,Z474⟩,⟨Z973,(R u124 Z2682 124),Z973,Z973⟩,⟨Z1392,(R (R Z3236 u59 59) u64 64),Z1392,Z1392⟩,⟨(R u106 Z1730 106),Z4026,(R u106 Z1730 106),(R u106 Z1730 106)⟩⟩,⟨⟨Z616,(R u124 Z2269 124),Z616,Z616⟩,⟨(R u70 Z1089 70),(R u50 Z2766 50),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R Z1477 u125 125),Z3373,(R Z1477 u125 125),(R Z1477 u125 125)⟩,⟨Z1850,Z4076,Z1850,Z1850⟩⟩,⟨⟨(R u71 Z717 71),(R Z2430 u112 112),(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1178,Z2849,Z1178,Z1178⟩,⟨Z1538,Z3719,Z1538,Z1538⟩,⟨Z1958,(R (R Z4132 u48 48) u112 112),Z1958,Z1958⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u71 Z1999 71),Z4153,(R u65 Z33 65)⟩,⟨(R u71 Z727 71),(R u121 Z2528 121),(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u121 (R u90 Z1246 90) 121),Z2859,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,⟨Z1569,Z3778,Z1569,Z1569⟩⟩,⟨⟨(R u65 Z396 65),(R u106 Z2150 106),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R (R Z894 u66 66) u114 114),Z2647,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,⟨Z1322,(R u126 Z3198 126),Z1322,Z1322⟩,⟨Z1635,Z3880,Z1635,Z1635⟩⟩,⟨⟨Z516,(R Z2221 u123 123),Z516,Z516⟩,⟨Z1002,(R (R Z2721 u49 49) u61 61),Z1002,Z1002⟩,⟨(R u124 Z1411 124),(R u126 (R u124 Z3291 124) 126),(R u124 Z1411 124),(R u124 Z1411 124)⟩,⟨Z1778,Z4036,Z1778,Z1778⟩⟩,⟨⟨(R Z627 u69 69),(R u126 Z2363 126),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u70 Z1100 70),(R Z2802 u114 114),(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R u90 Z1513 90),Z3510,(R u90 Z1513 90),(R u90 Z1513 90)⟩,⟨Z1895,Z4089,Z1895,Z1895⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u71 Z2004 71),Z4161,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z735,(R u50 (R Z2564 u49 49) 50),Z735,Z735⟩,⟨(R u121 Z1255 121),(R u121 Z2942 121),(R u121 Z1255 121),(R u121 Z1255 121)⟩,⟨Z1578,Z3789,Z1578,Z1578⟩⟩,⟨⟨(R u65 Z409 65),(R (R u106 Z2167 106) u122 122),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z926,Z2654,Z926,Z926⟩,⟨(R Z1370 u123 123),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R Z1370 u123 123),(R Z1370 u123 123)⟩,⟨(R u65 Z1673 65),Z3884,(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩,⟨⟨(R Z524 u67 67),(R u124 (R u106 Z2252 106) 124),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨Z1034,(R Z2748 u125 125),Z1034,Z1034⟩,⟨(R u124 (R u90 Z1417 90) 124),(R u126 (R u124 Z3301 124) 126),(R u124 (R u90 Z1417 90) 124),(R u124 (R u90 Z1417 90) 124)⟩,⟨(R Z1794 u67 67),Z4047,(R Z1794 u67 67),(R Z1794 u67 67)⟩⟩,⟨⟨(R u70 Z667 70),Z2382,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u71 Z1144 71),Z2811,(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨(R u126 (R u90 Z1520 90) 126),Z3577,(R u126 (R u90 Z1520 90) 126),(R u126 (R u90 Z1520 90) 126)⟩,⟨(R u70 Z1940 70),Z4098,(R u70 Z1940 70),(R u70 Z1940 70)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 (R u106 Z2096 106) 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z791 u72 72) u112 112),(R (R Z2618 u49 49) u59 59),(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,⟨(R u90 Z1298 90),(R u124 Z3095 124),(R u90 Z1298 90),(R u90 Z1298 90)⟩,⟨Z1583,Z3826,Z1583,Z1583⟩⟩,⟨⟨(R u106 (R u90 Z457 90) 106),(R (R Z2193 u41 41) u59 59),(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨Z937,Z2666,Z937,Z937⟩,⟨Z1380,(R (R (R Z3232 u59 59) u61 61) u64 64),Z1380,Z1380⟩,⟨Z1693,Z4018,Z1693,Z1693⟩⟩,⟨⟨Z577,(R u124 (R u106 Z2263 106) 124),Z577,Z577⟩,⟨(R Z1051 u69 69),Z2753,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R (R Z1451 u25 25) u61 61),Z3335,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,⟨Z1839,Z4071,Z1839,Z1839⟩⟩,⟨⟨(R u70 Z676 70),Z2425,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u71 Z1155 71),Z2843,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R u126 (R u90 Z1526 90) 126),Z3616,(R u126 (R u90 Z1526 90) 126),(R u126 (R u90 Z1526 90) 126)⟩,⟨(R u70 Z1949 70),(R (R Z4124 u48 48) u112 112),(R u70 Z1949 70),(R u70 Z1949 70)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u121 Z2104 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u65 Z834 65),(R Z2642 u123 123),(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R (R u90 Z1318 90) u122 122),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,⟨(R Z1609 u64 64),Z3861,(R Z1609 u64 64),(R Z1609 u64 64)⟩⟩,⟨⟨Z478,Z2209,Z478,Z478⟩,⟨Z976,Z2683,Z976,Z976⟩,⟨(R u90 Z1403 90),Z3247,(R u90 Z1403 90),(R u90 Z1403 90)⟩,⟨(R (R Z1742 u66 66) u114 114),Z4027,(R (R Z1742 u66 66) u114 114),(R (R Z1742 u66 66) u114 114)⟩⟩,⟨⟨Z618,(R Z2323 u125 125),Z618,Z618⟩,⟨(R u70 Z1093 70),(R u126 Z2787 126),(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R Z1479 u125 125),Z3382,(R Z1479 u125 125),(R Z1479 u125 125)⟩,⟨Z1851,Z4077,Z1851,Z1851⟩⟩,⟨⟨(R u71 Z720 71),(R Z2431 u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1181,Z2850,Z1181,Z1181⟩,⟨Z1541,Z3721,Z1541,Z1541⟩,⟨(R u7 Z1965 7),(R (R Z4141 u48 48) u112 112),(R u7 Z1965 7),(R u7 Z1965 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1835596 ok1835596)
