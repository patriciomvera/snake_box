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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3424567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129205167038635) (lf 136352864600136) (lf 129205167038635) (lf 129205167038635)) (lf 918844288368394372) (lf 1892455)) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (lf 11363464596172608667668) (lf 7315529805) (lf 1071986469458493610)) (node (node (lf 32437673631771) (lf 14362402902) (lf 32437673631771) (lf 32437673631771)) (lf 136901614182553) (lf 52232775720983) (lf 132507192074449)) (node (node (lf 1351717) (lf 11275108392) (lf 1351717) (lf 1351717)) (lf 140200686117039) (lf 16980353243) (lf 141304359002361))) (node (node (node (lf 1122437) (lf 3375433) (lf 1122437) (lf 1122437)) (node (lf 12684992683) (lf 136353804124246) (lf 12684992683) (lf 12684992683)) (lf 127008023060679) (lf 1071984270166769830)) (node (node (lf 83418980840616371656237060) (lf 11274616837) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 1396149973103861782) (lf 7449731147) (lf 139104127639725)) (node (node (lf 981886983818403986) (lf 17046757502) (lf 981886983818403986) (lf 981886983818403986)) (lf 855787295844155546) (lf 999917878962077846) (lf 991317)) (node (node (lf 56627600613411) (lf 128654940913716) (lf 56627600613411) (lf 56627600613411)) (lf 35738356260897) (lf 69825364451415) (lf 141303956250817))) (node (node (node (lf 7379382255801213173892) (lf 3440987) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819226795) (lf 136354877866086) (lf 12819226795) (lf 12819226795)) (lf 119310502125705) (lf 66527500738601)) (node (node (lf 47832447000599) (lf 819205) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 14027448521) (lf 69826438324327)) (node (node (lf 1302559) (lf 819217) (lf 1302559) (lf 1302559)) (lf 139100906021037) (lf 16711885015) (lf 140754200363224)) (node (node (lf 127005875364007) (lf 138550679928886) (lf 127005875364007) (lf 127005875364007)) (lf 141300197744801) (lf 122610245099679) (lf 3244301))) (node (node (node (lf 1433745) (lf 3408241) (lf 1433745) (lf 1433745)) (lf 132504104607913) (lf 12175256455500821782594) (lf 1117024664621465768)) (node (node (lf 84628054252196339615170568) (lf 10200743943) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288719541) (lf 1744981) (lf 140203773452463)) (node (node (lf 10805829789) (lf 117657945423896) (lf 10805829789) (lf 10805829789)) (lf 35738356244535) (lf 52232909840411) (lf 2089087)) (node (node (lf 6789194545579406164104) (lf 117660629778496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161584323) (lf 17248788641) (lf 3490079)))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 1204359) (lf 1204359)) (node (lf 129205167022243) (lf 119860995244116) (lf 129205167022243) (lf 129205167022243)) (lf 1630279) (lf 1612349146650951718)) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (lf 99517816152213) (lf 15906480331) (lf 62129722712165)) (node (node (lf 50031738740763) (lf 1106020) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 12617996333166656798742) (lf 141303419314353)) (node (node (lf 88255274414894044026257412) (lf 136350717116456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 140200551866551) (lf 121510733455517) (lf 141304358969585))) (node (node (node (lf 73735) (lf 3539273) (lf 73735) (lf 73735)) (node (lf 15906250925) (lf 128657491050586) (lf 15906250925) (lf 15906250925)) (lf 127008023109831) (lf 66527500755045)) (node (node (lf 99516339658901) (lf 12214255621) (lf 99516339658901) (lf 99516339658901)) (lf 101717107957911) (lf 14966989007) (lf 1135039063399415980)) (node (node (lf 6241624093) (lf 12080021521) (lf 6241624093) (lf 6241624093)) (lf 35738222026805) (lf 48934106603545) (lf 1024053)) (node (node (lf 56628540137507) (lf 139650057355316) (lf 56628540137507) (lf 56628540137507)) (lf 11806208975238779568160) (lf 69825364418591) (lf 3195139))) (node (node (node (lf 630801) (lf 3375461) (lf 630801) (lf 630801)) (node (lf 16040583343) (lf 136355146301546) (lf 16040583343) (lf 16040583343)) (lf 128106595131529) (lf 62129453998121)) (node (node (lf 118207768879251) (lf 15704342533) (lf 118207768879251) (lf 118207768879251)) (lf 31339772715033) (lf 16174948557) (lf 140203907735787)) (node (node (lf 12819112095) (lf 16107044881) (lf 12819112095) (lf 12819112095)) (lf 139101174472885) (lf 14564368585) (lf 1153058409375531192)) (node (node (lf 8486322024707295297670) (lf 116560715481146) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197728417) (lf 140202699579551) (lf 3244303))) (node (node (node (lf 1433759) (lf 3539313) (lf 1433759) (lf 1433759)) (lf 8855301943827497287824) (lf 129207314784459) (lf 1925227)) (node (node (lf 119307280507029) (lf 12080021511) (lf 119307280507029) (lf 119307280507029)) (lf 136902151184567) (lf 121510330785989) (lf 9372026984762365821102)) (node (node (lf 12953329817) (lf 131951596797976) (lf 12953329817) (lf 12953329817)) (lf 69823350956063) (lf 122610379350219) (lf 1720444884026638398)) (node (node (lf 8560118009301034123400) (lf 128655746220096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235342531) (lf 999920078052524192) (lf 3309863)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 1053944579064422562) (lf 131955623329876) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687899719) (lf 131407277777095)) (node (node (lf 12013723795) (lf 3539327) (lf 12013723795) (lf 12013723795)) (lf 103915996881045) (lf 14832738501) (lf 68726792478821)) (node (node (lf 120409073885339) (lf 15704580202) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559979) (lf 119311441748119) (lf 9445818464107209818288)) (node (node (lf 99517413531813) (lf 102266661453876) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833759) (lf 16980353237) (lf 17249067201))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 15435874404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466157489704943750) (lf 62129454243913)) (node (node (lf 6641530511650192507012) (lf 12885991488) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 855785096552530086) (lf 16040714443) (lf 1957999)) (node (node (lf 14832345243) (lf 12482723857) (lf 14832345243) (lf 14832345243)) (lf 68723839311925) (lf 48933972287513) (lf 2039929)) (node (node (lf 100616656707747) (lf 116560447045686) (lf 100616656707747) (lf 100616656707747)) (lf 106115691421873) (lf 14967070879) (lf 3350935))) (node (node (node (lf 1679517) (lf 3424615) (lf 1679517) (lf 1679517)) (node (lf 35737416605737) (lf 138554572243056) (lf 35737416605737) (lf 35737416605737)) (lf 8560226109437932765320) (lf 136904835915977)) (node (node (lf 6715326495144419672198) (lf 16643981317) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953542169) (lf 14698586323) (lf 140203907735759)) (node (node (lf 14966579355) (lf 16912621692) (lf 14966579355) (lf 14966579355)) (lf 139100905971869) (lf 119311307448473) (lf 141304224653501)) (node (node (lf 89464347826474012186542088) (lf 126456320278586) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602264933595480224) (lf 17248805085) (lf 3227925))) (node (node (node (lf 139273) (lf 3424633) (lf 139273) (lf 139273)) (lf 12148170899) (lf 129207314768067) (lf 131407546245323)) (node (node (lf 119307817394325) (lf 12483354682) (lf 119307817394325) (lf 119307817394325)) (lf 106115288703145) (lf 119311307415701) (lf 13577312605488510992432)) (node (node (lf 11208532131) (lf 98967321215016) (lf 11208532131) (lf 11208532131)) (lf 69823216672799) (lf 999920078253867210) (lf 141304358887615)) (node (node (lf 58827831894059) (lf 139650862661696) (lf 58827831894059) (lf 58827831894059)) (lf 1613893) (lf 1153042465383121056) (lf 3522857)))) (node (node (node (node (lf 73733) (lf 3547567) (lf 73733) (lf 73733)) (node (lf 4094009381) (lf 14362116182) (lf 4094009381) (lf 4094009381)) (lf 118210990497987) (lf 131407143297191)) (node (node (lf 7748434236364146507923) (lf 1187845) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846776247694688404) (lf 1695823) (lf 139104396091627)) (node (node (lf 120409073868947) (lf 16644104312) (lf 120409073868947) (lf 120409073868947)) (lf 105015911276699) (lf 122609976533143) (lf 1728691)) (node (node (lf 810742502202318980) (lf 117659824472116) (lf 810742502202318980) (lf 810742502202318980)) (lf 9371810785588751483038) (lf 139103053717709) (lf 17249050865))) (node (node (node (lf 1122313) (lf 3473751) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 16912449636) (lf 11879702699) (lf 11879702699)) (lf 114912455614661) (lf 66528037642341)) (node (node (lf 30238247673875) (lf 14228168788) (lf 30238247673875) (lf 30238247673875)) (lf 855784546461073558) (lf 8781650092566125297862) (lf 69826572574823)) (node (node (lf 12684861589) (lf 14228267092) (lf 12684861589) (lf 12684861589)) (lf 139101174472891) (lf 119311441764553) (lf 141303956185305)) (node (node (lf 127005875314855) (lf 126456051843126) (lf 127005875314855) (lf 127005875314855)) (lf 106115691389089) (lf 17114587343) (lf 3547567))) (node (node (node (lf 385041) (lf 3391851) (lf 385041) (lf 385041)) (node (lf 106114751783081) (lf 139654889193596) (lf 106114751783081) (lf 106114751783081)) (lf 1663051) (lf 136905372803241)) (node (node (lf 1253401) (lf 17046683653) (lf 1253401) (lf 1253401)) (lf 66524816023593) (lf 14430134467) (lf 131407411994799)) (node (node (lf 1318945) (lf 100065759117336) (lf 1318945) (lf 1318945)) (lf 9298023808194401632412) (lf 16711884953) (lf 140754468831420)) (node (node (lf 128104447402149) (lf 138550948364346) (lf 128104447402149) (lf 128104447402149)) (lf 5033746499) (lf 14967054497) (lf 3424537))) (node (node (node (lf 1187977) (lf 3539321) (lf 1187977) (lf 1187977)) (lf 12550824099) (lf 1053962173398212802) (lf 131407411962027)) (node (node (lf 7969822186296669536392) (lf 13422878792) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280873) (lf 972894631594852500) (lf 132507192107241)) (node (node (lf 12013854883) (lf 109962437656616) (lf 12013854883) (lf 12013854883)) (lf 140200686117051) (lf 999919527894007962) (lf 140754603065534)) (node (node (lf 102816082665643) (lf 13422592072) (lf 102816082665643) (lf 102816082665643)) (lf 117111478853827) (lf 15772442819) (lf 3522863))))) (node (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (node (lf 102816082649251) (lf 138551887888456) (lf 102816082649251) (lf 102816082649251)) (lf 954873085387358340) (lf 1612349146718330950)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (lf 103916265447603) (lf 14027432139) (lf 1062978719843958954)) (node (node (lf 50029859676187) (lf 14630469639) (lf 50029859676187) (lf 50029859676187)) (lf 7084382990303170461848) (lf 1540282755513507910) (lf 141303419347177)) (node (node (lf 55528088969251) (lf 126455112319016) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117023) (lf 14832853149) (lf 141304359002353))) (node (node (node (lf 1220741) (lf 3424585) (lf 1220741) (lf 1220741)) (node (lf 15906218155) (lf 138552827412566) (lf 15906218155) (lf 15906218155)) (lf 118211393151171) (lf 1071983720075411622)) (node (node (lf 117108257235091) (lf 11275378728) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501730326) (lf 7449862223) (lf 139104396091597)) (node (node (lf 981886983952621714) (lf 10200743953) (lf 981886983952621714) (lf 981886983952621714)) (lf 846779546229620890) (lf 999917328870719638) (lf 991285)) (node (node (lf 30239724216359) (lf 131953475846196) (lf 30239724216359) (lf 30239724216359)) (lf 35738356162593) (lf 69825364451407) (lf 17249018049))) (node (node (node (lf 7379454313395251101828) (lf 3490139) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040452267) (lf 138553901154406) (lf 16040452267) (lf 16040452267)) (lf 128107132035269) (lf 57731139051561)) (node (node (lf 47830836371475) (lf 1089636) (lf 47830836371475) (lf 47830836371475)) (lf 35737953558569) (lf 16174948559) (lf 69826438291535)) (node (node (lf 86441664369572614550798358) (lf 1187940) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021021) (lf 14564384921) (lf 140754200363192)) (node (node (lf 6715398561535624495238) (lf 139650191573046) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115557171361) (lf 140202699612367) (lf 3326221))) (node (node (node (lf 1302663) (lf 3441009) (lf 1302663) (lf 1302663)) (lf 7084346957107568115856) (lf 12175328513094859710530) (lf 1080992019110232232)) (node (node (lf 84628054252200188107210760) (lf 10201653272) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107974313) (lf 121510599237843) (lf 9372026984762366017742)) (node (node (lf 10805829785) (lf 10201366552) (lf 10805829785) (lf 10805829785)) (lf 69823350956091) (lf 1558297154291458122) (lf 210015244632158)) (node (node (lf 8560118009301034123428) (lf 119859653066816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235326147) (lf 17248755921) (lf 3522847)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 837765199746654370) (lf 14227898452) (lf 837765199746654370) (lf 837765199746654370)) (lf 43435608825923) (lf 131407277777123)) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (lf 103916265447589) (lf 14027432133) (lf 68727060930667)) (node (node (lf 50031738707987) (lf 15435874311) (lf 50031738707987) (lf 50031738707987)) (lf 1414164371881812010) (lf 1540282755446259734) (lf 132506789224625)) (node (node (lf 95119098552483) (lf 138549740404776) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866543) (lf 139103053766861) (lf 17249067257))) (node (node (node (lf 188423) (lf 3162443) (lf 188423) (lf 188423)) (node (lf 12684992677) (lf 131956025983066) (lf 12684992677) (lf 12684992677)) (lf 7896134315035445444742) (lf 57731273498697)) (node (node (lf 117108525703317) (lf 12214902838) (lf 117108525703317) (lf 117108525703317)) (lf 105015777091735) (lf 16040730831) (lf 1080994218401956012)) (node (node (lf 10805813403) (lf 12080783412) (lf 10805813403) (lf 10805813403)) (lf 35738222026797) (lf 66526426882121) (lf 827477)) (node (node (lf 56628540203047) (lf 102266795671606) (lf 56628540203047) (lf 56628540203047)) (lf 11806208975238511067168) (lf 14967070935) (lf 3219847))) (node (node (node (lf 9887797121271134814212) (lf 3391845) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8781505959783715651750) (lf 138554169589866) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668971721) (lf 136905372803303)) (node (node (lf 118209782161559) (lf 15704563818) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136297) (lf 16174948553) (lf 132507192090831)) (node (node (lf 14966595743) (lf 16643981329) (lf 14966595743) (lf 14966595743)) (lf 139101174472877) (lf 16711885013) (lf 2072701)) (node (node (lf 1384489) (lf 117660227125306) (lf 1384489) (lf 1384489)) (lf 7121298999747529801888) (lf 9371950412022486253726) (lf 3293455))) (node (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (lf 12282405043) (lf 120410416439491) (lf 1630363545496281162)) (node (node (lf 101715631349911) (lf 12080701492) (lf 101715631349911) (lf 101715631349911)) (lf 101717107875993) (lf 121510330785941) (lf 9372026984762097385646)) (node (node (lf 7084274890716363292816) (lf 136349643374616) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705591) (lf 122610379350171) (lf 1720444884026638398)) (node (node (lf 8560118009301034107016) (lf 131954281152576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161633475) (lf 1153043565163249824) (lf 3375401)))) (node (node (node (node (lf 1597603) (lf 3375425) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 136353669906516) (lf 1417261) (lf 1417261)) (lf 56630687883331) (lf 131407277777063)) (node (node (lf 14161207443) (lf 1105925) (lf 14161207443) (lf 14161207443)) (lf 846777897163571364) (lf 15906480325) (lf 59930565189677)) (node (node (lf 102815008776339) (lf 16107044871) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559963) (lf 122610110881991) (lf 9445818464106941382832)) (node (node (lf 774711505958748292) (lf 105565196386356) (lf 774711505958748292) (lf 774711505958748292)) (lf 7084410014100092207262) (lf 14832803997) (lf 141304224751857))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 15704342628) (lf 3288719399) (lf 3288719399)) (lf 1646665) (lf 62129454243881)) (node (node (lf 7822122132367603810436) (lf 13422362629) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 855785096552530070) (lf 14966972615) (lf 62129856929895)) (node (node (lf 10805813397) (lf 12885426193) (lf 10805813397) (lf 10805813397)) (lf 106115557187765) (lf 66526426865689) (lf 8121032793)) (node (node (lf 127004935774371) (lf 117659958689846) (lf 127004935774371) (lf 127004935774371)) (lf 106115691421857) (lf 14967038159) (lf 3449251))) (node (node (node (lf 1679533) (lf 3457383) (lf 1679533) (lf 1679533)) (node (lf 62126769446957) (lf 139654083887216) (lf 62126769446957) (lf 62126769446957)) (lf 8560262138234951729288) (lf 136904835915945)) (node (node (lf 7895918115861830975622) (lf 16644087928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339638497305) (lf 14295916739) (lf 140203907735727)) (node (node (lf 12819095703) (lf 17046683665) (lf 12819095703) (lf 12819095703)) (lf 7084401006900703232156) (lf 136903762026649) (lf 141304224522429)) (node (node (lf 89464347826477860678582280) (lf 128655343566906) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602264933327044768) (lf 14967087265) (lf 3277077))) (node (node (node (lf 270353) (lf 3449251) (lf 270353) (lf 270353)) (lf 12550856883) (lf 981897982156300482) (lf 131407546245291)) (node (node (lf 119307280490633) (lf 12885426183) (lf 119307280490633) (lf 119307280490633)) (lf 106115288703129) (lf 121510330671253) (lf 111225344864161882050265136)) (node (node (lf 11476967587) (lf 100066832859176) (lf 11476967587) (lf 11476967587)) (lf 106115691405495) (lf 999920078253867162) (lf 141304358756543)) (node (node (lf 58827831861283) (lf 116561655005256) (lf 58827831861283) (lf 58827831861283)) (lf 46734143692867) (lf 15772475619) (lf 3195179)))) (node (node (node (node (lf 172037) (lf 3391811) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651620) (lf 126458199326806) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127007083520195) (lf 1071984270166999238)) (node (node (lf 1220629) (lf 1187973) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 5436465227) (lf 132507057873101)) (node (node (lf 837756402579759250) (lf 16912449543) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911211163) (lf 999917878962176198) (lf 15168323762)) (node (node (lf 1368103) (lf 119858847760436) (lf 1368103) (lf 1368103)) (lf 9371810785588483047582) (lf 139103053717661) (lf 141304224686273))) (node (node (node (lf 40134926082057) (lf 3490135) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702695) (lf 17046683748) (lf 11879702695) (lf 11879702695)) (lf 128106595147973) (lf 62129454227529)) (node (node (lf 47830433718291) (lf 14362001413) (lf 47830433718291) (lf 47830433718291)) (lf 1515577) (lf 1712209) (lf 62129856897071)) (node (node (lf 14832345237) (lf 14362001425) (lf 14832345237) (lf 14832345237)) (lf 103916399665325) (lf 136903762043093) (lf 141303956185273)) (node (node (lf 100617059360931) (lf 128655075131446) (lf 100617059360931) (lf 100617059360931)) (lf 141300197744825) (lf 17114587295) (lf 3383707))) (node (node (node (lf 647185) (lf 3457387) (lf 647185) (lf 647185)) (lf 106114751766697) (lf 58829979623499) (lf 132506789159081)) (node (node (lf 48930482233367) (lf 17046741118) (lf 48930482233367) (lf 48930482233367)) (lf 66524816023577) (lf 14430134419) (lf 140203773485263)) (node (node (lf 35736342749209) (lf 105563317338136) (lf 35736342749209) (lf 35736342749209)) (lf 9298010295745849426076) (lf 136903761928345) (lf 140754468700348)) (node (node (lf 128104984289445) (lf 139650460008506) (lf 128104984289445) (lf 128104984289445)) (lf 1450199766641705027) (lf 17248805073) (lf 3473689))) (node (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (lf 12550824083) (lf 1679437) (lf 129207851638955)) (node (node (lf 7969822190145161576584) (lf 14227767303) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280857) (lf 990909030104334484) (lf 141303419363565)) (node (node (lf 15235080355) (lf 116559507521576) (lf 15235080355) (lf 15235080355)) (lf 106115691372719) (lf 1810525) (lf 140754602934462)) (node (node (lf 129204361732267) (lf 126457259802696) (lf 129204361732267) (lf 129204361732267)) (lf 117111747289283) (lf 15772442787) (lf 3473717))))) (node (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (node (lf 129204361715875) (lf 139651399532616) (lf 129204361715875) (lf 129204361715875)) (lf 954875284410613892) (lf 1612349146718330918)) (node (node (lf 1234000593027235859) (lf 3359103) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 101716973740181) (lf 13758980293) (lf 1071985919098699946)) (node (node (lf 50031738724379) (lf 14630838362) (lf 50031738724379) (lf 50031738724379)) (lf 9150449853405433594024) (lf 1540282755513507862) (lf 132507057856721)) (node (node (lf 55528357437477) (lf 128654135607336) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309487) (lf 121510733455565) (lf 17249067261))) (node (node (node (lf 1351813) (lf 3457353) (lf 1351813) (lf 1351813)) (node (lf 11879686309) (lf 139652339056726) (lf 11879686309) (lf 11879686309)) (lf 127007486173379) (lf 1908841)) (node (node (lf 117108525670547) (lf 12080021509) (lf 117108525670547) (lf 117108525670547)) (lf 11437260579666835849238) (lf 14027448523) (lf 139104396091565)) (node (node (lf 1286173) (lf 10201735192) (lf 1286173) (lf 1286173)) (lf 855786745484361882) (lf 1777753) (lf 1024101)) (node (node (lf 56628003282983) (lf 136351522422836) (lf 56628003282983) (lf 56628003282983)) (lf 96716463925156082222497824) (lf 69825364451359) (lf 3162371))) (node (node (node (lf 237585) (lf 3318163) (lf 237585) (lf 237585)) (node (lf 12819226791) (lf 139653412798566) (lf 12819226791) (lf 12819226791)) (lf 128107668906181) (lf 66528037642313)) (node (node (lf 84022336846697872777953286) (lf 15435874309) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737953558553) (lf 14027432137) (lf 69826438291503)) (node (node (lf 10805829787) (lf 15435874321) (lf 10805829787) (lf 10805829787)) (lf 106115557138605) (lf 136903762043081) (lf 140754200232120)) (node (node (lf 8486285992611741450374) (lf 105565599039546) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197728441) (lf 140202699612319) (lf 3162383))) (node (node (node (lf 1433735) (lf 3457393) (lf 1433735) (lf 1433735)) (lf 8855234388183685070992) (lf 120410416455883) (lf 1117020816129196200)) (node (node (lf 84628054252200188107194376) (lf 11274616839) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101717107974297) (lf 119311307530437) (lf 9372026984762366017710)) (node (node (lf 12953329823) (lf 126454038577176) (lf 12953329823) (lf 12953329823)) (lf 69823350956087) (lf 1558297154291458074) (lf 210015244632126)) (node (node (lf 8560081976655523119240) (lf 12885721152) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 17248755873) (lf 3178789)))) (node (node (node (node (lf 1597575) (lf 3440955) (lf 1597575) (lf 1597575)) (node (lf 1053937981860438178) (lf 126458065109076) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47833655337027) (lf 128108608643271)) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (lf 103916265447573) (lf 14832771277) (lf 62129722712141)) (node (node (lf 120407194837147) (lf 15436144742) (lf 120407194837147) (lf 120407194837147)) (lf 1414164371881811994) (lf 122610110882003) (lf 9445818464107210014928)) (node (node (lf 99517145063587) (lf 139649252048936) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866527) (lf 139103053766813) (lf 141304358969537))) (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (node (lf 15906218149) (lf 136354072559706) (lf 15906218149) (lf 15906218149)) (lf 8486430125394151096454) (lf 57731273498665)) (node (node (lf 117110136316053) (lf 12483338298) (lf 117110136316053) (lf 117110136316053)) (lf 101717107859607) (lf 13893198023) (lf 1135037413930401964)) (node (node (lf 10537361557) (lf 12214255633) (lf 10537361557) (lf 10537361557)) (lf 35738222026781) (lf 48934106505241) (lf 827445)) (node (node (lf 88858040197222780681601030) (lf 105565330604086) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11806208974138999439392) (lf 14967070927) (lf 3227907))) (node (node (node (lf 1286277) (lf 3424613) (lf 1286277) (lf 1286277)) (node (lf 62125695688749) (lf 139653681234026) (lf 62125695688749) (lf 62125695688749)) (lf 8560262142083443769540) (lf 132506789404873)) (node (node (lf 118209782145171) (lf 16107044869) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136281) (lf 8855378520966094717072) (lf 132507192090799)) (node (node (lf 10671579287) (lf 16644186232) (lf 10671579287) (lf 10671579287)) (lf 139101174472861) (lf 14564368537) (lf 1711436585126035516)) (node (node (lf 89464347826477860678582308) (lf 119859250413626) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9445602264933595545776) (lf 14967087321) (lf 3326223))) (node (node (node (lf 1695919) (lf 3375481) (lf 1695919) (lf 1695919)) (lf 12550840499) (lf 129206509461699) (lf 1630363545496281130)) (node (node (lf 88520954912905) (lf 12214255623) (lf 88520954912905) (lf 88520954912905)) (lf 136901614297257) (lf 117112149942421) (lf 1974385)) (node (node (lf 1335331) (lf 138548666662936) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 122610245066907) (lf 1720444884026638398)) (node (node (lf 1400875) (lf 136352327729216) (lf 1400875) (lf 1400875)) (lf 15235375299) (lf 1153043565163184288) (lf 3424553)))) (node (node (node (node (lf 873787397950718084) (lf 3440961) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4094009387) (lf 138552693194836) (lf 4094009387) (lf 4094009387)) (lf 56630687948871) (lf 128108608413863)) (node (node (lf 12013756563) (lf 1106053) (lf 12013756563) (lf 12013756563)) (lf 846777897163571348) (lf 15906611405) (lf 68727060930661)) (node (node (lf 120407194820755) (lf 16107233392) (lf 120407194820755) (lf 120407194820755)) (lf 103916399648923) (lf 122610110881943) (lf 1859795)) (node (node (lf 810740302977712260) (lf 109963242962996) (lf 810740302977712260) (lf 810740302977712260)) (lf 9371810785588751548590) (lf 16980353229) (lf 17249050873))) (node (node (node (lf 1368199) (lf 3359063) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 16107044964) (lf 3154468903) (lf 3154468903)) (lf 99135754527527676485877828) (lf 66527500755017)) (node (node (lf 7822230220957885309060) (lf 13422862408) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 828762948696850582) (lf 16040714439) (lf 69826572574827)) (node (node (lf 12684894365) (lf 13422362641) (lf 12684894365) (lf 12684894365)) (lf 106115557187757) (lf 66526426767385) (lf 8120901689)) (node (node (lf 100617059377319) (lf 119858981978166) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744829) (lf 17114587351) (lf 3482023))) (node (node (node (lf 918828892453732484) (lf 3506535) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 62126769446953) (lf 138555109113976) (lf 62126769446953) (lf 62126769446953)) (lf 8560262142083443769480) (lf 128108608430249)) (node (node (lf 7896026205551489900678) (lf 16912449541) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279119913) (lf 14295916691) (lf 140203773485287)) (node (node (lf 14966579351) (lf 92369177608216) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401697964) (lf 16711885001) (lf 139104127525053)) (node (node (lf 89464347826477860678565896) (lf 131953878499386) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602263833815416992) (lf 14967054545) (lf 3162391))) (node (node (node (lf 401425) (lf 3473785) (lf 401425) (lf 401425)) (lf 12282388643) (lf 1053955576194228418) (lf 130307900334251)) (node (node (lf 119309428007061) (lf 12886007872) (lf 119309428007061) (lf 119309428007061)) (lf 136902151184565) (lf 990910679573217476) (lf 13577312605488510795824)) (node (node (lf 15235063971) (lf 102265856147496) (lf 15235063971) (lf 15235063971)) (lf 106115691405487) (lf 999920078253801626) (lf 140203773386943)) (node (node (lf 10994520702001000833058) (lf 117661166649416) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530236715075) (lf 15504007363) (lf 3326251)))) (node (node (node (node (lf 303109) (lf 3162439) (lf 303109) (lf 303109)) (node (lf 11879686315) (lf 128657222615126) (lf 11879686315) (lf 11879686315)) (lf 118211393167559) (lf 1071984270166999206)) (node (node (lf 46732801155093) (lf 10200743941) (lf 46732801155093) (lf 46732801155093)) (lf 1499191) (lf 5302214727) (lf 132507057873069)) (node (node (lf 981871590655615122) (lf 16912539772) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844221098) (lf 999917878962176150) (lf 1024121)) (node (node (lf 25841275035683) (lf 12080414772) (lf 25841275035683) (lf 25841275035683)) (lf 9371806279240076607646) (lf 9298154428528259072156) (lf 17249050817))) (node (node (node (lf 110512261243017) (lf 3539287) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819243183) (lf 128658296356966) (lf 12819243183) (lf 12819243183)) (lf 110514274869385) (lf 62129454227497)) (node (node (lf 30238650343447) (lf 14362386518) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558581) (lf 12396576851988690042896) (lf 69826572574799)) (node (node (lf 14832607389) (lf 14630469649) (lf 14832607389) (lf 14832607389)) (lf 103916399665309) (lf 119311441764505) (lf 141303956054201)) (node (node (lf 127005338427555) (lf 131953610063926) (lf 127005338427555) (lf 127005338427555)) (lf 106115691323553) (lf 122610245099727) (lf 3178765))) (node (node (node (lf 9961593105864873607174) (lf 3285391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833321) (lf 58829979639883) (lf 136904835670185)) (node (node (lf 48932092846103) (lf 139271) (lf 48932092846103) (lf 48932092846103)) (lf 66524279021593) (lf 14698569923) (lf 140203773485231)) (node (node (lf 35736342732825) (lf 109961363914776) (lf 35736342732825) (lf 35736342732825)) (lf 9298023808193998979228) (lf 1794139) (lf 139104060407996)) (node (node (lf 128104447385737) (lf 109964048269376) (lf 128104447385737) (lf 128104447385737)) (lf 13356277955) (lf 17248805025) (lf 3490073))) (node (node (node (lf 1450129) (lf 3219847) (lf 1450129) (lf 1450129)) (lf 6863008549520194945170) (lf 5436448843) (lf 1071986469458690250)) (node (node (lf 7969822190145161560200) (lf 14228185172) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184553) (lf 990910679573102740) (lf 132507192107185)) (node (node (lf 15235113123) (lf 117659019165736) (lf 15235113123) (lf 15235113123)) (lf 106115691372703) (lf 14832853205) (lf 1153061708313116862)) (node (node (lf 102815948431523) (lf 128656283091016) (lf 102815948431523) (lf 102815948431523)) (lf 117111747322053) (lf 1053968771877191842) (lf 3359031))))) (node (node (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 129205167055019) (lf 117661971955796) (lf 129205167055019) (lf 129205167055019)) (lf 954875284611965060) (lf 1612345848116068390)) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (lf 103915996995733) (lf 14832738507) (lf 1941613)) (node (node (lf 50029859659795) (lf 819207) (lf 50029859659795) (lf 50029859659795)) (lf 9150449853405433495704) (lf 1540279456911376406) (lf 141303419314385)) (node (node (lf 55528894308389) (lf 131952670539816) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309471) (lf 139103053766869) (lf 141304359002305))) (node (node (node (lf 1613957) (lf 3490121) (lf 1613957) (lf 1613957)) (node (lf 12685025453) (lf 14630551642) (lf 12685025453) (lf 12685025453)) (lf 127008023044291) (lf 62129454243941)) (node (node (lf 117110136283283) (lf 12080685108) (lf 117110136283283) (lf 117110136283283)) (lf 101717107957927) (lf 14027448519) (lf 1135039063399416012)) (node (node (lf 4093911069) (lf 11274616849) (lf 4093911069) (lf 4093911069)) (lf 1548349) (lf 48934106603593) (lf 1024085)) (node (node (lf 56628540153895) (lf 138550545711156) (lf 56628540153895) (lf 56628540153895)) (lf 11806208975238779568176) (lf 69825364418639) (lf 3187075))) (node (node (node (lf 368657) (lf 3514795) (lf 368657) (lf 368657)) (node (lf 16040452263) (lf 131957099724906) (lf 16040452263) (lf 16040452263)) (lf 119310502109321) (lf 66528037642281)) (node (node (lf 100615582834835) (lf 15436128358) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023607) (lf 132505178579145) (lf 132507192090855)) (node (node (lf 10805829783) (lf 15704342545) (lf 10805829783) (lf 10805829783)) (lf 106115557138589) (lf 136903762043033) (lf 136904768684216)) (node (node (lf 8486322024707362447494) (lf 109963645616186) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 141300197728433) (lf 140202699579599) (lf 3211535))) (node (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (lf 8855301943827497320592) (lf 120410282221763) (lf 1117024664621220008)) (node (node (lf 101715094462613) (lf 11275395112) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297269) (lf 119311307530389) (lf 8855513644349823500462)) (node (node (lf 10805813401) (lf 128653061865496) (lf 10805813401) (lf 10805813401)) (lf 69823350956079) (lf 1558297154224209946) (lf 210015244501054)) (node (node (lf 8560118005452542083208) (lf 126456722931776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14161600707) (lf 1153043565163249872) (lf 3195173)))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 1053944579064430763) (lf 128657088397396) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 47834058006599) (lf 128108608643239)) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (lf 101716973625493) (lf 15906513101) (lf 62129722712109)) (node (node (lf 102814874558611) (lf 15704342535) (lf 102814874558611) (lf 102814874558611)) (lf 1414164371814563866) (lf 119311441748167) (lf 9445818464107210014896)) (node (node (lf 99517413499043) (lf 100067638165556) (lf 99517413499043) (lf 99517413499043)) (lf 140200551833775) (lf 14832804045) (lf 17249067249))) (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (node (lf 15906349229) (lf 138553095848026) (lf 15906349229) (lf 15906349229)) (lf 8486466157489772093574) (lf 66528037642343)) (node (node (lf 117110136348821) (lf 12885426181) (lf 117110136348821) (lf 117110136348821)) (lf 105015642742935) (lf 14966972619) (lf 1135039063399170220)) (node (node (lf 12684861595) (lf 12215001142) (lf 12684861595) (lf 12684861595)) (lf 68723839311931) (lf 66526426882073) (lf 696373)) (node (node (lf 96218610196643) (lf 109963377180726) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421881) (lf 17114587355) (lf 3260675))) (node (node (node (lf 1417373) (lf 3359079) (lf 1417373) (lf 1417373)) (node (lf 62126769446959) (lf 136355548954736) (lf 62126769446959) (lf 62126769446959)) (lf 7969930299079227113608) (lf 132506789404841)) (node (node (lf 118209782210711) (lf 16107217008) (lf 118209782210711) (lf 118209782210711)) (lf 35737953542185) (lf 14430150867) (lf 140203907735783)) (node (node (lf 12819095707) (lf 16912449553) (lf 12819095707) (lf 12819095707)) (lf 139100905971885) (lf 136903762026697) (lf 141304224653533)) (node (node (lf 89464347790445215167578120) (lf 12483067962) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9445602264933595545760) (lf 14967087313) (lf 3424531))) (node (node (node (lf 927837191354318982) (lf 3408249) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170915) (lf 129207314800843) (lf 1630362445917274154)) (node (node (lf 101715631349909) (lf 12214919222) (lf 101715631349909) (lf 101715631349909)) (lf 136901614297241) (lf 121510599237781) (lf 13577312605488510992464)) (node (node (lf 2886000675) (lf 139648178307096) (lf 2886000675) (lf 2886000675)) (lf 69823216705567) (lf 122610245001371) (lf 141304358887647)) (node (node (lf 58827831877675) (lf 138551351017536) (lf 58827831877675) (lf 58827831877675)) (lf 8338874188302428700867) (lf 1153043564894748832) (lf 3457321)))) (node (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 3288703013) (lf 139652204838996) (lf 3288703013) (lf 3288703013)) (lf 98530627489893313900199942) (lf 131407143526599)) (node (node (lf 14161240211) (lf 139269) (lf 14161240211) (lf 14161240211)) (lf 828761849185206420) (lf 8707854109071898132676) (lf 62129722662989)) (node (node (lf 120409073901723) (lf 16643981319) (lf 120409073901723) (lf 120409073901723)) (lf 103916399583387) (lf 122609976631447) (lf 1859763)) (node (node (lf 810742502000967812) (lf 116560312827956) (lf 810742502000967812) (lf 810742502000967812)) (lf 9371810785588751548574) (lf 16980353181) (lf 141304224751809))) (node (node (node (lf 1630343) (lf 3424599) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122169894) (lf 16643981412) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 99135754527523827993837576) (lf 57731273269289)) (node (node (lf 1237015) (lf 14227767301) (lf 1237015) (lf 1237015)) (lf 855785096552431766) (lf 16040845519) (lf 62129856929871)) (node (node (lf 14832378013) (lf 14227767313) (lf 14832378013) (lf 14832378013)) (lf 106115557187741) (lf 14564384981) (lf 1693419987324829752)) (node (node (lf 127005338443943) (lf 12214632502) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389105) (lf 14967038111) (lf 3514795))) (node (node (node (lf 253969) (lf 3539303) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 139654620758136) (lf 106114751783085) (lf 106114751783085)) (lf 8560262142083443753096) (lf 136905372803273)) (node (node (lf 7896026205551422750854) (lf 16912523388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953443865) (lf 14698602707) (lf 131407411994831)) (node (node (lf 14966841503) (lf 98966247473176) (lf 14966841503) (lf 14966841503)) (lf 9298023808194401697948) (lf 14564270233) (lf 140754468831452)) (node (node (lf 97318121824421) (lf 136351925076026) (lf 97318121824421) (lf 97318121824421)) (lf 1597507) (lf 17248805081) (lf 3375385))) (node (node (node (lf 663569) (lf 3506553) (lf 663569) (lf 663569)) (lf 12282388627) (lf 1053962173398221003) (lf 130307900137643)) (node (node (lf 7969714099905612644488) (lf 13422362631) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973658265) (lf 990910679573217428) (lf 13577312605488242360368)) (node (node (lf 11476983971) (lf 105564391079976) (lf 11476983971) (lf 11476983971)) (lf 106115691405471) (lf 990912328639266970) (lf 140754603065566)) (node (node (lf 96218878664867) (lf 119860189937736) (lf 96218878664867) (lf 96218878664867)) (lf 55531042054213) (lf 15504007331) (lf 3457325)))) (node (node (node (node (lf 565253) (lf 3211591) (lf 565253) (lf 565253)) (node (lf 11611234469) (lf 131955757547606) (lf 11611234469) (lf 11611234469)) (lf 127007486189767) (lf 1044962122311188646)) (node (node (lf 83418980840616371454885892) (lf 10201636888) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1396149973103861798) (lf 6375989323) (lf 139104127639757)) (node (node (lf 981886983952629915) (lf 17046683655) (lf 981886983952629915) (lf 981886983952629915)) (lf 855787295844221082) (lf 972895731106496662) (lf 991333)) (node (node (lf 30239321546787) (lf 126455917625396) (lf 30239321546787) (lf 30239321546787)) (lf 1581121) (lf 1826911) (lf 17249018097))) (node (node (node (lf 6198790635083801870468) (lf 3391835) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745452199) (lf 131956831289446) (lf 11745452199) (lf 11745452199)) (lf 128107132035271) (lf 66527500738633)) (node (node (lf 47830836387863) (lf 14630821978) (lf 47830836387863) (lf 47830836387863)) (lf 31339772813353) (lf 132505178595533) (lf 69826572574767)) (node (node (lf 8117414157133615939732) (lf 14630920282) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021045) (lf 14564384969) (lf 136904835801273)) (node (node (lf 127005875298467) (lf 136351656640566) (lf 127005875298467) (lf 127005875298467)) (lf 141300197744817) (lf 140202699612375) (lf 3195149))) (node (node (node (lf 1302673) (lf 3375473) (lf 1302673) (lf 1302673)) (lf 132504104607917) (lf 58829979607107) (lf 1117024664621465800)) (node (node (lf 48930482233353) (lf 1187975) (lf 48930482233353) (lf 48930482233353)) (lf 94300641405253634983526424) (lf 14698569875) (lf 140203773452495)) (node (node (lf 106113677910173) (lf 116558433779736) (lf 106113677910173) (lf 106113677910173)) (lf 1564735) (lf 51133398212635) (lf 1153060608667254972)) (node (node (lf 128105521225897) (lf 116561118134336) (lf 128105521225897) (lf 128105521225897)) (lf 13624713411) (lf 14832836769) (lf 3522841))) (node (node (node (lf 1712273) (lf 3375485) (lf 1712273) (lf 1712273)) (lf 1482805) (lf 6241755211) (lf 1071986469458690218)) (node (node (lf 1269787) (lf 14362001415) (lf 1269787) (lf 1269787)) (lf 136902151184537) (lf 1761367) (lf 141303419363561)) (node (node (lf 8338730055520019054755) (lf 119858042454056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200686117047) (lf 14832853197) (lf 140203706269886)) (node (node (lf 129204227498147) (lf 131954818023496) (lf 129204227498147) (lf 129204227498147)) (lf 7822338331541218279556) (lf 13134568226422339960868) (lf 3408183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x296e38f87211415 0x29763148639147d 0x2974518862f1469 0x29043138a4e94bb) (w 0x25ca52fca5d146e 0x298e4d68a6185b2 0x13e2532c71f13c9 0x63414b4a67815a)) (q (w 0x29ae065851e94d3 0x29b626c84db0029 0x29be1f183df0cf9 0x1f1a538c7c700b9) (w 0x402e87a910fa 0x6a60d481ab0f53 0x1d92539c4210a35 0xccc18f4a7586d6))) (q (q (w 0x170c2b84a7784da 0x1a7c02a4a7988de 0x221c3fe4a7b8d42 0x1e9443d87bc94fb) (w 0x253fc0010096 0x1acc30247a58f4a 0x12c3d587be9503 0x1523dfc7c70f57)) (q (w 0x19fc342822f0912 0x2a0e1a18a7a8f8f 0x1c6a542c58b00a9 0x69c14f4a878be6) (w 0x2a2e06082a09513 0x15ca546c1190ae5 0x214a547c31f02ae 0x2a4e4018a9190ce)))) (q (q (q (w 0x2a5636887830eed 0x1faa54bc4890ead 0x15254cc84f110e 0x1dda54dc4890446) (w 0x9240374a9d8f12 0x2a863638684953f 0x2a8e0d986530c3d 0x1a12552c6890cd9)) (q (w 0x12d40374aa78412 0x12d454f4aa98dc2 0x133c29d851c953f 0x2a5e2438a969557) (w 0x1e2c556c5590e89 0x187c38a851e955f 0x2ac621086510a8a 0x192c559c79f0e81))) (q (q (w 0xad255bc541156b 0xf5255cc26b05ce 0x14e428f4abb8692 0x1cb44604abd899e) (w 0x1c7c4604abf914a 0xbd43d087429583 0x2b16439888a9587 0x2b263b68ac7906e)) (q (w 0x209a565c62d1181 0x2afa3dbc4370f6e 0x108455e482785ea 0x2b3e1748744959b) (w 0x2212568c2e90e85 0x2b564368ad3910e 0x2b5e35c87370eca 0x1d1256cc2f90e8d))))) (q (q (q (q (w 0x1e5c3a24adb8f2a 0x2b7e1a5805495bb 0x15ca570c5411565 0x165c02a4ae38afa) (w 0x2b8e2688ae295cb 0x14dc573c5b50a39 0xb841594ae9899e 0x133c28f4aeb84d6)) (q (w 0x1d0a577c53b15db 0x1ae44664af185ea 0x1d0421f842c95e7 0x147429084d9094e) (w 0x15043c585b50bde 0x2bde29d874495eb 0x150457cc7a30e81 0x22dc39588c095f7))) (q (q (w 0x220257fc53b15fb 0x16643ab48819106 0x194c17e87429603 0x2c161fd84f49607) (w 0x2c1e2de846f0af1 0xaca584c7b50fdd 0x2282585c26b05ce 0x1c944604b0d83a2)) (q (w 0x2bf2587c79511aa 0x2c4617387450a96 0x2c4e3dd88850ecd 0x1dea560cac111a1) (w 0x192c4664b158b6a 0x69c0ea88c504aa 0x2c5e312801d0032 0x2c5c45082f9157d)))) (q (q (q (w 0x2c66136831e962f 0x1d9258dc365053d 0x22da251c7670946 0x197456c4b1d95d2) (w 0x2282590c8a1163f 0x2c8e462865d034e 0x21c258bc7eb162d 0x2ac459148718f66)) (q (w 0x14c458e4ab18336 0x2c763a08ab11166 0x2c72558cab10e81 0x2c4c58b4b1d8a4a) (w 0x2aac3a287410b3e 0x1ff44438812962f 0x2c961fe84f49647 0x222c3d98801053d))) (q (q (w 0x2aac2cf8767164f 0x2cae21085209653 0x1d04462865715e5 0x1d942cf85210842) (w 0x1d02579cb270ece 0x2bcc4594b2d8cae 0x2bce59488b70a62 0x1d92594cb1511b1)) (q (w 0x2c9c46688c50d72 0x2cbe3a086570ca2 0x14c445985b51655 0x2b143b24b2b916e) (w 0x22cc3db888e958b 0x211c3ee47b78ece 0x2cc653e87ea8fbb 0x212a599c6a500a9)))))) (q (q (q (q (q (w 0x2ba4595484b9106 0x209c3a24b2b8a4a 0x2cd65608525104f 0x2292558c5451561) (w 0x16ac28e4b378e5e 0x2cee17a87449673 0x64312865d1619 0xb9c3a24b0d803a)) (q (w 0x2cfe3258740967b 0x2d0617487a30e89 0x1ba5a1c5411679 0x108430d4b45848a) (w 0x2d2636f8776968f 0x2c844524b4b8b8e 0xea41d5833104aa 0x1d9c44287bb1026))) (q (q (w 0x22bc46a88cd11b2 0x1e8c3ca879f0f16 0x2afe59e8abe8f77 0xd7c58587291149) (w 0x2afc3ca87bb11aa 0x140406e88d11166 0x2dc292852f0a5a 0x22ba280c0c11152)) (q (w 0xe2418f47bb8f46 0x10442814b2184e6 0x1ae43138604969b 0x2d4635c8602969f) (w 0x181a5a9c6a31665 0x2b2c12a81cf1532 0x22da54cc01d0032 0x2bca565c8b30a62)))) (q (q (q (w 0x2c5c5654af38a4a 0x149405b8af31562 0x102454c4acb81ba 0x197429088cd1142) (w 0x22cc3a085b50cae 0x2ba446288b70a62 0x2b2c46c8b1d1656 0x2ca2466c525016e)) (q (w 0x2c3c466835f06ca 0x149455f48cd9176 0x1fb643987ec9533 0x2a62565c6c30ec5) (w 0x233646688a9161e 0x233445787a31669 0x1fc63dc87f0919b 0x1d6a466c8cd1581))) (q (q (w 0x4641924a998692 0x36c28088cc95e7 0x140617388a481b7 0x2cba466c2e70e8d) (w 0x231445088a9034e 0x1d04328865d157e 0x140628088a8962f 0x7c00c8b170f6d)) (q (w 0x10b23dbc7410c4a 0x10243db4b1787ba 0x2c3455888a88f6f 0x209421b88b3157e) (w 0x102400f80190fde 0x1d0431284cf0a3e 0xd9414085008fdf 0x2ba446c87b70742))))) (q (q (q (q (w 0x1ed43ed87fb01ca 0x147c2cf87450fde 0x6c00c84cf1556 0x22ec5878afd003a) (w 0x22ba06dc0b701b6 0x150458780db104e 0x55c03740db9176 0x29b428f851d0966)) (q (w 0x2c2c55c81b50362 0xb5c45488a51142 0x224c00b82c505a2 0x5e2a087bb1132) (w 0x5c57f82bb0e89 0x5e45d80b701b6 0x19fa06dc4d71671 0x2afc45442818e2e))) (q (q (w 0x22dc5888b368743 0x22a458783a10a96 0x1f3200bc0170182 0xa4a1d0c05d0f62) (w 0x152280c26d0666 0x5c56047b18d46 0x1ed62088602802f 0x1ec61a8834f0f61)) (q (w 0x20d23dbc25503a9 0xbec3a247bb910e 0x1f6e43988368f9b 0x1d9a3f7cac70a05) (w 0x1b2454e47fb86ca 0x209e569887e904b 0x1d9241ac2fb0e85 0x1a44460483786ca)))) (q (q (q (w 0x6fc15a487f9192 0x22660d882b49127 0x2cca450c25b03d5 0x2bb2452c137092a) (w 0xd2414a48a98a7a 0xdfe1bf877a915f 0xf42459c58d1509 0x25e245dc14702a6)) (q (w 0x260a46cc62b0c5a 0x236646c89fb0c86 0x29b64ff8643130d 0x1d5c3ac834b1165) (w 0x2ac61a6875a950b 0x2afe45a86431185 0x2602536ca6d1469 0x27e2560c6490c76))) (q (q (w 0x29b456089790c7a 0x2b06248840494db 0xffa576c5411431 0x108450043ff8922) (w 0x28dc376863b14be 0x2b7e1a68ade95fb 0x34257fc1b903d1 0x166c5a940918122)) (q (w 0x2c02586c75b0eb2 0x1e6c5868adf0d46 0x2c3e26885729603 0xab60b882ad052d) (w 0xd561ab804f06a9 0xd5e1ef84850809 0x1da2415c87b1055 0x116c53f476986c6))))))) (q (q (q (q (q (q (w 0x158c082810b08be 0x2c460f781f30aca 0x1e92583c4d7160d 0x167c2f647a58f4e) (w 0x1ef63de804a8f4f 0x20023dfc7bf00b9 0xd9458ec29f158a 0x2cae396892a9653)) (q (w 0x1f5a597c17b0389 0x1d0a3ebc7fd110e 0x24e23fec64b0f26 0xa82599c53b0e56) (w 0x2cde0608b3586c2 0x10da59cc59f0ae1 0x25321fac3f5081a 0x1b043024b558e3e))) (q (q (w 0xb9c135829296af 0x2d6e360860296b3 0x1ee440b4b5d8822 0x205e44883a90f73) (w 0x15e25afc7830ead 0x1aac3ae4b6188ea 0x2d962c0875a96c7 0x188a5b3c1bf0c3d)) (q (w 0xbe43a14b69837e 0x2db626f811a96d7 0x1c6a5b7c6b50ec5 0x9543784b7182ea) (w 0xcfc59e839296e7 0x1d141d7806100be 0x2dde060850496eb 0x24e649c872b1285)))) (q (q (q (w 0x250a5bcc25503a5 0x442fe4b7b8e3e 0x211c4024b7d801e 0x21cc4284b7f9076) (w 0x20025c1c88b1703 0x2e16445880190e6 0x2c9e1b28b270ff5 0x1d1a5c3c1a70c09)) (q (w 0x151422a4b898a8a 0x1d8a5c5c4210ca2 0x1ece42887b31116 0x1f43c9864b0e25) (w 0x2dec4a64b8d80fe 0x2dee2a387cc929b 0x1c6a33cc6790649 0x2b41834b8f96fa))) (q (q (w 0x29c14c4305860a 0x2e4e1af87789723 0x24e25cac6b30c05 0x1c944a14b978b22) (w 0x2e5e5cb895192a2 0x217a5ccc0ad01f9 0x22164428887910e 0x2d86008811916c1)) (q (w 0x180a5cdc4cf14e5 0x20e4429c86710a6 0x2e7e2088b9d8a06 0x2aea3e4c7c900b9) (w 0x2aee03e807b05ea 0xd945d0cb7f0541 0x2e8e06082c516ee 0x10445d2c7ef0ec5))))) (q (q (q (q (w 0x152c49c4ba78d72 0x2ea61b187649273 0x21925d5c4cf0a35 0x14d439b486590ce) (w 0x2d445c18766975b 0x2a4441c4baf8c4e 0x2ece04a811a9763 0x201a5dac67b0649)) (q (w 0x29c14a48079032 0x2e6e29c8b9a976f 0x15e2411c8731045 0x1e8459d4bb98cf6) (w 0x2ef63d08b3e9777 0x22325dfc78d0e89 0x21cc3ec485390a6 0x211c44787628fb3))) (q (q (w 0x21cc4264bc19076 0x2f0e139871a909b 0xae25e2c7810eed 0x9c27d4bc78712) (w 0x1ec44ce4bc98046 0x4e45a947b19186 0xf7c23a4bcb8046 0x1f1643d87c4979b)) (q (w 0x11d25e7c12f0aed 0x2f462b9857507d6 0x2caa5e9c1530a45 0x2e5c3ad8943067e) (w 0x2ccc3a04bd58f12 0x1c6a599c7890df2 0x143413582b5165e 0x2dd41c9873f0a2a)))) (q (q (q (w 0x18402f88df1576 0x19645958b970eb6 0x1ddc3bc8b8d0e26 0x2d7c4a18bd51666) (w 0x1e2403e807f172e 0x133c29d84f680bf 0x1cbc3968a0a80c3 0x1cac57788fc8a1b)) (q (w 0x145601980371212 0x1e2455dc5b50eed 0x5240a98af495df 0x145403785c90ef6) (w 0x2bbc36886d30d9e 0x2cb202fc78900be 0x9c27c45158a8a 0xe2c3bc4aef8046))) (q (q (w 0x2d12595c6d315eb 0x19645b54b2f806a 0x2d161b0829e9667 0x4e40594b758586) (w 0x1d025c6c2970526 0x55c1cc4bd58f12 0x144029835297af 0xf141da82b097b3)) (q (w 0x2b962ca8ae4878b 0x2f6e2cd859900a9 0x1d92562cac510a1 0x14b4283485390a6) (w 0x17dc5b34bdd8182 0xe5c034839496cf 0x54c0ab8aaa872b 0x3045d08bdc872f)))))) (q (q (q (q (q (w 0x4bc54b80549743 0x2c3c5efc571045e 0x2f8626885870eb6 0x2f8e028804f0d55) (w 0x26b25f2c1bf0571 0x29d43b28be786c6 0x2fae1b5830c97d3 0x18125f6c63d16e5)) (q (w 0xac2428c87310a2 0x21ec40e4bef8372 0x25e04b8b8e903b 0x1a9e35380530d51) (w 0xc9418e812f0f8d 0x2e3e38f8a0a8d53 0x222c35c862710a1 0x2e2632e8b8890a3))) (q (q (w 0x1bbc427c887109d 0x2fc62868996910f 0x1c6a5f9cb8f1425 0x106428d4bf589ae) (w 0x2fe6104831c97ef 0x17a25fdc6c10ec5 0x87c18e4bfd898a 0x30065638b7697ff)) (q (w 0x283a601c8850de1 0x19743a14c058d12 0x19742ad8748980f 0x302e19c87589813) (w 0x1422140c2810639 0x30416082a316fe 0x1c3c2478712981b 0x1c4e111820c8e1f)))) (q (q (q (w 0xc723e2c7c500b9 0x1a7402a4c0f8402 0x22943ad4c118d36 0x54418f48a58eb2) (w 0x216644188589827 0x216a60ac03d01f9 0xb04545485b90ce 0x17cc36b867c982f)) (q (w 0xd7c3b24c1988de 0x307644287649837 0xd7260fc33916c9 0x8741334c2180a6) (w 0xd5e01383569847 0x6525e6c4851799 0x940c94195804a 0x65e01281968327))) (q (q (w 0x1002203c027080d 0x9c2024401804e 0x71601a81c4880b 0x6620e4c0350391) (w 0x1f41334199804a 0x2d601180b484cf 0x70a06bc03301ad 0xd40e341c3806a)) (q (w 0x35601980d4838f 0x342069c03301a5 0xdc54f40d18066 0x1060188040953f) (w 0x5aa01fc031007d 0x1f4134416b80f6 0x98e03e826284d3 0x2ca132c07d04c9))))) (q (q (q (q (w 0x8c05840b38046 0x133603f84cc8163 0x100a021c0310085 0xdc2164403804e) (w 0x10be01b842e885b 0x10c2215c0370855 0xcc0484431806e 0x2b060138ac08123)) (q (w 0x2c5a1ffc02707fd 0x1f46114b17806e 0x308e17a850080fb 0x282605c7971815) (w 0x17dc55140a18036 0x12f603b84bc9547 0x6b220bc02f082d 0xac06241ad805a))) (q (q (w 0x62600e8188818b 0x2a8204fc01b013d 0xdc5544aa18be6 0x2f9613a8be49553) (w 0xab2604c3011811 0x137c5b042ad84ea 0x25e04a809696c3 0x6a2452c07b1149)) (q (w 0x17ec55341a9805a 0x1eb63d68000954f 0x12a000c7af0001 0x1f0c02547af8f82) (w 0x1763e5805c8097 0x50a042c7cf0109 0x1f8c0a147c18fc2 0x86e3fb821a8287)))) (q (q (q (w 0xf6a11bc7f9046d 0x219c10d43db9036 0x1f0e423883a8437 0x1f023e5c8471085) (w 0x20643ef47c1908e 0x1f7e40c880e8f9f 0x8da0a1c8190285 0x220c40542379032)) (q (w 0x1f8e441883e8fc3 0x2121edc88307b5 0x21ec3ea408590e6 0x1f9e43e87e68fab) (w 0x20b23f9c87d0fe5 0x21ac3e847f790fa 0x1eb643587ac8fa3 0x172000c85d0001))) (q (q (w 0x20443fa405d908a 0x12e408804a8feb 0x52019c0330029 0xc400a406780ce) (w 0xd601a80148063 0x5201bc0370029 0x19400a406380c6 0x1fe646f801480cb)) (q (w 0x52405c9050029 0x239c00a480f91e2 0x206648480149023 0x5240dc90d0029) (w 0x23ac00a482d91c6 0x20fe47c80149077 0x52421c9110029 0x246400a48459242)))))))) (q (q (q (q (q (q (q (w 0x217648e8014908f 0x52433c8ef0029 0x23f400a486b91ea 0x21ee480801490e7) (w 0x1ba00ac9150029 0x2c03740098012 0x36006806e8017 0x102037c89500dd)) (q (w 0x8401f40418042 0x10e0108042807f 0xc203ec23900f9 0x226c3fc40318042) (w 0x1be44d806e8ff3 0x203a405c8bf1015 0x228c408480f915a 0x206646188189023))) (q (q (w 0x20b240dc8c71035 0x229c41d482d913e 0x20fe45a883e9077 0x2112421c8cb1085) (w 0x234c423484591b6 0x217646b885c908f 0x21aa433c8ab10cd 0x22e4439486b9162)) (q (w 0x21ee45e887a90e7 0x2d4200ac8cf0029 0x18bc56b487d8c4e 0x220e59183a68c5f) (w 0xd8416181a7053e 0x19f41118684912b 0x227e23883ee9137 0x228e1b082c3074d)))) (q (q (q (w 0x153c45ac6510e8d 0x15a420084f4917f 0x232e268847108d2 0xa5446bc22b0325) (w 0x238e05388df852e 0x15a42c4889b00a9 0x19f444d86ae8ad3 0xdc01a862291cf)) (q (w 0x23be028811a91d7 0x238e007827111c5 0x23c61ef83fb11cd 0x15a247ac0cd0565) (w 0x1c6a2b4cb970b0a 0x13d247cc27109aa 0x28ca47ec4f90276 0x2562480c68b0d2a))) (q (q (w 0x2552482c2d70586 0x24264828973058a 0x64a021c0790085 0x1e614a829b04de) (w 0x9bc38d81750525 0x18f43238a36921b 0x24462fa861a8c8f 0x113a48ac3f9089d)) (q (w 0x554069491987fa 0x134c2fc871a923b 0x1bfc381867c9243 0x17ec137871a95af) (w 0x9401182969647 0x30961b5876696a3 0x240452386911469 0x27143fd89aa9203))))) (q (q (q (q (w 0x30a60a8811a984f 0x30ae52686911475 0x2f9e3b38c2517cd 0x30b61b1836b1359) (w 0x10c2613cbe7184d 0x55406a4c2f8966 0xdc019851e9863 0x12cc25783ee9867)) (q (w 0x1a1444d820a986b 0x30e603684af186f 0x5fa61dc1bd0c45 0x47261ec243048e) (w 0x1a444db4c3f82a2 0xd1c14a4c419376 0x8243544c43815e 0x30cc1f4851e8d53))) (q (q (w 0x171c2e4800c988b 0x7ee0fd8680988f 0x1d5c3ad834d14f5 0x86e349821a9893) (w 0x2252349c2ff0e89 0x2c405489584aa 0x24fe49f800d0012 0x166453d8adf0eb1)) (q (w 0x1d02625cc490b36 0x154c3494c4d8ca2 0x42e0858a7e989f 0x154c628c2ef0e89) (w 0x9440f7821a98a7 0x1d0a10dc1850656 0x43e94c558c96 0xdbc1b687be8003)))) (q (q (q (w 0x315e25a842a8fa7 0x1d2262cc36b0541 0x1ee44484c5b85fe 0x2104588830a98bb) (w 0x69c5ab4841901a 0x318606582b298bf 0x1472631c255074d 0x242c3df4c658196)) (q (w 0x14ec3a04945928a 0x167c05b8aaa98cf 0x31ae2a3874498d3 0x2f3a3efc7df1121) (w 0x124c200805507be 0x2f2427b84fb0a9e 0x2f3e11784d10b0e 0x15dc636c0891851))) (q (q (w 0x2f3c09c8055152e 0x8bc2688bc917c2 0x2f3e2c3875b0eae 0x1d625f0c4af1799) (w 0x2f7c2b94c6f94f6 0x13ea5efc75b0eae 0x2a5c249857718da 0xd2636c34d15be)) (q (w 0x2552638c00d0012 0x7fc33f4c738182 0xbfc63541ff8bf6 0x2ac62c68ab098d7) (w 0x27aa63ac36313c9 0x28ca63bc9e90d6a 0x313263cca350d6a 0x21c44064c7b8a8a)))))) (q (q (q (q (q (w 0x1c403a81d498fb 0x32062a38c5098ff 0x320e4f883611385 0x32165588a7b1509) (w 0x268a643c1770415 0x267a644c9a10d6a 0x2f7a645c9a30d72 0x1d5c3ad84d118da)) (q (w 0x151c6324c6d8b0e 0x5c0704c8d89ae 0x290200bc01b0032 0x2c42340198d82) (w 0x323e00588108037 0x20ea648c4cf09f1 0x24ac004800d0016 0xdbc1b68a709257))) (q (q (w 0x4b404480b086db 0x324e0dd82b086df 0xb40e88187120d 0x7043114c958052) (w 0x32660a88576992f 0x15da64dc6391301 0x11fc2b34c9d86de 0x17ec38d447f8aca)) (q (w 0x1c6a64fc2750acf 0x15c2650c4df04ee 0xdbc5874c999932 0x10ec2004ca380c2) (w 0x30a42bb4ca587ba 0x32a61b18766994f 0x22d2655c54514e5 0x1eec41048b58ab6)))) (q (q (q (w 0x32b631287469043 0x13da657c4850aed 0x13da658c4d10b0e 0x14e427a4cb38a7a) (w 0x10342814cb5899e 0x10d64108434996f 0xf7c410c4850801 0x6860d086049973)) (q (w 0x1d1a649c2751925 0x14fc5394cbb8c96 0x279c5cd89e094e7 0xca61948c62997b) (w 0xd8c1948c5d0ecd 0x31bc1a58ae48653 0x133c27b434b9892 0x17c2660c591197f))) (q (q (w 0x1ee03d807f172e 0x9c45c859109f9 0x1d437b407f8046 0x16cc6384cc380ee) (w 0x165c1a54cc58b6e 0x20c425e434b9892 0x2dbc35c8a3c9893 0xb3c1944cc78ec6)) (q (w 0xf94256842a8653 0x13442be84f69993 0x13e42c78ca49997 0x8bc1a94ccd80c2) (w 0x1d0422184cc999f 0x17c42f584a90916 0x33463ca859109fa 0x313a669c7cf1079))))) (q (q (q (q (w 0x103c5d24cd58f46 0x15f451746bd8d7a 0x168450c4ba58b22 0x33662a58ace99af) (w 0x336e29a852d1441 0x337628f84b3162d 0xca565c5a31595 0x30da66fc00b001a)) (q (w 0xbb40f34c378e2e 0x17dc4214ce18372 0x5340684ce38bea 0x171c36f877e99cb) (w 0x33a642786f099cf 0x3342675c2e70561 0x5aa668c1350272 0x17c41e18ced8296))) (q (q (w 0x334402a848f0bce 0x16443ab875b045e 0x1da44428bec99a3 0x15cc46585768ed3) (w 0x1344665857d06de 0xc8c12087129197 0x5bc0fa4cef9632 0x5142f44cf1846a)) (q (w 0x33d6197889499e7 0x33de18f82210649 0x115267cc3dd0861 0x4442bb4cfb8996) (w 0xd0c249805499fb 0x161c3ad87570682 0x124c3ab4cff979e 0xd041a18bdb00aa)))) (q (q (q (w 0xd3c1a880549a03 0x341632b84569a07 0x74c07183a30549 0x20f458487cf100e) (w 0x18dc01d8bdd1072 0xa960d380c10822 0x141c1d1cbb10c0d 0x14402786ac8f9f)) (q (w 0x341e05682948d5b 0x14dc65f4d0985f6 0x22e439588c2997f 0x17640a4877a9a17) (w 0x152c6854d0d82d6 0x34463c087451a1f 0xa8440287c316ed 0x14ec5774d138182))) (q (q (w 0xce413e4d158e32 0x345e00280030692 0x15da68cc72f1075 0x9ac68c4d1b895e) (w 0x347e34a80149a3b 0x10aa690c7251185 0x18743118d238ca2 0x349e39688c29a4b)) (q (w 0x1cbc45c4d299076 0x34b6396883a9a57 0x2e8a697c5911a15 0xa0c68c4d318a52) (w 0x22e400380050006 0x34bc3ad87191792 0x2f2469542838f2a 0x3fc5f54d198e32))))))) (q (q (q (q (q (q (w 0x1ffc40587e10ae6 0x344c15085a10b3e 0x22b4688836111b6 0xb1468c88a704da) (w 0xa740608d171162 0x1c6400380050006 0x1d14292875b064e 0x22b62088b949017)) (q (w 0x20b44058d1d10cd 0x22e414187450ab2 0xc3ca8d2f1792 0x22f438c8007000a) (w 0xa0c690885c8507 0xa0e0018005000e 0x17a2405c2551145 0x382451c5ed0e72))) (q (q (w 0x9540e648b999a6 0x2e561808744839b 0x34546854bc98a8e 0x1e8c59d42838506) (w 0x2a52688c54119a7 0x5441904a958b72 0x132c22b4d1382ae 0x345e38f88c29a2b)) (q (w 0xc1418d19908e 0x19fa141c007000a 0x1c7442e4d1d840e 0x34ae38f88469a43) (w 0x20ea697c721108d 0x1c8c423483b8e46 0x34d62d7877a9a67 0x211a35ec5a70d79)))) (q (q (q (w 0x1e143bb4d379a42 0xeac09383a69a73 0x34ee392885c824f 0xa6269ec2f5052d) (w 0x8c0128d3f8692 0x1fc42e4d418506 0x8c0128d3c80ff 0xc0038d290506)) (q (w 0xc6998d29800a 0x3482699c007000a 0x1c00280031a82 0x140018d29108e) (w 0x348669988a7000e 0x17aa694c2ff155d 0x201c1514d338772 0xa5c1d782989a7b))) (q (q (w 0x2bbe2678aee875f 0x345455f4d418a76 0x8601380210c4a 0x161c013c4d109f5) (w 0xdc405e82a0957f 0xdc60e18622817b 0x34563d086570e91 0x38607087d70545)) (q (w 0x30fc03782430649 0x1f5e329874680df 0x1dda61fc14701ad 0x1d926a1c6b10b3e) (w 0x103c2814d458d6a 0xe2c192440f8b4e 0x16bc03745a7840e 0x1de440785b90b76))))) (q (q (q (q (w 0xc1af83610ef6 0xa0c0268007000a 0x13669088b11156 0x1c6a037c2490735) (w 0x81c1924d478c1a 0x324629e8c909a93 0x233a10bc217074d 0x69c12a88c7156a)) (q (w 0xbe41938811074e 0xc01282970532 0xa0c0118007000a 0x229c69088b11156) (w 0x1c8403f48c79a4e 0x342a03fc8470e3a 0x20b4060887b15de 0xc012829705f6))) (q (q (w 0xa0c0118007000a 0x22ac1508d27114e 0x1c00280031a32 0x1d0432b883e95df) (w 0x206c6a088bd0822 0x1c0018005167e 0x2cfc40d86071a16 0x840038003000a)) (q (w 0x95446788c70f3e 0xbe41938811074e 0x345c46982970532 0x200c4008a91102a) (w 0x14001802515de 0x22c41418023000e 0x8669388a71a42 0x229c14182bb16a1)))) (q (q (q (w 0x14a45bb40239a4e 0x860118020804b 0xd9446d878b0099 0x1fc4558d211162) (w 0x1c00280030042 0x8e19f82988043 0x82026c789167d 0x140018d2b1a1e)) (q (w 0x712010c8c3000e 0x2ec4283407f848a 0x22ae0b585ee914f 0x1dfa458c23d04cd) (w 0x19f245ec6db0b86 0x3382463c571096e 0xa0c5a848cf8ca6 0x234e3cb87428507))) (q (q (w 0x34b23e7c4110f9d 0x1400180070506 0x1e0c3bd42839186 0x2bbe2d0876691b7) (w 0x2d462a5878b0e89 0x34a670c5a10a09 0x33c15c4d0b86fa 0x20ee41d88469a1f)) (q (w 0x230c01082e71a55 0xc00380050506 0x1c00288c31a5a 0x10b429140038006) (w 0x1e2d08b6e800b 0x1de2010c14d01a5 0x1b6468e42838f06 0x1e8c66c48c38be6)))))) (q (q (q (q (q (w 0x345e32c874899b3 0x313268cc5551a29 0x15543a04d1d8aaa 0x60c53f4d218cae) (w 0x1e741a54a7f830a 0x349e26284968697 0xd2a6a0c7850ead 0x1c7c40c434b8006)) (q (w 0x3536572875a9a97 0x35326a7c72b10e5 0x1fe453d83510f2a 0x64a6a6c0030d42) (w 0x354614a829905f2 0x35346a9cd4b108d 0x35562f986229a9b 0xf526abc72110e5))) (q (q (w 0xc3cd8349114a 0x1e409d875a914b 0x97c3ac800316a6 0x1e6c1a488a504c2) (w 0x2f6c6ab40798ff2 0x2296098811c8f37 0x1e46abc2f51aa5 0x21cc395881880f3)) (q (w 0xd2409b875a9ab3 0x211c3cd8a989ab7 0x13c6ad83d505ea 0x1e6e00183490ff2) (w 0x21ca6aec5910165 0x2b459d8d2f9a5e 0x8b414d8d5d01e2 0x1e43ac84950d56)))) (q (q (q (w 0xf543fc879b18de 0x1d6c00183491aae 0x125435540f18692 0x2a643ac8d4d0452) (w 0x1e607880790692 0x1e603c87971aa5 0x1d5a078c21f0415 0x355e2c8879b8f32)) (q (w 0x46a6aec72d1031 0x89c1334d5f825e 0x358e24284729ac3 0x16443ab87951aa5) (w 0x154414380b09acb 0x2f8c1fe84f509f6 0x359e11787190d56 0x34aa6b4c5a10ec5))) (q (q (w 0x2bc6964d2b8f2a 0x1c642c884f71032 0x359c695875a9a5b 0x10046968b5314f6) (w 0x1c643fc84f50926 0xc40c85911aca 0x34ae24984008ff3 0x1fe46a5854b108d)) (q (w 0x4f409883208ff3 0x2a0e0018a829a5b 0x1f1a53dc00314f5 0xc02a47c78006) (w 0x2a6e0018a9a80ab 0x2b7a459c0031165 0xc5804adf8006 0x2d4e0018b529603))))) (q (q (q (q (w 0x2e32586c0031619 0xc6084b8d8006 0x2b960018ae49823 0x31125edc00317b5) (w 0xc4754c458006 0xde001803691d7 0xd2619c0031865 0xc03340358006)) (q (w 0xce001803280cf 0x15a2031c00300c5 0xc03245698006 0x1aa600186a880cb) (w 0x31c2636c00318d9 0xc5424c718006 0x32160018c84950b 0x33425efc00317bd))) (q (q (w 0xc6254cd18006 0x31be0018c6e9897 0x331266fc00319bd 0xc6814cc58006) (w 0x34060018d009a07 0x1efa001c00319fd 0x2a2450d4cff84a6 0x69c06089649acb)) (q (w 0x359e6b2829f0542 0x2c25cbcb9717b5 0x54c0694bdb8272 0x35ae38c82b1056a) (w 0x20b26b6c2bd053d 0x2494005800d0012 0x2496049891c905b 0x346e2688d1b161d)))) (q (q (q (w 0x35be05380af0239 0x7e00f801d0bfd 0x70c6b8c64f0d5d 0x12241f2861b0c46) (w 0x23ac135826d186e 0x35ce13885f304de 0x2c004800d10cd 0xe0c3bd492f925e)) (q (w 0x97c1e64d758b92 0x35de0db861c84bf 0x1a36346845b0cd5 0x35e653d83510eb5) (w 0x1d6c3ab834316a5 0x2d4c1a087589af7 0x35f66bd859715ca 0x35fe24a813d00a9))) (q (q (w 0x3606267853b09e9 0x223a6c1c52d173d 0xbec01f47cb8f96 0x194c56c4d8585f2) (w 0x9e413d88669b0f 0x362e11780549b13 0x363619d833d00a9 0x362a6c7c26d0526)) (q (w 0x362e14b82930272 0x2ca6c8c2090d05 0xffe09d83ff0022 0x1fe15a807f0565) (w 0x364e44887b9074d 0x19aa410ca6f1041 0x9b418e4d958d12 0xbb43a14d97867e))))))))) (q (q (q (q (q (q (q (q (w 0x29ea6cdc6591b33 0x1fa40d6434d869a 0x33e422b405d80ba 0x2b427b41ad88aa) (w 0x3ec04380d68fd3 0x1ca449540fb81fa 0x36761f18d2a99f3 0x24aa6cfc6311b05)) (q (w 0xf8c2004da18e5a 0x369608c85769b47 0x2d26d3c3e30809 0x4641914da981ea) (w 0x36b619383a69b57 0x10b26d7c7850eb5 0x21c5c64db187d2 0x24e403d4db3852e))) (q (q (w 0x15c203dc94316aa 0xd94545493988e2 0x1ec3ca894c9287 0x253635a8ba880f7) (w 0x1ede01d82d70f6d 0xda40a14b558c92 0x2a3626f8a8c8287 0x16a605f85a90a09)) (q (w 0xc926dac4dd0e35 0x33fa6dbc39b02ee 0xec5bc424f849e 0x36e6007811a99ff) (w 0x25426ddc5a11699 0x1a643ab407b80f6 0x36f61f2842c92a3 0x307635a8c1d17d9)))) (q (q (q (w 0x36fe42b88071635 0xb0c31681a70c0a 0x370e0b881929b83 0x33aa6e2c4d71785) (w 0x6640bf4ceb84d6 0x37262a98cba9b8f 0x3426e5cb830ed5 0x2c26e6cacf18d6)) (q (w 0x2cc40e84dcf8022 0x1e1c54c41d18546 0x37460d882b09663 0x19fa6e9c0ad0531) (w 0x154427b4dd58412 0x376619f875c9baf 0x215a6edc1730325 0x5e40e14d3d9a7a))) (q (q (w 0x377e1b28d6c9bbb 0x378605682f7052d 0x46a6f1c32f1015 0x3c03f4de58022) (w 0x379e1358b8d1b66 0xad26f4c00f0161 0x37ae13580cb05ca 0x37b613983890561)) (q (w 0x1d6a287c50f0e81 0x2c63843398672 0x2cbe03d8b2e98e3 0x37be4c481b91481) (w 0x24006800b11d5 0x23c0104df180f6 0x24006886a8043 0x206a6f9c07b0016))))) (q (q (q (q (w 0x1ec0058009001a 0x338e2f98ce29beb 0x3c2672c08f19c9 0x12b46de40f182e6) (w 0x321e11f8c869b7b 0x3552660c5371981 0x17ec6c84d558daa 0x30ee2fb8c3a9b23)) (q (w 0x22b26fbc6c10ec9 0x1c546224df98c62 0x30e625b8c38988b 0x23c2462c8c51289) (w 0x1acc6cf48f187c6 0xa9616182a4928b 0x1b9200ec01d14fd 0x152371c6e300da))) (q (q (w 0x23d2372c07b025a 0xb144a148f584ee 0xa9629682a49287 0x147253fc07b18e1) (w 0x91c53f4c71819e 0x37ee0a98a9e9b3f 0x114c22a848b0809 0x34004885c9bfb)) (q (w 0x1b9a6ffc07b0016 0x1b743bc4e018492 0x381636d87769c07 0xe3c7014e078b8e) (w 0x382e09c835c9c13 0x261a706c1b50561 0x383e301862d0c4e 0x384603d800919bd)))) (q (q (q (w 0x1ec3bd8dfb0eed 0x3856047811a9c27 0x273a70bc1530725 0x121c23a4e198e5a) (w 0x11541ee8ac09c37 0xbfc17e803f1a0a 0x132c2aa8d150bce 0x146a682c07b0cae)) (q (w 0x7b43364e1d8a82 0x388626685e69c3f 0x17b2711c1530131 0xe044954e2582ae) (w 0x1b443bb4e278706 0x38ae38f899c9c53 0x38b64ce8725134d 0x146a717c6c11341))) (q (q (w 0x4441914e31883a 0x4ce099816a9c67 0x1dfa70ac14d1c29 0x440694e358dc2) (w 0x38e606682b89c6f 0x11ca71dc6530c39 0x142271ec4ad07ca 0x10442968df91762)) (q (w 0xbf43d08d169763 0x69c31b86069a2f 0x1d143cb8e2c9c7f 0x1e5c6424e4185fa) (w 0x35e43ab4c8580f6 0x340c6374d7980f6 0x390e03d858b0b1a 0x1a042fd82410415)))))) (q (q (q (q (q (w 0x90c1054e458cfa 0x3532723c6830cfa 0x392603d8009001a 0x15da725c3650ed5) (w 0x372c5a74e4d8b0a 0x2e0c3024dcb8d72 0x1cac50a4e4f8ed6 0x163c2c980549ca3)) (q (w 0x15242004e5380f6 0x2b9a72ac4f709f6 0x10d42834ae78a82 0x70e12381c2886b) (w 0x395e38b861f1222 0x342609c1571825 0x136c0594e59810e 0x396e72c851d099e))) (q (q (w 0x187272ec1311c29 0x1ec15a861f1bf6 0x1ec0068c8e9bf7 0x1ec53d867e991f) (w 0x17d42fb88109cbf 0x8bc116829a9cc3 0x399609e83589cc7 0x1ec6c64e678456)) (q (w 0x39a63cf85149b1b 0x524290843f0bdd 0x1ddc12483931c2e 0x133221fc5b5162a) (w 0x12362f585ef091a 0x214e35c863110a5 0x27aa70bc5191861 0x13ea735ca5306ca)))) (q (q (q (w 0x1c54736c493092a 0x1de46cf82b89cdf 0x1ec006801a9ce3 0x39ce11682988037) (w 0x39d603d8d030eb2 0x39de16d852f0e6d 0x4dc683871909ed 0xca73cc0ad026a)) (q (w 0x134c26a8297031a 0x161402a4e7b8e32 0x18822c4c07b0b12 0x24006800b006e) (w 0x296273ec07b14fe 0x229273fca2f15de 0x2296191831d029e 0x29ea541c07b1505))) (q (q (w 0x1ec3e34a7b80f6 0x15603d80548f8f 0x10254fc07b153d 0x1ec01f404180f6) (w 0x2a6e03d8a9a807f 0x22ca554c07b1551 0x1ec56f48b380f6 0x2c0603d8b0095bf)) (q (w 0x2c325a9c07b16a5 0x1ec5e54b0d80f6 0x1ec603d87b09797 0x2b92608c07b1821) (w 0x1ec6234ae580f6 0x3603d800c988f 0x2a004c07b0011 0x1ec354400b80f6))))) (q (q (q (q (w 0x31b603d8c6c8d53 0x2f3a542c07b1509 0x1ec5ef4bcf80f6 0x334603d8cd097bf) (w 0x31ba625c07b1895 0x1ec66f4c6f80f6 0x331603d8cc499bf 0x3402681c07b1a05)) (q (w 0x1ec0014d0180f6 0xd2e03d834a8007 0x35f26bdc07b1af5 0x1ec6c74d7d80f6) (w 0x362e03d8d8a9b1f 0x35fa6c2c07b1b09 0x1ec1a64d7f80f6 0xd360518dd680f7))) (q (q (w 0x1c946ebc7291339 0x3a0e0fe831c9d03 0x47402a814f0682 0x3a1e71589a49d0b) (w 0x3a26161819f1635 0x35f210bc219042d 0xc1414c42198f32 0x116c3df43058526)) (q (w 0x3a2e1a080549afb 0xcd402a4e8d8686 0x2bc14c4335866e 0x53c08e43378e32) (w 0x1c1c2f54e8f8646 0x3a4e38f8a189d23 0x1b843bc4e95899e 0x63c1a782989d2f)))) (q (q (q (w 0xff43334e998e32 0x3a762c88d409d37 0x2862102c2050015 0x315c30f4e9f8e4a) (w 0x1cb450c4c578c3a 0x288a751c9991d43 0x133c7504ea59d3e 0x3a542a58a209d43)) (q (w 0x1a8c6814ea7899e 0x3aae3ad87571d53 0x1e542c882fb19a2 0x288475089991d4e) (w 0xa4a750c4cf1d2a 0x2b6c5104ea7831a 0x152c75084cf1d2a 0x3a942678e951442))) (q (q (w 0x1e5c6254ea1899e 0x1b043d98b569d5b 0x234e32888d296af 0x83a757c2f516a1) (w 0x16646814eb18442 0x2f52759c7590eae 0x3aca75ac54f0cae 0x179a754cb0d1d52)) (q (w 0x26b2676c5f119da 0x2562166c2db059a 0xb36166895b058e 0x3ade171826b1b15) (w 0x19742a782ed0e8d 0x3aee3c28b149d73 0x303a6d7c5911b5d 0x14ec5d54c0f8682))))))) (q (q (q (q (q (q (w 0x1f342ad86629d7b 0x11a402a4ebf906a 0x2c3c760c5710222 0x3b042b94ec389a2) (w 0x3b1624980549d83 0x3b1e1a3834500a9 0x3b2638487030461 0x3b2413486a70461)) (q (w 0x1ac02a811d08de 0x6e415a4ec980da 0x3b3605482949d97 0x9e413286990419) (w 0x4c4696831f0472 0x3b3e24a822900aa 0x51413d85810239 0x1541118321063a))) (q (q (w 0x1e5c76783d1026e 0x10742904ecf892a 0x311c26c85229da3 0x1b7c3708e10988f) (w 0x3b561c782b09da7 0x3b5e2a68e5309ed 0x64a132c22504c9 0x3b665c680b3009e)) (q (w 0x3b6e2fb85f50065 0x383613582e31c19 0x7a40f3822504cd 0x9ac1718eca9dbb) (w 0x24005887a9dbf 0x4d40b54ee1801a 0x9ac1718bee9dc7 0x387e70f831c9dcb)))) (q (q (q (w 0x311c29184db00c5 0xe440348be50c32 0xad2623c5c9019e 0x9ac170837b1c22) (w 0x752773c37d165e 0x2a10bc21704a2 0x94625b81570492 0x3ba6004800d1089)) (q (w 0x3bae0ab84b70492 0x3b6a776c72b142d 0x109c3114eef819a 0x3bce38f8a3a9de3) (w 0x343a775c2511dd5 0x3bc40194d0f8722 0xae471c8ed31db6 0x109c01b4edb9a1e))) (q (q (w 0x3bd62dc8d389de3 0x3bde2eb85d109e9 0x3a627d80e909e9 0x23f627c88fd0161) (w 0x3be61c783910019 0x38c277dc8711759 0x1b4c1414e318a72 0x1ddc1c88a9e8507)) (q (w 0x32c2a18521162a 0x3bf63928a308a87 0x38e26aecd5d1255 0x38e613b80090382) (w 0xae476d85191875 0x3bc43114edb8382 0x70476d871704ea 0x38e62e485c71c72))))) (q (q (q (q (w 0xc9460982210419 0x1fe2609c15104e6 0x3aa276dc27704ea 0xb646314eff8f06) (w 0x42e082810a98c7 0xa6a648c0ad1921 0x2e5c6818f018322 0x324405684f70922)) (q (w 0x14f43f44f038a7a 0x1b543bf4f059d2a 0x1547638ecc9e0f 0x346c5e685769d9b) (w 0x9b40114f0989a2 0xd3c35287588047 0x122c24885f09e17 0x3ba60058ee89e1b))) (q (q (w 0x28e249cc4dd1271 0x23c06b4f0f8e3e 0x53419240d7829a 0x36347194f1182a6) (w 0x3c4e39288189c67 0x3c5e0068f159bfe 0x15278cc71d0035 0x1c9452a4f1b8686)) (q (w 0x1c8c7154f1d946e 0x2b478fcf1d1c57 0x152466585e90266 0x119425283570802) (w 0xde42e1806b0026 0x122c21d84b89e43 0x15c426884050806 0x4c3b88f211e47)))) (q (q (q (w 0x3c3c52a47718b86 0x3a1e2868e869e43 0x3c9622184450bcd 0x170c3b88b490cbe) (w 0x3c9e268871a8ee3 0x3ca62ba83130eb9 0x3ca42328e8d0eb9 0x3cb63938a0a9e57)) (q (w 0x394451c4f2f8e4a 0x3cac799cf2f1e63 0x19747644f358b86 0x12c40ba8da30eee) (w 0x4442b8871b08ca 0x346c268831b0626 0xde413c800f1e6a 0xde62e18f2b0ee2))) (q (q (w 0x293a3b8ce931441 0x3c82749ca350e3e 0x16b47958ec99e5e 0x5fc0c68f1e9e57) (w 0x197c33385f70366 0x3cde2fb871a9e6b 0x8c40ef8d8f1d01 0x9e479b86610316)) (q (w 0x3cd41fe80551e42 0x44418d84d104f2 0x3cac68d83130eba 0x364437184b883bf) (w 0xc4c3ae8f328973 0x1cb44d44f218aee 0x393a79cca3b1e6b 0x3cee51f8a470d82)))))) (q (q (q (q (q (w 0x372c506872f133d 0x28cc5ab8a309e7b 0x3ce479d8f3d1e7f 0x664188817f0336) (w 0x3cbc7988dd90eba 0x12e42cf8f210e2a 0x364421d86510cba 0xd5c20180530916)) (q (w 0x4c1af8625080a 0xde60ef837904f2 0x2c225cc6c11739 0xef41b98c2301f6) (w 0x1ac1188269076e 0x1cb44d340b180da 0x2c21dbca3904d3 0x112432e84f716e2))) (q (q (w 0x100402a8ebd088a 0x3c2b88465095a 0xc4c088831b0026 0x77c1bc84d11a36) (w 0x1c9451a40b184f2 0xde63928a3a83bf 0x3a9a1dec2f90525 0x16b40584f3185f2)) (q (w 0x3cbe79783b68163 0x3c8a79dcef314ad 0x100a791c5c30da2 0x2c40098f2b0cae) (w 0x28cc3608a309e57 0x6600c8a489e7b 0x3c3a7a0ce81076d 0x3c7678e8f0f8e3a)))) (q (q (q (w 0x346c7a1c3130eba 0x3a0452c4f459e56 0x28c45ae89f89e8f 0x290a7a4ca331432) (w 0x280c5118a4b16ba 0x1d9c4458b811d02 0x1c4439d82931e8e 0x1b41af862504c6)) (q (w 0x2d7632586590cae 0x9e45ae8c231e81 0x364468d83130eba 0x15c42de84b70b3e) (w 0xde452c4b5d89a2 0x3c8c5b88b5c86f3 0x100402984850916 0x9e40098f450cae))) (q (q (w 0x2c679584d10162 0x1d5a5aec5c30ae9 0xe64764875d076a 0x1014028811b16ba) (w 0x1ac1ab800f0026 0x3cca5b8c0b100da 0xe645b88acf0f2e 0x111408d8b5d073a)) (q (w 0x10141ab840300a2 0x1b40358013001e 0x10ec28d4b5d8162 0xb841494b71888a) (w 0x135c28d4ec99d8e 0xa6417281329e47 0x5e438d4f2b8526 0x37e44ca41798c46))))) (q (q (q (q (w 0x3d164cf89991342 0x346a7a3c44509ed 0x3c20080510236 0x1ac0588b5d0026) (w 0x3d3625887109e97 0x1527a7c12d0235 0x9d476480af031e 0x346c7a784f69ea3)) (q (w 0x111403584d1001e 0x2c60588b5d1e96 0x2d761c8838f0015 0x9042bb871902fd) (w 0x3c0058b2f0236 0x55c0a785749e97 0x100a7a5cf4b1ea7 0x1d5c7994f558026))) (q (q (w 0x3c08d85750ee6 0x19840c68bd89eaf 0x1d743ab87990f3a 0x1e547994f599e66) (w 0x334c1ca8b3d1eb7 0x30ec7ac865d0332 0x14c00582491eae 0xd5c7a980511e96)) (q (w 0x10ec2228013080a 0x19fa7a5c0b11eaa 0x15c27aac2490482 0x10141ab8051194e) (w 0x4c0078f4b0e2a 0x37dc5c18c5e994f 0x26045188a33136e 0x3d5e7948f329e97)))) (q (q (q (w 0x15da7accdd91e65 0x3d7638a875d0626 0x3d7e7998dd91d0d 0x3d86525868914a1) (w 0x3ccc6ec8f5d1b8d 0x2cbc1018f5f0cba 0x14c7ab81570016 0x4c20283570806)) (q (w 0x329e65382790162 0x371e1c5838d0015 0x10027abc20302fd 0x46c7a780511e8e) (w 0x1344009800f1e12 0x3d527aec069194e 0x3d767ae8f5f8bf6 0x28e27b1c72514b1))) (q (q (w 0x27927b0c9011ec2 0x53c5874f6584aa 0x144c2154f6782ae 0x2ec60608bb08a27) (w 0x29244df8a2112d6 0x3da65278a411402 0x29444b68bb11381 0x280c5258a431446)) (q (w 0x3d9c7ae800a9ed7 0x3c227aec0b1194e 0x3d0e7ae8ca71e86 0x10027b6c73b1219) (w 0x3dbe32b87110916 0xff402a818f0461 0x3db47b78f310cc6 0x3d0c7a08f370026)))))))) (q (q (q (q (q (q (q (w 0x9e411e82410492 0xc4c3ae84d10222 0x329c7b3800b1e12 0x2c7af8f5d0162) (w 0x2c60588ca71ece 0xd66028805306b1 0x100c203801111dd 0x137426f8064880f)) (q (w 0x3cc60448f4e994f 0x28da7a1c7730ead 0x2fcc390c72b0e42 0x3d3e6af875c97e7) (w 0x101c5f98651012e 0x329c2bb8f3300d2 0x17c2203c3570162 0x23bc2024f5d8766))) (q (q (w 0x19a477c00d0012 0x15c47afc4dd09be 0x3d0c2ba4f6d8b86 0xd5c7a98f6d11de) (w 0x3dbe13588ae9e87 0xe645f987970ead 0x2c42038f331e86 0x3c82203c3571ea6)) (q (w 0x101c1ab80b1194e 0x2a060d38a809e43 0x340048d4b0035 0x3d0e00480149a97) (w 0x352a1b8c65306e1 0x2c47948f530b5a 0x101c1ab8f331e42 0x101e79987570f2a)))) (q (q (q (w 0x275a6a5c2f70529 0x258a790c9cf0e3e 0x28cc5188a191762 0x77c39289f9136e) (w 0x2478a4f299ed6 0x1b045214f6b801a 0x23c0694f719496 0x3dd61ee842a9ee7)) (q (w 0x13da7bbcbcd0ae1 0x3dee7848f799e62 0x38440668423006d 0x2b3a7bec51d1756) (w 0x3c646ff4f7f8f42 0x38be717899e9e33 0x3de62688f790ae9 0xa5a7bec5371ef9))) (q (q (w 0x152c7bd4f8184d6 0x101c7b384d11e3a 0x32e42eb85709ef7 0x1d5c7988cb1088a) (w 0x3d9c2688f7b1e12 0xf7c0334f7b880e 0x14ec6194f83979a 0x3e1e2d68f169f0b)) (q (w 0x3db478b4f89870a 0xf8c7934f178716 0x3e2478b839b00ca 0xc4c3ae83191ece) (w 0x3c2408c8f830ae2 0x101c2688f7b0162 0x3c5c1ba8f869e2f 0xc4c3ae8f830ae2))))) (q (q (q (q (w 0x3d9c7bd8f090232 0x101e058840709a2 0x27aa78bc06d0725 0x27844ee89e71bf2) (w 0x257c5d88a109edb 0x281c4d889f3141a 0x5c44e4bb1941e 0x10445c18b5a802f)) (q (w 0x28045108a411bee 0xad244eca571492 0x2e727bdc26b1b66 0x289452284110d66) (w 0x2e765268a0514a6 0x3e1e50285271449 0x2941aa823100a9 0x35944be4f89814e))) (q (q (w 0xeec6994d659366 0x322664489a89a67 0x37c27c3cf87142d 0x9c45c84f8b8dd2) (w 0x369626f8da49723 0x15c27c6c009095e 0x37da7c1ca8d1f06 0x7ec7224f8f9706)) (q (w 0x14c7234f918492 0x342bb84050e2a 0x3912477c35711de 0x12dc6d38e4580a6) (w 0x23bc7af85711872 0x23be1ab8f531f22 0x28dc61cc72d1349 0x29c7c9ce2b1b4f)))) (q (q (q (w 0x3d727cac4d109ee 0x1e547c44f5d8f46 0x6541188f5d19da 0x29402a8f950cba) (w 0x110c1a684f7014e 0x20842348065088a 0x90411e8f9114de 0x101c47784d10492)) (q (w 0x3cc47a3434d8162 0x13442b885731972 0x208472284009ebb 0x134453c8f6a9043) (w 0x2c420388ef1ece 0x368c7234a79869a 0x15dc08d8051009e 0x336478c4e459972))) (q (q (w 0x134472283f900ce 0x3d9c53c839d0732 0xd34058840711de 0x3cc47a3882094f3) (w 0x440048d1b096e 0x3d9c2688f5d14f2 0xd34058840711de 0xed43b983989043)) (q (w 0x20843ae87571eba 0x2c44778f67069a 0x137c2b9434d880e 0x34da410c14f00c6) (w 0xc6c34148ef8012 0x29e62b885750e2a 0x34de1248a6f00c9 0x1a0438a831b0aed)))))) (q (q (q (q (q (w 0x19443754e458cfa 0x100c0338d2f0cae 0x39143ba84b7001a 0x3d4c6d28a791a6e) (w 0xd3420380b106ae 0x34be3928dfe94f3 0x206403383130eba 0x24e45468b0f00ca)) (q (w 0x3d9c1a684070162 0xd047a04f1994f2 0x13dc05280551ea7 0x32e419184451b1a) (w 0x391438b811908d2 0x9241208f551a6e 0x13441a684070162 0x1d5c78a4d3794f2))) (q (q (w 0x1dcc3ba85c314de 0x34dc7c684070162 0x29e47b3834d1e32 0x1ed47c28ee094df) (w 0x37d43b6888b1702 0x1a0c41f88ef0be6 0x12dc775831b001a 0x32e472285770d62)) (q (w 0x3e342cf84d106be 0x34ec40c48ef9ece 0x189447783f91a77 0x34dc7c684070162) (w 0x29e47b3834d1e32 0x32bc02a40b194de 0x1d741a083430626 0xd3453c84d10162)))) (q (q (q (w 0xd366c682988163 0x101e098814f0235 0x2c4477c5811e65 0x101e203857894df) (w 0x3c4a53cc0970235 0x246ff8caf8016 0xe72722c00d1a6f 0x161c78e4f1980da)) (q (w 0x3dae76382949ecf 0x2c6058857d14dd 0x53c03182770131 0xb947c04a6f82a6) (w 0x3b261358ec89f0b 0xeee1dc83bb0bdd 0x268a7c4c2490eed 0xb8c7c04f459e8a))) (q (q (w 0x3c660358f189f1b 0x3e4609d813d0531 0x3e5613782711865 0x101a7cbc58300a9) (w 0x18a203c01108e2 0x3e6638d8b2304e2 0x2ca203c4dd080d 0x3e6e149829b04e2)) (q (w 0x1baa7cec1531c21 0x80433f868308de 0x9b41a64f9f9eaa 0x270460b896c869b) (w 0x6527d0ca23134e 0x1941cd419584f2 0x3e9610086829f47 0x8c27b3cf6717e5))))) (q (q (q (q (w 0x10027d3c241047a 0x9b40ca4fa98cae 0x3eae17a8294832b 0x291e51f86c1148d) (w 0x291c35c86b51479 0x3eb61b089e4948f 0x2f323c1c7831e39 0x3ebe2b88f5d00d6)) (q (w 0x46a7d8c57d1581 0x161c5604fb38012 0x3ede78e8b5f1f6b 0x3ee64e9836313d1) (w 0x32e420084910ae1 0x31d663a89ce9f77 0x15d42f481451ef1 0x15c47d783569f7b))) (q (q (w 0x238c61f80f89f7f 0x29fc15c4c3f81fa 0x257266fc00919be 0xae27e0c9610a56) (w 0xada7e1c71b0c1e 0x19941718f8d03b2 0x2fac4df4fc59f86 0x21c43f0873713ae)) (q (w 0x3cec613888b1112 0x25a471c8e30576 0x14947e288e30c9e 0x2f6404480951962) (w 0x3fc6148e15064e 0x15dc028875d1602 0x189465c84010806 0x3efc2cf8fb70162)))) (q (q (q (w 0x31d2471cf1d1f6a 0x5447984fb78e3e 0x3f1e7848cb11f8b 0x19345be80950e35) (w 0xd5c2bb80511852 0x238c2228fc7080a 0x25678e8fb51f7e 0x2492471c36b1361)) (q (w 0x1c6415c82b105ca 0x2b043cd8f1c9853 0x18a04ac09509a2 0x3f142bb41ff83fe) (w 0x17ec0194fc98ae2 0x3f2e28f871b019a 0x43408a81ff00a9 0x27141b289aa83ff))) (q (q (w 0x3ed43cc89509f9b 0x13da04ac0951e3a 0x3ebe7d78f091f8a 0xa4a7e7c725136d) (w 0xbac7b94fd18322 0x337c0da82b10572 0x32641028e4685d7 0x10141ab80530d06)) (q (w 0x337e2f98c191582 0x1baa7b9c11500c5 0x1bac0ff4fd380d2 0x62c0bf41ff80d2) (w 0x17a40a28f5c8317 0x15cc222844306ae 0x3ec42d78fbb0ae2 0x273c53a89b69fab))))))) (q (q (q (q (q (q (w 0x19f4121868294eb 0x3f6617882969faf 0x26dc7edc71f137d 0x3dc18388de9fbb) (w 0x3f0c3ce85dd06a6 0x385400787570eba 0x112432a8bb30236 0x100c0288053088a)) (q (w 0x175c3ab4fc3880a 0x29e27f0cfc71fbf 0x3f842028fc300a2 0x16b45e685771f92) (w 0x3c747da80b11f7e 0x3efe1b089de94f3 0xca390c721171d 0x340c7c94b8f810e))) (q (q (w 0x27b4698896a9f87 0x295c5108a13137e 0xbac2ee80f70e42 0x16b42d587570696) (w 0x19845d98e150b3e 0x11242b885771f92 0xd5c66f8051088a 0x25405884050806)) (q (w 0x29e47ea8f1d1f6a 0x17767db8ef2812b 0x332c7e484691f85 0x1d743ab8f5d0bae) (w 0x3c747da8a79012a 0x16c46798572812b 0x326465c84450886 0x25678e8fb5012a)))) (q (q (q (w 0x11166f88c3b11d5 0x254390c4d117e5 0x29e67b28980812b 0x203266fcfbf1361) (w 0x6ec15c4cf39002 0xd846b24d318e32 0x35964e589b313c2 0xae453f8d310069)) (q (w 0x170c5e64d318e32 0x15c27b2c5730aee 0x15ca7dbc46f0b5a 0x7fe7db85b103fe) (w 0x3caa5d9c12f1765 0xb8c1494f2b84d6 0x11bc4634fbf84d6 0x15d40a285ec918f))) (q (q (w 0x5342ba4fc38b62 0x3f861b289c49fab 0x27b27eac1551fa9 0x3f8e4eb889d06c6) (w 0xca641cc8313b5 0x137c698408f811e 0x3b1c17882929fcb 0x1a2e34586f09fcf)) (q (w 0xada7f4c4b30859 0x1fa27f5ca7f1c22 0xd8c4ee4fed8a9a 0x14bc4fa4fef938e) (w 0x1c6a7e0cfc119b6 0x16ac2b84edb9db6 0x31745d44ff189ae 0x2dd60d38b7498bb))))) (q (q (q (q (w 0x3e527f9c6b91751 0x1e2c69a4ff58e32 0xa4c17d80b29a6b 0x1cac4e44ff78532) (w 0x273a7fdc9cf1ff3 0x5d446f4ffd8e4a 0x9ac1738f810e36 0x4006396899e9fff)) (q (w 0x34d404a50039462 0x38644c850058162 0x401e17a8f409c33 0x270a804c55919a5) (w 0x294c4c689f119ea 0x3de267ac9db148a 0x12a6266806b0952 0x2f347bcc06b1e61))) (q (q (w 0x402e2688fc91e12 0x40364b88b87131d 0x26344f888951385 0x26364ed8a4514a6) (w 0x3edc59180651a6d 0xff4802900b03fe 0x332c05384d11f62 0x3d0404a8f330a96)) (q (w 0x34de65c8fc883ff 0x332c7d884d103fe 0x7fe04a8f330a96 0x1d14077900719d9) (w 0x1e7c028848b0be2 0x332c7d881ff1f52 0x7fe04a8f330a96 0x152c7d4cfc91995)))) (q (q (q (w 0x704158500589a2 0x194465c9004a00f 0x2547998fb103fe 0x33d667a8a5883ff) (w 0x27047d8c6b91b81 0x28e4528898b13de 0x13447d450059486 0x3f567ea80d29f53)) (q (w 0x1d5a807ceed1475 0x7fc7da90118f2a 0x3f5c3754095812a 0xd9444e41ff8cfa) (w 0x2a809c9bf13da 0x104421a4f579eae 0x45c2d88574886b 0x405e38f8a48a02b))) (q (q (w 0x25280cc1810bfd 0x3c727accac11eb2 0x27a280dc0951bb2 0x34ea80ec9e50d22) (w 0xff46c680551d06 0x1e7c7944e8384da 0x80c18e833319da 0x37641368d910016)) (q (w 0x16b47ea8b0b1a76 0x32647f8848b0b3e 0x3a0c65c84011f76 0x13447f680951bb2) (w 0x332c05380af0162 0x3a0e7ac901b0a96 0x29c7418f371a75 0x3764136854b1996)))))) (q (q (q (q (q (w 0x2547ac84d12036 0x3ca6136871a9d07 0x26dc4f283651e95 0x36345ff834c9e97) (w 0x3a0c24884f30b12 0x254058826d1eb2 0x3a0e104832497ff 0x3d664f383651371)) (q (w 0x2962735ce6b1379 0x3d027eaca510d6a 0x18c7c54ff197fe 0x3a1a80dc06500ce) (w 0x268280fcbff09a2 0x40447f850218e5a 0x406a80fd01f2047 0x6f4005502584f2))) (q (q (w 0x3d5e13c85f71eae 0x15c40cc8d530b5a 0x14c32a8da51932 0x2ffc202840306ae) (w 0xc720ccd01f012a 0x1c6a202c1fd1ea6 0x188a7a9c5f704f2 0x300a813c4b3096e)) (q (w 0x354a601cb6f0d6a 0x66478481191ea6 0x1d720ccd01f012a 0x25476090298682) (w 0x9ec38d502ba03e 0x2545ff883b205b 0x40be0cc85f3203e 0x2c818c1170649)))) (q (q (q (w 0x230c81782790412 0x25405881991832 0x26ec1b289e88333 0x12140888054a05f) (w 0x20ea819c5710ae6 0x3e0c5f0883b9b4a 0x40d680f809517fe 0x9e4202c4052065)) (q (w 0x1541fe8e86a067 0x40e67a090378682 0x170c0058203063a 0x2ffc058865f2066) (w 0x45c81a82790332 0x25480f8f650222 0x2ffc5af8f409ecb 0x291c3b14f659eca))) (q (q (w 0x44481c865ea077 0x40d48198be10aee 0x407c0588bff0332 0x2ffc7a0875d012a) (w 0x2ffc0588404a067 0x25481a8279203e 0x199481b875c880b 0x15dc088819917fe)) (q (w 0x25480f840517c2 0x6bc12550379fe2 0xd9402e8b56a073 0x290444e836706d2) (w 0x245c4a58a4913da 0x12642de8f3b1c56 0x1bfc38490390016 0x1d745808d01062e))))) (q (q (q (q (w 0x40dc0e5865b0806 0x2f842bb8c991fe2 0x2c431284050b3e 0x5b480f809517fe) (w 0x40cc0cc8f65206a 0x2ffc8158f1e80bb 0x9e4741419980ba 0x15dc18b86828807)) (q (w 0x2ffc3ae8f1e880b 0x1bfe13c8bf88933 0x10142428e8d1e3d 0x1c5c2b78bb4880b) (w 0x1016202883b0e13 0x15be6c8856f0805 0x15bc80f8bff0809 0x2c404a805d0332))) (q (q (w 0x1b243bc405d8932 0x369469d40958f12 0x6663ae8f408163 0x172202c7891655) (w 0x3e1c5ce405da046 0x231c7eb800c8933 0x26ea2b7c4dd1932 0x25da41dc9e90ff6)) (q (w 0x227653182c70596 0x231e4f287fb136d 0x298e4df836513d9 0x1d9c41d8b6f1cd5) (w 0x2e766c6831c9657 0x44478e902900a9 0x1741ef84dd0aee 0x2fe63958a12976b)))) (q (q (q (w 0x37645da83fb1d0d 0x3a2a5dac05d1e3a 0x273a5ffc75d07f6 0x32647a74e839f5a) (w 0x445da8f1d0aee 0x2ed602e83df09ba 0x3d02743ce910bd1 0x13741f1871b04da)) (q (w 0x6541184e8b80ba 0x8e41e64195862a 0x9b419982f5063a 0x3a4639289f88473) (w 0x1ba278fcf6d13d1 0x152c7d74f4f896e 0xbd41494f6589ba 0x2ed47b28f329edb))) (q (q (w 0x1741ef83e30ade 0xc546af4bb59d16 0x1d742bb8c990e36 0x3d962a58e869d17) (w 0xf7c1f18e8b1769 0x17602e801109ba 0x2ed6121823f0c45 0x3a2e02e857d1e65)) (q (w 0x2672542c7971509 0x143628689970e56 0x17602e85811d15 0x2662745c72d132d) (w 0xcd41904f878e5a 0x3fc60ef8a509f5b 0x148280fc2210d05 0x2792811c0370066)))))))))) (q (q (q (q (q (q (w 0x87c5ce50298d22 0xa5a5cec34d04da 0x9b47fb502b8322 0x30b464150339b1a) (w 0x40d62c38bf2985b 0x137400681170af1 0x7e401b8423206f 0x135c2bc811903fa)) (q (w 0xc8c120820c8847 0x33dc2c450399632 0x40fe2be84f4a07b 0x410623786cb0cf9) (w 0x160068e110009 0x36227cbc57f1f2d 0x14ac41f4d8984e6 0x2c00680091dc2))) (q (q (w 0x6e004801aa087 0x17aa179c2f31d99 0x3e5a225c5ed0896 0x3b3608c8a8d19ee) (w 0x15c4088846700a9 0x162427d50458ae6 0x36ae13d8daaa08f 0x36fe0d38dbf18bd)) (q (w 0x41261c383850015 0x288a825c3411165 0x2c3a826ca030822 0x298c52b504f8b12) (w 0x39ac35c8f5894c7 0xc8a828c7670ec6 0x3b042ba87190cee 0x13442be8fec8cef)))) (q (q (q (w 0x13440579046a0a7 0x299e2688a66a08f 0x2232063c0c70065 0x318c4d6485b90b6) (w 0x9a631c9bd12e6 0x106401b5055814e 0x14dc27a5057819a 0x26045c389b6a0b3)) (q (w 0x514095816aa0b7 0x417e3cc875ea0bb 0x3c3c2c087991d55 0x87c6ed50619c56) (w 0x13442a4903e9bb7 0x418e2348496a07f 0x4196017802d0c0d 0x1812833c20100a9))) (q (q (w 0x227a0d2c1a50d8a 0x444833489f8bf2 0x1d72833c31f063a 0x303c78d50699a06) (w 0x131c24b4f1ba0ce 0x323e0048c8e898f 0x419e03980750755 0x134482380af1e8d)) (q (w 0x16247614f478b12 0x41ae8348e2a9d87 0x41b61c383850035 0x105636184150c05) (w 0x1aa2361c27b1d99 0x22354c5fb04f2 0x2c1c19285c1040e 0x41be08c827b1d9a))))) (q (q (q (q (w 0x174332903f17e5 0x41c6681875a8ccb 0x1a8c459872d134a 0x19943818f1d0d4a) (w 0x152332d061146e 0x1a0a719c26d1c66 0x22830ce3308d2 0x388e13d8ecd1c46)) (q (w 0xcec0c8826d0525 0x3f9c7df8a629d9b 0x9b4029833b0322 0x374613a8dd09fcf) (w 0x1d5c383906320d5 0x3c7434c805d206a 0x2fe62c38bf8a0d7 0x41a46bc870720c5))) (q (q (w 0x2fe461c869900ba 0x1c1e78e906b146e 0x38aa5fcc4d109e9 0x30e66bd87031bb2) (w 0x1d743f083270619 0x3fc5d487031112 0x2c3c4f28c7517be 0x273c52d84d11602)) (q (w 0x40d438f8f3d1872 0x3d2261cc7071e3a 0x2fec4458b810b56 0x167c38f8a311466) (w 0x199432d86251872 0x6bc15b4c398e0e 0x3d4423801b2026 0x4114232853d01d2)))) (q (q (q (w 0xd04746831306de 0x13d42b88dd9022e 0x9c044875d09a2 0x148a074c587161e) (w 0x4b40748fe31c2a 0x32e46de8703004e 0x1894587857117be 0x1c1c61c86650cb6)) (q (w 0x2fcc580858709a2 0x2df481640e99e3a 0x1ed42d58a2081eb 0x167c5fd888b1702) (w 0x280452486c101d2 0x196c3838c391482 0x782074c6250cca 0xf420d7c2f10322))) (q (q (w 0x9a1e8c33506ea 0x2d4c5e5812f1e12 0x161c58689510eae 0x15c45b685748a7b) (w 0x1996120831e8cb7 0x1d72360c2790645 0x1fa2381c75b0e06 0x3a479d47078aa2)) (q (w 0x2db63928a2281d3 0x3e52299c5330c5d 0x3fcc4ec4b7d97ee 0x16225fbca5113de) (w 0x226c7614c399cc6 0x40fc21d8f229e93 0x35e2791c53f0b56 0x13148314e439c86)))))) (q (q (q (q (q (w 0x16046bc8d030ea2 0x2a40b38c149f2b 0x1d72054c55705ee 0x160453d805d1f2a) (w 0x16b42d88e48982b 0x38cc33b82410412 0x13c13681111e36 0x1604028906906a2)) (q (w 0x38ce3ce8b648cef 0x22cc2c681911f35 0x392617883490b0e 0x8fc1e6874f0461) (w 0xa4c13781c9048a 0x64412d81af1d92 0xbc41a4858b1166 0x1d3e2348e8c8463))) (q (q (w 0x3c6e115822703c1 0x19a7cac47100c9 0x7b45524f9b8232 0x3fce1008daa9fc7) (w 0x29ec2c68a830eb5 0xb6c2998a0aa027 0x27947a3896318ea 0xd2c02780a90cee)) (q (w 0x20044a140a9982a 0x28844df85339116 0x3c8c4f68eb71bee 0x3ebc71981911fce) (w 0x305468186ab1492 0x40fc057805d0926 0x290433085491996 0x1cb44d2870712d6)))) (q (q (q (w 0x3a432f8f1d0b0e 0x19de38f8bf309a2 0x124c2448fc9004d 0x1d6c3ab833f1a06) (w 0x18ba60ac58709a2 0x28646cb852f06be 0x1aac79182db03fa 0x124c1fc89e51aa6)) (q (w 0x1e747d780a700ba 0x1524665903f0152 0x30545188a350cc2 0x28dc715870712c6) (w 0x3a432f8f1d0b0e 0x2a633b8bf309a2 0x3cea074c33918d9 0x8cc37840a98152))) (q (q (w 0x2a4443286bb0c0a 0x32606480328467 0xa6a33bc4dd113d 0x77617b80fd03ba) (w 0x36aa35dc04f208d 0x227e38a81191772 0x15be2fc84710add 0x2ee61c586a900c9)) (q (w 0x1de23c1c7830151 0xe4c3be4c6d871e 0x354e035806d0da2 0x283450387b513e5) (w 0x28c45a68a189bef 0x3c7429e8bf29d6f 0x15ac81e47838f06 0x3ade75b89f89e47))))) (q (q (q (q (w 0x3d1e005800d1031 0x3d227d7cc112081 0x3cc40134f4988de 0x121c2bc4027961e) (w 0x40f60a483929fcf 0x18a81fc1451e61 0x38fa361c38d0d86 0x1044820cb751526)) (q (w 0x14424a865aa08b 0x9e7ae8026a08f 0xa6a7aec2f11ed5 0x20627b5c2f1031a) (w 0x347e004800b1a3e 0x1b9a831c46f1135 0x3efa835c06b00d2 0x2c8c03150738322))) (q (q (w 0x9c2b98939022a 0x2fcc71584d10b0e 0x46c2bc41159e3a 0x46e035801108d6) (w 0x2fca78bc06b1e2d 0x9e8358f67004e 0x2f7a7b3c4b10ae9 0x380283ac5810f0a)) (q (w 0x2d943bd8d5f1ece 0x34e4835907509be 0x259a7b3c7850b02 0x3d9a83aca1d1516) (w 0x1e0c0548f1d022a 0x3c727b3cda7022b 0x15ca83bc0a91a72 0x2c8c81a89391ee6)))) (q (q (w 0x1b7436d801b1ece 0x3c7408a90770152 0x9c83b40a98e42 0x15e2013c7830152) (w 0x15c2054c5711cba 0x1c8626881158afa 0x1e0e268858717bd 0x262c4f790451381)) (w 0x5efc9d91406 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10219793473103403728900),(1,9445872513348911407301),(2,569519521387309359252769194142),(3,14093884491596361850967),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,1261091464453488645),(12,9150639029325103300719),(13,1117005968963780728),(14,2048711556803578913924463196241926),(15,1603340847951945733),(16,117658147291287),(17,1139513522209980564),(18,12617996332616766644249),(19,9150634525731852083386),(24,106663500726409),(25,106663500767378),(26,106663836401810),(27,109414427410578),(31,11275534473),(32,13423018121),(33,13423149193),(37,15089778950057228369924),(38,1148554810352263384),(42,13691617436),(46,129758010237125),(47,1148557009912471767),(48,1121517267924459668),(49,106663500832914),(50,106664373272722),(51,113812473921682),(55,9372022455321329320094),(60,9334926305739763105938),(61,1139541013624791229),(62,131954281685163),(63,69520023853916902279889046),(66,1896029738250698771),(71,106663500800151),(72,819753549076562071),(74,1148554810352296126),(75,128658296758419),(79,10182981059645553156114),(80,10182981059645553180693),(84,8191340772507713486999),(88,76170444189513452298395810),(89,954848893111279762),(90,954862087519273109),(94,11437553313642614874137),(98,10256632915856673923090),(99,873798943896707223),(100,968380583385440407),(104,819742003801809042),(105,963857191877664914),(106,963870386419859607),(107,117659959255191),(109,120411020517526),(112,217894373905014531829954412552),(116,9445872497405992804545),(120,102266259726501),(122,1053968770736283795),(125,534854781291855223646099546248),(133,15121510078609214046209153087049875460),(138,999919528095400138),(141,67103463608385938268831900),(147,11806208975238511067165),(153,864779649745617045),(161,1072094460884192719966379917334),(181,864779649745649816),(188,8781690634858577576099),(196,10773348927599370608674),(197,68310876628332994337489059),(201,94569275629730),(202,584364222429493580707906519195),(203,98967590576290),(204,129757137567924),(208,13208364209916566904867),(210,13208440771110232252457),(212,2089281327771555914135819929124868),(214,574473699433001613256558190728),(215,58337349310489194053025928),(225,1076460377775333538),(226,1035923583082487970),(227,1035927981531660455),(228,1035927981531652258),(230,732894659248564768110910160932),(232,257508455162160218573373620232),(238,576945347238037414245242708116),(239,16107151472),(253,8781713157803979694253),(255,628946084214071732561583390922),(258,1058459173606678686),(267,6491103965106261146749767719919624),(268,16980517051),(269,128452316392185424108691497),(280,626467181267477535289538584712),(281,15680241428791619805231),(283,130870278536229392593797158),(284,77380439803184168775884975),(295,18776927656597554358921924727409786884),(296,131406606360739),(303,77380144655278989490192557),(305,864788446912544936),(306,1080961229026295973),(307,1080969475564880044),(308,138550545711205),(320,71939794188723605458084010),(321,1148557009375183023),(338,31133049917344037327937561),(342,6752323574330410852500),(358,864791194214801465),(373,529900603504439915668638515355),(377,7527140876319328665753),(386,5030565002197725974164590453653668),(404,38387564160299237716172841),(410,112163139592379),(411,7859263338287885222045),(412,1153060607593291963),(421,16980467905),(422,918837140468826260),(426,1135012671898730676),(427,14228742341),(428,1135019818925662394),(438,118479416146543790858043398),(439,98966449619093),(440,5050909321196418182810300444950690),(444,17047715966),(447,1153061707239137463),(458,1144019871287689398),(459,1121514519010992287),(464,15089787958356128956422),(465,1544791853705510950),(471,7121303499498463723668),(475,16912908412),(477,8191327260608715808953),(478,9187325324955051434148),(482,9482495752530923241638),(488,77378779596215884910551200),(493,1878041731241902147),(506,812120101569158108182561185800),(511,8154415753665008828565),(512,112163609419970),(513,1058450378587398298),(514,1148554810351902895),(515,71032583252144118314819770),(519,12618144951954360098889),(522,13208440771110232580175),(523,12027664488512367419458),(529,549711574064342531236320092331),(533,963883583378350274),(534,1035941177416278210),(535,1035945575865450695),(536,1035945575865442498),(538,257522661258232988006093455382),(543,5192928278382762126847120525181110),(546,589329282504779927391449628818),(549,9445782426513024032928),(575,1558297154224234522),(582,77380107892409526124085408),(588,42207857223901414881944767962855309406),(593,210015244378174),(596,39881302545943306615117570471076888762),(604,314469112581547970930959638598),(606,1513254010252525640),(611,72846488485888830205403332),(614,1080978823360118984),(640,869297544769216676),(646,1736884),(647,9445854489604284637383),(649,8228225251256720482498),(650,1153058409979502793),(665,14130777965447310925849),(670,1153060609002791125),(673,9445881505704490492057),(691,129206710583459),(692,71939757254721205549359317),(695,1062978719441445059),(708,121510733455532),(723,9408897926320587399322),(724,12618144951954359705625),(750,1144019870951612479),(791,38387859393793702656196664),(803,136347026006057),(813,67103500542403732950991004),(818,6936818042713390014618),(827,1058466322244468931),(828,72241988714110318246510746),(837,111225787599531549674766384),(838,13355951676603929157709),(841,1153058408301600921),(851,138554573168874),(852,1071985916682657955),(854,138554371817629),(861,986405429537317021),(862,4685981949864469717065),(864,846779545692692634),(865,77077212341196320501153951),(881,1144046262788374758),(882,112161730027669),(895,1058450378654703779),(897,1139543212514050236),(899,8117526774615043907737),(900,71032767728592055201939643),(903,9445818464106941358256),(905,1067481766225600674),(912,122060489269450),(935,9335110967619613073595),(948,2576145827362085630820895456452649),(952,16644751446),(961,1153060607727722709),(973,139104396083420),(978,14351864145614343290884),(979,1153042464845856863),(980,1582191371073917402547305542893572),(981,14499483139698522718212),(982,14647012050793696116740),(983,14610163604140780027908),(984,9335137999112041693236),(985,197370860912734),(986,13208364209916567281737),(987,732894659248600801855731433497),(988,3547457),(989,3383639),(990,14315015698961427202052),(991,1582216129875072045039775274549252),(992,129660762420795607546544150),(993,3514711),(994,14351918195407746891782),(995,8781708649255677542556),(996,14610172612439680614406),(997,3137883),(998,1153058408301502617),(999,31435871735624143573663766),(1000,3252501),(1001,21103076649220553042591711637287256068),(1002,3186967),(1003,1121523315305283753),(1004,3449113),(1005,3449175),(1006,3514649),(1007,3137851),(1008,3416379),(1009,3416411),(1011,3219749),(1012,8117540287063797440665),(1014,3449129),(1015,1724930340235698246),(1016,3547433),(1017,3219755),(1018,3350827),(1019,3219787),(1020,9335011874682304741522),(1021,1720444882952658999),(1022,1139547611097522360),(1024,3449143),(1027,3547447),(1029,96718234826097957422948393),(1031,873800593164091450),(1032,873790697559441448),(1035,14130498728526183071776),(1036,106663500726372),(1037,1035934577795940454),(1038,3187015),(1040,67103500542399335240056991),(1041,3449161),(1042,1148554810352296158),(1043,3137917),(1045,3187019),(1046,927837191354384408),(1050,1153058409375244441),(1051,1720444884026400823),(1053,115461049714214774791553118),(1055,900826588974825544),(1056,571692156758394553084105021472792922603524),(1057,1053948976305422442),(1058,1144020968852832382),(1059,1116999371088609400),(1061,3416421),(1062,3449189),(1063,3023207),(1064,14130777979743512600614),(1065,4685981958109867327550),(1068,3416427),(1069,3137899),(1070,1135013769598091388),(1074,3481969),(1075,873798394140835894),(1077,873803891698974784),(1080,3449209),(1081,954869784503271508),(1085,963876983758012502),(1086,13208440776058035019846),(1087,128651249950725),(1088,3416445),(1089,11474167581912007639088),(1090,3137905),(1091,13245271212161739063376),(1097,8523224525002509672598),(1098,34155954726159423440871465),(1100,6789226075724801400982),(1101,1071985919098699949),(1102,864791195288543289),(1103,71032767724088454567911571),(1104,70124818809618394554597512),(1105,9187528009481090367648),(1106,66801195160903945496641682),(1107,1616840650576674838),(1108,968391031161823382),(1109,633892403467033606796287901848),(1110,108203030301612311141081161),(1111,9334921797192333541524),(1112,1080969476504428716),(1113,139103053766828),(1114,1121523314298650777),(1116,103668635911126749116792840),(1117,9445602263833278406807),(1118,1148547112294277310),(1119,1121523315104096440),(1121,1062978720179380399),(1122,569483248557709473859642834972),(1123,14094177263506634342494),(1125,71032472549158379721228440),(1126,1121523865061089461),(1127,9187518980837935972488),(1129,9335174024611331842232),(1131,103915124465826),(1132,1035937876733141093),(1133,1148557009375445182),(1135,6789217068525479542932),(1137,7822239212209657339963),(1139,76171182144862937689981130),(1141,8781690634857503539346),(1143,14832853204),(1144,76171182144862936817508547),(1146,968378385838825619),(1148,124259109609619),(1150,65289853518029061671288978),(1152,131957099831405),(1154,819738699427684393),(1156,819747501359243321),(1158,945859288190328995),(1160,1071984270166769859),(1162,65289853509024612403929224),(1164,65289853509026811628535944),(1166,1004420374849577106),(1168,129206912049330),(1170,1004420378809008279),(1173,927840490963058740),(1175,927841590474686518),(1180,1058467972988494019),(1183,981897980142665818),(1185,11437553330685716389913),(1186,34156102471267492534231065),(1190,14093884491596361637947),(1192,1153060609002922204),(1222,5152326320066700285549632944062524),(1315,1080992568865448047),(1325,1736825),(1326,131956831363177),(1327,136355549855849),(1328,6715371514092491055158),(1329,9372062987717371166783),(1330,12885893184),(1331,8080646798915438813337),(1332,6789217068525546659988),(1333,7969961829224420925593),(1334,131954818482281),(1335,63475763726756775992746132),(1336,14462598659850004201478),(1337,1040453574143393993),(1338,14094150241908870201444),(1339,869299194237984922),(1340,864783495015989297),(1341,139104127639708),(1342,3383607),(1343,113261375971486),(1344,108203030301612311140818985),(1345,1139541013624758459),(1346,1139547610761879745),(1347,129208120131762),(1348,11437445230550160171049),(1349,11437373172956122243097),(1350,999920078253678739),(1351,544759813722670512407171031194),(1352,3481959),(1353,2941239),(1354,140204713058511),(1355,140754468577483),(1356,1153060607593291957),(1357,130305752391836),(1358,1148554810352320734),(1359,131404995747998),(1360,1085496718316355754),(1361,1121523314097201315),(1362,13355951676603929239594),(1363,1071985917487964323),(1364,1148549312122773662),(1365,1121518367436087446),(1366,140754199969945),(1367,140204444156057),(1368,1153060607526183069),(1369,136905372795096),(1370,136905372786904),(1371,136905372786903),(1372,1121496924677259414),(1373,140754603065559),(1374,968391031363518614),(1375,1139531116543770772),(1376,121510263562434),(1377,1121528813937238197),(1378,197370860912702),(1379,3137879),(1380,1544804498559189054),(1381,1720444883556851791),(1382,1040449725718405270),(1383,1153058408301600951),(1384,1153058409375342775),(1385,3383679),(1386,3137913),(1387,9482711950605160300746),(1388,1121523865061073065),(1389,139104932790456),(1390,1139547609419489464),(1391,139101912703165),(1392,136905372795095),(1393,122060489269402),(1394,16980353196),(1395,1148554808607260822),(1396,140202162692246),(1397,869299193969549462),(1398,136903761100886),(1399,1720444882751512638),(1400,1153058409375342773),(1401,8080529691030267969683),(1402,1153061708312830127),(1403,1153058408234655928),(1404,136904768684225),(1405,136904768676033),(1406,9150553443889283211369),(1407,70126220762173494508462216),(1408,139104395894977),(1409,1153058409308233897),(1410,8117540287063797637315),(1411,1058466323385409690),(1412,3481897),(1413,1121500773102297238),(1414,1153060609002741948),(1415,999920078253891738),(1416,57491281268285738268900803298793144324),(1417,227057674731582),(1418,140754602877118),(1419,1035941177416278213),(1420,855787295844245658),(1421,11437553318590484504614),(1422,4685968424769855873062),(1423,1121515067961417897),(1424,1148521271623344282),(1425,129206710608035),(1426,8117540287063797637321),(1427,4685896368825085386790),(1428,4685968426419123314726),(1429,945862965659067162234245341278),(1430,1153058409979510985),(1431,113262516822174),(1432,1148557007965921461),(1433,1153058409979224233),(1434,11437274092115052650518),(1435,93694961046369001632358425),(1436,990912328639266911),(1437,1153058408301600949),(1438,1153058408301519029),(1439,1153058409979633880),(1440,136903694753975),(1441,1153058408234410165),(1442,11437274092115052650534),(1443,8781695141208057897161),(1444,1153061707843354831),(1445,1153061707843297487),(1446,12618036868861905264713),(1447,13208440776058035019814),(1448,140204444393656),(1449,139104396091548),(1450,89464679944441726964629529),(1451,4685954937063872380966),(1452,1121499673590669476),(1453,13208440772759567261766),(1454,1148531167496429731),(1455,1148557009375559900),(1456,70730351788226115544768659),(1457,76473413581743948660441260),(1458,140754468692156),(1459,1044962120432017571),(1460,8781690634857772146851),(1461,1153058409375244457),(1462,138552827224150),(1463,1720444884228071518),(1464,8597182655677521797317),(1465,111225344864161882050142249),(1466,11437445232199628939305),(1467,12617996333166656675865),(1468,732894659248564768110910160904),(1469,1153058408234393753),(1470,67103352950441143818428595),(1471,2810167),(1472,3449191),(1473,3137895),(1474,3137847),(1475,13208364209916567019561),(1476,1121514518205628585),(1477,9187518998432739565704),(1478,64079857656643871470452882),(1479,106663500767381),(1480,959370086870974611),(1481,140754603065407),(1482,1153058408301404313),(1483,139103053717676),(1484,65289853400927223680278664),(1485,1040453574143418569),(1486,7527127368819182772372),(1487,33249297426092078463115337),(1488,26296830116539008679338009),(1489,38386863157014934019563545),(1490,121510330073178),(1491,38387564200847579227545673),(1492,1720444884026400827),(1493,999917878962200774),(1494,13872496536163998695449),(1495,38387564200851427920756798),(1496,39881586526911834102938031823738617940),(1497,851282596168188059),(1498,1040455772025512107),(1499,7859159753297432559763),(1500,77077802709064273244840082),(1501,1121528812863496373),(1502,1121528813870317761),(1503,1148554808674230456),(1504,188574767890526),(1505,124258908332215),(1506,1148557009912447198),(1507,9408681751339450286230),(1508,1153058408234295449),(1509,1139543212782231701),(1510,128656686538949),(1511,9445872513348911407290),(1512,70730351792736862132076698),(1513,8191322758108935610527),(1514,1148554810352271576),(1515,9371950397727291424942),(1516,923343489412317364),(1517,851279295821291666),(1518,12617964799721787023385),(1519,5111662454171237448989786793369687),(1520,128657827389637),(1521,131957302050973),(1522,1040435979809480854),(1523,14094177263506634293307),(1524,14094177263506634424379),(1525,11585127268431583174682),(1526,111225344864161881848815657),(1527,8523251547150365376681),(1528,14228553812),(1529,2031828),(1530,124259512541362),(1531,945862361195968200433082531943),(1532,990912329042010308),(1533,1720444883825385566),(1534,8191345279406077190304),(1535,626468994619286449688080244892),(1536,14130629347210839908377),(1537,38387564223372725263777840),(1538,8634031051746795364436),(1539,1153058407294894249),(1540,1153058407294771353),(1541,1139547610761666747),(1542,232759326963731764562383650841),(1543,9335110951675620638893),(1544,132507057873052),(1545,579423343010606505986220114079),(1546,1153060607526346933),(1547,11437373172956055117849),(1548,1062978720179642575),(1549,210019539738734),(1550,314470926117869363709654581289),(1551,1153060607526183099),(1552,9298082356639026282652),(1553,1121502422638174372),(1554,1720444882952609847),(1555,14094177265709348806750),(1556,67405510600343111440179366),(1557,1144042956669296749),(1558,9371810782839703068731),(1559,1035950524204638402),(1560,1004420376862851223),(1561,7969961829224152318098),(1562,8338932739496235008195),(1563,71939757146614470708412578),(1564,71637009259452786955165844),(1565,1071983718196175011),(1566,8818561578617231671459),(1567,35893496849265984064577872120484364424),(1568,1053942376752324662),(1569,7859182271295569412253),(1570,8375794705192021311634),(1571,77077839584549566758051999),(1572,1747441190875791432),(1573,1153060608600088769),(1574,1153058409308422345),(1575,1153058408100274329),(1576,1153058408301519001),(1577,1153058408100192409),(1578,1153058409979633848),(1579,70126220951341722899071142),(1580,11437553315291949621270),(1581,9445854489604351598745),(1582,1445725306756800571),(1583,108203546810446375008264233),(1584,7932955736791659724953),(1585,6490965342422546231211364666802230),(1586,8191327264458147291289),(1587,1153058409375523029),(1588,1121514519010205719),(1589,1153058408234492057),(1590,1153061708312797359),(1591,1153060608599883932),(1592,8191327264458147291295),(1593,6198790603742216781847),(1594,864793391560163391),(1595,8855491103255029473344),(1596,1080992561953103972),(1597,1153058409308414153),(1598,3088699),(1599,10920940896786378424337),(1600,1153058408234410137),(1601,9371810782839703584831),(1602,1139547610694770881),(1603,102266125508775),(1604,9372026982009962094644),(1605,8855473082259450224692),(1606,9187478468235586101401),(1607,927837192025522216),(1608,968391031027835033),(1609,855785096552505507),(1610,10920940896787183771655),(1611,8781690634857772146863),(1612,990912328639266975),(1613,756671265435885608),(1614,66499000698575873895497877),(1615,129206710624419),(1616,124259512279187),(1617,616561243064661787781352554648),(1618,128106796474565),(1619,120410684645538),(1620,1720444882952659003),(1621,9187519002281500098761),(1622,136903694680169),(1623,7600932352364161155197),(1624,1139531116745236628),(1625,8117535783464169840788),(1626,990910129817329860),(1627,12617996333166656823363),(1628,13624737989),(1629,1121528813870317752),(1630,67103242206916404528726080),(1631,120960709206164),(1632,139102651064468),(1633,1657386792662138897),(1634,1004420926081917090),(1635,14094366441079263076446),(1636,117661368910023),(1637,120411020501140),(1638,616564567463073759923684302996),(1639,8744621485983115149468),(1640,633901773859764857423128895640),(1641,136903694753973),(1642,136903493427353),(1643,963840145957314651),(1644,136903493427383),(1645,1117010361305341977),(1646,569519823655680271254642270358),(1647,7822284278442500808763),(1648,12618144953603694714902),(1649,127008827916394),(1650,100065961246871),(1651,1148544913002586302),(1652,13245271212161739063344),(1653,1121500773102297254),(1654,77379369995620580991402136),(1655,586854307718535750471763902618),(1656,1342104577746755623),(1657,2580791),(1658,5152356033651359663286203113078910),(1659,855786745484386458),(1660,927840490963058813),(1661,8892375597402300137608),(1662,8117553796212875288733),(1663,6003873048564537768810398576066585),(1664,9445872493556225515707),(1665,139101912670389),(1666,77380440019374544753598657),(1667,7859159753297432559769),(1668,9187437918794227794073),(1669,64684652652883257077194898),(1670,77380661272200542113988760),(1671,9408807852129016660127),(1672,136903627645109),(1673,1004406083547381919),(1674,9187564034978299257016),(1675,1121528812863496361),(1676,1121528811856863416),(1677,990912328840634522),(1678,140754200355017),(1679,72543150109230114643353709),(1680,140754200436937),(1681,75264229494198190269325506),(1682,616566079173800140566827647142),(1683,8707854107422429356228),(1684,140204444229785),(1685,130305551278274),(1686,995399983804268701),(1687,1135020367473262693),(1688,522472963416333114554352582802),(1689,8191345279405271802041),(1690,140204444442814),(1691,66499000698574775524999317),(1692,140204713033950),(1693,138551485546642),(1694,1616823056242884630),(1695,9334921795542864658580),(1696,140204713017564),(1697,140754602025055),(1698,1720444884228071486),(1699,1049465720864825522),(1700,8670825501388973662362),(1701,6936791021115222990996),(1702,76473302905768810835624082),(1703,954869784503271525),(1704,75262569062031781549850772),(1705,633902378027445689815859151030),(1706,1148547113099509926),(1707,139104396083413),(1708,116561252991122),(1709,9445872482560035266717),(1710,62266837857597603114631314),(1711,851282594758877330),(1712,1080969476370210990),(1713,981897982089142466),(1714,6288116494234704843226664334442552),(1715,767592345487454656394670039081),(1716,1720444884026613847),(1717,64685316704144714168991890),(1718,11437274093764252966950),(1719,8043739782374401204373),(1720,76171071441878296795906217),(1721,5111756551216446610158013136617644),(1722,1153061706769375391),(1723,8781695141208057569449),(1724,1153060608600146101),(1725,1153060609002799291),(1726,145655974592827369775372087065332959723524),(1727,130306960498860),(1728,1121517267924459716),(1729,33249297426092078395891737),(1730,136901614280841),(1731,1121523315305259177),(1732,106665178718262),(1733,8744675526429528965284),(1734,112162871140533),(1735,918837140670292132),(1736,1062978718233223331),(1737,14130498728526183071792),(1738,13355951676603929239626),(1739,1139515171880214698),(1740,1153058409375260841),(1741,1153058409979240617),(1742,130307363242181),(1743,131405465313438),(1744,927840490963058789),(1745,124808261599429),(1746,990912328102273171),(1747,16644472952),(1748,8006841792827854389397),(1749,986391685037899923),(1750,11806767423241975169072),(1751,140204712829116),(1752,1035952722691031239),(1753,64079857656643871470452887),(1754,124259512377522),(1755,42206883551859567470766568871793246362),(1756,837759151493054619),(1757,103367843513966311968006217),(1758,126457461932231),(1759,314469112581547954985893290025),(1760,38387453520386983717167145),(1761,94569275646117),(1762,1017933926738911415),(1763,1148531167496462499),(1764,9187564043225441697945),(1765,38387564200851427920691238),(1766,633900563716347531290364534930),(1767,878300893853974677),(1768,855785096552456355),(1769,7859159751647963676825),(1770,8781713157805590405283),(1771,12080619620),(1772,1139540462862295221),(1773,11476992165),(1774,819753550150434983),(1775,11437553318590417379366),(1776,7859128224800700661913),(1777,96718677764131257345040425),(1778,878304192523108507),(1779,569516497928940579173858312344),(1780,810737553594581141),(1781,968374537346662553),(1782,1148520721666203814),(1783,9150409311109021220904),(1784,8781690634858308944030),(1785,927847088032825408),(1786,1035941175671111782),(1787,886434589259121454632554790996),(1788,13208377722364716834889),(1789,574474002033287802400930152614),(1790,70125667485961969869537416),(1791,1135020367473262716),(1792,8855513644349823500479),(1793,1153061708111528111),(1794,1153061708111790287),(1795,1153061708111732943),(1796,1153061708111470767),(1797,9298023808193998979221),(1798,855784546662473897),(1799,108207716049329909171789894),(1800,113261375897751),(1801,1153061707239186583),(1802,102265051635863),(1803,1004412130525642903),(1804,12483723322),(1805,1053963822665654466),(1806,1121518367436062918),(1807,896326019355865056621791903851),(1808,633897843854636857904978297032),(1809,4503237213224084261271893775122579),(1810,9445723872019340329119),(1811,9408767325230800994356),(1812,1153061708514443471),(1813,1474681),(1814,16912908340),(1815,8634112153374935605300),(1816,8191322759759008489673),(1817,139102919336124),(1818,1148544913472209071),(1819,963877533245440151),(1820,631421359645211193615417008303),(1821,9187550532427431878822),(1822,119860459299015),(1823,13208332667674530603049),(1824,9187451432341821792308),(1825,1153060608600137909),(1826,138552290951326),(1827,71335294344902343740719266),(1828,76472712537900308336287896),(1829,14093884489946221781047),(1830,8080633286467893411994),(1831,38387453524891684802379814),(1832,138552693194853),(1833,14832804012),(1834,8117526774615245340820),(1835,574474001000288147571924598946),(1836,819742003801809045),(1837,549710667369887725729822736533),(1839,9335124487216131555484),(1840,1040456319767822376),(1841,1067454278904684692),(1842,9298154414233064259756),(1843,9298154414233064259749),(1844,136905372655817),(1845,9372026958920352137279),(1846,1067470223769706644),(1847,1067477920552427668),(1848,633902376736029476273035395222),(1849,8744603467186022228116),(1850,77380587426671405947003028),(1851,13872496536164938293273),(1852,65289853400927223747420313),(1853,64383085249239957565005972),(1854,8781695141206715383966),(1855,115461787854213491823665214),(1856,1474685),(1857,864793389747920951),(1858,5131989433243117727418520215707794),(1859,8892380104301737607328),(1860,11437553318590417281059),(1861,116560312967252),(1862,139101912670395),(1863,539799590273130441112164728978),(1864,13422796872),(1865,16644964464),(1866,117112149319766),(1867,1153061707843092655),(1868,9335002860335821774996),(1869,74962256302718214341173416),(1870,140204713017557),(1871,14362320982),(1872,14295916630),(1873,14362771542),(1874,16913186902),(1875,6936804533563976655011),(1876,1153060609002741941),(1877,1153060609002799285),(1878,1139547610694721729),(1879,1148554808472903861),(1880,1053946229137195179),(1881,1153060608667197621),(1882,1148554810352115913),(1883,103371644043204978962841688),(1884,1121513418693992617),(1885,140204712845502),(1886,1121518367436087494),(1887,77380440014875341092094105),(1888,71032583247640519694049452),(1889,8670969634171584471212),(1890,130305349746844),(1891,112163139592373),(1892,918840439138066596),(1893,8523224525002509721750),(1894,842274297536159913),(1895,5132066195500445878982106867523752),(1896,8191327264457946112150),(1897,1148549312122437783),(1898,9408668240540568248486),(1899,959382180894810260),(1900,4300326452619072284963998948040850),(1901,9335070431924901658807),(1902,594281343638898662748470952072),(1903,1040432131384615062),(1904,963883581633183830),(1905,864795043109781656),(1906,1040435979809628329),(1907,927847638929694901),(1908,1144027566728003710),(1909,1144045711958466686),(1910,139652204839013),(1911,1040456322922242199),(1912,1040449724778561682),(1913,17046683769),(1914,140204713033935),(1915,1157547714076623044),(1916,1148531167764930743),(1917,15532703502797858340889),(1918,15436062822),(1919,1148557009375371445),(1920,6936804533563641110676),(1921,626462647500465537906331951257),(1922,66498853138122536416911446),(1923,1148547113099706558),(1924,8634067138824910708890),(1925,1153060609002479789),(1926,1153040265621577888),(1927,2064505),(1928,842270998262964375),(1929,106663500726397),(1930,76169927568074002436178066),(1931,932350688801276086),(1932,1144028117624897718),(1933,6973698017312745242760),(1934,2064632),(1935,886437612311621326649788203072),(1936,16644522042),(1937,67405768890801585246396594),(1938,9445782426513024032965),(1939,124259512524978),(1940,124258908332213),(1941,58035376141532163795591326),(1942,14228103268),(1943,16913170612),(1944,102265185853589),(1945,2064596),(1946,139650057355365),(1947,127007687327907),(1948,17047126142),(1949,17047683198),(1950,1053968765165625444),(1951,70730646521744047106408486),(1952,2064564),(1953,72543150109230114912059504),(1954,886437612311621326649788104756),(1955,927837191354335332),(1956,589330491430671611160809824443),(1957,579425458704555281634485403748),(1958,77380144848943670346997936),(1959,9372026984762365960366),(1960,64382827035356422594650261),(1961,127007687401635),(1962,1062978719843868847),(1963,8523323606392395554974),(1964,8486367065098930667583),(1965,17249018068),(1966,7527140876319328641172),(1967,120410684907682),(1968,138554573144173),(1969,139654889193573),(1970,75264524651114967863042208),(1972,41210936227062727977212859578256916574),(1973,7121289988698977624212),(1974,9187347846801680384164),(1975,9334921797192467783828),(1976,9298212981914779746415),(1978,963883583378350277),(1979,70730351792736862400528581),(1980,113811936993429),(1981,64079857665652720126951576),(1982,549710365064771960312360616094),(1983,1121528812863496375),(1984,828762948898160788),(1985,579423041886100376784526074018),(1986,824258248618221716),(1987,117659824595030),(1988,1153061707239121071),(1989,628946084140266739667870007454),(1990,824258248953856148),(1991,1616862092395864126),(1992,995395035397914781),(1993,2031796),(1994,8670956114574058995858),(1995,14832853164),(1996,8670987643621016510623),(1997,8080606256072827879579),(1998,113262516879511),(1999,42207857228854686786719678552132247725),(2000,767598994579597709721581092926),(2001,628932179943634501063454998674),(2002,8707921672961711890605),(2003,8707723493685574607012),(2004,8117553799512148492474),(2005,9187347846801680384148),(2006,7527140881267734954138),(2007,8892389113699948421276),(2008,38387564200851425974476841),(2009,7600896323567142273179),(2010,1139532216458059970),(2011,1058466873409683663),(2012,8633941019887630368831),(2013,8191340772507579359426),(2014,549711876443434445576064286906),(2015,846777347407683748),(2016,9150548940841559203929),(2017,9445723878067795476639),(2018,122608030015637),(2019,5132029053067990172542396003819706),(2020,8117553796212875280533),(2021,581897108391433735659549286578),(2022,7084387493899240202298),(2023,12214837302),(2024,6936804533563976687785),(2025,9372026984762097385631),(2026,9372081028500267327595),(2027,1062978719843958959),(2028,7121258461852318597268),(2029,136351656484918),(2030,16644489270),(2031,1139540463063892185),(2032,7084387463658375430199),(2033,13356212887031785545829),(2034,542281515644913593256714158230),(2035,8191349784655307579546),(2036,1035950523265114306),(2037,7600914343464887763102),(2038,990909030104211609),(2039,7379562422875380580415),(2040,16913399920),(2041,8670956106328527184019),(2042,972895730032615603),(2043,616558219569349973360910762130),(2044,116560715620410),(2045,14228602938),(2046,12483272762),(2047,9187424405246566531220),(2048,126455917625445),(2049,15436513382),(2050,623994323835375601401323315324),(2051,8523251547150365376687),(2052,136902151151769),(2053,70730278001253668527489173),(2054,886420080894709274208178593844),(2055,17047388286),(2056,139104932954332),(2057,9445872506752915431611),(2058,990912328102273183),(2059,136355146186853),(2060,13134824933800324931652),(2061,628946084140266739667064602770),(2062,1053947874310463552),(2063,8707921672961711906989),(2064,128654940913765),(2065,8191327264457073377426),(2066,5152326321277065131352594903883922),(2067,1040455773703495846),(2068,864759855247614016),(2069,6789217068525815144596),(2070,124258908332179),(2071,8633941017688607113279),(2072,8080529691030267969695),(2073,616558220159672806966648078482),(2075,67103463590368790980288686),(2076,579412764798977389192006615194),(2077,14094393464882962882654),(2078,7084410014100092207265),(2079,102265387180181),(2080,31132533394999174846930985),(2081,64685132308756622771953753),(2082,31133049917344037596487721),(2083,71637046152936537535758494),(2084,927846539149631651),(2085,1139532216457994427),(2086,9298122893429356421191),(2087,999919528095088794),(2088,945862965659049147835735859294),(2089,120410818912409),(2090,8117553797861740028051),(2091,7933005284633897877655),(2092,990910129817403588),(2093,108205576227017358930927716),(2094,105563922063512),(2095,1139543212715376828),(2096,584378731273516561667997401258),(2097,8781708649257691111597),(2098,196819561537543),(2099,1441187619047669777),(2100,1139540462862434485),(2101,1080995317913796767),(2102,9150512907099087233144),(2103,8670956121172135600275),(2104,1153060607593382069),(2105,846777347407716521),(2106,767593554413274295213503217719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2223197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c472ec7251485 0x15fc232865a9ecf 0x28ea232c06b00a2 0x38bc4d44f3d9e7a) (w 0x146c6de80a89ee7 0x238e47189c8a06b 0x152c7b2903f09ed 0x3d96268857d15c6)) (q (w 0x2e3a81fc01101a1 0x3ffc38d807f0bf2 0x41de1738b2304d6 0x40d626b90350a39) (w 0x257a83cc1710069 0x314283dc5270a5a 0x1cb44c84c518ab2 0x40d629d9034a0fb))) (q (q (w 0x2b417d8553187d 0x9c7b28f32987f 0xdfe3c6837e9ecb 0x2ae27a3c0091e8d) (w 0x41fe1c88d9f1c22 0x2812840c5551679 0x2e3c46f508387ee 0x421e0198ab8a10b)) (q (w 0x13d27a1c00b1e85 0x4226268857d0a96 0x4236353908b80ba 0x34ea847d089004d) (w 0x8b45c890919646 0xff41fc86af045e 0x198c268908f00ba 0x1acc5264b919eca)))) (q (q (q (w 0x2e448464a4d948e 0x2e4679980271eca 0x2efa53aca751475 0x46c217508f85ea) (w 0x40ac2c4442f8cee 0x424482a8271014e 0xbe426886bb085e 0x10be013865d206a)) (q (w 0xfec35784f31cc5 0x32e47dd805d0ae2 0x19742688f65085e 0x3d94846802705f2) (w 0x10be0138b911e66 0x3f4a33bc4950d5d 0x1ae451d46bb80d6 0x1ae452c4b91946a))) (q (q (w 0x10bc7a04f6594a2 0x3f4e0048818885f 0x2ca441c8831ad9 0x12a47de502b8116) (w 0x3c2c4598eaa8953 0x1a2460e4fbd8f26 0x9543448c02983b 0x41563ca9080a06b)) (q (w 0x8b4731902b0525 0x2a644598ebf2057 0x1e5c17a8ab10692 0x37da75fcfbd150a) (w 0x1e547214df78e56 0x1f340798e62a103 0x2a6472482311166 0x3ce17c8a850f2e))))) (q (q (q (q (w 0x12242478fc3208d 0x16045b287571a06 0x1cac51842318f2a 0x8c40134a85941a) (w 0x196a724c50d085e 0x2b7c54b848f1f86 0x196e5b285811562 0x2f442ba84a50bd9)) (q (w 0x21ca558c12f026a 0x26825e8c0090e5e 0x268a7e1c99d0d12 0x29ec80550478e5a) (w 0x2c3c27a812d00ba 0x2f3c2c3873909ee 0x9c2178e4909a2 0x10be31b8980804f))) (q (q (w 0x2ca724c3010e8d 0x2e32059c089025a 0x137c26e8d6b20f2 0xb044ad4b8d84d6) (w 0x51c0b542c1857a 0x2cde1628b369ad7 0x316a805c2e70e85 0x1dfa62dc7a30ab2)) (q (w 0x3c434150799e2e 0xb144ab4fd79fae 0xc043a450918582 0x25e284ac5592127) (w 0x261a4bcc9ff0c66 0x18de4bc86370c62 0x14321e3c3c703d5 0xd4a4bccf331f7a)))) (q (q (q (w 0x8bc32d8bd91562 0x16041188b650eae 0x151c3a3465b9e66 0x147482b851a9563) (w 0x1cac50c50578a8a 0x3ccc3ca865aa12f 0x257c59b89b08cb7 0x133284cca0713be)) (q (w 0x15d42f6855508de 0x29ec09781350e82 0x8c45b2875717b2 0x196c64287950b02) (w 0x15d60138f3312f2 0x37440d8838f1db9 0x1cc03a83ac92f3 0x35fe1178d7e875b))) (q (q (w 0x24926b1c3df1ac5 0x1dd477545178a2e 0xc5618a8bb2924b 0x144a1ffc4f307fd) (w 0x1cc47e044f38966 0x2ece1708f6e8a27 0x42425fcc58717f1 0xc246164eeb873e)) (q (w 0xf061e08d5a8613 0x150a616c4d11c99 0x13fc78245438b6a 0x38c62678e309ab7) (w 0x24e25b4c5f716d1 0x18045264407880e 0x6be12d81ae949b 0x2d325dcc6dd1771)))))) (q (q (q (q (q (w 0x1c645be4b4d8a4e 0x39360098e5696fb 0x3f9272bc4cf1e05 0x55c4104f0389ba) (w 0x2e760298b9c9043 0x8e20d2c62d0349 0x92483f423986ea 0x347e0068d1e9e0b)) (q (w 0x39d2677c26d19dd 0x1e846824e7580a6 0x1d563aa8ece9a0b 0x5e2609c0691825) (w 0x1b8471c41798bee 0x3b3e2678f7c9c73 0x40e27b7cfc717f1 0x1c5c8124f7d84da))) (q (q (w 0x36fe1678dbe9f83 0x3342119c6270465 0x9bc79b4cd18a96 0x48674281209f8f) (w 0x388a441c2bd1105 0x1d845954e238232 0x10fe29f843e9657 0x1a147aa84891c79)) (q (w 0x2cbc3118df10482 0x17cc2dc877902ae 0x1b543c587770b5e 0x3c2c5728eaa9d0b) (w 0x2932785c7991d57 0xbdc72b4a4d8dda 0x2a063198a809caf 0x302a7f2c62b0f69)))) (q (q (q (w 0x55c60947558eaa 0x304e1c78e389817 0x3f0271cc5871edd 0x135c5c64f6f84f6) (w 0x33463ca8cd0971b 0x17aa090c00f0241 0x36620b1c55702c6 0x1acc5074d998cba)) (q (w 0x409600588729f83 0x24006800b107d 0x1e243698778a073 0x240069024a0ff) (w 0xbfc2ad8d14a04b 0x15dc04b8d5e8ab7 0x34561c08e02812f 0x6b26afcffd13b1))) (q (q (w 0x132c68b81ad807e 0x366484c4e038aaa 0x424632c90929b33 0xbf484dc65d0e91) (w 0x2fb44278b86a13b 0x2f7c511509f8c4e 0x2ddc5bf8b3697bf 0x428e4b189b72143)) (q (w 0x3832603c2f9180d 0x3cc75f50a5871e 0x3662079c50d1e66 0x25ec40089f31812) (w 0x2ebc3b4888b0822 0x390c34386b9198e 0x16043ca87571422 0x282c1b18f331f7a))))) (q (q (q (q (w 0x167c4ef8a07142e 0x27023b4c5750b5e 0x1c944f24baf9f9e 0x15543e68cec998f) (w 0x1f6c5a6872b13f2 0x2d36184876d1116 0xb9c6288b8d012d 0x2a5c6bc85750b62)) (q (w 0x1e542c0875b1a06 0x25c5a69096812f 0x340c247900f148e 0x1d5c3ad8d7917c6) (w 0x3ccc7de85810f2a 0x15d42d7859f0ed2 0x25e7fd8a850a1a 0x18a07dc55901f5))) (q (q (w 0x32ba3b4c4710412 0x36d2542c009001a 0x11c43424b4d8bf2 0x81c5dc85f9171b) (w 0x11c481b4bb98dba 0x366632e8e48995f 0x36d61c5838d1be5 0x1a42e28caf0d85)) (q (w 0xe340068fd28d87 0x1b0a721c38b1b8e 0x169a361c1170806 0x169e5dc827b0232) (w 0x2ee672186c31e8e 0x3afe3ab904b0eb1 0x17147dec38d0ef5 0x104e20986029fa7)))) (q (q (q (w 0x832825c2730561 0x1b0c6f950a799ee 0x2f1a854c5a7117a 0x34708892f1b12) (w 0x1b0c6fa4bc794fe 0x2dca361c5a7117a 0x18cc540884f909e 0x42ae2088e3e9b13)) (q (w 0x421a6c4c6b31b11 0x421e6508b4d006a 0x2962856c4691b19 0x8ac6d550afa00a) (w 0x15e26d5cddb0326 0x46438a889f215a 0x1dae523876a913f 0x28ec4c086331e95))) (q (q (w 0xc8a858ca31146a 0x1e2459950b38522 0x425e84b8a06a16b 0x42de2378f5f0aed) (w 0x147a85cc86516e5 0x32c6e285bd1b62 0x42ee2a384d7191a 0x42f601980350569)) (q (w 0x3afa85fcb2f0569 0x412403f5013a026 0x32c1778c610b7a 0xd72646c273191a) (w 0x36f42b850c1845e 0x3912861c4d70a36 0x15e2862c385070e 0x14741f290c799ca))))))) (q (q (q (q (q (q (w 0x40ba864c4d70a36 0x1dac7ac876b17f6 0x2d609c80b48ed7 0x268a7acc2bd0541) (w 0x1cb44c74fc39f86 0xaf41618970a197 0x43363448bec857b 0x387a7c7cf8f16b5)) (q (w 0x400270fc6870ea2 0xf8c6fe50cf96ae 0x386c2b950d188a6 0x434e6728e1b8af2) (w 0x28fc4c1864913f5 0x2cbc58546378c6e 0x2cf428650d59572 0x43661808ab0a1af))) (q (q (w 0x3f861508c591fc1 0x26aa558c2fb1561 0x27144ba89cf1b82 0x14746de90c69357) (w 0x434a863c4d70a36 0x146c28e90c9083a 0x1e4c6cd50c989ae 0x434e39289629b37)) (q (w 0x159a86dc7251339 0x1a444d0456784f2 0x35ec2c68b52a1bb 0x27ba2c6c7931d7e) (w 0x163479950df998e 0x376c05990b2a1c3 0x32341738de71ffe 0x1a02646c4d704da)))) (q (q (q (w 0x199419150ada15a 0x2404c828d0ccb 0x46444f85c11c2e 0x9b438d8567006e) (w 0x2dd44e04e1789ae 0x42ce4ec89ef1316 0x32c17790bf18c1 0x1e5c3aa833898c3)) (q (w 0x41bc1ba8e228eab 0x159c26b9023171e 0x146c28e841d0832 0x1efa20cc54509ae) (w 0x388e46089071282 0x232448789470f7d 0x199409c8da88f7f 0x9ec08c80090132))) (q (q (w 0x14402786ae9193 0x251e3c08f32921f 0x179c80a855902d5 0x3a342478a970bda) (w 0x2d9475f83390686 0x32ba1a1c7950b02 0x27026d4c06900d6 0x280c4b6898b054a)) (q (w 0x20da152ca231486 0xd0c7994837948e 0x100c0198d309d7f 0x421c67c885c8067) (w 0x1c640199049070a 0x10443188f8e8067 0x5440d887b108a 0x1d9240dc843107e))))) (q (q (q (q (w 0x1040f5483f948e 0x2d342b680329a63 0x16b41398bc31942 0x206a019cebf0b62) (w 0x145c781835f2092 0x126228bc4dd09be 0x29145028a530c62 0x32863ca90129037)) (q (w 0xcc38485fb0161 0x16b45a68ca1218a 0x4082019c2731d7e 0x66c31b8f3f219e) (w 0x15dc18982b905d6 0x9cc2d885ad0a2e 0x247419f859f1036 0x314474684891b4a))) (q (q (w 0x3afc3ca875b0eae 0x3cca019cf330066 0x198c3a040b19942 0x3d12175c559172a) (w 0x145e5d88b810e5e 0xbac28b888b0ed5 0xcc3ca875b067e 0x3afc2cf80b11036)) (q (w 0x3faa019c8ef1e66 0x17641e9904b0476 0x1e8c5a0837305d2 0xbfc0b480fa8163) (w 0x1e8c19c8f3281f7 0x95c1e845178066 0x15fc2c08f971c8a 0xcc3d185170ba6)))) (q (q (q (w 0xce75f85ad0b62 0x25a12bc72513b1 0xce019809781e6 0xc72079cdbf1085) (w 0x876131821d044e 0x24ba131cda11e8d 0x37cc0068df501e6 0x40a2079c92b191e)) (q (w 0xf46620902f06ca 0xc9228bc22d2065 0x10bc51845d38042 0x4646ed8ff6885f) (w 0x9b458c831d0222 0xcc10c8f328bb3 0x26dc85589808067 0x206e50c89f91462))) (q (q (w 0x10be46c842f13f1 0x2bca019c033012d 0x2d433248d984f6 0x23be2628cec816b) (w 0x197417c8f5b0e91 0x247628680330aaa 0xe6c7cb85b11d81 0x292a579cf551f3e)) (q (w 0x29444f7898b183a 0x3cca760ca591472 0x3c0e286803320aa 0x292c41b8b831501) (w 0x29444f7898b1382 0x2dca41bca4314b2 0xcfc7994f3f8c66 0x176648e850d0bb2)))))) (q (q (q (q (q (w 0x3e5c26f87692029 0x3e7c57990610736 0x42b433247699eaa 0x16c4722806f0482) (w 0x34ec08c889f0b5a 0x9b43b485fb0bf2 0x34ec2fc86848ed3 0x1bc1cd8aa70482)) (q (w 0x15fc23490151b4a 0x13c7f9851695e7 0x1da45798d8d0d5e 0xcfc3ad45179942) (w 0x42c23b4c7950b02 0x1da441b8af38e4a 0x247478185d90a2e 0x5242f745178a1a))) (q (q (w 0x1da63cf8b2c8bb3 0x145e01985550a2e 0x6b241bd0d312d9 0x1e8c2aa909d18b6) (w 0x1e8c60f8f2e835b 0x2cc191491d8a2e 0xf5414a8ddb02d2 0xccc17a823904ca)) (q (w 0x427448e826d1846 0x145c3d180330aaa 0x380c2d68d048473 0x145c11c855b0cae) (w 0x3cba019c0970066 0xcc2d585750686 0x417426185ee812f 0x15046e290bb1b62)))) (q (q (q (w 0x39a46de85790f3e 0x8e62d584d71c3a 0x1c2c6d881950e35 0x3ac2f784c30e0a) (w 0x15e42118239218e 0x430c6de86591f2e 0x1e7c73487410e8a 0x135c2a0851d1c3a)) (q (w 0x63c01b40eb8b56 0x15e46c681191fee 0x36f42bf85831f2e 0x135c70e85412186) (w 0x6562d5857504da 0x1c6c591889f1a75 0x32348578af304da 0x1c6c1f48195163e))) (q (q (w 0xd0c075809704da 0x15d426b85411c3a 0x432204bc0330b56 0x31ac5a090c70832) (w 0x15042ba80970f46 0x425204bc0330b56 0x220a075c79f0cb2 0x541988255034e)) (q (w 0x246fa8dff191e 0x371c6da8bc7001a 0xe341c5835f1256 0x8e617d8aae832b) (w 0x25c2d78ebf0ae9 0xfa63958f468663 0x323c00a8695213d 0x3d1c0048df51bfe))))) (q (q (q (q (w 0x371c6da8bc7001a 0x187a20cc38d0716 0x186a211c61d096a 0x3e0a28bc4b1095a) (w 0x15d626e80131272 0x15fe30f8d9f0c35 0x160e2fb85f51ab1 0x188c22281772061)) (q (w 0x5dc8188e7c888b 0x283a34ac61d037a 0x106c72647058d6a 0x227e3cb83389107) (w 0x1d563aa87971605 0x187a48ecf291e5d 0x40b260fc035006e 0x216c3b24c8d89be))) (q (q (w 0x1ad4344885b8cd6 0x356612486e89a0b 0x15fc5978a9f0c39 0x2d867f38b609b6b) (w 0x3a346dec1fd0645 0x162e13c858b1166 0x22ce25884ad16d1 0x30826e2c6b510b5)) (q (w 0x2d845464c2180a2 0x137c7894b618232 0x10e42f44dc789ba 0x27bc1b28ec09c07) (w 0x3c4e63c8a3a9e07 0x3d164ff86b513f9 0x3c0e52c8f031381 0x3d56100869d0cfd)))) (q (q (q (w 0x36da382c7051421 0x1c647af856d037e 0x37726dbc06d00d6 0x194c6db871b1786) (w 0x409c25984b70c36 0x36de75f833100da 0x17362e685d10e81 0x17562ea85db0e81)) (q (w 0x21726eed0a70649 0x247426f84dd1b8e 0x19442158c3a9b8f 0x80c1928db50492) (w 0x1ba469242038016 0x55c192840302ee 0x15b46e3820300d2 0x247438c84dd09ae))) (q (q (w 0x34966db8ebf0662 0x3a3418a84670aed 0x406c3ca858116ca 0x32841988c8d0e36) (w 0xc566928ebf0b62 0xc5426e8ca12035 0xc561988d25191a 0x1ba434a8d230889)) (q (w 0x80c03481570806 0x9e479b8bf50ada 0x36dc64683150026 0x186a18acebf0662) (w 0x2702222c4b3096e 0xc5234ac9ef06ca 0xdc42224315a1c2 0x3e2c7a7858b0966)))))))) (q (q (q (q (q (q (q (w 0x227c1b983750ad6 0x3afc1988f330eaa 0x321448e456b862a 0xc8a2b5c3150ad6) (w 0x98c61183331bb6 0x1e8c1018b03194e 0x137438c83310b5a 0x3afc2b5856d09ae)) (q (w 0x29dc7974203862a 0x55c08b83150eaa 0x80e75f82030662 0x1a4031827b1bb9) (w 0x16345618f2e8ad7 0xcc418a82030c96 0xc41ab8da48407 0x308218ac455089a))) (q (q (w 0x2f8423a84571b0a 0x39f408c8da50cca 0x1e5418a8617006e 0x1c5c2aa87410e8e) (w 0x16b42f985f70bea 0x3afc10185d50b9a 0x236403243158662 0x23621abcf4f0486)) (q (w 0x39f43108065047e 0x3564310423f86ae 0x10ac11fc23f165e 0x3afc2d585ad062a) (w 0x80c2f985f70bea 0x40d443543158662 0x398400a88451032 0xd5e2fb85f519c6)))) (q (q (q (w 0x3a342b6ca971b49 0x199479987950b02 0x167c1ab81190012 0x194c31282030e2e) (w 0x3afc2d68331062a 0x3544648036862b 0x8fc3a1874115e2 0x17dc2fa871518b6)) (q (w 0x1e8c2d583310be6 0x3afc2d683150162 0x308c05a423f8406 0x4646d580090132) (w 0x10c07d80d50b06 0x2c4581823f0ca2 0x3afc2d585ad0f46 0x80c2fb87170e2a))) (q (q (w 0x2c687083150662 0x2c408b81570ad5 0x80c2fa85f70be6 0x390a058c3311d7e) (w 0xe2c1a18dff0e4a 0xcc42d7878b1692 0x186a05ac0b11a6a 0x38d2101c6df084a)) (q (w 0xfa4812423f8716 0xd0e1c58e96862b 0x30ea1abc2fb1169 0x4c005842b0dc2) (w 0x2d44a38fd287d3 0x4c408d40b58162 0x1ba208dc5790ae2 0x19460f86210be6))))) (q (q (q (q (w 0x1a122c1c037006a 0x3b6446f458b8db2 0x3ccc840850c8b1b 0x145c1f2857e8b9b) (w 0x185e3ca874087cb 0x6e41768dfb17dd 0x211636c8d768eab 0xb240608d3d1c7d)) (q (w 0x2d42435c411034e 0x152c2d78d351a66 0x170c5a4489f8afa 0x153c32e87409193) (w 0xc5ed84fa91b3 0x13442c38c150eb6 0x251e0018bf8923b 0x15f484485af1eed))) (q (q (w 0x367402e4a7789a2 0x2f7e5ef8a429587 0x26b240dc7251035 0x27844ee897710d6) (w 0x3d1a5f7c9e712b6 0xbe47664bf58e5a 0x316e2a98b949877 0x170c3bb84b10229)) (q (w 0x1a1208ac4d114ee 0x209253bccb91b3a 0x1a02642c1150b5e 0xc0a646ccb914ee) (w 0x9c3a04ca18aa6 0x1062653c54b0b5e 0x1dda671c6b10db6 0x52691cce30b5e)))) (q (q (q (w 0x323c5dc8d1f213e 0x1ac45e38dff0012 0x1de445e90a90d86 0x227c13689211a46) (w 0x169c8098fd3190a 0x4542688ca70ace 0x6562e181948d87 0x227c0ca8ce30eed)) (q (w 0x4546539013190a 0x1cb45dc41958d86 0x1b0c0ca88bd1256 0x4546538fd30b4e) (w 0x200c54887b4832b 0x21ec00a8631182e 0x40e400680051256 0x2f1c6fa8009105a))) (q (q (w 0x3b0c35886db1876 0x32141af85af0eee 0x3f4c0ca8c5b11b2 0x45426885670b4e) (w 0x2c7a002cca71a6a 0x1743a341158a9e 0x30e42a982fb14ce 0x13443f480ad05f6)) (q (w 0x4547a041958aa6 0x255c39689628d87 0x265439689f890f7 0x15e42fc8f9a917b) (w 0x170c36d846f1e92 0xf747dd4a6789a2 0x163c580049773 0x305e2e185c50019)))))) (q (q (q (q (q (w 0x3cda61cc0210571 0xe3c74b4c8584ea 0x36940328bc6994f 0x3eec2c285c30b8a) (w 0xa745e185f51b46 0x32e42688005190a 0xa9c39d861e978f 0x46c77c871b0ef6)) (q (w 0x32e45dc8fbb0bea 0x305c3708c968237 0x329a153c4011b46 0x30b47d48fb30e7a) (w 0x3dd415380510b0a 0x2f1c08d85c30b8a 0x1426890891972 0x17d4279411b96a2))) (q (q (w 0x1b7c83c42a78c42 0x2bd657a8e7c89e7 0x36d25e3c2f91e81 0x17141c98245054e) (w 0xa9e46487770ef2 0x1e2432586cf17aa 0x2bd43708e44992f 0x1cfc4648fd30006)) (q (w 0x148448b510e7a 0x1a9c02e857e9193 0x2bd62c285871b46 0x1dbc2fa80350c41) (w 0x1a9a01ac7410afe 0xe39d805d0006 0x3dd457a8da50069 0x3d4c65c85c30b8a)))) (q (q (q (w 0xc46484d1000a 0x40da01acb512112 0x8fc7dd85f50406 0x142688003006a) (w 0x1348448cb916a2 0xa9a01ac0051192 0x14439e8fb30dc2 0x2bd46d18f091f52)) (q (w 0x170c2e28f750afe 0x32e408d8005113e 0x2d448448003006a 0x393417c827c809b) (w 0x4400985f50e36 0xc0268bb91f76 0x2d4408d800509a2 0xd464b80352112))) (q (q (w 0xe08d8005113e 0x299c4758c17195d 0x17cc2b385a704f6 0x142688a870daa) (w 0x3f240458f94806b 0x15a41f48df109f6 0x1b542f985c30b8a 0xd400284d1150e)) (q (w 0x9141b8404d8006 0x10ac6aa861b02f2 0x17cc78384f3080e 0x29dc33f408b8daa) (w 0x1346f88f75176a 0xd404585c30b8a 0x46c00185f30daa 0xe002889f09a2))))) (q (q (q (q (w 0x3d4c01a8b611865 0x109c214853b09a2 0xd600285bf1d7a 0x11d470d80511c29) (w 0x3fd47a0404d8152 0x1e0401a804d150e 0x3af421484271c26 0xc2df853b1556)) (q (w 0x1d02001c00509a2 0x1432880358f16 0x27b2001c0030a9e 0xc78e400594ca) (w 0x28dc3488a548007 0x1c7c00d404d9492 0x1e143c1401b9e8e 0x2a631d8a368117))) (q (q (w 0x1d6a08dc64513f1 0x2f8c66741799a02 0x1d5c3ad8c150407 0xc5c54d875c847f) (w 0x9740c881ea84fb 0xa9e3f38a7084bb 0x27e450c86350f69 0x22c00143719462)) (q (w 0x22e3c38c4a8007 0x271c4e58fe5139d 0x198401f845087d3 0x114620d83ee880f) (w 0x39ca0bec17d0e35 0xa279d0691a06 0x180c52140038b5e 0x169e32089868ad3)))) (q (q (q (w 0x28444f988ad1419 0xc5f945bf940e 0x1d6c10187568b87 0x264c39689e48407) (w 0x188686589b68b8b 0x18d64aa90a112e5 0x3b1c117813506b5 0xd6e1e683d3066a)) (q (w 0x1eaa1e9c42b0c45 0x2a4c540432b8656 0x19061638a608857 0x280208dc6390235) (w 0x27fa054c11b0152 0x2a45278a350c7e 0x191c64d89888237 0x293c2d38a348c7f))) (q (q (w 0x3a0c4db45a78c7e 0x1dbe10f820c8c8f 0x386a3c1c5f711bd 0x311c68747e7822e) (w 0x22b67c88ff6913f 0x31b2464c65316d5 0x1b843bb49558da6 0x29867c48b1492e7)) (q (w 0x34004800b1085 0x299e1c4877a9087 0x25aa57ac00d1e85 0x3a1432d4b61858a) (w 0x16bc0018331016a 0x3d5c7d140038b86 0x1d74111822d063a 0xff47b78e8d0dca))))))) (q (q (q (q (q (q (w 0x414c4b545af87f2 0x1cb44f689a51286 0x14ac39b45c38e3e 0x28dc4f289f9058e) (w 0x200443887710b86 0x16bc0548b2b1116 0x332c6d28f3b1fba 0x3bdc2eb8be11e12)) (q (w 0x15f4268859f0006 0xb1e2d885ad0b56 0x3a342a68a971939 0x5e43ad8bf9157e) (w 0x15f426882c7182a 0x8fa163ce931e3a 0x8fe71c85d70b0e 0x28ea163c2c71e3a))) (q (q (w 0x2fca2d7ca172106 0x2f6c5b242c7858e 0x2afc77b854d182a 0x39da2d8c4d117f2) (w 0x279450c896310e2 0x38ac38f87e91116 0x5e479d85d70ed6 0x134411f80f50b62)) (q (w 0x16ac2c08a5f0b3e 0xb1c78e8bf30006 0x4041968bea81eb 0x1fd41d0804b19e2) (w 0x1bbc23e8461105e 0x1f8442c8865154a 0x6ac129849d07b2 0x300c6e28889111a)))) (q (q (q (w 0x1a243b58f8f1c9e 0x27b451b8a410d66 0x295c4df8a4f14c6 0x234448b894b1492) (w 0xc2ae8a5f01ea 0x3a207ac2c70b3e 0x38aa074c79d0b02 0x1604080c79d1532)) (q (w 0x2fca0d5cf1d01ea 0x3d40d58a5501d2 0x2c3437d875c81eb 0x2bc11680548357) (w 0x8fe13682951b1e 0x1d5c163c5951a05 0x1d62230c7950eb2 0x3f22d8c3490f2e))) (q (q (w 0x2bc17d85531cf2 0x12ac25b85ee8b87 0x1d5c24785f08cb7 0x3b1c78080548feb) (w 0x6dc12c81e8957f 0x1c5c38c83ee83d3 0x2ed67898a7496cb 0x3aca5dcc3fd09f9)) (q (w 0xd045724bdb9afe 0x1e5460bc7590eae 0x312e2d98ed0988f 0x2b9264bc54b0c2d) (w 0x147a64dc75b0d42 0x21c0088aab1fd2 0x23f626784f911fa 0x13dc00885990801))))) (q (q (q (q (w 0x3af264ece5901a2 0x32be0358155162e 0x333e29d84cf193a 0x333c66eccdd1555) (w 0x194c17c82ed11fa 0x2364633874518b6 0x337246cc53b099e 0x15262dc53b099e)) (q (w 0x9e46de4cdd9fa2 0x268c7ac89bc99c7 0x316a678ce6b13d6 0x333e29d88fd199e) (w 0x2fa65f48fcd0ec9 0x3962680c1551cb1 0x55464e4caf995e 0x3276267851f0a36))) (q (q (w 0x20046138c691fc1 0x31a64098ad3102a 0x5e246cc79511b1 0x382c18f41798b22) (w 0x1ac72c4d0f99ee 0x179a58bcc5b162e 0x196456c4d1f8b6a 0x13942788a6e9a47)) (q (w 0x1d36197874c89cb 0x26d64da836513c5 0x29be513872b1411 0x289c51786911451) (w 0x30ae6158a589a4b 0x2fa2620cc411381 0x3f32699c8011116 0x3cca184cc830612)))) (q (q (q (w 0x1e7c3a0854b1e16 0xc741844c838c96 0x53c0374d3586be 0x289a6acc323063a) (w 0x14cc3fd4d778e56 0x363e39289c08a67 0x163646f80870b19 0x1c6a6d2c15319d5)) (q (w 0xcb41954dab89a6 0x248447c88ea8657 0x1ac413685f30d52 0x1d8c613883b06be) (w 0x152c665432d8ece 0x2e9e2d08ba69077 0xce457281910a01 0x407c02a43398f3a))) (q (q (w 0x4f42fc849107be 0x155484e45019afe 0x3a5427b4c278f46 0x36de09b816a9b6b) (w 0x42826dec5e70bde 0x70c30f4dc58a52 0x3b7c77787548387 0x28ba3aac65304d6)) (q (w 0x6fc2c64dc78e4a 0x9ac17a8ceb15d6 0x14640aa857e95d7 0x2d4c0578cc09be3) (w 0x29cc1238cc49c17 0x4c1f089110c3e 0x24462108dfd21a2 0x1672539c58f17f9)))))) (q (q (q (q (q (w 0x1244030459d827a 0x12cc20e90c697fb 0x12ce2048e3e883b 0x410c265864d08a9) (w 0x3400480370062 0x311430f44558016 0x5431c8f46988b 0x14943128c4508aa)) (q (w 0x2c708800d006e 0x160a22ac00914fe 0x2400587410f16 0x1d043cf8625001a) (w 0x340048455108e 0x115631285250016 0x11546fa862b1e8d 0xc43128cfa8b07))) (q (q (w 0x2c0068009006e 0x160e2c190390a4a 0x160c00a86271e8d 0x37d4005800d0012) (w 0x164427b445588aa 0x211e26289188b07 0x36bc2c8822f1a81 0x2ac0b380f69233)) (q (w 0x311632b8cfa81ef 0x2d4618a8b510035 0x323c5a88fb11dd1 0x37d429287470cba) (w 0x6c18a8819117e 0x2d46006800b0012 0x2d444338ab91b41 0x6c40c8e1114fe)))) (q (q (q (w 0x219e006800b0012 0x2d4672280791b41 0x2440c88671be6 0x3342433c00d0016) (w 0x112c79284fd01de 0xdc55e85cb0b22 0x2c00487411c22 0x251c3768867001a)) (q (w 0x112e29283150036 0x340c56f80f706a5 0x36bc48c8cd11d1a 0xc4708844b108e) (w 0x2c0068009006e 0x1bb400d83150a4a 0x2c0048d3b10ce 0x185c722444b801a))) (q (q (w 0x1494433844b0e76 0x133c619444b8036 0x2af617d8d5c90cf 0x219c770852d105a) (w 0x24005800d0a4a 0xc5400d844b2072 0x6c292874495bf 0x2b467c4c3395be)) (q (w 0x240188e1101f2 0xc54292800d0016 0x20b43ca8dff198b 0x40e456f8c330a5a) (w 0xc544338ee10896 0x2c00685250036 0x311481c444b8012 0x3b8401b80310a5a))))) (q (q (q (q (w 0x149400d831510ce 0x2bd4004800b001a 0x25440794adf8896 0x21743cc859101d6) (w 0x32ec07c80ad198a 0x2c00480311c22 0xc5422a8525001a 0x20b42258af50036)) (q (w 0x16444a840f395be 0x20b455e80f288ab 0x2c006801b15be 0xc407d40f38012) (w 0x149400d831510ce 0x20b4004800b001a 0x1f346ae40fb95be 0x3ec0798ee90f12))) (q (q (w 0x2c00685250036 0x20b42258af50012 0x9cc1cc40f395be 0x42f415b87890f42) (w 0x20b40798c5305de 0xc542258af515be 0x2c53f80090036 0x3112079ce11001a)) (q (w 0x345e840fb8aaa 0x2ae413142b78016 0x219a131ce1114fe 0x2c04697444b8a76) (w 0x24005800d1032 0x1e478a42b7856e 0x2c00482b71256 0x3aa46ae4079801a)))) (q (q (q (w 0x243c48a8510ba 0xade18a800d0016 0xc48488c3f1b41 0xc542a9886704c6) (w 0x29fe004800b001a 0x98c0188c3f19f1 0x3418a855310ce 0x3922433c0090016)) (q (w 0x1e4c6ff88670cb2 0x219e18a855314fe 0x152c3a482f919f1 0x29fe32c83150f3e) (w 0x16848508219101d 0x21743c9853d127e 0x34005800914fe 0x37cc131892f01e6))) (q (q (w 0xadc774831500f2 0x1ff47548302856f 0x37d4392885d0f26 0x20b415b8c8f10d6) (w 0xc542258ee110ce 0x1e4004800b001a 0x1e67a38263125e 0xc403c80fb2071)) (q (w 0x2c0068009006e 0x2c2258d4e8063 0xde7a3800d0012 0x37d41988ba7127d) (w 0x40e4018801501e6 0x34004854b0aaa 0xde01b8ee10016 0x206203cc54b0629))))))))) (q (q (q (q (q (q (q (q (w 0x2c004800d16a2 0x69c69e860481e7 0x33842d08bc084c7 0x2fb46a18504856f) (w 0x200c40288650f86 0x5642cf848c862b 0x1f743e180e30a0a 0x21cc6688d2e8897)) (q (w 0x24ac11c87450e56 0xc43c5881917ea 0x1ff60058009001a 0x1ff2407c2f90e89) (w 0x69c58e407980f2 0x370440788108ffb 0x546fa80370d72 0x3ba40798df30062))) (q (q (w 0x24ac86a892f00f2 0x21743ca8e1117ea 0x2c0048819150a 0x35342304037801a) (w 0x23246478c1d1086 0x21743ca8819006e 0x43544978365150a 0x1e47748bf51256)) (q (w 0x5470880f31be6 0x2c004800d0062 0x2e5418c9a8013 0x6a006ca7b0eb9) (w 0x2c60b40158012 0x6e11482668017 0x1e146a082c70eb1 0xde3598f3e8063)))) (q (q (q (w 0x1d6203ccc051415 0x16d453040f3869e 0x381c6ba800884cf 0x198a407c78d1a2a) (w 0x26ba408d08f0aaa 0x27d44ae89f31b8a 0x1cac4af4819938e 0x315c1f3861e905b)) (q (w 0xcfc7478d9687cf 0xe6c58c484384da 0x2176136811d0cca 0x22b409d81731aa1) (w 0x22941118b9700aa 0x1d643ad849504da 0x4ec6a84867867e 0x22473a4873809e))) (q (q (w 0x21cc637805519de 0x1d6c24a826d001e 0x2c2439c33f0eb2 0x219c00188a58b0e) (w 0x219e19f875b10e6 0x13d427b84930dc9 0x21ce0578a7a8dcb 0xa52433c79510cd)) (q (w 0x15146d848ad85ce 0x1b41cd492b8a3a 0x24fe24984f4925f 0x3a624aec2f515b9) (w 0x1dea4e3cb9709d6 0x298678b8779096e 0x28644f290a3139d 0x2a167e08a1094ff))))) (q (q (q (q (w 0x1a042ca85f908e5 0x11ca55ecd410cfe 0x1f1c38883ed0986 0x3c2c28644c38d02) (w 0x1e544a885910e23 0x2b7e3968a2695bb 0x2bd63ad859718dd 0x185a58ec3910029)) (q (w 0x1c1964b518a82 0x168425c4bc18b42 0x2f4681e848c8973 0x3812408c81115e1) (w 0x1d6a5fac0150b72 0x171c00a4c058b22 0x321c3424c178b92 0x3b345cb8dd89867))) (q (q (w 0x1fbc5774c4585c6 0x2b1c67047ef8b42 0x15342c14ac795de 0x179a64dc0ad191f) (w 0x16d43be4cbb9b6e 0x2bc02a478f8f1e 0x164c06788aa998b 0x22ae68f8ae90b6a)) (q (w 0x29fa67ccb8515dd 0x262a67dc2e705ea 0x286268fca390c7a 0x34be53f89630a52) (w 0x226c7d78a7b0ced 0x4c436b85f31832 0x11bc2de84d70ae2 0x16845174b07960e)))) (q (q (q (w 0x33ce679830a9833 0x23aa086c10d0aed 0x13ec0c684d509a6 0x1abc6b984931fb2) (w 0xbc473185f30cee 0x11b461b48eb8c9e 0x3dac58c82710ff2 0x1ec1e088af0256)) (q (w 0x5436b88eb14f6 0x13ea1e0c16505e2 0x22bc38c8623194a 0x398c2f9869f172e) (w 0x134c26783d288db 0x19dc357849309f6 0x1b436c81b708da 0x193c1788e630be6))) (q (q (w 0x63403143d38caa 0x23e438c84d31fb2 0x124c36b84fb002a 0x17cc33b86af11d6) (w 0xf4c32782f11cc6 0xf2c0a7839c88db 0xa6c09f823f03b6 0x1ec34f8b971766)) (q (w 0xf04236808b14f6 0x22e1788e6307a6 0x57c09f814f0795 0x187c36b81d71b3e) (w 0x13ec1fc83dd14ee 0x1c6413887f901e2 0x22bc14d8f6b047e 0x29ec03d869f172e)))))) (q (q (q (q (q (w 0x22c1788e630be6 0x1abc3638d7280f7 0x3c61788e631eba 0x134c7ec818d183d) (w 0x13ea0afc71909aa 0xa547ae8d7f0926 0x39b407841d785e2 0x22c0af884500f6)) (q (w 0x1040f3407b8be6 0x35cc1f784510c32 0x211438c80530912 0x104450408b8be6) (w 0x3c624983f900aa 0x106c22886710c35 0x15412d81eb0082 0xbc460f80f10116))) (q (q (w 0x29ec05680a70be6 0xa241378719015e 0x3004612408b80f6 0x26fc4eb8a210b42) (w 0x57e52b896b145a 0x8fe1ea814906b5 0x1ec0578a7b1e39 0x30d43bb429b8ca6)) (q (w 0x1c5c001878708ee 0x1e741e6435b8e32 0x3a423b439d9e32 0x184c5b2835b073a) (w 0x2b402081af0c2a 0x1aac3fc8abf04b6 0x3b1c14d86a717c6 0x9ac136826f05e2)))) (q (q (q (w 0x3a632a864f04e2 0x35ca14dc79d1531 0x185430881e104b2 0x96632786a705e2) (w 0x19603380650029 0x1a9c12c8b651f32 0x2b414480410536 0x14c244849509f6)) (q (w 0x9bc38c871701d2 0x19e32a864f04e2 0x184c0568041035d 0x1a9c6b888f100f6) (w 0x195424984010c9e 0x1ee439807a81d3 0x2afc05683ff0535 0x124c074807b17c6))) (q (q (w 0xbc4327865500ce 0x8b405680f080cf 0x124c5f186ab157e 0xc23b407b85e2) (w 0x114430d85170dd2 0x78c02081b70836 0x3a6355825b03d6 0x3a20d7c4950535)) (q (w 0x1aac55f822d015a 0x2c0403d8be3035e 0x1c5c60f871905e2 0x19c045827104de) (w 0xf9437d823e80f7 0x10420d84510c36 0x2afc02a80ad04ba 0x307c38c82f11d8e))))) (q (q (q (q (w 0x1ab4138826f0e2e 0x19c04586a704c2 0xa2469840e980f6 0x125422884fb015a) (w 0x1a9c13080e90912 0x1c5c60f871905e2 0x19c045827104de 0xa2407840e980f6)) (q (w 0x124c3568abf015a 0x307c045807b01d2 0x1c5c137827100ce 0x3b1c66e406785e2) (w 0x36aa03dc2f11886 0x192045c0670bea 0x634045806380c6 0xbc414a8293014e))) (q (q (w 0x3b9c772406580ce 0x194c1e38af08117 0xa440208f1d05e2 0x134c22881d7015a) (w 0x124c24480630bea 0x196032806700f6 0x3a605384d509f5 0x3c6327826103c5)) (q (w 0x1a9c3398e3b1e39 0x6342fb817f01e2 0x3a417880650366 0x19c03d8493092a) (w 0x3c638f8a2680cb 0x293a0d7c15f0fde 0x6bc3b841b78d6a 0x1e741e6835f1e76)))) (q (q (q (w 0x194c0ed83391c66 0xbc41a482931a0e 0xf3a0d7c5250812 0x5963ce81651c4a) (w 0x520ebc79715e1 0x22c0d781e902ca 0x13d402084251de2 0x17d4269845107de)) (q (w 0xa4c683818d00c6 0x3a40328b310692 0x124c244848f092a 0x196178806700f6) (w 0x2fcc033c65303ad 0x40ac355406580ca 0x55c5e9407b97c6 0x137c26e80628117))) (q (q (w 0x5960438d0a81d3 0x21b4569871f1769 0x187421186e8835f 0x288415b8a2c83af) (w 0x22c59741e394ae 0x520f4cef10c46 0xddc18e423f86ee 0x96e0d9817e84b3)) (q (w 0x355200fc01f1181 0x9762f986d51866 0x64a130c4450afd 0x173c2274289845a) (w 0x123c35542f19582 0x2b942f38d790eae 0x25bc35a89668673 0x1ba425a851a86b7))))))) (q (q (q (q (q (q (w 0x13da1cecc3d1e9e 0x28021e0c0af0b26 0x144c510896b0a5a 0x147c6f8851a878f) (w 0x109c28d85b30797 0x30f430e43cf8bea 0x3b8a0dec5f7037a 0x82436043b38766)) (q (w 0x54c0e28cea87a7 0x9ac173807f00d2 0x14a445c8504838b 0x24e4546806287cb) (w 0x296052806287df 0x5220dc8670a19 0x2d2c3bd8e970b92 0xe341c580148847))) (q (q (w 0x1d62211cb4b0846 0x1ae46b4442597c6 0xc740a7839a888b 0x371c51344518646) (w 0x11de7488a0288db 0x35fc03dc59500f5 0x12ac5f18d0d1146 0x34e43bd8f050db6)) (q (w 0xdfe230855906fe 0x16e42dd90a50011 0x137632c82f906fe 0x7641e681651571) (w 0xd245d9829303b6 0x2ae20b2c26b05f2 0x372c15b819b016e 0x168435c81651fde)))) (q (q (q (w 0x27dc4d78a050ab2 0x219c29289ff13f6 0x194c32c873909fe 0x14145238ac883b7) (w 0x10d21e6c4ff0932 0x29ba21aca450b5e 0xf3421a84998b42 0xa541d988a30976)) (q (w 0x35e403680870b96 0x54c572839901a6 0x2ae40c8835f016e 0x219c17c8f7b19d6) (w 0x194c19886590c4a 0x21e27f816504d6 0x1f6c5c08df71d6d 0x291c24c876d1116))) (q (q (w 0x340c2ca8d79201e 0xad41af81d9077a 0x189417c85251616 0x137413583310cb2) (w 0x194c27f854b0e72 0x21c0ed89f882cb 0x13740b28db303b2 0xbe4292829d04d6)) (q (w 0x152c19885590e72 0x12645d840878ca6 0x59639584ff142e 0x228c2cf872b1761) (w 0x2f8c6818d0d091e 0x5946a08b310eb6 0x152c19885590e72 0x304453416589fe))))) (q (q (q (q (w 0x28cc4db84111bf2 0x28d44fc8a3112c6 0xd3c81580f283b3 0x7640b28ae50b2e) (w 0x152c2ac87390a4a 0x35e41638af481e7 0xbe404380f302cb 0x21e32986590e72)) (q (w 0x154c17d80ad01f1 0x1e4c2cc8d7a83b3 0x4f427b41db9d1a 0xe146a442c78156) (w 0x13dc24884f88767 0xef638a8d8d051a 0xf3626d84d900c5 0x14ec28f8b070839))) (q (q (w 0x2cc672811d099e 0xdd400a8089025a 0xc7412c832306e6 0xccc17a8ddb052a) (w 0x396a1b9c26d1846 0x133c29d85bd20ee 0x22409680b3023a 0x1c542568684883b)) (q (w 0x381c39e851d0a42 0x339400a85c70db6 0xc741918451029e 0x381c39e851c886b) (w 0x1266035839b0b8e 0x540ab892b0115 0x2e3c044831f0932 0xf3438d85f900c6)))) (q (q (q (w 0x10d46ed82090532 0x22e1b9826d05ce 0xc8c0a7841d0029 0xa4c14a8ddb063a) (w 0x2aaa045c26d0116 0x4b4059885d0b56 0x33941c580690112 0x1994103831d070a)) (q (w 0x11cc0fd441d84da 0xa242fc8e1700a6 0x159c38d851f0326 0x11ca24cc06d04da) (w 0x12b633f86850912 0x137e38a84d909ae 0x14c0fd80b508e5 0x64c14485f90a76))) (q (q (w 0x137c2b3871b0932 0x339420e8299052a 0x199418e83850492 0xdcc136806d040e) (w 0xa54173843483f7 0xf341e982090166 0x22c2f9871b099e 0x22e1b9826d03f6)) (q (w 0x1c5433f84b10d05 0xcf41a383948167 0x402c78e41fb9e82 0x7ec1be838706aa) (w 0x2d920fdc6fb0df2 0x7940208441088e 0x2a4c5c343478602 0x2bc729813e86ab)))))) (q (q (q (q (q (w 0xc8a1b9cf331e82 0x7ec1b9439584da 0x1b2400a814f0292 0x304434c86cd0d96) (w 0x1ac49741fb8d3a 0x5240a382b886e7 0x10d63ca8c50883b 0x38c0728083013d)) (q (w 0x4c2fb8c56813f 0x9ee13d80628883 0x3ccc34f84610a19 0x1ed45c18d68888f) (w 0x137e2dd80148933 0xfae00983eb1c8d 0x1e542868d0315e9 0x281a223cf33088e))) (q (q (w 0x282424c85138a82 0x111c5068a850662 0x282c508862713e6 0x3d6c6038b3d141a) (w 0x145e2868f331b36 0x2cf428b84dd142d 0x3ccc2868f5b2016 0x1d1407985128a2f)) (q (w 0x3d6c17c8b6b180e 0x145c2868f33088e 0x19643c98b6a81e7 0x3ce799850d01e6) (w 0x2722289c7111e65 0x15042df4517988e 0x3d6c294d0d70aaa 0x18cc2238a0f1702)))) (q (q (q (w 0x2844079897b141a 0x145c50a45938a26 0xdc3458ba90d0e 0x285c2c988631116) (w 0x18cc2238a85141e 0x28444ef8255141a 0x145e079897b0a26 0x144c508844700f1)) (q (w 0x218c5c085288b27 0x111c5078593006e 0x25ec2898a110c66 0x14a63c58a0d01e6) (w 0x34e41558a9f0a41 0x15042da83910e8a 0xda2c9c78b162a 0x165e5088a0f00f2))) (q (q (w 0x284c4ef85290a2d 0x277c2cb8a0c8a2f 0x26c45408b8110c6 0x28342238a0f0a2e) (w 0x144c50880f312f6 0x204428645179426 0x3ce07985130f46 0x27cc4a2900912bd)) (q (w 0x28445068447141e 0x344450385a10a26 0x3cc50b83311412 0x3cc2aa874481e7) (w 0x145c28687a305ea 0x1ec2d840f39426 0x8e417a83491662 0x111c03dcf330a1a))))) (q (q (q (q (w 0x344428645179426 0x2bac47145299426 0x7c43d4459786be 0x16a455280bb03e6) (w 0x21641fa840f0a0a 0x222c44488230fb6 0x168401d85970eda 0x38cc2ac8a0912be)) (q (w 0x25ec312852513e6 0x2bc459d89c911a6 0x219c17a834900ce 0x3ccc505850d0f2e) (w 0x3cc45b893711f6 0x1bb428b8a170d6a 0x281c5098447141e 0x106c79943f58a52))) (q (q (w 0x283c35a8ba91392 0xfd44ef8a13088e 0x257c4a189b0881f 0x284c3ca88352016) (w 0x222c40083f513be 0x14345038f33081e 0x106e7998a1316a2 0x282c03c8bed12f5)) (q (w 0x2234432841b0ca6 0x111c50786b5081e 0xfd44ef80f31426 0x106e1738f7a881f) (w 0xa8405c81270039 0x66c20d89b119be 0xec3db8b790302 0x117c11c895f05ae)))) (q (q (q (w 0x21643dc868d1b2a 0x218443487ed1002 0x24dc47d8bed10c6 0x19444f980031412) (w 0x9542078a1700f2 0x3ccc28688671392 0xfd44ef865312f6 0x283c31280f31416)) (q (w 0x26c200eca13088e 0x281c1c7907b2142 0x3bd42da895f002a 0x27241fa89df0472) (w 0x2f140ab859f10ce 0x103c50b87810ef2 0x143400e86b11426 0x284c32889f31e66))) (q (q (w 0x42644e4401d81e6 0x282c03c8867062a 0x25ec4d880c11e66 0x2dac805895f140e) (w 0x1e2c11c85250a82 0x277c5098447006a 0x742078a1707ea 0x164c5e8401d8a1a)) (q (w 0x16d413384231696 0x1e668e8ebb0a82 0x1432093c5b909bd 0x3cc00e8a111906) (w 0x2b946a0401d9426 0x1a3c0f7866c81e7 0x7652d801c862b 0x9c6137827100c5)))))))) (q (q (q (q (q (q (w 0x7439585131469 0x103e3e5856287eb 0xb245bb8b7f18b1 0x203c03d441b8182) (w 0x2bd2211c3f50dda 0x11842da8339045e 0x13fc1fa86ed15da 0x1cac2868f330f02)) (q (w 0x1bb403c4447803a 0x38045e240798f02 0xa745308ebb0b6a 0x111c3c088670dda) (w 0x3ccc286842300f2 0x164c4db407987ea 0x743958f3300f2 0xfcc20583da80f3))) (q (q (w 0x1e945138a3308ba 0x1f9406d8af50f8a 0x62405b80b9064e 0x2cd405e880b042e) (w 0x1fb440087b90f6e 0x222444881a3033e 0x1cbc6548b271116 0x273c4a089071182)) (q (w 0x28ec4f2886718ea 0x2d4431283f500f2 0xec15d8b3d136e 0x2bb43a282f91302) (w 0x1e545bd896309fe 0x74395850d1e66 0x6240d182a681b7 0x1edc0e98e89042e)))) (q (q (q (w 0x22443f688010f72 0xec4a089071116 0x2bd46bf84608313 0x6245da819f9af2) (w 0x8c451385a50b46 0x260453c80db0b3e 0x26dc15d82f912c6 0x2cf43a28b7b0c4a)) (q (w 0x31d4576879516a2 0xfd4376872f13ca 0x13fc2868f3310ce 0x7439580791476) (w 0x38ca03cc50d1a22 0x177c3af40db8692 0x6fc132828907aa 0x2bac55c829306f6))) (q (q (w 0xadc4db80b704d6 0xd2c4b18c790836 0x19c59d89810ab2 0x289c2d08ba71462) (w 0xbd41a4879701b6 0x219c4e783f50dda 0x149c395850d1e66 0x19e00e8079212e)) (q (w 0x42c711819d046d 0x15945888109020a 0x300c343875f0af6 0x28cc63c868d062a) (w 0x23041fa86ed15ea 0x219c4e78941120e 0x1e5400e872b0a1a 0x10d44b140db9e66))))) (q (q (q (q (w 0x202c1d389b705ae 0x29b453c80db064e 0x1bb43ca88c91302 0x31d44f289cf07ea) (w 0x1cac2868f3310ce 0x216465b87b9003a 0x222444887db0fc6 0x2e9c5778a311116)) (q (w 0x149c35e84330b42 0x31d41fa8079212e 0x1434799886700ce 0x300a06dc01d0e56) (w 0x1a1c536818994f2 0x1184464859f1466 0x25c3ca82310b9a 0x1d8403380db144e))) (q (q (w 0xfd4376801d0e56 0x10cc2868f3310ce 0x329c093837e80cf 0x198c742807b1a5e) (w 0x33ec3a28743010e 0x219c1fa86ed0e56 0x1e484b85270866 0x8e47998781003a)) (q (w 0x200459b40878a1a 0x3c145b989b710c6 0x23245a4898114da 0x25e358877b0dda) (w 0x260480584dd1679 0x218c5ee8f3f136e 0x180c42a8b810f86 0x25c51884110c62)))) (q (q (q (w 0x10cc43389cf07ea 0x258c3c08079212e 0x143423086870472 0x21c2cf8bc50d62) (w 0x1cac0338a3b1e66 0xd2c03d4079803a 0xfd4376807913ca 0x1cac0338a3b1e66)) (q (w 0x155459d4067803a 0x3ccc03389f90f2e 0x1e600e872b0a1a 0x2dd203dc3510849) (w 0x34744db8a310856 0x260443389cf20aa 0x3ccc1fa8781180e 0x279403389f90a1a))) (q (q (w 0x743958a3300f2 0x42c417c909a810f 0x1bb482a85551a3a 0x19c4fc850d1e66) (w 0x743958079010e 0x76799879507ea 0x74033c795033d 0x765f98f330a1a)) (q (w 0x1d7203cc1c30c35 0x417a043c01d09d6 0x155c2f840978b22 0x1c944c040db82d2) (w 0x2614348898082d3 0x14409b8e20833b 0x422405841a3891a 0x60c0fa41c38ec2)))))) (q (q (q (q (q (w 0x36044cc4185830a 0x741f885910b42 0x40d439285ff134e 0x117453887f3030a) (w 0x21645528d95109a 0x218c38f89a510c2 0x24a431e868916e6 0x30741b3836911d2)) (q (w 0x3ed459c41858e5a 0x2f0c1f18f4116de 0x266c05881c309a2 0x30741b2898f030a) (w 0x1cb43b089a51322 0x116438f885f15a6 0x2dcc43088591b2a 0x210a058c63d0d12))) (q (q (w 0x8c1918089025a 0xf2a0c2c26d067e 0x19442108cab096e 0x335c51341c38a8a) (w 0x7d62c8801c83a7 0x85e3bc81570eed 0x8c6141812711b5 0x1d0411bc54b0039)) (q (w 0x26403142658f26 0x278c1b189cc8133 0x261420d89668507 0x2a2a153c9bb13a6) (w 0x76c586436b86d6 0x18d44ba41db8f26 0x20b4801886b17de 0xdfe53f90cb1d46)))) (q (q (q (w 0x8641bf881913b9 0x192c32c85250a96 0x1e4c3a282650cae 0xdfe13286590606) (w 0x192c3c9853d0661 0x1cb44ca43cb84ca 0x1cb4717876c87ab 0x2d4c5af83091e72)) (q (w 0x2dc2c880f712a2 0x21543e184110a16 0x266a1edca91111a 0x1cb44b843f395be) (w 0xf6c2088e3f07eb 0xdfc00e855303b6 0x196432586570086 0x400c865879304ca))) (q (q (w 0xdfe7c382650c96 0x26dc4f290451461 0xdfc4c089cf1432 0x76c132864b0cb2) (w 0x99432b88bd003a 0x403456e8e2e86ff 0x200c548872d1352 0xdfc02f86590c4a)) (q (w 0x2a221edc2650c96 0x263c4c98365057a 0x99432c89a912e2 0xdfc02f83db0e5a) (w 0xf6e132864b2002 0x165411082270985 0x1db409e86b115ca 0x254434c888b0eb2))))) (q (q (q (q (w 0xd946b68a331002 0x28c451d81a71b7e 0x26744c089b713ca 0x1e4c1bf805f07b6) (w 0x99432586590c4a 0x3aa44cc405f8796 0x13e2113ca190e5a 0x147c64e81551cb2)) (q (w 0x1664652437f8a36 0x2eac07384f709f2 0x1d1402f859f1556 0x154c132879316f6) (w 0x1c6c5ec8da287b7 0x1cb44cd440b961a 0x1096270801c8847 0x258c667886b1431))) (q (q (w 0x27e45188a0b136e 0x195c32586591302 0x1cb4215c42504ca 0x255c4358998888f) (w 0x195c3258ccf088e 0x195c21583d504ca 0x10ac32c83f504ca 0x7421590cb04ca)) (q (w 0x10ac132864b2002 0x76e0ed801c87ab 0x3aaa1fac7931d51 0x2e8a1eac3d50f26) (w 0x133c1ed442b8a5a 0x30fc80043db87aa 0xf5432c804307b6 0x192c50686571462)))) (q (q (q (w 0x2834627842504ca 0x1094132864b0f26 0x1e4c627444787aa 0x2722261c3d5003a) (w 0x137620890410432 0x13745038b7b1d15 0x27cc4bd89b113be 0x195c32c87931416)) (q (w 0x111c1ea842504ca 0x1be43ab44478986 0x168479c8a9d0b22 0x30fc02f859f0f26) (w 0x195c02183d507b6 0x130c22382650cb2 0xf6c61f83cb07e6 0x195c02183d50986))) (q (q (w 0x89c22382650cb2 0x130c22383db0f26 0x27cc75488bc80bf 0x109413286570f26) (w 0x3cf43968f72844f 0x16444a8887b1b06 0x314c3128f390b42 0xfd4751879300be)) (q (w 0x89e132864b044e 0x255454a8b1d0461 0x400c3c9805f044e 0xfcc1fa82650c96) (w 0x89e00e83cb07ea 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10219793473103403728900),(1,2089179),(2,16644571200),(3,14093884491596361850967),(4,136903023509662),(5,140754468823227),(6,1139539913106489500),(10,13825851550),(11,1261091464453488645),(12,9150639029325103300719),(13,1080994215583162542),(14,212),(15,195720318353413),(16,117658147291287),(17,1139513522209980564),(18,12617996332616766644249),(19,1049465171914481850),(24,140204713017525),(25,9372067512210203263188),(26,140204444549336),(27,111225344855154132972478505),(31,11275534473),(32,13423018121),(33,13423149193),(37,15089778950057228369924),(38,1135043461243666541),(42,13691617436),(46,129758010237125),(47,139104932995254),(48,1121517267924459668),(49,13020446866),(50,9335119981415266427049),(51,139104932946101),(55,9372022455321329320094),(60,70126220951332925597876386),(61,9445872508402115453085),(62,131954281685163),(63,69520023853916902279889046),(66,1896029738250698771),(67,1139540462258323605),(69,616565171888968467605315977368),(71,106663500800151),(72,819753549076562071),(74,1148554810352296126),(75,1139543212715319484),(76,63475763668198435427893396),(79,46528578015425499835378633176240037896),(80,10182981059645553180693),(82,959373384130732181),(84,136352864542825),(88,3651148199583492332650509724237865),(89,1062978718837366954),(90,136903896236219),(94,11437553313642614874137),(98,10256632915856673923090),(99,873798943896707223),(100,968380583385440407),(104,819742003801809042),(105,963857191877664914),(106,963870386419859607),(107,117659959255191),(109,9445723872020011688089),(112,217894373905014531829954412552),(116,14698569890),(117,136905372278937),(120,14630723674),(121,140204713017516),(122,74962256307227312466083964),(123,7969952792885087879304),(125,1121528811856904328),(128,139102986444921),(133,15121510078609214046209153087049875460),(134,8117553796212875059357),(138,1121513418693976233),(141,136355549610089),(144,76472601789873624123146395),(147,17114587310),(153,864779649745617045),(161,1072094460884192719966379917334),(175,5152346123481363049529385952411736),(177,9445732885816335917209),(178,140754468823221),(180,11275313192),(181,864779649745649816),(188,1153060607123562683),(190,115460667695267),(194,9335034388832285180068),(196,3894638630141884832542963616481374),(197,68310876628332994337489059),(201,94569275629730),(202,1121516718034165913),(203,98967590576290),(204,129757137567924),(206,1053934680170930216),(207,1153060609539793077),(208,13208364209916566904867),(209,77380107892409526124085405),(210,13208440770560342220841),(212,2089281327771555914135819929124868),(213,9335138000213634621628),(214,616564265748123183981583212737),(215,113950630525660810081386617),(219,9150665994297548857451),(222,8560329679583434801315),(225,75264450855133672457781449),(226,75264118597542821405933727),(227,1035927981531660455),(228,1035927981531652258),(230,732894659248564768110910160932),(232,257508455162160218573373620232),(233,981902375034585183),(235,628946084140271246017618624678),(236,9187437914944057819272),(237,139104932995259),(238,576945347238037414245242708116),(239,16107151472),(241,628948501401533539093289041942),(244,4827785482279489260633876944142482),(250,2072797),(253,1085498917742534847),(255,628946084214071732561583390922),(257,633901773527696444696206721204),(258,1058459173606678686),(267,140754603065503),(268,16980517051),(269,128452316392185424108691497),(270,58035449946521208748359848),(275,139104932995286),(281,15680241428791552679983),(283,2040025),(284,140204444131481),(287,927847638929727662),(295,18776927656597554358921924727409786884),(296,131406606360739),(299,138550948175930),(300,7121289991998116544671),(301,69823804812800355059663011),(302,77077692010589831262847148),(303,77380144655278989490192557),(304,8560329705974935371934),(305,33249297426071185527218198),(306,139104932995304),(307,140754602877103),(308,138550545711205),(312,13020602547),(317,106665178718370),(318,76472675572351267673178267),(320,71939794188723605458084010),(321,8043645209528924586047),(324,130303403532450),(333,139102986444981),(338,5111736737223203088520806948372545),(339,38883691855556023285819659031363125335),(342,6752323574330410852500),(347,4685968440714922221590),(350,810740296265965623),(352,864774695164502069),(355,7969952822024561991833),(358,864791194214801465),(373,9445854494003337691289),(376,552188058642761624344648499336),(377,7527140876319328665753),(386,5030565002197725974164590453653668),(388,1144019870952112191),(394,13355951676603928895533),(404,38387564160299237716172841),(405,118779765975004035110010884),(406,7748452461275472211592807915012190),(408,136904634491092),(410,112163139592379),(411,7859263338287885222045),(412,77380587588823535070912684),(417,1153061707843068079),(419,338959789466915542880078902795948510199972),(421,16980467905),(422,918837140468826260),(426,11474370266987869167657),(427,1121523314298626201),(428,1135019818925662394),(429,9371999915327724838936),(437,93696436884974090198638617),(438,118479416146543790858043398),(439,98966449619093),(440,108207347321663497071083620),(441,1144028117692047542),(444,17047715966),(447,5131984484808465964665015606100120),(458,846779546430947482),(459,1121514519010992287),(462,345766766479622345878389274710302210162851),(464,15089787958356128956422),(465,1544791853705510950),(470,1441187618913452049),(471,7121303499498463723668),(473,8670811988391068295322),(475,16912908412),(477,8191327260608715808953),(478,68614510215940685220487349),(480,972894631594729629),(482,9482495752530923241638),(483,1117010368755073113),(486,14430134434),(487,8560329700476840460483),(488,70729244816905070747426879),(489,1058449279075770522),(498,232759024658426817720713641992),(499,70126220951341723637317798),(500,108206756962795046262595642),(501,71335294344907292147138732),(503,8670969634721742938274),(505,14631207002),(511,995405482033348757),(512,112163609419970),(513,1058450378587398298),(514,1148554810351902895),(515,5030631862445380626379100524970136),(517,348491185450995824963749439789014285975730),(519,1724930340504166474),(521,13208364209916567281731),(522,13208440771110232580175),(523,12027664488512367419458),(524,42374254127145053362289412395586879598),(525,314465182982266336189729808409),(526,824256599485063327),(529,119858847850586),(530,85),(533,38386863152503637810798617),(534,1035941177416278210),(535,126457260343401),(536,1035945575865442498),(538,139104932520089),(543,633902377732266256140579848374),(544,8560329699376321839267),(546,14093884491596093415511),(549,4783858334109767088959608736583073734009733128),(552,628931575333132726761755623594),(554,1153060609002922197),(560,139104932954293),(562,999919527692705978),(566,16913219674),(571,16913072200),(575,1558297154224234522),(582,77380107892409526124085408),(588,38387453524891684601258057),(593,210015244378174),(596,39881343113239300802092368728025530554),(598,71939757254718455763452074),(601,13208765029731633913897),(604,314469112581547969281692196934),(606,1513254010252525640),(611,72846488485888830205403332),(614,1080978823360118984),(626,537330359618640486694688931999),(633,76472675576851569235566740),(640,1058467421688979645),(647,9445854489604284637383),(650,1153058409979502793),(665,4685896380920317272089),(673,1153061706769293465),(685,1121528811856863385),(691,129206710657187),(692,108208159050418552149180486),(693,70729318639943150436868250),(694,77380587498749892517912723),(695,1062978719441445059),(698,8191345281054807711931),(703,8560329705973794521246),(705,1139529467276443796),(708,121510733455532),(709,8671010170415783207082),(710,524942193923226597285644402839),(718,9298154428528259072189),(723,136355549347945),(737,9187437914944326279304),(738,12886376512),(745,64684541954401668739301527),(746,136904768741585),(748,9445732883617782685855),(750,1144019870951612479),(779,139104932921560),(784,12215287862),(791,38387859393793702656196664),(795,1080990367829262441),(799,136350717059177),(800,819747499278868537),(803,864793395251150911),(813,1153052910743576736),(818,846779546229661850),(828,72241988714110318246510746),(841,1153058408301600921),(842,9298023804342151118911),(851,138554573168874),(852,1071985916682657955),(861,1144046262788341919),(865,1135044009590857897),(881,1144046262788374758),(882,71636972352453842398707867),(895,1058450378654703779),(897,1139543212514050236),(898,8855491114250145751124),(899,8117526774615043907737),(900,71032767728592055201939643),(903,9445818464106941358256),(905,1067481766225600674),(912,122060489269450),(934,14020088505352482988091),(935,9335110967619613073595),(938,9187518998431061680297),(948,136905372664009),(949,945858734197319567749109768286),(951,1053937981793280162),(952,16644751446),(961,69823841733316148160954516),(967,1148550412104294590),(973,139104396083420),(978,14351864145614343290884),(979,1153042464845856863),(980,1582191371073917402547305542893572),(981,14499483139698522718212),(982,14647012050793696116740),(983,14610163604140780027908),(984,9335137999112041693236),(985,197370860912734),(987,732894659248600801855731433497),(988,3547457),(989,3383639),(990,14315015698961427202052),(991,579387977797812130688010534940),(992,129660762420795607546544150),(993,3514711),(994,14351918195407746891782),(995,8781708649255677542556),(996,14610172612439680614406),(998,1153058408301502617),(999,31435871735624143573663766),(1000,3252501),(1001,21103076649220553042591711637287256068),(1002,3186967),(1003,1121523315305283753),(1004,3449113),(1005,3449175),(1006,3514649),(1007,3137851),(1008,3416379),(1009,3416411),(1011,579423041849166354041236054175),(1012,8117540287063797440665),(1014,3449129),(1015,4685882870672667492414),(1016,3547433),(1018,9445872497405791412384),(1019,3219787),(1021,1720444882952658999),(1022,38387453520365542636445737),(1024,3449143),(1027,3547447),(1029,96718234826097957422948393),(1035,14130498728526183071776),(1037,108207347321663501165199485),(1038,3187015),(1040,8117553787416043864223),(1042,1148554810352296158),(1043,3137917),(1045,3187019),(1051,16912678936),(1053,136903896244372),(1055,14094393464882962882622),(1056,571692156758394553084105021472792922603524),(1057,76472601713314080195051666),(1059,7969952819276588564616),(1061,3416421),(1062,3449189),(1063,108505261770028966407053353),(1064,14130777979743512600614),(1065,4685981958109867327550),(1068,3416427),(1069,4685968450062046019646),(1074,3481969),(1075,139104932552885),(1077,3800421132487614603289),(1080,3449209),(1081,9335119983615631859861),(1086,13208440776058035019846),(1087,128651249950725),(1088,3416445),(1089,70126220838741285646262440),(1090,3137905),(1091,13245271212161739063376),(1097,8523224525002509672598),(1098,34155954726159423440871465),(1100,6789226075724801400982),(1101,1071985919098699949),(1102,864791195288543289),(1103,77077839584549566758142111),(1105,9187528009481090367648),(1106,9372085537054207467707),(1108,968391031161823382),(1109,5192928273244790490993448149508248),(1110,9187325326054764462228),(1112,1080969476504428716),(1113,1040445327000658083),(1114,1121523314298650777),(1117,9445602263833278406807),(1119,1121523315104096440),(1121,1062978720179380399),(1122,569483248557709473859642834972),(1123,14094177263506634342494),(1124,1153058409308135593),(1125,71032472549158379721228440),(1126,1121523865061089461),(1127,9187518980837935972488),(1131,103915124465826),(1132,1139547609352544425),(1135,6789217068525479542932),(1139,76171182144862937689981130),(1143,633891799004110293632902463640),(1144,76171182144862936817508547),(1146,968378385838825619),(1148,124259109609619),(1150,5050889509017264529007674656194712),(1152,131957099831405),(1154,819738699427684393),(1156,819747501359243321),(1158,945859288190328995),(1159,138554573168797),(1160,574474001664461022712166916232),(1162,65289853509024612403929224),(1164,140204712829101),(1166,77380587629354282248241298),(1168,129206912049330),(1170,131406606360702),(1180,1058467972988494019),(1183,8744747601617900683469),(1185,11437553330685716389913),(1186,34156102471267492534231065),(1187,9445872513348911431893),(1190,14093884491596361637947),(1198,1139547609419489461),(1209,1153061707843354799),(1212,5172608730274814856774245351186568),(1222,5152326320066700285549632944062524),(1237,475425196851569623211933753402),(1242,8043645207329901330495),(1251,9335047913926831808675),(1315,1080992568865448047),(1318,1144042955796766823),(1326,131956831363177),(1327,136355549855849),(1328,9445881497456609804470),(1329,9372062987717371166783),(1330,12885893184),(1331,1153061707239088311),(1332,6789217068525546659988),(1333,7969961829224420925593),(1334,131954818482281),(1336,14462598659850004201478),(1337,8191327263358300266656),(1338,14094456488886245638244),(1340,864783495015989297),(1341,139104127639708),(1342,3383607),(1343,529896372116492793978941063256),(1344,13208377722364716572713),(1345,1139541013624758459),(1347,129208120131762),(1348,11437445230550160171049),(1351,544759813722670512407171031194),(1352,3481959),(1355,140754468577483),(1357,130305752391836),(1358,1148554810352320734),(1359,131404995747998),(1360,1085496718316355754),(1361,1121523314097201315),(1363,1071985917487964323),(1364,1148549312122773662),(1365,1121518367436087446),(1366,140754199969945),(1367,140204444156057),(1368,1121523864993964185),(1369,136905372795096),(1370,136905372786904),(1371,136905372786903),(1372,1121496924677259414),(1373,140754603065559),(1374,631425893375347723298907209898),(1375,61662338072320388378099860),(1377,1049463522445557957),(1378,197370860912702),(1379,4685882870672667426838),(1381,1720444883556851791),(1382,1040449725718405270),(1383,1153058408301600951),(1384,1153058409375342775),(1385,3383679),(1386,3137913),(1387,9482711950605160300746),(1388,1121523865061073065),(1389,139104932790456),(1392,136905372795095),(1393,122060489269402),(1395,1148554808607260822),(1396,140202162692246),(1399,1720444882751512638),(1400,1153058409375342773),(1401,628946084140262217374934302845),(1402,140754468823228),(1403,1153058408234655928),(1404,136904768684225),(1405,136904768676033),(1406,9150553443889283211369),(1407,70126220762173494508462216),(1408,139104395894977),(1409,1153058409308233897),(1410,8117540287063797637315),(1412,3481897),(1413,1121500773102297238),(1415,999920078253891738),(1416,57491281268285738268900803298793144324),(1417,227057674731582),(1418,140754602877118),(1419,41376886855392946000530453952975798421),(1420,855787295844245658),(1421,11437553318590484504614),(1422,1148531167496429742),(1423,1121515067961417897),(1424,1148521271623344282),(1425,129206710608035),(1426,8117540287063797637321),(1427,4685896368825085386790),(1428,4685968426419123314726),(1429,115461271264300344905031774),(1430,1153058409979510985),(1432,1148557007965921461),(1433,1153058409979224233),(1435,11437373174605591011353),(1436,990912328639266911),(1437,1153058408301600949),(1438,1153058408301519029),(1439,1153058409979633880),(1440,136903694753975),(1441,1153058408234410165),(1442,11437274092115052650534),(1443,8781695141208057897161),(1444,1153061707843354831),(1446,129207314702514),(1447,13208440776058035019814),(1448,139104932921559),(1449,139104396091548),(1450,89464679944441726964629529),(1451,4685954937063872380966),(1452,1121499673590669476),(1453,13208440772759567261766),(1454,1148531167496429731),(1456,9150269673678358126647),(1457,76473413581743948660441260),(1458,909835989534924979),(1459,1044962120432017571),(1460,1071983718196240547),(1461,1153058409375244457),(1462,138552827224150),(1463,1720444884228071518),(1464,8597182655677521797317),(1465,111225344864161882050142249),(1466,11437445232199628939305),(1467,12617996333166656675865),(1468,732894659248564768110910160904),(1469,1153058408234393753),(1470,8191327264457543295155),(1472,3449191),(1474,3137847),(1475,13208364209916567019561),(1476,1121514518205628585),(1477,9187518998432739565704),(1478,8781708649257691013290),(1479,106663500767381),(1480,1144046254197366884),(1481,140754603065407),(1482,1153058408301404313),(1483,139103053717676),(1484,65289853400927223680278664),(1485,1040453574143418569),(1486,855786745685713044),(1487,33249297426092078463115337),(1488,26296830116539008679338009),(1489,38386863157014934019563545),(1490,121510330073178),(1491,38387564200845929960104009),(1492,1720444884026400827),(1493,999917878962200774),(1494,13872496536163998695449),(1495,16912924726),(1497,1139516820879220884),(1498,115461787800179096549769316),(1499,7859159753297432559763),(1500,8117540287063462060180),(1501,1121528812863496373),(1502,1121528813870317761),(1503,1148554808674230456),(1504,63475322562768668357368282440249598039),(1505,124258908332215),(1506,1148557009912447198),(1507,138555176722601),(1508,1153058408234295449),(1509,1139543212782231701),(1510,128656686538949),(1511,9445872513348911407290),(1514,1148554810352271576),(1515,9371950397727291424942),(1517,9445872497955345768629),(1518,12617964799721787023385),(1519,5111736737223203133566700840353916),(1520,128657827389637),(1521,131957302050973),(1522,1040435979809480854),(1523,14094177263506634293307),(1524,14094177265709348806766),(1525,11585127268431583174682),(1526,111225344864161881848815657),(1528,14228553812),(1530,1153061708111397022),(1531,945862361195968200433082531943),(1532,1139531116745236676),(1533,1720444883825385566),(1534,9187446939738988650644),(1535,626468994619286449688080244892),(1537,38387564223372725263777840),(1538,140754468643004),(1540,1153058407294771353),(1541,8634080632029593223327),(1542,232759326963731764562383650841),(1543,9335110951675620638893),(1544,132507057873052),(1545,9408879931715770310831),(1546,1153060607526346933),(1547,140202699579566),(1548,9298140867695691423831),(1549,210019539738734),(1550,38387564218865824484016169),(1552,1135019818925662388),(1554,1720444882952609847),(1555,136902688121001),(1556,67405510600343111440179366),(1557,1144052859521712237),(1558,986405430141468826),(1559,1035950524204638402),(1560,1004420376862851223),(1564,64684541936387269961408664),(1565,1121499123700572329),(1567,616558824954601489610138919048),(1568,1135035761172521014),(1570,76473265913197623458046121),(1571,139104932954299),(1572,1747441190875791432),(1573,972895730905194646),(1574,1153058409308422345),(1575,1153058408100274329),(1576,140754199961753),(1577,1153058408100192409),(1578,1153058409979633848),(1579,70126220951341722899071142),(1580,11437553315291949621270),(1581,75264118741675603815604374),(1582,1445725306756800571),(1583,108203546810446375008264233),(1584,75263565298804501731590297),(1585,6490965342422546231211364666802230),(1586,8191327264458147291289),(1587,1153058409375523029),(1588,53340324183239657943196312268735709239),(1589,1153058408234492057),(1590,1153061708312797359),(1591,1153060608599883932),(1592,8191327264458147291295),(1593,6198790603742216781847),(1594,864793391560163391),(1595,8855491103255029473344),(1596,1080992561953103972),(1597,1153058409308414153),(1598,3088699),(1599,10920940896786378424337),(1600,1153058408234410137),(1601,136905372786869),(1602,127007687368867),(1603,102266125508775),(1604,9372026982009962094644),(1605,8855473082259450224692),(1606,1071985917353828522),(1607,1139527817807208596),(1608,968391031027835033),(1609,855785096552505507),(1610,10920940896787183771655),(1611,139104932921557),(1612,990912328639266975),(1613,1139527817807437977),(1614,5131984484808465919627919753658520),(1615,129206710624419),(1616,616559731649011238778256654504),(1617,616561243064661787781352554648),(1618,128106796474565),(1620,1720444882952659003),(1622,136903694680169),(1623,41376886855392946000521438505370574997),(1624,1139531116745236628),(1625,8117535783464169840788),(1626,990910129817329860),(1628,13624737989),(1629,633892403467033606796489244824),(1630,67103242206916404528726080),(1631,120960709206164),(1632,139102651064468),(1633,1657386792662138897),(1634,959378882964062357),(1635,12885925952),(1636,117661368910023),(1637,120411020501140),(1638,616564567463073759923684302996),(1640,9335174029559939408024),(1641,136903694753973),(1642,136903493427353),(1644,136903493427383),(1645,1117010361305341977),(1648,12618144953603694714902),(1649,846779545894019226),(1650,100065961246871),(1651,1148544913002586302),(1652,13245271212161739063344),(1653,1121500773102297254),(1654,77379369995620580991402136),(1655,71637488735172821102379162),(1656,767599600001783245966729412630),(1657,1400653572999700522),(1658,5152356033651359663286203113078910),(1659,855786745484386458),(1660,1400689309208207422),(1662,8117553796212875288733),(1663,6003873048564537768810398576066585),(1664,1004402782663532693),(1665,139101912670389),(1666,4685981960310769664062),(1667,7859159753297432559769),(1668,9187437918794227794073),(1670,77380661272200542113988760),(1671,623979815249778180857485541525),(1672,136903627645109),(1673,1004406083547381919),(1674,1153061708111552687),(1675,1121528812863496361),(1676,1121528811856863416),(1677,990912328840634522),(1678,140754200355017),(1679,1134999473396523113),(1680,140754200436937),(1681,1121528812863398057),(1682,1135035763588440154),(1683,8707854107422429356228),(1684,140204444229785),(1685,130305551278274),(1686,995399983804268701),(1687,529896372116492793978941063253),(1689,11474739607242592477294),(1690,76773873942030054512214079),(1691,66499000698574775524999317),(1692,140204713033950),(1694,1616823056242884630),(1695,9334921795542864658580),(1696,140204713017564),(1698,1720444884228071486),(1699,1049465720864825522),(1701,6936791021115222990996),(1704,75262569062031781549850772),(1705,633902378027445689815859151030),(1706,1148547113099509926),(1707,139104396083413),(1708,628945780359091657592909742250),(1709,8117535783462223683705),(1711,16912957498),(1712,1080969476370210990),(1713,119860593516741),(1714,6288116494234704843226664334442552),(1715,767592345487454656394670039081),(1716,1720444884026613847),(1717,864779649611399319),(1719,8043739782374401204373),(1723,14630469717),(1724,1153060608600146101),(1726,145655974592827369775372087065332959723524),(1727,15906611389),(1728,1121517267924459716),(1729,33249297426092078395891737),(1730,136901614280841),(1731,1121523315305259177),(1732,34156139382774984788598825),(1733,8744675526429528965284),(1734,112162871140533),(1735,138550679740470),(1736,1062978718233223331),(1737,14130498728526183071792),(1739,1139515171880214698),(1740,1121515067961319577),(1742,130307363242181),(1743,131405465313438),(1745,124808261599429),(1746,9187302806956109193367),(1747,16644472952),(1748,8670969634170376511647),(1750,11806767423241975169072),(1751,140204712829116),(1752,1035952722691031239),(1753,64079857656643871470452887),(1754,8117540287059636199510),(1756,837759151493054619),(1757,103367843513966311968006217),(1758,77379443782596875829624984),(1761,94569275646117),(1763,138553095659610),(1764,9187564043225441697945),(1766,633900563716347531290364534930),(1767,878300893853974677),(1768,855785096552456355),(1769,7859159751647963676825),(1770,8781713157805590405283),(1771,12080619620),(1772,1139540462862295221),(1773,11476992165),(1774,70729171052474814881349786),(1775,11437553318590417379366),(1776,7859128224800700661913),(1777,96718677764131257345040425),(1778,878304192523108507),(1779,569516497928940579173858312344),(1780,810737553594581141),(1781,968374537346662553),(1782,1148520721666203814),(1783,9150409311109021220904),(1789,574474002033287802400930152614),(1792,8855513644349823500479),(1793,67103500528892385185800352),(1796,1153061708111470767),(1797,9335137999113787449525),(1798,855784546662473897),(1799,108207716049329909171789894),(1801,1153061707239186583),(1804,12483723322),(1806,1121518367436062918),(1807,7342868654175400082033182226890859),(1809,30226023524740091458338844),(1811,9408767325230800994356),(1812,1153061708514443471),(1813,1474681),(1814,16912908340),(1816,999917329072120009),(1818,1148544913472209071),(1819,963877533245440151),(1822,119860459299015),(1824,9187451432341821792308),(1829,14093884489946221781047),(1832,138552693194853),(1833,14832804012),(1834,8117526774615245340820),(1835,9335020892327054221465),(1836,819742003801809045),(1837,549710667369887725729822736533),(1838,138553900974181),(1839,9335124487216131555484),(1842,9298154414233064259756),(1843,9298154414233064259749),(1844,136905372655817),(1847,1067477920552427668),(1848,633902376736029476273035395222),(1851,13872496536164938293273),(1853,64383085249239957565005972),(1855,115461787854213491823665214),(1856,1474685),(1858,140204444573927),(1859,8892380104301737607328),(1862,139101912670395),(1866,117112149319766),(1867,1153061707843092655),(1868,9335002860335821774996),(1869,74962256302718214341173416),(1870,140204713017557),(1871,14362320982),(1872,14295916630),(1874,16913186902),(1875,6936804533563976655011),(1876,1153060609002741941),(1878,1139547610694721729),(1879,1148554808472903861),(1880,1053946229137195179),(1881,1153060608667197621),(1882,1148554810352115913),(1884,1121513418693992617),(1885,140204712845502),(1886,1121518367436087494),(1888,628949711139100004544542638142),(1890,130305349746844),(1891,112163139592373),(1892,918840439138066596),(1893,8523224525002509721750),(1894,842274297536159913),(1895,67103316047930951925514398),(1897,1148549312122437783),(1898,9408668240540568248486),(1899,959382180894810260),(1901,9335070431924901658807),(1902,594281343638898662748470952072),(1903,1040432131384615062),(1905,864795043109781656),(1906,1040435979809628329),(1907,927847638929694901),(1909,810731500172943415),(1910,139652204839013),(1911,1040456322922242199),(1912,1040449724778561682),(1913,17046683769),(1914,140204713033935),(1915,1157547714076623044),(1917,15532703502797858340889),(1918,15436062822),(1919,1148557009375371445),(1920,6936804533563641110676),(1921,628949711139100004545482522748),(1925,16980517045),(1926,1153040265621577888),(1927,2064505),(1928,842270998262964375),(1929,1144046262451822692),(1931,932350688801276086),(1933,6973698017312745242760),(1934,2064632),(1935,886437612311621326649788203072),(1936,16644522042),(1937,67405768890801585246396594),(1939,124259512524978),(1940,124258908332213),(1941,58035376141532163795591326),(1942,14228103268),(1944,102265185853589),(1946,139650057355365),(1947,127007687327907),(1949,17047683198),(1950,1144042963648503908),(1951,111225344864161881983033385),(1952,2064564),(1954,8855491107653075984456),(1957,579425458704555281634485403748),(1958,77380144848943670346997936),(1960,64382827035356422594650261),(1962,8892402629447102455981),(1963,8523323606392395554974),(1968,138554573144173),(1969,139654889193573),(1970,9372081028500267327591),(1971,16913317990),(1972,41210936227062727977212859578256916574),(1974,9187347846801680384164),(1976,9298212981914779746415),(1980,113811936993429),(1982,70729097265500169176367258),(1983,1121528812863496375),(1984,828762948898160788),(1985,579423041886100376784526074018),(1986,824258248618221716),(1990,824258248953856148),(1991,4685954937063872184382),(1993,2031796),(1998,113262516879511),(2000,767598994579597709721581092926),(2002,8707921672961711890605),(2003,8707723493685574607012),(2004,8117553799512148492474),(2005,9187347846801680384148),(2006,7527140881267734954138),(2011,1058466873409683663),(2012,8633941019887630368831),(2014,1153061707239088287),(2015,846777347407683748),(2017,1080992565509857332),(2018,122608030015637),(2019,127007687352483),(2020,8117553796212875280533),(2021,581897108391433735659549286578),(2023,12214837302),(2024,6936804533563976687785),(2026,9372081028500267327595),(2027,8707921672961711882405),(2029,136351656484918),(2031,1139540463063892185),(2033,13356212887031785545829),(2034,13208364209366677250121),(2038,990909030104211609),(2040,16913399920),(2044,116560715620410),(2045,14228602938),(2046,12483272762),(2047,9187424405246566531220),(2050,623994323835375601401323315324),(2051,8523251547150365376687),(2053,1153058409375260853),(2056,139104932954332),(2059,136355146186853),(2060,13134824933800324931652),(2062,1053947874310463552),(2063,8707921672961711906989),(2077,14094393464882962882654),(2079,878301993499820183),(2080,31132533394999174846930985),(2083,131953475846245),(2084,927846539149631651),(2085,855786745887121574),(2086,9298122893429356421191),(2087,999919528095088794),(2088,945862965659049147835735859294),(2091,75263823593768775262331042),(2092,990910129817403588),(2093,108205576227017358930927716),(2094,105563922063512),(2097,8781708649257691111597),(2098,196819561537543),(2099,1441187619047669777),(2100,1139540462862434485),(2101,1080995317913796767),(2102,9150512907099087233144),(2104,1153060607593382069),(2105,846777347407716521),(2106,767593554413274295213503217719),(2107,75264303276668684913254568),(2110,102266661806138),(2111,1148554810351927471),(2114,58639691468378040452792471),(2116,136903896244420),(2117,1121526065225490645),(2118,76171514195262914430722261),(2121,9445854489604351402137),(2127,279807698323495990642088534057),(2128,28413003779749664155688985),(2136,628946084140262217374934302820),(2137,767598993767958985977455673447),(2138,1148554810351853737),(2139,8670960626971926872218),(2140,128452537793670347789705257),(2144,9298226471827102138524),(2150,111225344864161332093001769),(2153,10201571352),(2156,1121523864993865881),(2157,12080619572),(2158,8633886943155789275188),(2159,16913006656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2223197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f462d82a90815 0x2fc429d84cf0e8a 0x109413286570c96 0x1e4c02f82271902) (w 0x1e4c1138b4303b6 0x2c0400e405f80be 0x33443a2405f80be 0x35f20edc05f0a96)) (q (w 0xb044c9422788ba 0x133c00e42319dd6 0x194c2878aa284cb 0x10a45b442a9879a) (w 0x1b7400a42c196ba 0x171c71443cb8db6 0x12340d1816a87ab 0xf6e0a4848c8347))) (q (q (w 0x12ac65d41a38346 0x30744ce43f58cb6 0x102e4d089931346 0x22ea223cbf71485) (w 0x17bc264870b0b3a 0x14846e681471d0e 0x150426784d709b6 0x123602f87a315f6)) (q (w 0x322c261c3650ff9 0x18044c989711352 0x135e35c8b288993 0xfca0e3c245038d) (w 0xe3400a44db90ce 0x13763bd8b4912e6 0x154c746856d1239 0x229405a89470eb6)))) (q (q (q (w 0x14363ca84df8006 0x14362868795179d 0x4e4115829106a5 0x144e17c8a688a1f) (w 0x145e0288be320d1 0x14862fa85f700c5 0x1f5a286c50d0039 0x8940cb452785da)) (q (w 0x321402088cf15fe 0x89632982ed1712 0x1f5a0e1c1c3168d 0x3d02294c5530602) (w 0xd944d4453d9b0e 0xb444d645579326 0x8c61188959131e 0xefe57f83bf1dc9))) (q (q (w 0x148638b8bb70a41 0x158e2cf84091d79 0x16ac86c8ad91945 0x1d1a2b2c57d0a96) (w 0x14345e3801d0a96 0x2fec2b18b5a8adb 0x1a9c845856c8ac7 0x3cf22b6c01d0a1a)) (q (w 0x2aca2c9cf710e4a 0x14645f245958cb2 0x9dc0f445199de2 0x55c6308a9f04ea) (w 0x151c535842918ca 0x146647a851883d3 0x55c0f4871718c1 0x319453584290a32))))) (q (q (q (q (w 0xf320f4c2ef0a8e 0x32c0f487191126 0x17845cc41e985de 0xbec2a385198fd2) (w 0x16762a987448b2f 0x28d455682fb208d 0x168c3ca8ff08b47 0x1d6c2cd8c6e8b47)) (q (w 0x2a0c5cb87568b53 0x367a1a0c5a90682 0x1dec3bc85bb0b72 0x16be6f683890f16) (w 0x2dea2d8c0ad1f09 0x10c61f84cf0b2e 0x16fe2e180548b2f 0x1c5c15a817b00fd))) (q (q (w 0xd2403287588b93 0x17cc44d825c80cb 0x29c10f884284bb 0x87e09d8b970b0e) (w 0x9ea29fc53f1895 0x3744031427984f2 0x2e14223427b91ea 0x4282223ca432166)) (q (w 0xd944f045cb8a5a 0x18a2e6c5a11366 0x49a2efc8f91242 0x1e2c3bd87790dba) (w 0xe341c58bf48c23 0x26b2309c78b0c22 0x24244ad89770592 0x38241c88bf48c2b)))) (q (q (q (w 0xa9615289ee8723 0x2230cc78d159d 0x1ddc3bd86db0706 0x2230dc78d1a2a) (w 0x2742004cc171f7a 0x26e44c189e71016 0x18d634a8a588c3f 0xf4a327c5a312d1)) (q (w 0x2e9a095c1350256 0x25b451181358a5a 0x29645218a2f1406 0xfd469c467794a2) (w 0xb5c0e6468b8f0a 0x28fc3db89e6839b 0x1a364c1896513f6 0x342069c00f01a5))) (q (q (w 0x3c09140d1801e 0x3e007811c8d1f 0x472091c0110245 0x20403140118022) (w 0x24e04980628103 0x18a08ec27700c5 0x135403140898112 0x236046806284ef)) (q (w 0x18a08cc11900c5 0x33403140a38146 0x44e0898062819b 0x18a087c10f00c5) (w 0x9d408e4063814e 0x4762698276814f 0x415a13bc2730765 0xc01943b3879a)))))) (q (q (q (q (q (w 0xf3e26c83ce8067 0x3342137c26f0a25 0x3a47c144d580be 0x44e089856a8a27) (w 0x972246c48d1c39 0x9c4842425d8daa 0x29e0538fca8ad7 0x31a231bc6370d19)) (q (w 0x47438d468d853a 0x183e30781bf0d2b 0x2eaa356c7810ef1 0x2eaa35ec4090b3e) (w 0x129e26684a70b66 0x36c206dc79101b5 0x17dc5c744cd8c1a 0x18e44de46c18bea))) (q (q (w 0x49c3bd4639936e 0x1e141c88e090d8f 0x1bd432284bc8d93 0x176c75e46458de2) (w 0x194421084531222 0x2c7c01f8c7b1716 0x3bd455e44218a8a 0x2bd400180f30442)) (q (w 0x8860ed8ff881e7 0x80c11c81db1ff5 0x3c840fa878500be 0x1e14694822088a7) (w 0x8862298f21139e 0x2aba229c2cf0985 0x2e041f445458602 0x2fa45e48c091116)))) (q (q (q (w 0x3ff44ec84350f2a 0x27542a289db0d72 0x95a1f4c9d101d6 0x154c3a3454580be) (w 0x1b2e3c582ea8bb7 0x152c4e78cd320f9 0x10d41f489aa8db3 0x1e540ed43e993a2)) (q (w 0x3fec36c83e90db7 0x27644e889d50d72 0x29a1f4c9db1ffa 0x15141f440a7922a) (w 0x2f6c6bc43e9939e 0x8e483e45458b52 0x76a36cc3e9139e 0x1b6412b86e98f16))) (q (q (w 0x95e1f48ffb139e 0x18421f4c6b908a5 0x15643e643918722 0x1b66138871a88a7) (w 0x129a385c5531b9d 0xf0467687118916 0x152c66984cf1b02 0x1d6659180628e73)) (q (w 0x34a3b6c7951abd 0xac455c878d82a6 0x13d408e860f0f23 0x2334173826b1b02) (w 0x1d4c0c78e648f27 0x183c14a8f81078a 0x1ed6135811d09d6 0x321438d85f500c5))))) (q (q (q (q (w 0x1ed427c87b784d6 0xb9c4668b3d0f26 0x6fc3c8479384ae 0x38da3c8c2e704d6) (w 0x9ac1588ab902a6 0x152c3c947cb85ce 0x13f43da84f88f27 0x154c62980ad119a)) (q (w 0x1e4e17382570f26 0x1541e4879506b1 0x10c11585c31732 0x154c62985b11a12) (w 0xb9c45f826b0a52 0x1e445fe84008f6b 0x22fc6c381930026 0x3e0413582950456))) (q (q (w 0xefc45847d785ce 0x194c4648ee515fe 0x1f5c29d879111ae 0x9ac14a8f810456) (w 0x1ed402087931906 0xefe12b82e7117e 0x1e4c1df84ed0f6d 0x1db43a243bf84ae)) (q (w 0x30744e7476d8a96 0x35e44ed830913a6 0xefc2c886e90f2a 0xbd44e282f912ea) (w 0x95c64189d50eda 0xd5c2cb476d9abe 0xefc3b685290f27 0x2be212bce1904ae)))) (q (q (q (w 0x152c55a43bf8a96 0x95e12b801c8edb 0x8923ebc5590c2d 0x1e5468e42258eaa) (w 0x16941b487668eab 0x1fce2a684fc8fcb 0xa6222ac79908a9 0x53400847f9831e)) (q (w 0x534007408f811e 0x1a444b1408f811e 0x674164814d92ce 0x262c164896c8ffb) (w 0x1f3c51147fd8ffa 0x9ac6e18db30a76 0x189415d8c831486 0x195c5018b3d0a4a))) (q (q (w 0xb5c4f787a12016 0x2dc675819b1ec2 0x13416989a71616 0x31044c5896d05ba) (w 0xd1412f480b8ffa 0xb4c4d382bb1016 0x3d8416e804d0f42 0x25b44c582d713de)) (q (w 0x1fc66c858c84bf 0x9ac0298ec9031e 0x144438d43459906 0x370c0ba8ab901a6) (w 0x125a288c26b0326 0x12fc27784f11e9a 0xebc7648de70762 0xebe1a2851116b2))))))) (q (q (q (q (q (q (w 0x2cf412f8ee706fa 0x1341358c830f42 0xb5c16e89a713de 0x1a1c4c5896d05a6) (w 0x1ff462082bb1ec2 0x3dfc13583ae84bf 0xdf400a87a118aa 0x43744ce437b86f6)) (q (w 0x14ec3e78a1886fb 0x14943128dc31bce 0x2dc675819b1efe 0xdf4343837b1616) (w 0x27e415d8c551462 0x31043d08ad10cae 0x1347b082d30ffa 0x97c0ce814d05ba))) (q (q (w 0x28743e789fc875f 0x379c348853b147a 0x2dc1a28dc3075e 0xdec6758b0b0336) (w 0x315431286570a4a 0x1a1c3d08ad11efe 0xb7402682bb1ec2 0x5340ce82d306fa)) (q (w 0x40743fe8c4104be 0x97c0ce814d05ae 0xb763cf8c5284bf 0xb0c0268c411e5a) (w 0x67439289e505b2 0x39421a2c25f1ec2 0xb0c0268c4105ba 0x28e44c589ef05b2)))) (q (q (q (w 0xd1612f8f61068a 0x3c743d08c531ca1 0x3d8412f83451472 0xebe2cb801c86f7) (w 0x3104165804d0ab6 0xd1412f8f6106f6 0x27e21bdcf411316 0x282a1d8c9fd0d22)) (q (w 0xdea25fca0f0d22 0x1e84628437b9d02 0x97c7b0855b075e 0x286212fc37b068a) (w 0x3c721a2ca1d0d22 0x1cbc1be425f84be 0xefc25f89011906 0x30ac16e8f4a86f7))) (q (q (w 0x1e243d086250cb2 0x37243a5859d0bb6 0x1d2c026801d1202 0xb7417d8e8085bb) (w 0xb76398874b009a 0x3294277c58f00c1 0x16d424688fd162e 0xd41d8886b1432)) (q (w 0x5345188eaf1d6a 0x1d2c66c8c4105ba 0x24042a58d17033a 0x317c05b8d3c891b) (w 0x39a447e862518b6 0x14460d3854b18ce 0x3ec0d684b50e19 0x21ac1d886570996))))) (q (q (q (q (w 0x28cc3438511068a 0x31040a68a310f42 0xfc0ce825f19b2 0xb74480854b1a2e) (w 0x3ee3a5848d1856 0xd1468c886b0761 0x67407d8d1105ea 0x33642a58c411a2e)) (q (w 0x53451889010e96 0xdea07dc01d05ba 0x3ee48080fb0c96 0x28f20d6c05f1e81) (w 0xdf212fca310d22 0x134641837b8e52 0x12363a589010e3a 0x33415785f50c45))) (q (q (w 0x123412f42af96d2 0x3ee39280fa84bf 0x13225acbbb11f9 0x3ee3a5871d01f6) (w 0x2cf2265c79f1201 0x2404288c79f046e 0x28ca1bec72906fa 0xf44577455b8e4a)) (q (w 0x42d474043d181f6 0x1f6c44583d11856 0x2404075814d17ba 0xdf4620825f0822) (w 0x1c9416e40eb8e96 0x674435814d05bb 0xdf4620825f01d6 0x1743a040eb8e96)))) (q (q (q (w 0x1a1c26590890a96 0x3ac692848d0662 0x422c57040eb8e96 0x123448086870662) (w 0x2cf20a6c0eb068a 0xdec480837d8f3e 0xf4629d801c86f7 0xdee1bd80eb068a)) (q (w 0x1e2420283d50011 0x200435e88408013 0x191c5ba832f2082 0x3d2c615800904ae) (w 0x240434889071282 0x3ec80e825f10fe 0x53469280eb068a 0x6743a5837b1882))) (q (q (w 0x742468433085e 0x340470e40fb8ab6 0x1846c08b1718b6 0x3ec267848d0af6) (w 0xd141bd82dd003a 0x2404691843301d6 0x3a04075834507a2 0x3ee1728d0681d7)) (q (w 0x3ae3a580eb1e39 0x38c20a6c5b718e1 0x153c596419d8b66 0x13448080eb0762) (w 0x12fc3cf874b0e3a 0x1c7402689010e4e 0x152c3a4425f8e96 0x1c042f742dd8f3e)))))) (q (q (q (q (q (w 0x40fc1cb81470f1e 0x16d46a98ebd085a 0x1db43cf800915d2 0x51e2a58bd51d6a) (w 0x1f843a6855f0619 0x216c5d488891102 0x279412b8c75065e 0x2b6446690b0868b)) (q (w 0x35a21bdc99d15c2 0xec65b98397910a 0x412400a8f1117c9 0x4746c882091166) (w 0x17cc1398bc31186 0xf562a08b4087a3 0x12362aa865d0069 0x1e2c26e8343024d))) (q (q (w 0x12fe74b86c68687 0x10163c584050d8d 0x39c2265c78b097d 0x1b9a26ec2730ba6) (w 0x68c19c87550d42 0x17c11c81270eee 0x334c59e8a6108c2 0x1186433878b046e)) (q (w 0x2f142adc59f1a5d 0x334c230824904ce 0x219c3c58237167a 0x99e11c86e91416) (w 0x99c75d855b0ef5 0x334c37488671416 0x1e2c11b8b3d0472 0x416c53c8ce884cf)))) (q (q (q (w 0x41fc3588a31146a 0x189466987790996 0x97c3a282f9006a 0x49c1338a390c22) (w 0x1dec3c58237167a 0x51c00e455b8f16 0x28c44fc886b1432 0x258c6698ab51a42)) (q (w 0x260459e89b70472 0x1e2c11b874505f2 0x68c2da8a18828f 0x28c44008d1d166e) (w 0xcbc6f18895102a 0x8e44b182571e2e 0xbe44c08b3d136e 0x28d42ad878b0e8a))) (q (q (w 0x8dc66989e5028e 0x36222adc2671472 0x184c5188a3304be 0x51c51a855b0686) (w 0xbe44c082671472 0x2cf43a289e5136e 0x51e11b878b19a6 0x3bc3fa42679d02)) (q (w 0x5e42adce8d09fa 0x301437482370e8a 0x13f22c6c5910f16 0x2ac17585f10886) (w 0x80c1a98e8502ce 0x30142c889190b1a 0x28e401a801d0dd2 0x51c11b878b04ce))))) (q (q (q (q (w 0x1372133c147035a 0x16ec09385b90486 0x299c3bc8b1505de 0x13763c583890b5e) (w 0x3d022cec6ad1e81 0xe040938147178a 0xee45df45af84ce 0xe0c00a85af0cb6)) (q (w 0x99c11b878b0702 0x28c406082628707 0x260458a84cb1432 0xaec17e8963136e) (w 0x1d1469486190c4a 0x99c11b878b006a 0xe0c2ce86b10706 0x98e3968147828e))) (q (q (w 0x80a133c72d1c59 0x3d0477a85911c4e 0x98c55a872b132e 0x3a140a382370f16) (w 0x521a1c59d0686 0xe0e77a821718da 0x49a1dcc7251495 0x49a2cec77718da)) (q (w 0xe2e3bc87770716 0x16be3c583831e81 0x17c422184fd0039 0x29ec6bf81670272) (w 0xc0c01a8af501e6 0x85c77a80150702 0x12342d78f410d5a 0x3ce3c582370e8a)))) (q (q (q (w 0x3cc2e9c1f50405 0x3bd410b80150702 0xe2c32b8f410d5a 0x3ce3c58237006a) (w 0x85e3be8f170345 0x167c2da85cb1331 0x8dc1758957042e 0xd0c3c5838b04ae)) (q (w 0x3cc4ca85af131e 0xbae13181ad1326 0xbac17e81ad0cc5 0x8dc3a280350686) (w 0x10fa079c0f30f16 0x720d6c78b0716 0x2a0452582eb8dd2 0xd0e6b388031522))) (q (q (w 0xe061a182eb1315 0x1d1417c81651315 0x4720b2c78b046e 0x13d4142871502fe) (w 0xa162e7844309fa 0x1a1414c85fb00c5 0x113c48a8d6304e2 0x37c1d28327050a)) (q (w 0x3040c08a150a0a 0x9540e68b79004a 0x67c4f78a2312da 0x1f0c40a86070812) (w 0x20144008b091522 0x5940d38d671006 0x167c6c280030702 0x9040e38f1706be)))))))) (q (q (q (q (q (q (q (w 0xaec3928777024e 0xbe43288239035a 0x2cf401a86250e8a 0x1e2c1c5823719a6) (w 0x941758a50804b 0x1e2c11c8d210e4a 0x941758a42804b 0x194411c81470e4a)) (q (w 0x9611b80f3006a 0x1c9401282eb1381 0x3cc59e8239028e 0xd0a012c78b046e) (w 0x262c52889c106c2 0x184435689ef1486 0x19440d68725004a 0xe2c12b81471a42))) (q (q (w 0xd459e823919a6 0x8dc3a282f90576 0x2f7a012c0f30f16 0x198c02f81658e4a) (w 0x17c72e419f8c02 0x1c940a341ad8cc6 0x280c2e5896c839b 0x320c10b859f05d6)) (q (w 0x1d1417c819f035a 0x946698147006a 0xe2c12b8237167a 0x3cc11c81cd0f16) (w 0x941758a22804b 0x960798239039a 0x7439286e913dd 0x8e46698147004a)))) (q (q (q (w 0xbaa012c0f3046e 0x2cf46c780f30472 0x943c5823701e6 0x963c58abb028e) (w 0x9945738e131c39 0x3e72079c78b0b6a 0xd545ba419f8492 0x27bc4e08a431316)) (q (w 0x1dea0e6c725035b 0x2cf478b42178f16 0x732132ce011e82 0x51c12b82650722) (w 0x348401282170d62 0xd4312848d189a 0x99a0e6c78b046e 0xe342608dbd08a6))) (q (q (w 0x1ac40a381cd0832 0x31346908217004a 0x73611b848d0f16 0x9960e6858d0039) (w 0x41ac78b8c510d15 0x99e11b878b1c02 0xe4c18181f502c5 0x118413282670722)) (q (w 0x3484626848d039a 0x92411b878b0e8a 0x38020b1c025042e 0x31343bd83bb0982) (w 0x58c30d87451a42 0x58e01282370f16 0x73611b8cd31e81 0x33b210bcd2905d6))))) (q (q (q (q (w 0xa2c19e8e53050a 0x8e4136831d0676 0x1e2c11b8745006a 0x91c3ba858d1c5a) (w 0x940b181270486 0x427a132c263042e 0x267c4d189711f86 0x1ac40a3898f1326)) (q (w 0x123410b86dd0da6 0x49c37084dd04c6 0xbc2131c02502c6 0x4426285f10862) (w 0xc946c6833d1dc6 0x8e46c2826d063a 0x3cc001826504c6 0x1b843ba85b90b76))) (q (q (w 0x940b181270486 0x1e2c11b8745042e 0x1c9417581ac84c7 0x1ac40a38239167a) (w 0x940b181270dc2 0xd4312848d042e 0x98c12b878b046e 0x6b42e98f40835b)) (q (w 0x1b74369821704c6 0x943c58163024e 0x1b2c1758f4082c7 0x58c01281270da6) (w 0x68c03583f4835b 0x94365866305fa 0x8dc3a2803502c6 0x176400a42178f16)))) (q (q (q (w 0x92410b86d10e02 0x1e2c01a81ad0ef6 0xf6a0d6c025046e 0x132c093801500d6) (w 0x6b436786e10dbe 0x58c01282370f16 0x5242028164835b 0x1c0409380150bde)) (q (w 0x198c02f86d30da2 0x58c0798025028e 0xbe401a8b3d19a6 0x6b43c582370e8a) (w 0x320c0d1877a806b 0x58c11b8cd30dbe 0x1b8409381ad0472 0x963c58025006a))) (q (q (w 0x267c4c782bd0991 0x4e419040359326 0x17c43888d8081e7 0x1504660859101de) (w 0x1e543a2801d0f2a 0x3af2077c5411e82 0x32442e8858f194a 0x2ac400e84cf0fd2)) (q (w 0x3be2a080ef0f9a 0x334c5558d6b1145 0x51e2a084cf0782 0x51c2d984cd0e35) (w 0xf742c7848b04e2 0x51e26780ef194a 0x133c0b1c4270db1 0xb146998c5882cb)))))) (q (q (q (q (q (w 0x2ebc1bc8a4721be 0x6c03e86808347 0x7240f081a30dd6 0x30ec0c8801304ae) (w 0x5943318837085a 0x396c0358069099a 0x9439d8cd30082 0x2aac05b8e530f2a)) (q (w 0x38f42a084cf0782 0x3b3a00dd0890b1e 0x3f4478d81b50362 0x1edc331407d84d6) (w 0x394c00d814d00fa 0x51c77b84f909ea 0x133c07780410e76 0x3cdc031401b8a82))) (q (q (w 0x163c20084f900fb 0x15041e78271099e 0x51c03e8cbe828f 0x6c26783cf04e2) (w 0x2c5c65f407d8a82 0x214c30f41479b02 0x11dc7f8832f0d1a 0xc2467a844721be)) (q (w 0x3c0a0b2cbaf04ae 0x334c13f837b0e4a 0x1504466879515b2 0x363404541a3804a) (w 0x51c2c781650346 0x1d1c56c82bb00fa 0x94204801b119a 0x1e542a08cd301de)))) (q (q (q (w 0x1541fd80cc8037 0x8f40f08191031a 0x188a03ec1b51c1a 0x70480386c1033e) (w 0x9ac466807d0cc6 0x5465f8e5905ce 0x16cc2db85d11dee 0x10400d8e1d0a3e)) (q (w 0x150426783c101de 0x40fc20084f88037 0x387428f85b71cb2 0x58a03ec4cf0a82) (w 0x198c03e808b8c1a 0x1ce459e82f90b1e 0x150400d8c670e8a 0x3d0200dc4cf01de))) (q (q (w 0x133c27a81478b22 0x3d020b1c5410036 0x122c67683c30ebe 0x329469580511e1a) (w 0x3bc0b183dd07fe 0x15043a28c670036 0x133c2a08ccc82c7 0x129a0b1cc6702c6)) (q (w 0x32fc09985f11e1a 0x51c07785411b02 0x38742db801b07aa 0x13ba0b2c4cf02c6) (w 0x16dc0b2807d1cb2 0x15040b18e1d0a3e 0x3d020b1c4cf01de 0x6c0b181658f2a))))) (q (q (q (q (w 0xd63b0803482c7 0x742a581650e89 0x67e13588ac82cb 0x2b8c79b85750111) (w 0x20ec268857d2112 0x2d20d1c26d016a 0x214422240b59e4e 0x70638c84f4835b)) (q (w 0x5210bc117151d 0x19942b98577095e 0x16dc81f4217842e 0x150426c8e1d0a3e) (w 0x2e3ca800a8473 0x346c00a88210e11 0xfbc08c82770aee 0x98e2688bc3193e))) (q (q (w 0x98a132cf651485 0x3ffa131c273169a 0x422c3a342678f6e 0x3d8c78942858a96) (w 0xbae5268a44857b 0x3c4a178c1691315 0x3c4a1a1c0250772 0xd0c7ea80250e4a)) (q (w 0x152c6694343804a 0xe062968ce086f7 0x1cb4644859709a9 0x1944329854b0e8a) (w 0x1e5452982eb1e26 0xbae7898eed0686 0x1e542a58b3d1e69 0xd0c78982eb1dda)))) (q (q (q (w 0x1ad451442eb804a 0x1cb4644438d9456 0x30142ad81da8723 0x1e543a2859102f2) (w 0xdac4dd41798a96 0xbec59e880112ce 0x1cb46548c891116 0xaec2d0817904ae)) (q (w 0x152c0b18745143a 0x1d8478986510f2a 0x741a1850d071a 0x32221c9c2eb148e) (w 0x106c4de872d167a 0x287c12b85a10a5a 0x1e542a5816302f2 0xe4c35a864f130e))) (q (q (w 0x3d143b08f130ca6 0xbac1c68a470ca2 0xe4e00e83430a1a 0x95c2d0852d0835) (w 0x58c0bc89bd143e 0x31dc329898719b2 0x14341c6801d0726 0x291c3288f450686)) (q (w 0x25741c843b985d6 0x743b08f130a76 0xd0c175839318ee 0x313c0bc82a68723) (w 0x14b466c8a1d0f2e 0x1ad41c88a1d0b42 0x19447a286530772 0xe4c63b850d071a))))))) (q (q (q (q (q (q (w 0xbac523801d0686 0xa9c1ad864e854f 0xe4c63b8797189e 0xd0c1758761003a) (w 0xd0e397870485d7 0xbac1adcc970039 0x292c3928c788723 0x18a1c8c6b50722)) (q (w 0x2d41c9c5f50bee 0xee61c881de816b 0xd0e3b083431911 0x29441a187952015) (w 0x325c17583910772 0xe441dc8a5105d6 0xbac29286168687 0xeee1c883b914a2))) (q (q (w 0xee452882eb16a1 0x2c0c67843db8722 0x27464443ef96d6 0xec4ea83e510ce) (w 0xfbc15d898718b2 0x1d543ca8f450e86 0x20f44038a4705d6 0xd0c4de80c10a0a)) (q (w 0xe342d087610c9e 0x287c1dc8a510a1a 0xd0e1dd839107b6 0x29441a18c970e09) (w 0xd0e17583910772 0x17dc2fa80630f05 0xbbc2ed438d8e2e 0xee617383b68723)))) (q (q (q (w 0x29621ddc2e71d01 0xd0c01282eb06b6 0xbac3a582bc85d7 0x1ea215ec0250686) (w 0x285a05dc0bf0176 0x152c3e684250db6 0x3cd43ca8425142e 0x3482175c3791476)) (q (w 0xe1400a43438f3e 0xcc21bcc31d070e 0x91430e43db928e 0x91618e8d5908a2) (w 0x11ca1cbc3970ded 0xf9633f86830962 0x177c10487c707a5 0x18c14c43ef84da))) (q (q (w 0xef613685fb077a 0x5fa1fac14f001d 0x177c10486a9038e 0x71e1368921077a) (w 0xef629d8bbd0969 0x2ffa073c0e718b5 0x13dc27a80ab14f6 0x220c13840ab89a6)) (q (w 0x133c0e143ff84d6 0x9e438d41c38ca2 0x10662e689b4880b 0x27ac4de8b37143d) (w 0x16846e3441b92d2 0x2b12212cea503a6 0x6960d286c506ce 0xd9e3b184190ec9))))) (q (q (q (q (w 0x4642bb874f042d 0x161c3ae442d81d2 0x4c2fd83e4887f 0x111e05184f88887) (w 0x4e408684710131 0x1002086c0e9027a 0x4f627b84f90a02 0x2e6c566815501a1)) (q (w 0x144c5f085768803 0x248403140e981d2 0x1236392894088c3 0x1a040f68b930615) (w 0x12d62388278894f 0x2c92264c7950e85 0x3cea265c0551ca6 0x1c7c4a544cd85d6))) (q (q (w 0x13761fc84f889b3 0x16c022871f1c45 0x11c024805700b2 0x1406392894e89df) (w 0x2bd2282c54b09f1 0x1cac49b45138f2a 0x156e39689288a83 0x16402d80451c46)) (q (w 0x15d6023804900ae 0x14022c6cb591259 0x13bc4a5857500ce 0x16402d80451c46) (w 0x16be023804900ae 0x16c02285011c45 0x11c024805700b2 0x16361b0858c8b67)))) (q (q (q (w 0xc9c1a483ad1265 0x24dc3958940875b 0x1a244a045b5815a 0x1d403b86f50b97) (w 0x15c3df86ed057a 0x16c0248059008a 0x17c2d945cd808e 0xd247b645cf9292)) (q (w 0x419c1d6858c8ba7 0x173416b88690f72 0x174c4a489311266 0x252c2d7805f10ce) (w 0xeb649185b309de 0xbec1d6458d8b6a 0x13bc4a5858d052e 0x16363968940875b))) (q (q (w 0x1d121d6c3ad0ae9 0x24dc3ca85b58a96 0xaec392872b129e 0x16402280571c46) (w 0x1736023805b0092 0x252415e86890de5 0x218c392894f00be 0x1d403b8c7f0fda)) (q (w 0x16402280570f7e 0x174e023805b0092 0x18f44a4805f0a01 0xeb40c085cd0ba6) (w 0x16402d80451c46 0x16bc023804900ae 0x16c0228e2309b2 0x11c024805700b2)))))) (q (q (q (q (q (w 0x24a4135892c875b 0xeba165c2d50596 0x252c15d81cb116a 0x1634494826b0596) (w 0xb2449142cb875a 0x24a4135892d0596 0x2165c3ad0b1a 0x394071809f0106)) (q (w 0x60c43187d90e56 0x388c34485d30de6 0x2bc459d86250a4a 0x1c4039889700ee) (w 0x15c3df88dd00ea 0x16c0248059008a 0xf5c13f82cb008e 0x1bb415e83ad04e2))) (q (q (w 0x109c11c40018b5e 0x218c4008b371276 0x9ac496892304e2 0x1c61d6826d1262) (w 0x189432483ff1269 0x24cc2e580710de6 0x1dc37682bd0002 0x16bc3df81cb00ea)) (q (w 0x12402c804500ae 0x248c1d6804700b6 0x13bc4a540018b9e 0x13d2000c00100e3) (w 0x1e54038408387f2 0x6000848d129e 0x13bc4a58357075d 0xeb40e5826b0002)))) (q (q (q (w 0x1ae41cb40018aea 0x156c60d8cea80e3 0x2d3c5c3819b125a 0x217c56988631702) (w 0x252435c86331986 0x2314246894f00be 0x16c02280490002 0x250402b8059008e)) (q (w 0x250426c802512a6 0x37840c88ed68003 0x63408e409f815a 0x27e04f80e39bc2) (w 0x111a072c71507cd 0x944a941838bee 0xb2e277894b0473 0x20044a18b511275))) (q (q (w 0x24b41b283ab102a 0xbf417689231266 0x1d403982bb0602 0x249c277894b0ca6) (w 0x194c26482cb0002 0x449384ef1296 0x150471140738b66 0x124022804711b2)) (q (w 0x252c02d805900ae 0x16cc000892709de 0x1d403b80708003 0x1140248073118a) (w 0x15c02c804700b6 0x2502000c0011276 0x1cc46280010c4e 0x11c02d80450092))))) (q (q (q (q (w 0x17c4a4805700b2 0x252c11c84ef1296 0x143449e400189de 0x16cc277894b0002) (w 0x38b408a84768003 0x11e60c8a22808b 0x28b2024ce3d11cd 0x114202bca2b00be)) (q (w 0x166034806b06f2 0x3b7c6fd86c10529 0x9ac0dc8ee505c6 0x1c638f890680b7) (w 0x1ce48d8725120d 0x1d6015802f0a15 0xb401786b90c11 0x6e6313890680ef))) (q (q (w 0xcc42a5879507b5 0x241a11cc60100e6 0x1c448b42cb8c52 0xbaa11cc23905ab) (w 0xcc62d082fd804a 0x245c19883a30a15 0xb4015802f00e2 0x1ca038c2391206)) (q (w 0x1dc198c91300be 0x168428588391522 0xbc11c89030056 0x8e6165891680ef) (w 0x1c203bc07100ee 0x1cbc47d42398472 0x2ccc75a88e90597 0x18b448988f711ca)))) (q (q (q (w 0x1c448386270c56 0xd5e11c8077123e 0xd5c3c481b91225 0x1c403b891f0472) (w 0x1c943ca891a80e3 0x6e616a8077920e 0xbb44748c9511c9 0x201c15188ed05ce)) (q (w 0xaec83288570fe2 0x746338af70c4a 0x1c447f802d0056 0x23ea038c2d50372) (w 0x7420dcc53b0e56 0x424a0c3c643030e 0xafc0c341d18ca6 0x23b447481d111ca))) (q (q (w 0xac0f4854716f6 0x23dc483802d0052 0x1c4485807718f6 0xb401582a2830f) (w 0xb4c64a87eb14fa 0x241c321818711c2 0x242c03b8c7b11ee 0x2bdc16541d180e2)) (q (w 0x23a40e888ed05d2 0x23940dc80771676 0x242c03b8b03120e 0x27407041b980e2) (w 0x23b411888fb0a62 0xaa411288e918ce 0xa401588c90ca6 0x1dc63d88f7005a))))))))) (q (q (q (q (q (q (q (q (w 0x61c47080711216 0x2cfc0b1409d8372 0x242c03b8c7b0a76 0x2adc48940e180e2) (w 0x10dc41487f116f2 0x38447d853107ee 0x274472864305ae 0x61c47081b911e6)) (q (w 0x241c03b8c7b11ee 0x242c0168029005e 0x18ec483407780e2 0x3863248b78813b) (w 0x23cc29382d111ca 0x30344768cd90a96 0x1c4485802d0052 0x20e45848331003a))) (q (q (w 0x1dc47f802b0a12 0xb5c0704187805e 0x152c4798d8711ca 0x242c016802906f6) (w 0x386198801d00e2 0x20e4584818711d2 0x23fc015802f0a12 0x274198418780ee)) (q (w 0x3841b78572813b 0x27421b88290fe2 0x15f4268883b07e2 0x167c2d089032112) (w 0xa401780d9030e 0x247c00e807711fe 0x2b1c481402f804a 0x1e540bc89470612)))) (q (q (q (w 0x1dc47f802b086a 0x238400e8cd50aa6 0x1cc012891f005e 0x1dc03a88fe8057) (w 0x10d4039402f8f76 0x6544748ddf11da 0x29f401785a11206 0x23cc012891f005a)) (q (w 0x14b4470801d19aa 0xbe03b88ff0056 0x60447485b111d9 0x2de40e782cf0586) (w 0x239412a802f0fd6 0x335404e852911e6 0xcc4015852d11c2 0x242c0168029003a))) (q (q (w 0xa603b88ff00e2 0x1c4485875500e5 0x192014c02911ee 0xa416a402b8f0e) (w 0x9cc19f80fa8053 0xbe19f8dae805b 0x1c642a880ad09b9 0x12bc256407184e2)) (q (w 0x2d7415840738d0a 0x394c6628e5480eb 0xad43c682b080ef 0x3860a7868e813b) (w 0x61e6c884870885 0x125a019c57d0065 0xcec7a041b987fa 0x7461fc8062839f))))) (q (q (q (q (w 0x41a40f4c8731961 0x40d442258b0e 0xa40008b108353 0x8e600087bc8463) (w 0x1eba154c0010f55 0x402542bf8002 0xa400083a08097 0x401487c48597)) (q (w 0xa400087c8859f 0xa40008a7085a3 0xb5601487a485a7 0x2102174c0290f59) (w 0x1f4a176c0010052 0xdb2198c0010052 0x42a1abc0290002 0x93a085c0290002))) (q (q (w 0xcaa127c0290002 0xa4113432b8002 0x405d42278002 0x1ecc2b440018052) (w 0x290c0238265209a 0x196417c82dc8053 0x26041f4899c8177 0x7aa16eca3113ca)) (q (w 0xb421b6c291051a 0x134410b42d185d2 0x4e419a835c842f 0x13ec68984671d1a) (w 0x13442c4820d1932 0x152106c01300d2 0x33dc2348403021a 0x2922086c117063e)))) (q (q (q (w 0x5f408941b7836e 0x1f9c0ab8117064a 0x5f6268827900d6 0x554791810d1931) (w 0x5f413c84d102ae 0xddc0e78058821b 0x413c2c38cf70402 0x9e40be810d161e)) (q (w 0x344a086c1170006 0x16241008fa5045e 0x36a423885f91932 0x1d720bec10d09a2) (w 0x3d41068e8d0d4a 0x2c3c07484671816 0x1d2c2c3850d1932 0x4c08b84d11e82))) (q (q (w 0x1c6a0e7c17d021a 0x55c2bc820d87da 0x5f40e7826d1bba 0x1a408b810d0026) (w 0x14bc50c410d89a2 0xaf40db411792c6 0x3a608c80e882fb 0x28620dbc57d0951)) (q (w 0xde407a41cf8a6e 0x1b9411281f904da 0x16b42eb80151f52 0x15dc2b8871d0e62) (w 0x1d4426885871932 0x38ac22c801d182a 0x7e42498ef683f3 0x11642c384d10ae2)))))) (q (q (q (q (q (w 0x1e6400e8e2b182a 0x289c00e8e2b182a 0x32a20fccf0f0e3e 0x279463a830d0fbe) (w 0x37641a48225939e 0x167c07f8e2b1476 0x10fc2b88577064e 0x3c400184d10b0e)) (q (w 0x116400e8f0f03f2 0x31f439b41f98e3e 0x17ec34142e9861a 0x258c071898086bb) (w 0xb6638c82db05b2 0x13ec1fe8cbf06e1 0x1c542fc86b100c6 0x1a0c34085f306ba))) (q (q (w 0xc2c0f682311466 0x157c5c087e10fc6 0x32a4112888b1112 0x230422c8d411476) (w 0xc9c8348dd9139e 0x743ae834913ca 0xdc60fc871f1c56 0x18fa1bbc3fd1969)) (q (w 0x13f21d0ca5f1dbe 0x1e1479d43a38aa2 0x1cc41b88c750757 0x1d741a487571bb2) (w 0x3cea1b8c71f1c56 0xeb600e81d31d3a 0x28ec08d8c7505d1 0x1cc400e8e9d1e16)))) (q (q (q (w 0xb6c38f89cf1c56 0xddc4b189f90a6a 0xdc42b083ad1ab6 0x41a4193834913ca) (w 0x1c7c398801d0eba 0x38ac6ec81f90aba 0xb3c06182d485d3 0xcc418781f103e6)) (q (w 0x4c0c940c38472 0xa646a58d2b045a 0x74056870709f6 0x7c40f980008663) (w 0xadc44488590cda 0x3c4c22f845d16de 0x29ec5a98a33146a 0x2b40578963022e))) (q (q (w 0x230471581f9003a 0x1d8438f8a190d0e 0x45c00082b686e3 0xeb650c88c112c6) (w 0x4a6094829b0449 0xb543e880a10109 0x4a411c82bf0186 0x7cc2af83ad01b2)) (q (w 0xc54336823103e2 0x22243f087e310b2 0x28d47898b6f1116 0x38ac391801d09c2) (w 0x286417486871182 0x19a43b0871f139e 0x7e422d845d08be 0x1912050ce2b1e16))))) (q (q (q (q (w 0x42416586bf049a 0xc3c10a830c8187 0x22343f088650186 0x20c41ab8aef1112) (w 0x20bc41587f70096 0x12e09281f908c6 0x309463a8bb3136d 0x18fa061c9cf0ece)) (q (w 0x3cac08e8e77031a 0xf044b1811714fe 0x17940b3816113ca 0x11fc07f813f0696) (w 0x28640fc8731003a 0x1a6451a875114f6 0x22243f1888b10e2 0x2845198d790186))) (q (q (w 0x38ac17489cf06e2 0xe40ea41258e3e 0x3dc1a5898114f2 0x45c05b818105ee) (w 0xa5429287350e66 0x9c4281850b0532 0x38ac00e83d707b2 0x1bba01cc71f1432)) (q (w 0x127424d85030e66 0x49401c804b0942 0x22343f687db10ca 0x1d4451a80c31116) (w 0x28cc6bc869914f6 0x230471583710142 0x273c50c82e90d0e 0x1c46a540398e3e)))) (q (q (q (w 0x1cc401c83aa8097 0x251474b8a308143 0x17b44fc8925024e 0x16746768d0d0a92) (w 0x45c53f8963003a 0x28d43988f3b1432 0x2b43f940c38e3e 0x124c24780c3024b)) (q (w 0x3aa4838807b1466 0xba400e80a10a8a 0x1cc401c8f3b1662 0x38aa01cc71f1c56) (w 0x4745e1407b9e16 0x31e45538a310be6 0x1d8400e86b11722 0x21c41d08e768143))) (q (q (w 0x1d8c15b888b016e 0x45c5d189b70142 0x2864715873112c6 0x1a12050c71f146a) (w 0x376c24986ab1ab2 0x8c38a84fd045a 0x27c19880fb0a9a 0x743b080a1015a)) (q (w 0x2794715833f04da 0x3cea03dc07b0e3e 0x116400e807b1b5e 0xcfc17481f90e62) (w 0x1d6c3ce80391c56 0xe67158039067e 0x15342478d0d0bd9 0x1e1419c8d0306a2))))))) (q (q (q (q (q (q (w 0x24647858b311b5e 0xe42cf81d31e76 0x157438f8731003a 0xe61748e2b03f2) (w 0x27e408d8efb1019 0x273c3238377061a 0xc9c3d8833f1a06 0x279416d87230e62)) (q (w 0x38ac00e8d5b12c6 0x124c82c407b8e3e 0x1d92050c01d099e 0x28ec53d836518f2) (w 0x2b4c65f8daf015e 0x27e408d8bad10da 0x356c4b182db0e62 0x30e38f8e2b003a))) (q (q (w 0x222c0d480b90109 0x28ec5da85a509ae 0x28cc671845f1b5e 0x2bc0908a7b00aa) (w 0x2df451880630136 0x14e45cd83f909ee 0x28d405080c3196a 0x133c17488c10aba)) (q (w 0xe46ad896305b6 0x127c2cf8e2b003a 0x1c7c4db81f90ac2 0xba403d8e2b1e16) (w 0x158438f89e50072 0x10e4695407b83f2 0x146c09983dd0bd2 0x73c65f84f5029a)))) (q (q (q (w 0x167c00e84cf09fe 0x26e6d7801c810b 0x30e04d80a11a05 0x356c174808500f5) (w 0x1c7c715801d0072 0x2166818dae80f7 0x622061c0c31c55 0x8b42fb8fbf14ba)) (q (w 0x29ec02a80631466 0x14dc77b83c107c6 0x1a1c38d9071197e 0x28ec135801d099e) (w 0x2846818a350186 0x380a061ce2b0e3e 0x53428d8d9d0266 0x30c65f853709ea))) (q (q (w 0x742678d5b0e36 0xba47058e2b04d6 0x1ec715801d0072 0xe470582e88187) (w 0xb42090ce2b003a 0x1174336823502de 0x29ec5198f1308be 0x2f405c85370782)) (q (w 0x222440088590542 0xd943fd8b271116 0x1a1c46081f91476 0x258c16d84cf05d2) (w 0x38ac00e80391ab6 0x48406189b700f6 0x340c6d7871f13ca 0x7401c82e90142))))) (q (q (q (q (w 0x742c881011c56 0x1ee29b88aa8073 0x28e2050c38f1639 0xe638e871f0072) (w 0x3fc205cc1b30881 0x361c68f80bd9906 0x18ec05e40c39e82 0x28e4061854f1406)) (q (w 0xe452a801d1e82 0x262c2a78d22817b 0x18ac3168ff11406 0x747a08a390c4e) (w 0xe452a80bd1486 0x27d43248a1e817b 0x4062088ba08187 0x39205cc0b90239))) (q (q (w 0x39608e84cf037e 0x74312854b1199 0x10bc6418a6c8243 0x3c740908f40824f) (w 0x1d1c2a781268243 0x72093c625003a 0xd0c21741298eda 0x74a094cf1d0252)) (q (w 0x231c12b859f0346 0x200440a888b1bc6 0x3d0478e8a3b1286 0x1c9451a89e5136e) (w 0x108401281339d4a 0x28d453686331462 0xbd417d89630252 0x3c747a08981024e)))) (q (q (q (w 0x2b62090c7250242 0x3c747a081210a96 0x2f6312801d017a 0x160a093c62506b5) (w 0x2b340aa82610d82 0x2a452f85391736 0x49c31286ed15fa 0x293a054c01d099e)) (q (w 0x2f401c81299e16 0x2f409380390152 0x1945808a5e8153 0x1963ce8127003a) (w 0x19431f8b01149d 0x2f401c801d024e 0x74056804a80cb 0x29240f48a2c8097))) (q (q (w 0x222c3ae8d4515de 0x250c40085910a92 0x26fc531804b12d6 0x293c08d8a5f00b6) (w 0x27b43b08625003a 0x2a45108f0b024e 0xe405e812700ca 0x2a664d801c8097)) (q (w 0x2a40aac71901c5 0x2f20b7c01d0153 0x1d4424b41899e16 0xff42a484c519da) (w 0x16640b781890236 0x740258d0306a2 0x2f4093806508b2 0x1a8c1fe84c68097)))))) (q (q (q (q (q (w 0x6ac30e40658b32 0xa640c98dc30bee 0x743528b53015e 0x2904312875d07fe) (w 0x28040328d030c5a 0x293c51b89890c86 0xe4093804b0c7e 0x164405e801d08b2)) (q (w 0x3e2025c0bd003a 0x154401e87071cf6 0x23ba01ec0ad05ee 0x15243c28d0306a2) (w 0xac0fa803d1b5e 0x293c08d8a5f0c7e 0x49c0258a571dfe 0xae05e8039003a))) (q (q (w 0x740158c971b4d 0xae05e86250072 0x1d32025c1f30215 0x1d4c3fc40bd904e) (w 0x28b207cc01d172e 0x1fec577859f0ae2 0x298c4a188011116 0x26fc52b845913da)) (q (w 0x42c18641278072 0x29243f0821b08be 0x2d141ae87ff1006 0x66c0bb898906c2) (w 0x39422080b9137e 0xaec23d849307fa 0x27b41938d0313ae 0x34fc14c8023052e)))) (q (q (q (w 0x116478e8a3711a2 0x28b408e816d099e 0x74276803909a2 0x295c5698d688173) (w 0x1aac2ff86d51092 0x340c83481ab0d0e 0x187462b86b107fa 0x3a6405c818102e2)) (q (w 0xac1f884ed09d2 0x134c08e8f1d146e 0x133c51084d1145a 0x2e601c801d0e36) (w 0x115a0b7c5490039 0xfc02a8087091e 0x13f405680af0522 0x63c62b8b9702de))) (q (q (w 0x47478e818d02e2 0x7438d84cf09a6 0xbc0eb416f8172 0x74029869f041e) (w 0x6242cc8d268313 0x3c740bf8c5700ca 0x2e426784d308b2 0x1c6c08e816f037a)) (q (w 0x15341834065803a 0x742738d3f052e 0xc342b08b768313 0xd8419383a501be) (w 0x27b4182825516f2 0x2054785829b149e 0x20043f08b090f86 0xa8c3ff8803100a))))) (q (q (q (q (w 0x2b44b580c10592 0x26fc4eb818909fa 0x5dc0df8989030a 0x1664032819b0366) (w 0x28b408e8f1d0056 0x1c6c2678a2109a2 0x5bc05c8039003a 0x6fc14d830480cb)) (q (w 0x154111817f0366 0xa6419b84eb010e 0x4740b780651a06 0x19678e801d0e36) (w 0x2d941fc84f106fd 0x2e638c801d084e 0x246406fc29b024d 0x9ac38c801d0b22))) (q (q (w 0x25ac02a80b91442 0x3c7400e80ad015e 0x194135827108b2 0x49c4b540b98072) (w 0x16447f68daf0536 0x3c740b7c039003a 0x626032826b0e32 0x2e40c48cc11441)) (q (w 0x3c746818039003a 0x28846d780de8173 0x2b4143842712d6 0x16641fd84fb16ca) (w 0x1c6401c8459003a 0x19405c826b04e2 0x330478e40659e3a 0x17dc00e85f500c6)))) (q (q (q (w 0xc9c0b740b980ca 0x1ffc3f0830d01bf 0x26fc5108361166e 0x1d720c4c03912d6) (w 0x6445cb80551cde 0x43c0118521060e 0x3fc0c489d7067e 0x742fa80630e2a)) (q (w 0x3fe01c89ed0bee 0x15842af80df05d9 0xd8459b81891002 0x15e40898a2d13ae) (w 0x26406a8c3102a6 0x234422c896b01fe 0x17d403187170e2a 0x17cc52485f7003a))) (q (q (w 0xe44df89ed1442 0x35600e87151936 0xb940638ecb0719 0x31e2fa85f70e2e) (w 0x1494563878514ad 0x30b427b8eb3145a 0x2dc0108b971cde 0x3b7c0c88d0306be)) (q (w 0x1c547c6805b1dca 0x28842fb85f500c6 0x19406380390172 0x16e00e84591e3a) (w 0x293c52b83631839 0x39bc7598f0b0f0a 0x164427940c7803a 0x18c68182990326)))))))) (q (q (q (q (q (w 0x37644eb40df803a 0x37c2cc8e6f018e 0x35402d80c79312 0x1c5c78e8a3713da) (w 0x17dc00e85f500c6 0xe403285f31492 0x2ecc0b7405b8172 0x2e4510805b0692)) (q (w 0x1c542fb85f500c6 0xe400e8f1d00ca 0x1960728eda80b7 0x16e01c805b1b4d) (w 0x16a05cc6872031 0x1b5c34240d586b6 0x44e06a8f4081ff 0x26020c4c23700b5))) (q (q (w 0x4ce39289630266 0x2704023842b13dd 0xbac0998a0312da 0x133c75284d1004a) (w 0x11c29941a9803a 0x27044f7802505d6 0x4ca0d5cea512da 0x133c0d581bd804a)) (q (w 0x58a0e7c01d09a2 0x75600e81bd0842 0x17cc591840900f1 0x18d47818ea51742) (w 0x74501802502c6 0x17cc78140799382 0xffc0d5871b0006 0x7544b680790842)))) (q (q (q (w 0xbd417d8ab3039e 0x1d1c4668d870576 0x16c06a81130312 0x11c5d28fa880b7) (w 0x2e8c56385f31e52 0x9417586351e06 0x27bc3258459003a 0x2704060865305ea)) (q (w 0x280c752852d05ce 0xbec4b6805b0ca2 0xbac0238ba280f3 0x1e429684d1004a) (w 0xbec4b6801d1d4a 0xbd44f782e71382 0x58c02d86511406 0x16c3258651003a))) (q (q (w 0x3560b1801c80f3 0x112c0d18465036d 0x2e8c402859f03a6 0x14b401282eb1286) (w 0xec06a8ea50182 0x26044db89e513f2 0x7403c872512c6 0x192c329865108b2)) (q (w 0xbd402d873b0576 0x7201dc2fb05ce 0x1cec17d803b03b6 0x1e4408e403b80b6) (w 0xec56d407984ce 0x167c1fd81b681ab 0x2b1c5d18b65145e 0x30429682710812))))) (q (q (q (q (w 0x280c38d8f291742 0x18544b689c113de 0xbac09986350352 0x3a9403c802506f6) (w 0x1f2089c01d071a 0x9c42138b6507f6 0x44c26782670e36 0x2792089c01d071a)) (q (w 0x1c9444689812172 0xaf47b08ec10eca 0xd7c82482eb01fe 0xf14825811d1bda) (w 0x99c135860f1bb6 0x165c2d8819f0f6a 0x3547f88113015a 0x192c01d8745071a))) (q (q (w 0x116400e86510ca6 0x295a01dc05b0056 0xec78e40d58762 0x13f456b8e9a8227) (w 0x3ac42cc85450be6 0x83a099c28d1a06 0x740298599001a 0x1c6c2fb82108313)) (q (w 0x1541118087150e 0x4cc14c80af0312 0x4ce6ed826b003a 0x21c03185f51785) (w 0xcfc00e822303fa 0x293c60e8a48810f 0x21c5cb8703001a 0x8c1c480af14ae)))) (q (q (q (w 0x376c1208133067e 0x44c51b805b003a 0x27b41af898908b2 0x21e01c803b05c2) (w 0x2a1c2fb85f501d1 0x13442c38bf91786 0x4406f40e9803a 0x1c0c2cc859b01f2)) (q (w 0x3e600e8d6f1d52 0x292407fc5f301fd 0x3a407c8a4f183a 0xe541c4838714ae) (w 0x28dc02d833f20da 0x262413584590226 0x3e61af80390076 0x47c091805101bd))) (q (q (w 0x26206fc14f01c2 0x1c6c2fb85f500c6 0x5841cc40e1803a 0x1aac12e813f0b16) (w 0x199c249843b00aa 0x2e5c381875d09fa 0x5fc147828b031e 0x740708715023a)) (q (w 0x37c7988cb081c3 0x21c07c80e1029e 0xae415a82e113da 0x26fc135860f1dbe) (w 0x16c00e80b70182 0xec4b584590226 0xf98072 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,215425143324316055107249823748),(1,2089179),(2,16644571200),(3,14093884491596361850967),(4,1148554810352132283),(5,139104932946107),(6,1139539913106489500),(7,981874339568910491),(8,981891931754954907),(10,13825851550),(11,1261091464453488645),(12,9150639029325103300719),(13,9187559530829721436341),(14,212),(15,195720318353413),(16,117658147291287),(17,1139513522209980564),(18,2089209),(19,1049465171914481850),(20,42208100627671939320997378417658658920),(21,860235),(22,9335011870834282635417),(23,1148557007496110261),(24,140204713017525),(25,1121522765885300950),(26,594280739175979851533096312884),(27,111225344855154132972478505),(28,991307),(29,1121523315305259083),(30,8117526769665899307161),(31,11275534473),(32,13423018121),(33,13423149193),(34,9298280526566159614004),(35,9298140915524648796255),(36,623994324130717185557264957639),(37,2170443155649904483204641665015812),(38,1135043461243666541),(42,13691617436),(43,1139530560546144346),(44,76773873942032803291283615),(45,15571148875),(46,129758010237125),(47,16980582641),(48,1121517267924459668),(49,959373385405841557),(50,626467786099353760272100114615),(51,139104932946101),(55,9372022455321329320094),(56,959377233696678041),(57,71939757254721205347827882),(58,77076621887753926919635107),(59,7859258843485223428268),(60,616563962926367952620383174808),(61,633902377068174466136071921816),(62,616559127186155482906608713880),(63,69520023853916902279889046),(64,13020446739),(65,8117540287063797604547),(66,1148557007496249525),(67,4685771466273541158374636183158859),(68,106663500800149),(69,8597223188074168115381),(70,116011497177237),(71,119857237680279),(72,819753549076562071),(73,116011497177239),(74,1148554810352296126),(75,1139543212715319484),(76,63475763668198435427893396),(77,17114833084),(78,64684320575458385446854808),(79,959366238378991769),(80,140201558532279),(81,959373384130699413),(82,959373384130732181),(83,39050453909034892468538272406901809288),(84,1139527815861182617),(85,626468692387845065625761702041),(88,3651148199583492332650509724237865),(89,1062978718837366954),(90,616563963110835395556502028437),(92,13135149224309576998980),(93,1121528812662071465),(94,14130768969794740297787),(97,8855401035659051974697),(98,10256632915856673923090),(99,189339731900099002254957496420724076427003000618000449),(100,968380583385440407),(102,968380584794800279),(104,819744752983539863),(105,963859941059395735),(106,345768093293711771407372570531960982085673),(107,117659959255191),(109,9408830383872592584857),(111,626463553383065421594467041435),(112,104090618448868007882120808143727154320374729692560214778428211350),(113,7859263334439393239193),(114,8560329698827304501431),(115,5050889508714959228579277362634901),(116,76473081472794427313807538),(117,128651249950793),(119,1121528263040630937),(120,14630723674),(121,7010605014608973611157),(122,74962256307227312466083964),(123,7969952792885087879304),(124,69823435891419778642436119),(125,7859159752747676745881),(127,1058472919918264490),(128,31133049917342388127719449),(133,225328059175747842285173432324),(134,120410818961567),(135,873801142919995547),(137,1135034114187370571),(138,1121513418693976233),(139,963853891261988953),(140,986394983572717723),(141,136355549610089),(142,14295916706),(144,138549740413033),(145,981891933634019483),(146,990909029164687513),(147,5152346124085678412405704265130009),(148,1139547057314267248),(149,1058448727709327517),(153,23112760249881072001558912626596102049853714292904),(154,38387564200845929892880409),(158,581897108317646762663648665748),(161,1072094460884192719966379917334),(163,14832804020),(166,972895731106373791),(170,959382731254735001),(175,5152346123481363049529385952411736),(177,1121528263040737480),(178,16711614644),(180,11275313192),(181,864779649745649816),(183,626472621027697813863451517003),(188,139104932765883),(190,1080992561953177711),(193,571996912660061639234092023961),(194,9335034388832285180068),(195,71335294322393141763981475),(197,68310876628332994337489059),(201,94569275629730),(202,1121516718034165913),(203,98967590576290),(204,129757137567924),(206,118211795869897),(208,13208364209916566904867),(210,4685936921013544935465),(214,38387564200851427719569446),(215,113950630525660810081386617),(220,71334740884036637108551881),(222,41875732781497201481542016793796870269),(224,990910679573102771),(225,9187519004480523378889),(226,75264118597542821405933727),(227,323987864046598662439954467422632985034916),(228,1035927981531652258),(230,16913473729),(232,7859218307239413825685),(233,981902375034585183),(236,9187437914944057819272),(237,1153060609539612824),(238,576945347238037414245242708116),(239,16107151472),(241,628948501401533539093289041942),(250,2072797),(253,1085498917742534847),(255,628946084214071732561583390922),(257,633901773527696444696206721204),(258,1058459173606678686),(262,115462345613490),(267,66499000712078976666189978),(268,16980517051),(270,58035449946521208748359848),(271,76472712510875412037148821),(272,1148557008905388090),(275,264946674236686412472698241028),(281,15680241428791552679983),(283,2040025),(284,1747438439814627332),(287,927847638929727662),(290,42207694957195735695284647328931528874),(295,279798025736176287515788148740),(296,131406606360739),(299,16711630906),(300,7121289991998116544671),(301,69823804812800355059663011),(303,15704498285),(305,8670960626972329730231),(306,9372081028507380973679),(308,138550545711205),(311,1121495824360300692),(312,13020602547),(315,1058448729051619482),(316,13020651699),(317,7932973754488771240105),(318,76472675572351267673178267),(320,71939794188723605458084010),(321,8043645209528924586047),(322,1121526064285917368),(324,130303403532450),(333,139102986444981),(338,5111736737223203133564500877443196),(339,9187559541276423348249),(340,1769956437951479812),(342,6752323574330410852500),(343,71939609631215274062962839),(347,4685968440714922221590),(350,136905305702511),(352,77077802691061419875950755),(355,7969952822024561991833),(358,864791194214801465),(359,213860246470686),(361,215509513912350),(362,1751936541212688388),(364,64383085235696168702844985),(366,569510453152200969753392349239),(373,17047691390),(376,16912810024),(377,7527140876319328665753),(382,2039934),(388,1144019870952112191),(404,38387564160299237716172841),(405,14499483151245609754628),(406,7748452461275472211592807915012190),(410,112163139592379),(411,7859263338287885222045),(412,77380587588823535070912684),(416,1153060608600088763),(418,41376116052001490285968093129451798619),(419,338959789466915542880078902795948510199972),(422,918837140468826260),(426,11474370266987869167657),(428,1135019818925662394),(429,16980582632),(430,1062978718233084067),(435,115460459517489109137350766),(437,93696436884974090198638617),(438,70124671222156655263391880),(439,98966449619093),(441,1144028117692047542),(443,990910129817362633),(444,7600905337914900496554),(445,136903493427381),(446,1121528812863414453),(447,5131984484808465964665015606100120),(448,103367843459920916409163798),(449,1153061709319880887),(453,140754603065531),(454,8523418196279563821224),(456,1121523864859762841),(457,1040456322788008085),(458,846779546430947482),(459,314470926191642823709529079856),(462,345766766479622345878389274710302210162851),(465,8117526769666905809044),(472,2576145827362085644330046547566633),(473,9187478466035623321762),(475,16912908412),(476,1135044007711662204),(477,136901614297213),(478,616566985277810486687594717336),(479,136904768659649),(480,972894631594729629),(482,9482495752530923241638),(483,1117010368755073113),(485,140203773485214),(486,14430134434),(487,1044962121640239299),(488,8707921675711229157559),(489,1058449279075770522),(490,136903627645111),(498,71335294344911141041881258),(501,71335294344907292147138732),(503,589330491430631061169829544090),(505,14631207002),(506,981889733067243675),(512,69823399142073763710132376),(513,1058450378587398298),(514,124258908389563),(515,5030631862445380626379100524970136),(517,594281948101790429818843988009),(519,1724930340504166474),(521,13208364209916567281731),(522,13208440771110232580175),(523,12027664488512367419458),(524,65894353240252030246445119),(525,767595367802183902929842208827),(526,824256599485063327),(528,9187518998432269639832),(529,119858847850586),(530,1135026967227129951),(534,626468692387858565978746405026),(536,1035945575865442498),(538,139104932520089),(544,8560329699376321839267),(545,8707921668563799457955),(546,14093884491596093415511),(552,628931575333132726761755623594),(553,140754199945369),(554,139104396075221),(560,8670929080881868193941),(566,16913219674),(571,16913072200),(588,38387453524891684601258057),(593,210015244378174),(595,6369310517924541341410599121682491),(598,71939757254718455763452074),(601,13208765029731633913897),(602,1058466322579939507),(604,314469112581547969281692196934),(606,1513254010252525640),(607,140754603008190),(609,38387453520367191903887401),(613,7969952822025367421084),(614,2080894),(618,1139547609218097304),(619,38387564200831634161197094),(621,1139547609553657946),(623,1153060609539662011),(626,537330359618640486694688931999),(642,1121513419298078868),(646,16980582619),(647,864795044787560597),(648,136905372393653),(649,139104932946108),(650,1153058409979502793),(651,9335133493865227919517),(652,636366470046203483762818490504),(659,1121523315305275561),(660,1121523315103834265),(670,1135044010798940329),(671,118211393167510),(673,1153061706769293465),(674,1153060608600088757),(683,9371810779533182165044),(689,7748766908926631764523585796636775),(690,9187523504231860052137),(691,129206710657187),(693,7158165462447820128407),(694,1121528264315855017),(695,1062978719441445059),(703,8560329705973794521246),(705,1139529467276443796),(708,121510733455532),(709,8671010170415783207082),(713,9372081025208846114927),(714,136905372663977),(715,75263491484806059574755481),(721,136905305038960),(723,136355549347945),(724,1153060608600088764),(728,959367338091905177),(730,140754200207544),(735,75263491502819907724320904),(737,9187437914944326279304),(738,12886376512),(740,8486524692189158899862),(746,136904768741585),(749,1121523864859771033),(750,1144019870951612479),(751,8670987645269411512482),(775,8597223186972844376231),(778,864791195288797241),(779,139104932921560),(784,12215287862),(791,38387859393793702656196664),(794,9372081002115880681535),(795,6004187523420365618274496959791140),(796,1080963974248079414),(800,819747499278868537),(807,136905304703000),(827,5152356033651359780395187795329148),(828,72241988714110318246510746),(838,6511270041899372307519077395922999),(841,1153058408301600921),(842,124259109585058),(851,138554573168874),(852,1071985916682657955),(861,1144046262788341919),(862,972895731306979399),(864,127008827957397),(865,1135044009590857897),(868,140204713009335),(877,139104932765848),(881,1144046262788374758),(882,71636972352453842398707867),(895,1058450378654703779),(897,1139543212514050236),(899,8117526774615043907737),(901,75263639117312591165358229),(903,9445818464106941358256),(905,1067481766225600674),(912,122060489269450),(938,139104932913353),(940,8670929096825860694165),(948,136905372664009),(949,945858734197319567749109768286),(950,136905372786901),(951,1053937981793280162),(952,16644751446),(968,75264155630643657657573528),(969,75264155626139508274430105),(973,139104396083420),(979,1153042464845856863),(986,75264155626141707432009881),(988,3547457),(989,3383639),(992,129660762420795607546544150),(995,8781708649255677542556),(997,75263528355776758612803736),(998,1153058408301502617),(999,31435871735624143573663766),(1002,3186967),(1003,139104932921497),(1005,3449175),(1006,3514649),(1008,3416379),(1010,1720444882751332383),(1014,3449129),(1015,4685882870672667492414),(1017,990909029164458132),(1018,9445872497405791412384),(1024,3449143),(1027,3547447),(1035,14130498728526183071776),(1037,108207347321663501165199485),(1038,3187015),(1042,1148554810352296158),(1051,16912678936),(1053,136903896244372),(1055,14094393464882962882622),(1059,7969952819276588564616),(1061,3416421),(1062,3449189),(1063,108505261770028966407053353),(1068,3416427),(1069,4685968450062046019646),(1074,3481969),(1075,139104932552885),(1077,3800421132487614603289),(1080,3449209),(1086,13208440776058035019846),(1091,13245271212161739063376),(1100,6789226075724801400982),(1102,864791195288543289),(1103,77077839584549566758142111),(1108,968391031161823382),(1112,1080969476504428716),(1113,1040445327000658083),(1119,1121523315104096440),(1125,71032472549158379721228440),(1126,1121523865061089461),(1132,1139547609352544425),(1135,6789217068525479542932),(1144,76171182144862936817508547),(1154,819738699427684393),(1158,945859288190328995),(1159,138554573168797),(1164,140204712829101),(1168,129206912049330),(1180,1058467972988494019),(1183,8744747601617900683469),(1185,11437553330685716389913),(1186,34156102471267492534231065),(1187,9445872513348911431893),(1190,14093884491596361637947),(1212,5172608730274814856774245351186568),(1222,5152326320066700285549632944062524),(1251,9335047913926831808675),(1315,1080992568865448047),(1327,136355549855849),(1329,9372062987717371166783),(1330,12885893184),(1334,131954818482281),(1337,8191327263358300266656),(1338,14094456488886245638244),(1340,864783495015989297),(1341,139104127639708),(1342,3383607),(1343,529896372116492793978941063256),(1345,1139541013624758459),(1347,129208120131762),(1348,11437445230550160171049),(1352,3481959),(1355,140754468577483),(1357,130305752391836),(1358,1148554810352320734),(1360,1085496718316355754),(1363,1071985917487964323),(1364,1148549312122773662),(1369,136905372795096),(1372,1121496924677259414),(1375,61662338072320388378099860),(1377,1049463522445557957),(1379,4685882870672667426838),(1381,1720444883556851791),(1382,1040449725718405270),(1385,3383679),(1386,3137913),(1393,122060489269402),(1399,1720444882751512638),(1401,628946084140262217374934302845),(1402,140754468823228),(1403,1153058408234655928),(1410,8117540287063797637315),(1412,3481897),(1413,1121500773102297238),(1417,227057674731582),(1420,855787295844245658),(1421,11437553318590484504614),(1424,1148521271623344282),(1425,129206710608035),(1429,115461271264300344905031774),(1432,1148557007965921461),(1435,11437373174605591011353),(1436,990912328639266911),(1438,1153058408301519029),(1449,139104396091548),(1450,89464679944441726964629529),(1451,4685954937063872380966),(1452,1121499673590669476),(1456,9150269673678358126647),(1457,76473413581743948660441260),(1458,909835989534924979),(1459,1044962120432017571),(1462,138552827224150),(1464,8597182655677521797317),(1465,111225344864161882050142249),(1466,11437445232199628939305),(1472,3449191),(1475,13208364209916567019561),(1477,9187518998432739565704),(1478,8781708649257691013290),(1479,106663500767381),(1480,1144046254197366884),(1482,1153058408301404313),(1483,139103053717676),(1484,65289853400927223680278664),(1485,1040453574143418569),(1486,855786745685713044),(1487,33249297426092078463115337),(1488,26296830116539008679338009),(1490,121510330073178),(1492,1720444884026400827),(1493,999917878962200774),(1495,16912924726),(1497,1139516820879220884),(1500,8117540287063462060180),(1504,63475322562768668357368282440249598039),(1509,1139543212782231701),(1510,128656686538949),(1515,9371950397727291424942),(1520,128657827389637),(1521,131957302050973),(1522,1040435979809480854),(1523,14094177263506634293307),(1524,14094177265709348806766),(1525,11585127268431583174682),(1526,111225344864161881848815657),(1537,38387564223372725263777840),(1538,140754468643004),(1543,9335110951675620638893),(1544,132507057873052),(1545,9408879931715770310831),(1546,1153060607526346933),(1547,140202699579566),(1550,38387564218865824484016169),(1552,1135019818925662388),(1555,136902688121001),(1556,67405510600343111440179366),(1558,986405430141468826),(1559,1035950524204638402),(1564,64684541936387269961408664),(1570,76473265913197623458046121),(1571,139104932954299),(1572,1747441190875791432),(1575,1153058408100274329),(1576,140754199961753),(1577,1153058408100192409),(1580,11437553315291949621270),(1581,75264118741675603815604374),(1582,1445725306756800571),(1585,6490965342422546231211364666802230),(1587,1153058409375523029),(1589,1153058408234492057),(1593,6198790603742216781847),(1595,8855491103255029473344),(1603,102266125508775),(1606,1071985917353828522),(1607,1139527817807208596),(1609,855785096552505507),(1613,1139527817807437977),(1614,5131984484808465919627919753658520),(1616,616559731649011238778256654504),(1618,128106796474565),(1620,1720444882952659003),(1622,136903694680169),(1623,41376886855392946000521438505370574997),(1624,1139531116745236628),(1625,8117535783464169840788),(1626,990910129817329860),(1628,13624737989),(1630,67103242206916404528726080),(1631,120960709206164),(1632,139102651064468),(1635,12885925952),(1636,117661368910023),(1637,120411020501140),(1642,136903493427353),(1644,136903493427383),(1645,1117010361305341977),(1649,846779545894019226),(1650,100065961246871),(1651,1148544913002586302),(1653,1121500773102297254),(1654,77379369995620580991402136),(1655,71637488735172821102379162),(1657,1400653572999700522),(1660,1400689309208207422),(1662,8117553796212875288733),(1663,6003873048564537768810398576066585),(1665,139101912670389),(1666,4685981960310769664062),(1667,7859159753297432559769),(1670,77380661272200542113988760),(1671,623979815249778180857485541525),(1683,8707854107422429356228),(1685,130305551278274),(1686,995399983804268701),(1690,76773873942030054512214079),(1691,66499000698574775524999317),(1698,1720444884228071486),(1699,1049465720864825522),(1701,6936791021115222990996),(1704,75262569062031781549850772),(1706,1148547113099509926),(1707,139104396083413),(1709,8117535783462223683705),(1712,1080969476370210990),(1713,119860593516741),(1714,6288116494234704843226664334442552),(1715,767592345487454656394670039081),(1716,1720444884026613847),(1723,14630469717),(1727,15906611389),(1728,1121517267924459716),(1729,33249297426092078395891737),(1731,1121523315305259177),(1733,8744675526429528965284),(1734,112162871140533),(1736,1062978718233223331),(1737,14130498728526183071792),(1739,1139515171880214698),(1740,1121515067961319577),(1742,130307363242181),(1743,131405465313438),(1745,124808261599429),(1746,9187302806956109193367),(1747,16644472952),(1750,11806767423241975169072),(1751,140204712829116),(1754,8117540287059636199510),(1756,837759151493054619),(1757,103367843513966311968006217),(1761,94569275646117),(1763,138553095659610),(1767,878300893853974677),(1768,855785096552456355),(1769,7859159751647963676825),(1770,8781713157805590405283),(1771,12080619620),(1772,1139540462862295221),(1773,11476992165),(1777,96718677764131257345040425),(1778,878304192523108507),(1780,810737553594581141),(1781,968374537346662553),(1783,9150409311109021220904),(1797,9335137999113787449525),(1799,108207716049329909171789894),(1807,7342868654175400082033182226890859),(1816,999917329072120009),(1818,1148544913472209071),(1819,963877533245440151),(1824,9187451432341821792308),(1829,14093884489946221781047),(1833,14832804012),(1834,8117526774615245340820),(1835,9335020892327054221465),(1836,819742003801809045),(1839,9335124487216131555484),(1843,9298154414233064259749),(1844,136905372655817),(1847,1067477920552427668),(1848,633902376736029476273035395222),(1855,115461787854213491823665214),(1856,1474685),(1862,139101912670395),(1866,117112149319766),(1868,9335002860335821774996),(1870,140204713017557),(1871,14362320982),(1872,14295916630),(1874,16913186902),(1875,6936804533563976655011),(1878,1139547610694721729),(1880,1053946229137195179),(1881,1153060608667197621),(1882,1148554810352115913),(1884,1121513418693992617),(1888,628949711139100004544542638142),(1890,130305349746844),(1891,112163139592373),(1894,842274297536159913),(1897,1148549312122437783),(1898,9408668240540568248486),(1902,594281343638898662748470952072),(1903,1040432131384615062),(1905,864795043109781656),(1906,1040435979809628329),(1911,1040456322922242199),(1913,17046683769),(1915,1157547714076623044),(1918,15436062822),(1919,1148557009375371445),(1920,6936804533563641110676),(1921,628949711139100004545482522748),(1925,16980517045),(1926,1153040265621577888),(1934,2064632),(1935,886437612311621326649788203072),(1936,16644522042),(1940,124258908332213),(1944,102265185853589),(1947,127007687327907),(1950,1144042963648503908),(1951,111225344864161881983033385),(1952,2064564),(1957,579425458704555281634485403748),(1960,64382827035356422594650261),(1962,8892402629447102455981),(1963,8523323606392395554974),(1968,138554573144173),(1971,16913317990),(1972,41210936227062727977212859578256916574),(1980,113811936993429),(1982,70729097265500169176367258),(1984,828762948898160788),(1990,824258248953856148),(1991,4685954937063872184382),(1993,2031796),(2000,767598994579597709721581092926),(2002,8707921672961711890605),(2003,8707723493685574607012),(2004,8117553799512148492474),(2005,9187347846801680384148),(2006,7527140881267734954138),(2011,1058466873409683663),(2012,8633941019887630368831),(2015,846777347407683748),(2018,122608030015637),(2019,127007687352483),(2020,8117553796212875280533),(2023,12214837302),(2027,8707921672961711882405),(2029,136351656484918),(2031,1139540463063892185),(2033,13356212887031785545829),(2034,13208364209366677250121),(2040,16913399920),(2047,9187424405246566531220),(2050,623994323835375601401323315324),(2056,139104932954332),(2059,136355146186853),(2063,8707921672961711906989),(2077,14094393464882962882654),(2080,31132533394999174846930985),(2084,927846539149631651),(2086,9298122893429356421191),(2088,945862965659049147835735859294),(2092,990910129817403588),(2094,105563922063512),(2097,8781708649257691111597),(2100,1139540462862434485),(2102,9150512907099087233144),(2105,846777347407716521),(2106,767593554413274295213503217719),(2107,75264303276668684913254568),(2116,136903896244420),(2117,1121526065225490645),(2118,76171514195262914430722261),(2128,28413003779749664155688985),(2139,8670960626971926872218),(2144,9298226471827102138524),(2150,111225344864161332093001769),(2153,10201571352),(2157,12080619572),(2159,16913006656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2223197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62600e85871f51 0x8476f80df0571 0x21c07040df84d6 0xec22c82b505c2) (w 0x16c00e860f0226 0x34c34a408784d6 0x21c1558153071a 0x16c00e860f01be)) (q (w 0x44c22c818904d6 0x47403184f6810f 0x740698e3701c3 0x1c6c36084f6833f) (w 0x4fc76241a3803a 0xa2c0c784fd0eba 0x1c5408e817f051e 0x1a420e81330346))) (q (q (w 0x21c15c82b1033e 0x16c00e860f01be 0x44c22c818904d6 0x54c0cf40878076) (w 0x21e0438ee51dbe 0x44c27f801d0b22 0x4ce598815e81bf 0x295c48c87850671)) (q (w 0x42842cf85a11e16 0x26fc0fa813313da 0x275c0c48a2d01be 0x25ac22c8113003a) (w 0x37e27f80390076 0x49c56384d11459 0x7404d8a5714c6 0x3e414d803912d6)))) (q (q (q (w 0xec08980df067e 0x26e089801d0b22 0x4ce1c48c391641 0xd7c2f986ff0bbd) (w 0x295c0f18ac702fa 0x28b40fa87030266 0xcfc04d860f01d2 0xe400e80df04da)) (q (w 0x13fc089803b00b6 0x2a9c2ef409b81f2 0xec4358817d0be6 0x28b46d7868714ae) (w 0x21c074833f1bb2 0x293c015845904d6 0x164414d89ed1e16 0x19544c48113003a))) (q (q (w 0x16c27f809b078e 0xe52043c0390076 0x13440578d9707ea 0x5bc14a8ddb0512) (w 0x9b419f8dd90526 0x295a06fc01d0b22 0x164414d8daf1782 0x44c7858a4f003a)) (q (w 0x222c6d680390076 0x2cdc5168801102a 0x37c4eb818906c2 0x95404389bf060e) (w 0x293c4f6898905ae 0x1644785829b0caa 0x7427f809b078e 0x25ac089805b08b2))))) (q (q (q (q (w 0x351a043c0390076 0xddc27b837f050e 0x742678d030b32 0x3f1c0e88c9c8137) (w 0x13d43ae8493194a 0x26c00e84cf09ee 0xe40438a210b22 0x74089805b0076)) (q (w 0x9ac777871a8137 0x133c045851f0136 0xe400e80871442 0x199a043c03b00b6) (w 0x1ac406a408b9e16 0x370c0b986851aaa 0xa6428b868713da 0x340c02a906905e6))) (q (q (w 0x193421d83fd149e 0x26245cb84fd0116 0x133c0718e991442 0xac38a8719023a) (w 0x740568cb1145a 0x44c22c80870072 0x3c0201dc05b0076 0xec647409b85ee)) (q (w 0x740898087015a 0x21e13580fa8077 0x35601d854d0039 0x340c06fc4931d39) (w 0xa6c0b784fb024e 0x3544b5801d0b22 0x3a678e80391442 0x28b474e8ac714ad)))) (q (q (q (w 0x340c2bb84fb0926 0xd7c05b80210b22 0xb8c7728edf052a 0xec2928459003a) (w 0x3c7401c8a2101aa 0x17d406380e904d6 0x1c6c4f68a490bee 0x3a41358bb3150e)) (q (w 0xe478e8a37003a 0x9ac143816e818f 0x7406383930e36 0x31e78e80391442) (w 0x7b459b836119e5 0xa640bf89d7064e 0x27b40c681b30046 0x3c2c2a4829b0cce))) (q (q (w 0x3544b5805b137e 0x1c5478e80391442 0x139c271811d0e32 0x8e01d801d018e) (w 0x22a06ac18d1f19 0x139c01180d50a92 0x7478e80c7023a 0x7429b803b00b6)) (q (w 0xd747b040238076 0x152c011408b8d0e 0x76a011c01d0076 0x3d0400e8797189e) (w 0x166427b403b8046 0x17d40c180a31b46 0x28e00e871b1e6e 0xd4a063c1470039)))))) (q (q (q (q (q (w 0x8bc27e813902f2 0x31c3ab875b1a56 0x194418180a309a6 0x3d0439d803b0ca6) (w 0x28e02d8023003a 0x28c063c2ef09a9 0x28e011801d1e82 0x31e00e80c71e81)) (q (w 0xb1c53d901f06a5 0x3a600e85a90682 0x3a42c881790405 0x1c5c38c80c70606) (w 0x116400e873b0146 0x16c7a0864b0ca6 0x8c0b2803b0046 0x8c6d3801d0a96))) (q (q (w 0x175c0c440238072 0xe46d38c150ae2 0x74268858708b2 0x387c2d6906c8077) (w 0x3d481d888910b2 0x29ec5a98a49148e 0xec1368dd919fa 0x15c42cf8da7182a)) (q (w 0x8c22c874b0b0e 0xc52b801d09a2 0x32ca01dcf1d0072 0x3c2c78e405b899e) (w 0x742c88f1c8147 0x3a62e38e30818f 0x28842f6859f173d 0x152429b8d0d1402)))) (q (q (q (w 0x13d435980f58a4a 0x1514249848f1492 0x1e1474e8d0306a2 0x3bfc5278c9b1b5e) (w 0x8c520802b003a 0x3e60638f1d0072 0x9545d482d71b25 0x326c527896b0d72)) (q (w 0xd8c193801d1e16 0x27b452b833f13ae 0xe478e80231482 0x21f435e87628227) (w 0x28845c08ad30a6e 0x3cfc1d8886310be 0x1a1c0518a4f0d72 0x3e452b81130eba))) (q (q (w 0xac00e89ed018e 0xec51680231482 0xe44c48a371e3a 0x3e62c8829a818f) (w 0x3c740638113803a 0x49e4e3811c818f 0xec2099c1131e39 0x1a1c09481478d72)) (q (w 0x8c520802b0eba 0x28844c4803b145a 0x3c740638127099e 0x295c09989ed003a) (w 0x6e4500415f8072 0xe5c24c86870976 0x293c12a86b9028e 0x295c0af8d030146))))) (q (q (q (q (w 0x8c520802b08b2 0x28844c4803b145a 0x3c740638127099e 0xe409989ed003a) (w 0x7478e8e9d0147 0x11342a88406824f 0x218c5c086030812 0x49c343848f0de2)) (q (w 0x8c3308a410056 0x28c77f8a4f04aa 0x4cc4f689891e3a 0x49e00e83fd0072) (w 0x1acc524869f0cf9 0x1164093815f8d62 0x31c38a80231482 0x3c740518eff149e))) (q (q (w 0x28a093c039003a 0x21600e8f1d010a 0x218c5f686871d39 0x28040af8fe51702) (w 0x290422c8085024e 0x1c544c48a370046 0x27b406384cf1442 0x28c77f8a4f0266)) (q (w 0x21601c801d1e3a 0x343406a87a71ed1 0x38c67684e70a92 0x7438c811d099e) (w 0xda405f87c08147 0xaa420b810302b6 0x20c4419881d059e 0x1bbc129847d097a)))) (q (q (q (w 0x219435c86f10466 0x349a05fc3d9093a 0x31e2c8906907fa 0x3efc4008943137d) (w 0x474003818d1116 0x13d45248a210ea2 0x123c34f837719da 0x15244f680510926)) (q (w 0x742c8803d12d6 0x66c111818a81c7 0x1c5408e81ad00aa 0x70427a8a21015e) (w 0x40e00e8cb509fa 0x223c5c080bf10f9 0x16846b4888b111a 0xcac5f540bf8d72))) (q (q (w 0x105c08587e1103e 0x117422d89d71112 0x6143b28f8f08be 0x5b44df8a631492) (w 0x64483986a10446 0x330403b80630426 0xfe405f8a21099e 0x1a1c0718d030206)) (q (w 0x152401e896b018e 0x234401584591402 0x21451b803b145a 0x8c5208a570d72) (w 0x44c4f6801d0b22 0x135a03bc0391e3a 0x26fc0f282c50336 0x1540c890730452))))))) (q (q (q (q (q (q (w 0x358205fc4931a06 0xa441b681e70476 0x10405f875d051a 0x395c27a83c112d6) (w 0x28842678cc10a6e 0x1dc21984990cbe 0x1ae42c8811313da 0x2904015801d14ae)) (q (w 0xe401d8a2d0046 0xee37680851e3a 0x1acc64d80f509e9 0x124c2478a490146) (w 0x44c68183510a8a 0x16446d787851d3a 0x8c520802b003a 0x1bb40428f1d0072))) (q (q (w 0xe478e81290076 0xd4a01cc0391b4e 0x8bc5f187cd19aa 0x5e4602901103b6) (w 0x742c8854b0f2a 0x1de01c803b80be 0xe4042c6db0039 0x154c3ca8b948147)) (q (w 0x2fe01c80a3003a 0x188401a872d05b9 0x1e54628803585d6 0x168c03380bf004a) (w 0x17c03b8ead0146 0x1de01c8023003a 0x176c1fe84490b7d 0x394c27e40a385f6)))) (q (q (q (w 0xa5c11580bf8146 0x1bb433180711a0e 0xbec2ed8553015a 0x3fc2063c01d1e82) (w 0x154c3e680c70f3e 0x772063cf41003a 0x3ac05e40e3826e 0xa482890df027a)) (q (w 0xbac022809b084a 0x9fc0128e530036 0xbec2ed8659032a 0x9b412b826b0af6) (w 0x13e42488da30d2a 0x154c6cc811d09ee 0x7405680c704de 0x38c55f409b9e82))) (q (q (w 0x13e4248809b1d8e 0x31c137811d09ee 0x3d0417d80ad0bb6 0xac04dc01d0aa6) (w 0x2f603b80390046 0x31e13682090d29 0x3d9c0d384d705f9 0x1dc01c80231fe2)) (q (w 0x38e05e829d120a 0x2c6c1af809505d5 0x95a04ac1a71512 0x1e2425387790622) (w 0x1c3a075c3270d02 0xc4410e873d0e7e 0x95c10381c7069a 0x3ac17583650616))))) (q (q (q (q (w 0x18c14c88df064e 0x17e42fd81ed1bb6 0x7433e86810e2e 0x3542075c39f053a) (w 0x3d61368aa71b1a 0xa640ba8ddb0d09 0x1c5472a41039aa2 0x35fc18581ed0d0a)) (q (w 0x744908103064e 0x40e7a080f504ae 0xc2c03e832f0549 0x1a145b281ed07f2) (w 0xd94081871704e2 0xe7c14e801d05d6 0x947a080f504ae 0x1a7434d8c11015e))) (q (q (w 0x181c358840901d6 0x200c3f08a91170e 0x3d9c0d380950ffe 0xac22c801d1e82) (w 0x72c03b80390046 0x38c05e829d120a 0x164c1aa8b1a812b 0x38e7b381a705d6)) (q (w 0x34472c80911aa1 0x2428f805306b2 0x246267853b00fa 0x55c048881b0549) (w 0x1ac42048a9d0ef2 0x3d0400e8b870c0e 0x3d9c0d3829d0396 0x30486940918f12)))) (q (q (q (w 0x95c0048ea5054a 0x215c4038b750546 0x24141cf81cb0122 0x3ad47b381a7053a) (w 0x8c015801d01c6 0xa7448280770072 0x2e1a048c095017a 0x3fc47b38f61109e)) (q (w 0xac04a8091057a 0x24603b80390046 0x25600e837b13dd 0x254392837b13c9) (w 0x24403b801d1e82 0x2ec17840918072 0x1dc01c801d1e82 0xdec00e40958122))) (q (q (w 0x1f2068c0390177 0x3a92071c491194a 0x9400d86350202 0x25b44f78a03058a) (w 0x34404a829d017a 0xbc408a80231ece 0xe400e80770122 0x4041b282ea81d7)) (q (w 0x27941628ea5004a 0x1c944b189f902c6 0x3d9c178811501d6 0x24405e8023003a) (w 0xe404a807701a2 0x324a048c0771e82 0xecc00a8345070a 0x17440ce82eb144e)))))) (q (q (q (q (q (w 0x360401283d52116 0xa9c5198b3d05ce 0x3d84353872512c6 0x742a788cd0cae) (w 0xbaa04ac0cf1e82 0xcec67583450ee6 0x289c4868f5102f6 0x2dc402e85fd00aa)) (q (w 0x2bc04a83f907fa 0xa9c3538f610b92 0x41dc38d8fff1466 0x4543928963099e) (w 0x195c59e826b05ce 0x3d0400e854f119a 0x34c0bd8da4812b 0x18c0e28e36819f))) (q (q (w 0x1c6c7ff85c9019e 0x33e13582e7003a 0x34615388870c09 0x3441ae848f1b15) (w 0x22c276844f0976 0x66c0b88177055a 0x1ac0a984310562 0x258c7b3802b01a6)) (q (w 0x3fc401f826b05ce 0x4742a788cd0cae 0x45404a80cf09a6 0x2447a08725136e) (w 0xe405e845900ee 0xbf2068c01d0046 0x22c1da89e5028e 0x2c2c0b8817716b2)))) (q (q (q (w 0x134451380d11572 0x25475280cf023a 0x233417886571fe2 0x3d9c4db8115167a) (w 0xac22c87251e82 0x24405e80770046 0x22e00e80390a9e 0x28bc75281ad05f9)) (q (w 0x5ec38d84d1099e 0x28e40118a430336 0x233432b8ff104d6 0x270400e854f1e82) (w 0x1dc01c80910116 0x3b040748074812b 0x133c83b890d078a 0x2ae41af815301a6))) (q (q (w 0x2f4011809519d6 0x2cf413582e71d72 0x153c7a088cd0cae 0x1dc04589c1003a) (w 0xeca03ac0390122 0x15ac06783e31dee 0x1d408e869500fe 0x3d04173826b167a)) (q (w 0x3ae42a780bd0046 0x24403b808b1382 0x27203ac039003a 0x2b4c2b1407f84ea) (w 0x22e431885f1702 0x3d0204ac54b06f9 0x2c8c230409d8a22 0x289c2cf8720819f))))) (q (q (q (q (w 0x2e4475284991b06 0x274012801b05d6 0x74392896313f2 0x1d405e802b08b2) (w 0x2ebc01c80231ece 0x27603b8f410122 0x134466582631f91 0x198c0148ba50ada)) (q (w 0x233400d8b6d0932 0x152c04a82eb04ca 0xac22c801d004a 0x8c7b38f410072) (w 0x1d45018091175e 0x6e03b809d1472 0x278a011ccaf18b5 0x1f6c4a189dd0702))) (q (q (w 0xdaa014c0c11002 0x2e44261402b9002 0x6f40128f6705d6 0x1c944f28baf05e2) (w 0x1d620884b88073 0x126203bce0b012d 0x371a048c6b90c62 0xbe42da40978f2a)) (q (w 0x289a04ecd771412 0x25e1f9809d012e 0x18204ec3010bb5 0x165a011cd810046) (w 0x15c6e340618f6a 0x289c26d8dc6817b 0x28a4033842281a3 0xa0c2368057183a)))) (q (q (q (w 0x25fc513873113c6 0x15e06882eb012e 0x11b402b834907e5 0x28a42898dc680af) (w 0x289c4f18283183a 0x344175809712fe 0xfcc00e837b00ae 0x15e5138731017a)) (q (w 0x1c5427b4067804a 0x2f638f8116812f 0x211c1c58aa9185d 0x36c05680ed06a6) (w 0x179c0a5813900aa 0x3b8c5988de881a3 0x13d4269811d01a2 0x123c2f3814b0926))) (q (q (w 0x4e411780550fea 0x85a068c7510b22 0x340888cfd096a 0x27e206dc4d10b0e) (w 0x6c42d40e98e3e 0x3b6097808e81d7 0x1a0204dc6250135 0xf742bf40f588e6)) (q (w 0x13440868fb7080a 0x4062f990890afa 0x28e42ed82fb04d1 0x42e3c98f408207) (w 0xedc2cb86572009 0x42c081802514b2 0x42e66c810399aa 0x412469580b31d81)))))))) (q (q (q (q (q (q (q (w 0x134c19284fd06be 0x237c6ed808f0bc2 0x7642e18b990a32 0x9ac03080ad0b62) (w 0x192c0218f41032a 0xe442a980250ca2 0x42c0818c5305de 0x142c05f904c8217)) (q (w 0xd7c73f888b0fb6 0x33ac5118047016e 0x63c0b88deb1572 0x9ac05685b111be) (w 0xbbc2a98a59032a 0x42c52180250206 0x367438d40bf876e 0x14a404d809c8207))) (q (q (w 0x2ce45cf409b817e 0x42245118cb90a5a 0x25b421981630066 0x189c01282650136) (w 0x134451c8a511486 0x20044458e4a8067 0x15945718fa10b3e 0xdbc4f786351382)) (q (w 0x4546138eb90cba 0x20ec04d802514b2 0x13443ac8f40813b 0x11dc84483f91076) (w 0xee480240bf8066 0x1a9c02e8285077e 0x994844809d017e 0x9452c803308ee)))) (q (q (q (w 0x1760b186768067 0x1b0c019809b004a 0x3d8425d80a6813b 0x22344328bed0dee) (w 0x10245d5859f0ec6 0x28e4521862704ca 0x294412a9005007e 0x26c04e898b13de)) (q (w 0x9452c84770a9e 0x1a5c62440a7899e 0x1f945f686f7059e 0x2e0444688631596) (w 0x95431382651522 0x296452181a514a2 0x41c0ad8142817f 0x12f441882cf05aa))) (q (q (w 0x104c44884810002 0x11141cb8147082a 0x6840538a23084a 0x25b446a80bf1c1e) (w 0x15c31382650136 0x27bc0d28a5104aa 0x28e452c8a430066 0x604e898b004a)) (q (w 0x94000843300b9 0x9a2000c0330136 0x60008a3906f6 0x2019c0791e81) (w 0x18a02ec54b0a7a 0x134441d89391f8e 0xcb473f8ba50b3e 0x2cdc400888b15de))))) (q (q (q (q (w 0x296404d896d04ae 0x9431a89c113de 0x204c1d340798cd2 0x11c1228b13064e) (w 0x1e41368101018e 0x288c52c87470606 0x262c4f782d70a96 0x9431a809b12da)) (q (w 0x3ca403c40478be6 0x2b1c51784d11196 0x11c3288a030a5a 0x3c0c31a80c10be6) (w 0x404d896d1382 0x152c0128a591446 0x262c52889ef04aa 0x404d803300ba))) (q (q (w 0xdec7a0403380ba 0x19442ea40338066 0x11e0b18b9b1716 0xcc000809b007e) (w 0x2e3c2e8809680bb 0x10045cd81c3159a 0x149c63383cf02c6 0xcc29d805d0ca6)) (q (w 0x1db4000c09b0002 0x404a8f408067 0x19642a58ab280bb 0x262a04ec00100f3) (w 0x25b4511809d10d6 0x27040198a430136 0x2a44259409d80ba 0x2c6c2c7880300fa)))) (q (q (q (w 0x8c0128a5913de 0x25b41648a03013a 0xcc52181a70136 0x1d02053c05d1382) (w 0x14ec3d083bd01c6 0x2fc053898a817f 0x17400080330046 0x1964501809d0136)) (q (w 0x280c04e853b1566 0x153c3b440338002 0x600e80330002 0x26744c983630161) (w 0xce35a86690816 0xd202ec0850001 0x10d42d1805f004a 0x197402e845305fe))) (q (q (w 0x1d542aa86170e8a 0xd6000879500be 0x28cc34381d31805 0x1e540058c4709be) (w 0x74a02ec02505d6 0x95c194801d128e 0x29e44f2899d00ba 0x168c22982eb1302)) (q (w 0x3bc3eb8625172a 0x1d1417f802500be 0x364a02ec7950ab2 0x268457a8aef064e) (w 0x25c4019899904aa 0x1e5402f83090e5a 0xce012805705d6 0x114c019800b0075)))))) (q (q (q (q (q (w 0xaec21a80ef172a 0x1e542ac874505fe 0x171402f85a300ba 0x114c3a282ff0a1a) (w 0xd404287950ab2 0xabc291400b8002 0xce1608429079a 0xc8a01acc13182d)) (q (w 0x1564349403b87ea 0x1bfc610844280af 0x1ca4005405d8412 0x26e1358a86810b) (w 0x161c06d87510add 0x29e05f8022813b 0x3f6c058cfcf0015 0x9e421640bf936e))) (q (q (w 0x2761a08587013a 0x13dc1fe80a500a9 0x367a052c11d09ea 0x1a0c33f86bb0962) (w 0x19c0788a2c81b7 0xc7407682b880cf 0x9cc121824704ee 0x47458280e081c7)) (q (w 0x32fc2db8e5881db 0x8fa077cb9b159a 0x12dc00a40f186ea 0x382080c24902ae) (w 0x292083c11d0106 0x3a041c11d0106 0x1bfc2018151025e 0x29ec3a88336814b)))) (q (q (q (w 0x4460568d4a8217 0x295a089c5fb1ba9 0x95c4eb412785d6 0xee01d831c8253) (w 0x97a071c38501c5 0x4ce00e868707a2 0x58c4b181351d49 0xbac75c8045013e)) (q (w 0x267404a8a351462 0x2cc07186ea826f 0x1c5408e80c70226 0x74343825f20ee) (w 0x22c83b8a328167 0x51c5b98ea5099e 0x189409b89810166 0x2544668b91146a))) (q (q (w 0x9cc4ce89e51462 0x152c3a582eb00ce 0x7466c87290e4a 0x243c3e3803a8117) (w 0x5f41e880c70d2a 0x58c50c83b10d62 0xb9c45f838d195a 0x4cc4c08a351bae)) (q (w 0x22c293876d13ca 0x1cc42a58cd90e4a 0xbac033801d04e6 0xee012800b0e96) (w 0x1d1a02ed0c100b9 0x1c6c2a590891586 0x7401d827309a2 0x1d1c32b908c8117))))) (q (q (q (q (w 0x143400e808b0a9e 0x143400083bb0076 0x3a04000408b8076 0x22c2be82628167) (w 0x2ca01dc01d0076 0x22e2688567013a 0x404191871720c5 0x16242bc83350402)) (q (w 0x3c485b846f0b0a 0x11a4616409d89a2 0x22c12083951b1a 0x4342b3809d0736) (w 0x22e01d800309a2 0x3634243848509f5 0x1ba04ec67b072a 0x39bc6c6406f8796))) (q (q (w 0x3542071c3950d02 0x1bc07182010622 0x1d6404c8153013a 0x248401d85671e52) (w 0x8dc2f4409d84da 0x17a2071c495091e 0x364424181018a96 0x1bc0a480e3030e)) (q (w 0x363419e83ef04a2 0x1c5408e80c707a6 0x22e045803b013a 0x3eac1e9808d0eb1) (w 0x9b4490808b0666 0x1e041a0408b8166 0x22e0bc808a811b 0x26642d0840f15dd)))) (q (q (q (w 0x27622c80670e52 0x31e1048d7f030d 0x243a071c1fb121d 0x1cc1b98825011a) (w 0x53c01d806f095a 0x17ec1fa805107ca 0x159c26883191242 0x402086c08b0636)) (q (w 0xc6c5538073094a 0x4c409585fb1242 0x22c1fa831901e2 0x38c2b3810d09a2) (w 0x1441f2810d1d5a 0x159c2fd84d107ea 0x22c18c89210636 0x3ab47d58f4080e7))) (q (q (w 0x1cc49080890626 0x13ea071c08b0632 0x3c62398d63090e 0x15411682991e81) (w 0xc4c07886811cde 0x43c0a7806f0d2a 0x1cc08e81190112 0x22c18d83191242)) (q (w 0x3232078c0e30076 0x25c080c4fb0a9e 0x3c40128372821b 0x3d2078c03b01c6) (w 0x23453d859906e6 0x38c037810d01e2 0x4640448695021e 0x53c4908073023a))))))) (q (q (q (q (q (q (w 0xec04583190636 0x1c5c60780b280df 0x1ce0378055173a 0x397c7aa88f10a09) (w 0x47402a8073080a 0x13da039c06f0d52 0x1bc354811d0202 0x22c69680728117)) (q (w 0x121c340407380de 0x22c039808d892a 0x17e40448d0e80e7 0x363474683350e2e) (w 0x22e35482810cfe 0xbac39485570139 0x1a140248cd51152 0x9b4047836f004a))) (q (q (w 0xc7419080010e2e 0x22c1178a7b1822 0x15ec696808d00aa 0x1cc037803b0162) (w 0x373c1b780f28093 0x1a141ef84f50aa6 0x47438b826d04f2 0x124039806f0d52)) (q (w 0x248404483248093 0x1bc35480730092 0x248408c83248093 0x1c5c5c6827880e7) (w 0x1bc354804900e6 0x354433a81988093 0x2240248201062e 0x1bc35486951242)))) (q (q (q (w 0x22e5cb8f4080e7 0x22418b8d5100e6 0x1bc35489210402 0xf243a240738092) (w 0x804729408d8786 0x1e8c786408f8092 0x368c0bc8c21011a 0x152c07084f50106)) (q (w 0x1a54039831f011e 0x124100811d1242 0x3d02024c06f0d52 0x124039c26d02f2) (w 0x20e24a893e8093 0x1c5c13c83df1f49 0x9e433c8404811b 0x9b404584f6811f))) (q (q (w 0x124047804f1242 0x17a2045c54b00de 0x66204ec4b70956 0x9b404581390276) (w 0x1bc024808f1242 0x1ce03989208117 0x1d4c5cb82010641 0x154c7a083410156)) (q (w 0x22c490826d1b9e 0x2ae0378049011e 0x14141fd808d00a9 0x23c490808b0156) (w 0x1c2a045c06f0092 0x23627d84f50272 0x7243a183471941 0x1bec37e86f909ee))))) (q (q (q (q (w 0x65c09c8aa10d9a 0xfec02a8fad0d5e 0x8bc6bf8a83011a 0x22c33986710642) (w 0xec047892104da 0x1262b3804900de 0x1014044854b012d 0x22e2b3804900e6)) (q (w 0x5e47298b9d0165 0x12403980890116 0x172024c06f0ace 0x17620186ff025e) (w 0x363424784831b21 0x17a42f587a300ba 0x31c052854b02f2 0x1bfc097800f028a))) (q (q (w 0x12408e840309a2 0x10243f7404980de 0x126024801c80bb 0xd6a02bc7a300ad) (w 0x58a037c0b30ca6 0x152c6c340738eda 0xd9a037c01d00de 0x1bc3c9803f008e)) (q (w 0xdec3b68049057a 0xec01282eb003a 0x1ce039801c808f 0x25f450f80c316e5) (w 0xaf4037807313c2 0x741bd876d0092 0x25f460e8a1e80e7 0x32f40e98419143a)))) (q (q (q (w 0x223443280730842 0x1242cf85a1008e 0xec03787930c02 0xbac00e837b0eda) (w 0xe2023c55d004a 0x1e4c30a80010842 0xdec3b6803b00de 0x261201cc867003a)) (q (w 0xe45368b7301d6 0x22344328cc706ca 0xdec15e80471656 0x219c000801d0eda) (w 0x94175804900de 0x193a037c03b0162 0x2004663806f1286 0x219400080731116))) (q (q (w 0x2c40238b2b111a 0x1db401282eb0076 0x124433801d06f6 0x2d466540398072) (w 0x152c12f803900ce 0x124433826d0002 0xe60058e81003a 0x112023ce810015)) (q (w 0x16540b184330e52 0x7446c80010a76 0x7343a5800a808b 0x94579800a80df) (w 0x11401c80490076 0x31ac053407380de 0x1cc28a80390076 0x22600e80730f42)))))) (q (q (q (q (q (w 0x1cc02f87250001 0x22c0908f4a8117 0x2400082eb0112 0xec022807300be) (w 0x3aa000c0390092 0x124004ca331e7a 0x2c41b287610072 0x12412f40458076)) (q (w 0x49a022c00b008a 0x1163988045004a 0x11602287250015 0x2b8a02fc1730edd) (w 0x16840338ccb06de 0x25c40d38b570b3e 0x152c1df8e410c4a 0x26644d0899f132e))) (q (q (w 0xec05880570176 0xbac00080390092 0x331c0058727004a 0x6042800b008a) (w 0x13dc6c080e70045 0x12a011c53b099e 0x41044f2403983de 0x95c39282f108ee)) (q (w 0x10247b3874b0002 0x163c740859700fa 0x2c3a5829d0046 0x2bdc03c8e690eda) (w 0xac40a40238f3e 0xae3928de312c6 0x1a3486f8de302d1 0x2c3a5802505d6)))) (q (q (q (w 0x95c02382e70162 0xac4f2403b8002 0xec74f872505e2 0x95c005874b05d6) (w 0x11c17380b105f6 0x2a015c0250002 0xae015803b83be 0x28c41d38b9118b9)) (q (w 0xd8c0b4872504aa 0x95c7f88045865e 0xac45f90df0002 0x2c3a5802505d6) (w 0x8ac05184fc8057 0x16c407d80ad1cce 0xb5c058883704d6 0xac86f81690586))) (q (q (w 0x2c3a58001008e 0x1ed441b402b8a96 0xb0c16b80b11e82 0xaec3a386630e96) (w 0xbc4000800b0a96 0x331c015800b0e96 0x34dc84440498016 0x12e2688ccb0afa)) (q (w 0x15e000802b0a96 0x222c0308029106d 0x3a7c3948aef21b6 0xac0b1874b0162) (w 0x12401d804506c6 0x95c012800b05d6 0xa602b80670002 0x11dc41b87ed19fd))))) (q (q (q (q (w 0x3a7c577888b05e2 0x237c03187cb0336 0xb9c13587b50f22 0x15c03380291e82) (w 0x941758363008a 0x412b800b0e96 0x1240158a6d02c6 0xa60058cc70076)) (q (w 0x1d2c23b8dbb1df9 0xd8c577888b0fb6 0x1c940488a308057 0x19c015852d0c9e) (w 0x361c86f811508ee 0xbac2a58029008e 0x95c005874b004a 0x11c08a804b0002))) (q (q (w 0xae014854b0002 0x1d2c08a81631d49 0xa401580470016 0x31646398d648053) (w 0x412b80b11ace 0x9c39281d28057 0x20044458be70b3e 0x2c418480230056)) (q (w 0xaec023809505f6 0x1e7c03c87410e8a 0xbac2a580290eda 0x412b800b004a) (w 0x2e20887ee8003 0x1c6a000c0010039 0xc03340238726 0x603780008007)))) (q (q (q (w 0x3341834005800a 0xf8c0ba81910192 0x133c27c82950532 0x1c7c00440258002) (w 0x2f5c7d386871de6 0x478e400986be 0x26fc5b089ec804f 0x297a014c001059a)) (q (w 0x4330402b8002 0x11600086668077 0x197a023c001146d 0x452040498002) (w 0x15e000896a8097 0x2802030c0011441 0x4527406f8002 0x1e600089be80e7))) (q (q (w 0x27b203ec0011491 0x446840858002 0x22e00089888113 0x336a046c001060d) (w 0x46f7408f8002 0x25600087708123 0x3c82051c001202d 0x453140a58002)) (q (w 0x136000804c814f 0x46a055c001078d 0x42d340b18002 0x2d60008f928167) (w 0x1e2000c0010031 0x1e141c140198c72 0x30e2cc83768177 0x162a063c117008d))))))))) (q (q (q (q (q (q (q (q (w 0x153407b40c98be6 0x38e2a4884681c3 0xde2073c54914e5 0x1c541f540f184e6) (w 0x16612c805881e7 0x39c207ac5490995 0x318c03c40f78142 0x31e0638a7e81f7)) (q (w 0xe72068c0d11b5d 0x134403341018bee 0x43e2348066821b 0x19a089c5bd00cd) (w 0x16ac03341158b02 0x4662d68066822f 0x19a08dc5c100cd 0x161c033412188ce))) (q (q (w 0x4be23580668257 0x19a098c57300cd 0x15dc03341338ae2 0x47e2ae811e80cf) (w 0x11ca09bc55d08f1 0x157409141398aba 0x462ae80108247 0x1ea007c55d001d)) (q (w 0x18cc0a3407b8a86 0x3460688e9c8277 0x1b8a09ec4cf06fd 0xb0c04541018202) (w 0x520a1c64100f2 0x339c3bf8e35113e 0x24c15a4145806a 0x3ac40bf409380fe)))) (q (q (q (w 0x5263c284be828f 0x1f40398689008d 0x1b7c01a80328297 0x42416940338142) (w 0xd6185830f0656 0x2f845e68f790261 0x4cc7e2806682af 0x46c089801482bf)) (q (w 0x1a402f80588227 0xce019814480bf 0x1a1c0268d570295 0x4546ec404d803a) (w 0x46e08c85e8822b 0x149429b807500c1 0x46608c813280eb 0x32600a82050191))) (q (q (w 0x5161388ea700c5 0x13ec2eb84850265 0x93a0a5c10d09ee 0x2274042415d82ba) (w 0xa601480a90286 0x32e42498fdf0265 0xa5427b84fb1a06 0x4ac014826b0576)) (q (w 0x3bdc0994143821a 0x51402a848907f6 0xcfc76681150eb6 0x456057810d0256) (w 0x1f4006810f1a05 0x57c1b184591a0a 0x3c2c03981150252 0x2b402b82d70116))))) (q (q (q (q (w 0x4ac0868143015e 0x49c02380850576 0x3b7c00680008287 0x840968ddb043e) (w 0x2c646cb82950526 0xd8c094833f005a 0x9ac15b8ac706be 0x5f4866400189fe)) (q (w 0xd7403988650146 0x32a42498f0b111a 0x376c0948d031972 0x21c27e88df0116) (w 0x27c2d880ad005a 0x429280ab0b22 0xaec27f81430b42 0x11c042802904d6))) (q (q (w 0x47c04c4001824e 0x35413d80cd09ca 0x15c1fd82d70116 0x2e5c02d84f709f6) (w 0x8ac19f8d0306a2 0x9ac15d8f81052a 0x8f41cc40a3899e 0x4b615a81e102a6)) (q (w 0xfec076827b0362 0x37420a9c26b09e2 0x4162096c1b1025a 0xaec681850f02a6) (w 0x15c16b808b099e 0x21401480a3015a 0x15429b80ec82a7 0xa4c839818d02c7)))) (q (q (q (w 0x2bc13582bb02a6 0x2b402b82d70116 0x54e04280290146 0x420b2c34f20e5) (w 0x340a28cef00be 0xcfc622890d0526 0x22c0b28b9702a6 0x2b402b804105ae)) (q (w 0x9ac15d80a3015e 0x54e2678029010a 0xa540a283e320b1 0xa4135871b0576) (w 0x4840314169899e 0x9ac287815f025a 0xad40da811282db 0x32e41fd80cd0266))) (q (q (w 0x340c0b684fb01aa 0x395c0208169067e 0x133c014826b0576 0x32c02b40cd8256) (w 0x22c1c685c905ae 0x133c0a9871b019a 0x9ac15d800100c2 0x1fca000c0850052)) (q (w 0x8ac6818b9701be 0x15c2d880ad010e 0x32e042802905ae 0x4740aa81b100fd) (w 0x182c05d407f899e 0x3bfc76a8edd0092 0x104135807f0e36 0x24206fc2bb0052)))))) (q (q (q (q (q (w 0x2ac06f819b0f9e 0x3bfc058806f00c2 0x24601480cb0116 0x124057897902c5) (w 0x10404880330146 0xc042826b0576 0x22c0b28b971dfe 0x27c01480010196)) (q (w 0x9ac00080cb0116 0xff468140018052 0x3d2019c29509f6 0x9ac03f8033015e) (w 0xa40008165172e 0xcfc0af40918576 0x2ee204fc75b152e 0x15441158d03172e))) (q (q (w 0x15c2d880ad010e 0x4048808b05ae 0x50a000c0850052 0x3b7c02580dd0016) (w 0x405b82d70116 0x49c0378029010a 0x1840a980cc8017 0x22c09383630016)) (q (w 0x1c6a005c08505ae 0xb5c045826b00fe 0xaec014808500ae 0xfb42f184968123) (w 0xad43ab81b100c6 0x405b826b0122 0x2e5c15d807f09ea 0x15c16b808b02ca)))) (q (q (q (w 0x7aa048c029010a 0x22c407a80410092 0x12602880b70566 0x122051c36301d5) (w 0x3b7c0b2826b1796 0x22c03f8001016e 0xa4042805705ae 0x12619f850f0576)) (q (w 0x244278889901d9 0x2dc13582bb0092 0x22c0b28b970002 0xa4042805705ae) (w 0x4a46d7800a8093 0x1d408a409180ae 0x18ac0488daf024e 0x12c02382bb00de))) (q (q (w 0x1f400080b71dbe 0x22c0b28b97001a 0xa4042805705ae 0xa4c0c680ed01ea) (w 0x5945cb826b0092 0x15c16b808b00fe 0x14415d8029010a 0x4a474e800a8093)) (q (w 0xcc27d833f0926 0x2e5c1358049052a 0xb5c045807f02ca 0xaec014808500ae) (w 0x15405782948017 0x22c0b2800b1a06 0x9ac15d805705ae 0x50a005c0850052))))) (q (q (q (q (w 0x3140a0811f0006 0xfec3ea80810132 0x63416f84fb1012 0x9fc0e5803d00fe) (w 0x2dc135829d0576 0x340c01680d90002 0x16c41158b9706a2 0x2c0568029010e)) (q (w 0xcc6e182b48067 0x2c2d880870456 0x9ac15d8001016e 0x1c7c4b140018052) (w 0xb6c532400b8002 0x2792005c0010016 0x2c64d871f05b2 0xff41d140018002))) (q (q (w 0x961c980248017 0xd94785817d01d5 0x13403e8079010a 0x14e40128acc8053) (w 0x103401c830c804b 0x2e843f088590cde 0x1bc59b87ff0036 0x33b429b854900c2)) (q (w 0x2141b0808900ae 0x11ec249848f024a 0x88428b83271a06 0x3a746d7802f0f0a) (w 0x49c0018eff0b22 0x403e804d0052 0xbe22a802980f2 0x13ec2eb8cb90265)))) (q (q (q (w 0x304563810d0b06 0x16446608061011e 0xce0378785024e 0x133c29b8b2301d9) (w 0x434087815e8073 0x18404780c1158e 0x3419f8d030072 0x1e40378033015e)) (q (w 0x1e1405381270b22 0xce02b80290a8a 0xf614a818d0119 0x9c400680af0532) (w 0x33e44a140498026 0xd4407a8ea1021a 0x15240838049069e 0x1e404280570066))) (q (q (w 0x1e1405381270b22 0x374a019c0290a8a 0xe9c193875d0172 0x222c448884d0f72) (w 0x1841f88aef04aa 0x1c64086808b0166 0x326c054805b09fa 0x29c01980ad0a9a)) (q (w 0x1cc2c88785024e 0x11c0148545005e 0x34aa014c0850002 0x28c094402f87c2) (w 0x16e02280e48067 0x3df402f80110229 0x3efc0c68295028a 0x36bc13582e302ca))))))) (q (q (q (q (q (q (w 0x21647f18d9680bf 0x433460e886106be 0x1cc28b805f0116 0x36bc093817d00fa) (w 0x13403e8033008e 0xce6d7812702fa 0x22a03ac18d1f7d 0x49c0968363183a)) (q (w 0xa3407680830062 0x133c66085370a1e 0x340c039826b010a 0x104023833f0252) (w 0x49c0be80a28083 0x11e026807d010a 0x251407b8ed30095 0x17b42cf84b70b76))) (q (q (w 0x2ec2478ced1a1a 0x18402387851d3a 0x1f4135806f0082 0x4a41a88d0300e6) (w 0x15c7858033067e 0xec2020c0850052 0x49c04580b302fa 0x43414680d100fe)) (q (w 0xff407a84fd00c2 0xd4402085490186 0x1cc0198d03069e 0x13401480851e16) (w 0x3c2c01880468067 0x4a468184fd0926 0x2b401680870a9a 0xb62c880290066)))) (q (q (q (w 0x2b4c08684450095 0x17ec3f58e5500ca 0x1140c98b550026 0x1840c082e30116) (w 0x2bc6608299052a 0x3409386a10d3e 0x1cc2c886c90eba 0x9ac042806f08aa)) (q (w 0xa40438057005a 0x1a1445981388067 0xec409d86b10096 0x22c0598ddb00c2) (w 0x35408684cf0216 0x1a7c05780130bf6 0x49c08383c10d0e 0x15243ae800d00e6))) (q (q (w 0xcc2c884550d92 0xb42a28029010a 0x133c0678cc08067 0x57c0a5404184d6) (w 0x26c0258135021e 0x12c76f805a808f 0x4345638135016e 0x1bc02b80ab008e)) (q (w 0x3f5a023c06100e6 0x153427e80971972 0x10402385b1015a 0x1514093836308aa) (w 0x2a023c6c90252 0x6fc06d400b815a 0x3cc1468093190e 0x3d408384fd0e2a))))) (q (q (q (q (w 0xd3c13584550a92 0xff419f875106a2 0x15143a9800b0186 0x1d4402386c91a06) (w 0xcc19f8d030ea6 0x214014802d0a8a 0xb626790588053 0x1d7469583dd0279)) (q (w 0x356c267853709ea 0x14d44fc40338052 0x11e39b871f12c6 0x26cc50f83651a89) (w 0x1684595404b943a 0x25a44a189bc809b 0x351483a89ba80af 0x9b469a805700b7))) (q (q (w 0x106c4ea40578096 0x15c184805b00c3 0x167c02681331536 0x134086804b1656) (w 0x21b45698a7d0096 0x15e05880ab0e6e 0x153464d802f09f9 0x15c266402f815a)) (q (w 0x1d747858517005e 0xcc00280290002 0x2b4c026804a8067 0x12e058873710da) (w 0x1b9202bc12f0231 0x9f411181330bae 0x4c677805701e2 0x1d7478585170eb6)))) (q (q (q (w 0xd7c41f4057821a 0x2a6c6648d9716ce 0x13ec77b80630266 0x17c02280571a56) (w 0x1d7478585170eb6 0x5446f24057821a 0x16e106813300ce 0x12246dc806b08e9)) (q (w 0x3bdc0af80630262 0x15c02d8d2b09f6 0x145c3ad826b021a 0x2c439b886d15a6) (w 0x21c055875d1e16 0x16202bc0290002 0x33bc00880690e26 0xdc4be40118026))) (q (q (w 0x35a450e8a1f1436 0x13ec0318fc7148e 0x9ac02f80111a56 0x1d7478585170d0e) (w 0x3ee400389d48023 0xde2d08aef1952 0x287450f894d1395 0x291c6b44037806e)) (q (w 0x440228e9501ca 0x219428b803700be 0x1cdc4368ad310ea 0x21c0558f0b0162) (w 0xcc02b80290002 0x278400389ea8023 0x15c008800793d2 0x2c439b886d15a6)))))) (q (q (q (q (q (w 0xcc04380ab1e16 0x4626680290002 0x4426781030059 0x46019826b0eba) (w 0x1334003c037000d 0xb639b886d15a6 0x31dc3b140338162 0x21c402340379952)) (q (w 0xde05280371116 0x11e2f4859f1de6 0x29d2008cdaf0021 0x82c64686b10e3e) (w 0x21b4569812300d2 0x3ca405880ab0e6e 0x367465c813f0266 0x13ec72a85e50bae))) (q (q (w 0x4024811d09ee 0x330402780510052 0x1a64017800d015e 0x126008875d0a8a) (w 0x27e451d81351469 0x3a5431b871f12c6 0x17ec72a8065021a 0xb8c02282890026)) (q (w 0x9ac14c82950302 0x1cdc43a8b090092 0x4660802f0156 0x3405780510052) (w 0x443ae86990162 0x1daa008c5911b5e 0x2f4779873715aa 0x3d5c099802b0b3e)))) (q (q (q (w 0x3c036810d08ea 0x7f4671805908a2 0x4c1388053031e 0x2b4c02684cc8057) (w 0xd9402e404990da 0x642668005089a 0x3a5402487370c4a 0x3d4249848f021a)) (q (w 0x41c057802b0d56 0x2f410c80110a92 0x401485911bb2 0x3c260811a8033) (w 0x338c02c80f120ba 0x41245f2402b83fa 0xec283841f016e 0x38c74a84570812))) (q (q (w 0x1aac07a8493091e 0x1cdc43687bb0056 0x6402f803f0166 0x46ec8219017a) (w 0x4c13880af0052 0x442c88549020e 0x57c0ab84f48033 0xe4c12d403b821a)) (q (w 0x31a01fc01304e2 0x254024c5a10e3e 0xa400c803b1de6 0x13600885910a92) (w 0x3c2c03a80b30059 0x6401d80bd009a 0x42c88549020e 0x2f3200cc0110052))))) (q (q (q (q (w 0x338c0998ce50a7e 0x133c08b803b0056 0x32d406180550a72 0x164007402b8b22) (w 0x1d72007c1fd19c6 0x1c7c519885b0d0e 0x3bc1848a470036 0xa400885911de6)) (q (w 0x2428e401b80ee 0x1d74114824b0556 0x6ec0fb817f004a 0x6c0a6819d002a) (w 0xa4c080802b001e 0x41c1fc818f04e2 0xa42c88077196a 0x30c02a8539099e))) (q (q (w 0x2605780110032 0x3a641fe8f0b16c5 0x152408384f709fa 0xf419b400f8b22) (w 0x3a00ac719023a 0x3a004c0110012 0x36bc0088009015a 0x3e45980fe8013)) (q (w 0x4fc010814f17c9 0x3c09c80c902c2 0x260409d8a30801f 0x1c7c4f28a3b146a) (w 0xf8406a8173001e 0x36d4086810b002a 0x33042c184fd020e 0x151400880290a92)))) (q (q (q (w 0x1d7434c869f0d0e 0x36bc004800d015e 0x10f4311400f8b22 0x35c51886b101c2) (w 0x260409f813b0762 0x59c4f28a3b146a 0x1a640b880b30e3e 0x41c6da810d0d0e)) (q (w 0x1d7400684fd012e 0x21c0148d5b0e0e 0xa6408880090aa2 0x440078071015a) (w 0xca004cdaf0b22 0x1a4758400d8156 0x4c40318f31007e 0x57c04f85d70242))) (q (q (w 0x166419f850f0076 0x3aca007c10d1a06 0x166427d814b0926 0x1a40a34011821a) (w 0x18c14f8f310336 0x175c09080fb0262 0x143c1438393001e 0x4401d815f013e)) (q (w 0x29f43dc800d021a 0x2ac39b886d10f2 0xc2419380290002 0x340c2cc80b1067e) (w 0xa1c011400d8012 0x2400684cf1982 0x2ac0d78736801b 0xea4002400f8162)))))))) (q (q (q (w 0x22442f487b902b2 0x133401b883f0b3e 0x133c29b84f50916 0x4058800d001e) (w 0x340c2cc83270052 0x36004833f0612 0x12bc035816b01cd 0x4c3a88497026e)) (q (w 0x1314076810d19da 0xd3c1fe854901ea 0x3e681859906a2 0x4e4ed8b371449) (w 0x240078f0b0019 0x43c0af8010801b 0x340c2cc833f021a 0x1f1c0f68034802b))) (q (q (w 0x1ac435f89e11396 0x663b284a315de 0x27c44b780131385 0x642f98a1a8027) (w 0x5c0098aef0c5e 0x2b4c53e87dd00c2 0x21bc43688770fc2 0xe418480ab0e6e)) (q (w 0xcfc01480010162 0x340c2cc847b06a2 0x24006801508aa 0x3a5402484cc8027) (w 0x5400980c301ea 0x340c1a8834f0052 0x360068009067e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139527816599478329),(1,2089050),(2,1572928),(3,945858734197247510155340275803),(4,1139527816599535797),(5,8117526771866264838297),(6,76776124557402535588438168),(7,626468389898068179396848951448),(8,9335011880729752797274),(10,9335110964320138600538),(11,1261091464453488645),(14,212),(15,195720318353413),(19,252),(20,1139527816599478392),(23,76473302838225263060754585),(24,140204713017525),(32,9335110965421260857525),(33,13423149193),(34,131957033337000),(35,190087290065655898854674316429443858193946553772474424),(37,2676407963680018619977303742008459328055943224),(48,767595367802183905130879058032),(49,959373385405841557),(61,77380661263204890885750967),(73,529902114809292892893793796248),(75,1022438076189417620),(78,1076481271717814432),(80,140201558532279),(84,1139527815861182617),(85,117661167190105),(88,16107765865),(90,180),(93,140204713033911),(95,1490998),(97,1139528917520589001),(105,963859941059395735),(109,628946084214071732561583095975),(116,13422764104),(118,8117540287063461896354),(122,959382182841122972),(123,77380661222655999551455382),(124,139102516682933),(134,14295916634),(144,112713566543962),(164,140204712976574),(166,972895731106373791),(174,2292105426830756147330985916309508),(175,8117513259417108389978),(181,864779649745649816),(255,628946084214071732561583390922),(272,1148557008905388090),(275,264946674236686412472698241028),(284,1747438439814627332),(359,213860246470686),(388,1144019870952112191),(430,1062978718233084067),(544,8560329699376321839267),(593,210015244378174),(614,2080894),(674,1153060608600088757),(728,959367338091905177),(750,1144019870951612479),(973,139104396083420),(988,3547457),(1006,3514649),(1008,3416379),(1035,14130498728526183071776),(1055,14094393464882962882622),(1061,3416421),(1068,3416427),(1168,129206912049330),(1222,5152326320066700285549632944062524),(1342,3383607),(1352,3481959),(1385,3383679),(1399,1720444882751512638),(1479,106663500767381),(1524,14094177265709348806766),(1556,67405510600343111440179366),(1603,102266125508775),(1613,1139527817807437977),(1628,13624737989),(1654,77379369995620580991402136),(1665,139101912670389),(1670,77380661272200542113988760),(1709,8117535783462223683705),(1743,131405465313438),(1754,8117540287059636199510),(1819,963877533245440151),(1913,17046683769),(1919,1148557009375371445),(1925,16980517045),(1935,886437612311621326649788203072),(2019,127007687352483),(2027,8707921672961711882405),(2106,767593554413274295213503217719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2223197 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x8e416786b70cd5 0x7c40848105044e 0xc2c186907503de 0xd840a48f1e8027) (w 0x7c030801306be 0x1f8442c8a9114fa 0x21bc43a886d1096 0x2c429285370e6e)) (q (w 0x3c1108ced017e 0xc42a28687091e 0xc9c01480010f0a 0x166423d8351067e) (w 0x3bfc00180091a06 0x20fc2664003801a 0x57c09080631f8e 0xcfc0868011002a))) (q (q (w 0x287a006cd030b32 0x572009ca5315de 0x2bbc4b7401582b6 0x128c266401992c2) (w 0x6e39b886d15a6 0x561d380150751 0x544f88aef13c1 0x3400980190036)) (q (w 0x2b4c3ee87b9002e 0x1cdc436887710f2 0xc9c01480010156 0x2468180b108f6) (w 0x122c0b58046801b 0x14dc02084f5029a 0xcfc0148001099e 0x1664058800306a2)))) (q (q (q (w 0x32009c0091a06 0xcfc01480130bba 0x36a006cf0b0012 0xa3404981bf02ee) (w 0x1c544908f0b0d3e 0x3d400780ed09fa 0x3406183fd0a92 0x340c2cc8351069e)) (q (w 0x36001826b0012 0x38dc0698b8f09f5 0x28407b8d9f1852 0x34342f685b90b76) (w 0x124c247807b19da 0xd443c280310176 0x341358d030b32 0x3a2001c0090006))) (q (q (w 0x36779804b0a56 0x2745f48159102d 0x321c22081ff131a 0x3433e835d0d62) (w 0x1a006c0450612 0x3bcc0ac835f102e 0x5c47eb80fd0562 0x32e400685b105ca)) (q (w 0x25c38c879b0086 0xbc07684fd1b6a 0x153464d80a90022 0xd3c19f83270002) (w 0xc6ad800b015a 0x2468185990052 0xbc0184001800a 0x1664001800b0002))))) (q (w 0x7405a80091a06 0x9c00e80b501f2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h58 h64 h112 h114 h123 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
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
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3575,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1039,Z4110,Z1039,Z1039⟩,(R Z1742 u114 114),Z2594⟩,⟨⟨Z368,Z3874,Z368,Z368⟩,(R Z1290 u25 25),(R u6 Z1921 6),(R Z2750 u125 125)⟩,⟨⟨Z583,Z3960,Z583,Z583⟩,Z1421,Z2177,Z2891⟩,⟨⟨Z845,(R Z4041 u114 114),Z845,Z845⟩,Z1569,(R u112 Z2358 112),Z3291⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3652,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1091 70),Z4129,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1780,(R Z2645 u123 123)⟩,⟨⟨Z447,Z3905,Z447,Z447⟩,(R (R Z1345 u25 25) u59 59),(R u7 Z1974 7),Z2788⟩,⟨⟨(R Z631 u69 69),Z3978,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1478 u125 125),(R Z2221 u123 123),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z902,Z4058,Z902,Z902⟩,Z1590,Z2394,Z3308⟩⟩,⟨⟨⟨Z189,Z3737,Z189,Z189⟩,⟨(R u71 Z1150 71),Z4155,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1834,Z2662⟩,⟨⟨Z484,(R Z3925 u114 114),Z484,Z484⟩,Z1378,(R u112 Z2042 112),Z2817⟩,⟨⟨Z686,(R Z4001 u114 114),Z686,Z686⟩,Z1516,(R u112 Z2255 112),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z942,Z4075,Z942,Z942⟩,Z1623,Z2421,Z3375⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3827,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1207,(R Z1874 u5 5),(R Z2695 u114 114)⟩,⟨⟨Z551,Z3943,Z551,Z551⟩,Z1402,Z2117,Z2850⟩,⟨⟨(R u112 Z769 112),Z4022,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1535,Z2291,Z3211⟩,⟨⟨Z998,Z4092,Z998,Z998⟩,(R u65 Z1675 65),(R u112 Z2477 112),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1048,Z4114,Z1048,Z1048⟩,Z1746,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u65 Z399 65),Z3882,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1303,(R u70 Z1941 70),Z2754⟩,⟨⟨Z596,(R Z3966 u114 114),Z596,Z596⟩,Z1428,(R Z2195 u59 59),Z2903⟩,⟨⟨Z870,Z4045,Z870,Z870⟩,Z1573,Z2362,Z3295⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3660,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1099 70),Z4135,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1789,Z2649⟩,⟨⟨Z459,Z3909,Z459,Z459⟩,Z1351,(R u71 Z1993 71),(R Z2801 u114 114)⟩,⟨⟨(R u6 Z653 6),Z3983,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1482,Z2227,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z913,Z4062,Z913,Z913⟩,(R Z1610 u64 64),Z2401,Z3319⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3775,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1156 71),Z4159,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1841,Z2666⟩,⟨⟨Z504,Z3929,Z504,Z504⟩,Z1383,(R u112 Z2051 112),Z2834⟩,⟨⟨(R u71 Z720 71),Z4007,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1520,(R u112 Z2260 112),(R Z3104 u122 122)⟩,⟨⟨Z950,Z4079,Z950,Z950⟩,Z1629,Z2427,Z3385⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3832,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1214,Z1886,Z2700⟩,⟨⟨Z557,Z3947,Z557,Z557⟩,Z1408,Z2148,Z2856⟩,⟨⟨(R u112 Z784 112),Z4028,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1544,Z2304,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z1002,Z4097,Z1002,Z1002⟩,(R u65 Z1682 65),(R u112 Z2483 112),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1056 u69 69),Z4119,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1754,Z2626⟩,⟨⟨(R u65 Z408 65),Z3886,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1312,(R u70 Z1949 70),Z2758⟩,⟨⟨Z616,Z3970,Z616,Z616⟩,Z1456,Z2200,Z2909⟩,⟨⟨Z882,Z4049,Z882,Z882⟩,Z1579,(R u112 Z2367 112),(R u112 Z3300 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R Z4147 u114 114),Z1105,Z1105⟩,Z1798,Z2653⟩,⟨⟨Z468,Z3914,Z468,Z468⟩,(R Z1370 u123 123),(R u71 Z2000 71),Z2806⟩,⟨⟨(R u70 Z668 70),Z3987,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1494,Z2238,Z3052⟩,⟨⟨Z926,Z4066,Z926,Z926⟩,Z1615,(R u112 Z2412 112),Z3328⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3787,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1174,Z4163,Z1174,Z1174⟩,Z1848,Z2681⟩,⟨⟨Z521,Z3933,Z521,Z521⟩,Z1387,(R u121 Z2096 121),Z2840⟩,⟨⟨(R u71 Z727 71),Z4012,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1526,Z2264,Z3199⟩,⟨⟨Z975,Z4084,Z975,Z975⟩,Z1637,(R u112 Z2464 112),Z3415⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3860,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1252 121),Z1895,Z2729⟩,⟨⟨Z566,Z3952,Z566,Z566⟩,Z1412,Z2158,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z821 65),Z4032,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1553,(R Z2323 u125 125),Z3246⟩,⟨⟨Z1019,Z4101,Z1019,Z1019⟩,Z1693,(R u112 Z2487 112),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3620,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1074 6),(R Z4125 u114 114),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1774,Z2639⟩,⟨⟨Z417,Z3900,Z417,Z417⟩,(R Z1320 u122 122),Z1958,Z2781⟩,⟨⟨Z625,Z3974,Z625,Z625⟩,Z1466,Z2214,(R u121 Z2944 121)⟩,⟨⟨(R Z897 u114 114),Z4053,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1584,Z2372,(R u112 Z3304 112)⟩⟩,⟨⟨⟨Z141,Z3721,Z141,Z141⟩,⟨(R u71 Z1139 71),(R Z4151 u114 114),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1826,Z2658⟩,⟨⟨Z477,Z3918,Z477,Z477⟩,(R Z1374 u123 123),Z2005,Z2811⟩,⟨⟨(R u70 Z676 70),Z3994,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1511,Z2251,Z3095⟩,⟨⟨Z933,Z4071,Z933,Z933⟩,Z1619,(R u112 Z2416 112),Z3339⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3803,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1194,Z4167,Z1194,Z1194⟩,Z1852,Z2691⟩,⟨⟨Z527,Z3937,Z527,Z527⟩,Z1393,(R u121 Z2104 121),Z2845⟩,⟨⟨Z739,Z4017,Z739,Z739⟩,Z1531,(R u112 Z2268 112),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z981,Z4088,Z981,Z981⟩,(R u1 Z1653 1),(R u112 Z2468 112),Z3434⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3864,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1260 121),(R Z1904 u69 69),Z2739⟩,⟨⟨Z577,Z3956,Z577,Z577⟩,Z1416,(R Z2167 u122 122),Z2886⟩,⟨⟨(R u65 Z832 65),Z4036,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1564,(R Z2328 u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z1032,(R Z4106 u114 114),Z1032,Z1032⟩,Z1721,(R u121 Z2531 121),Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,Z4111,Z1041,Z1041⟩,(R Z1743 u114 114),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u1 Z370 1),Z3875,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1296,(R u70 Z1935 70),(R Z2751 u125 125)⟩,⟨⟨Z584,Z3961,Z584,Z584⟩,Z1422,(R (R Z2191 u41 41) u59 59),Z2896⟩,⟨⟨Z849,Z4042,Z849,Z849⟩,Z1570,(R u112 Z2359 112),Z3292⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3654,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1093 70),Z4130,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1783,(R Z2646 u123 123)⟩,⟨⟨Z451,Z3906,Z451,Z451⟩,(R (R Z1346 u25 25) u59 59),(R u7 Z1978 7),Z2793⟩,⟨⟨(R Z632 u69 69),Z3979,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1479 u125 125),(R Z2222 u123 123),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z903,Z4059,Z903,Z903⟩,Z1595,Z2396,(R u112 Z3309 112)⟩⟩,⟨⟨⟨Z190,Z3739,Z190,Z190⟩,⟨(R u71 Z1152 71),Z4156,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1837,Z2663⟩,⟨⟨Z487,(R Z3926 u114 114),Z487,Z487⟩,Z1380,(R u112 Z2045 112),Z2823⟩,⟨⟨Z709,(R Z4002 u114 114),Z709,Z709⟩,Z1517,(R u112 Z2256 112),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z945,Z4076,Z945,Z945⟩,Z1625,Z2422,Z3380⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3828,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1210,(R Z1875 u5 5),(R Z2696 u114 114)⟩,⟨⟨Z552,Z3944,Z552,Z552⟩,Z1403,Z2144,Z2853⟩,⟨⟨(R u112 Z772 112),(R Z4025 u114 114),(R u112 Z772 112),(R u112 Z772 112)⟩,Z1538,(R (R Z2297 u41 41) u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z999,Z4093,Z999,Z999⟩,(R u65 Z1676 65),(R u112 Z2478 112),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1051 u69 69),(R Z4116 u114 114),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1747,Z2621⟩,⟨⟨(R u65 Z402 65),Z3883,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1306,(R u70 Z1944 70),Z2755⟩,⟨⟨Z599,Z3967,Z599,Z599⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2196 u41 41) u59 59),Z2904⟩,⟨⟨Z872,Z4046,Z872,Z872⟩,Z1575,Z2363,(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1100 70),Z4136,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1794,Z2650⟩,⟨⟨Z460,Z3910,Z460,Z460⟩,Z1354,(R u71 Z1994 71),(R Z2802 u114 114)⟩,⟨⟨(R u70 Z661 70),Z3984,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1483,Z2231,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z916,Z4063,Z916,Z916⟩,(R Z1612 u64 64),(R u112 Z2409 112),Z3320⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3776,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1158,Z4160,Z1158,Z1158⟩,Z1842,Z2678⟩,⟨⟨Z510,Z3930,Z510,Z510⟩,Z1384,(R u112 Z2054 112),Z2835⟩,⟨⟨(R u71 Z721 71),Z4009,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1522,(R u112 Z2261 112),Z3158⟩,⟨⟨Z951,Z4080,Z951,Z951⟩,Z1634,Z2434,Z3388⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3854,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1246 121),Z1889,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z559,Z3948,Z559,Z559⟩,Z1409,Z2150,Z2857⟩,⟨⟨Z786,Z4029,Z786,Z786⟩,Z1547,Z2306,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z1003,Z4098,Z1003,Z1003⟩,(R u65 Z1684 65),(R u112 Z2484 112),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3614,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1057,Z4120,Z1057,Z1057⟩,Z1760,Z2627⟩,⟨⟨(R u65 Z409 65),Z3896,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1317 u122 122),(R u70 Z1950 70),Z2760⟩,⟨⟨Z618,Z3971,Z618,Z618⟩,Z1457,Z2201,Z2910⟩,⟨⟨(R Z894 u114 114),Z4050,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1581,(R u112 Z2368 112),Z3301⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3690,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1116 7),(R Z4148 u114 114),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1799,Z2654⟩,⟨⟨Z469,Z3915,Z469,Z469⟩,(R Z1371 u123 123),(R u71 Z2002 71),Z2807⟩,⟨⟨(R u70 Z670 70),Z3989,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1508,Z2239,(R u58 Z3066 58)⟩,⟨⟨Z928,Z4067,Z928,Z928⟩,Z1616,(R u112 Z2413 112),Z3333⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3789,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1178,Z4164,Z1178,Z1178⟩,Z1849,Z2682⟩,⟨⟨Z522,Z3934,Z522,Z522⟩,Z1389,(R u121 Z2098 121),Z2841⟩,⟨⟨(R u71 Z729 71),Z4013,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1528,Z2265,Z3200⟩,⟨⟨Z976,Z4085,Z976,Z976⟩,Z1638,(R u112 Z2465 112),Z3417⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3861,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1255 121),(R Z1900 u69 69),Z2730⟩,⟨⟨Z568,Z3953,Z568,Z568⟩,Z1413,Z2161,Z2882⟩,⟨⟨(R u65 Z824 65),Z4033,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1561,(R Z2325 u125 125),Z3247⟩,⟨⟨Z1022,Z4102,Z1022,Z1022⟩,Z1695,(R u121 Z2525 121),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3623,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1079,Z4126,Z1079,Z1079⟩,Z1775,(R Z2641 u123 123)⟩,⟨⟨Z421,Z3902,Z421,Z421⟩,(R Z1321 u122 122),(R u7 Z1962 7),Z2782⟩,⟨⟨(R Z627 u69 69),Z3975,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1468,(R Z2217 u123 123),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z898,Z4054,Z898,Z898⟩,Z1585,Z2374,Z3305⟩⟩,⟨⟨⟨Z161,Z3722,Z161,Z161⟩,⟨(R u71 Z1142 71),(R Z4152 u114 114),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1828,Z2659⟩,⟨⟨Z478,Z3919,Z478,Z478⟩,Z1375,Z2011,Z2813⟩,⟨⟨(R u70 Z677 70),Z3995,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1512,Z2252,Z3096⟩,⟨⟨Z935,Z4072,Z935,Z935⟩,Z1620,(R u112 Z2418 112),Z3341⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3806,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1200,Z1860,Z2692⟩,⟨⟨Z534,Z3938,Z534,Z534⟩,Z1394,(R u121 Z2106 121),Z2846⟩,⟨⟨Z745,Z4019,Z745,Z745⟩,Z1532,Z2269,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z990,Z4089,Z990,Z990⟩,(R (R Z1661 u41 41) u49 49),(R u112 Z2469 112),Z3436⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3866,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1261 121),Z1905,Z2745⟩,⟨⟨Z578,Z3957,Z578,Z578⟩,Z1417,(R Z2168 u122 122),Z2887⟩,⟨⟨(R u65 Z834 65),Z4037,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1565,Z2329,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z1034,Z4107,Z1034,Z1034⟩,Z1724,(R u121 Z2532 121),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1043,Z4112,Z1043,Z1043⟩,(R Z1744 u114 114),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3880,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1298,(R u70 Z1938 70),(R Z2752 u125 125)⟩,⟨⟨Z590,Z3962,Z590,Z590⟩,Z1423,(R (R Z2193 u41 41) u59 59),Z2897⟩,⟨⟨Z858,Z4043,Z858,Z858⟩,Z1571,Z2360,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3656,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1095 70),Z4131,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1784,Z2647⟩,⟨⟨Z454,Z3907,Z454,Z454⟩,(R Z1347 u59 59),(R u71 Z1988 71),Z2794⟩,⟨⟨Z633,Z3980,Z633,Z633⟩,(R Z1480 u125 125),Z2223,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z905,Z4060,Z905,Z905⟩,Z1608,Z2398,Z3317⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3756,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u71 Z1153 71),Z4157,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1839,Z2664⟩,⟨⟨Z495,Z3927,Z495,Z495⟩,Z1381,(R u112 Z2048 112),Z2824⟩,⟨⟨(R u71 Z714 71),Z4003,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1518,Z2257,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z947,Z4077,Z947,Z947⟩,Z1626,Z2424,Z3382⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3829,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1212,Z1880,(R Z2697 u114 114)⟩,⟨⟨Z553,Z3945,Z553,Z553⟩,Z1404,Z2145,Z2854⟩,⟨⟨(R u112 Z775 112),Z4026,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1541,(R (R Z2299 u41 41) u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z1000,(R Z4095 u114 114),Z1000,Z1000⟩,(R u65 Z1679 65),(R u112 Z2480 112),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3593,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1053 u69 69),Z4117,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1748,Z2623⟩,⟨⟨(R u65 Z403 65),Z3884,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1307,(R u70 Z1946 70),Z2756⟩,⟨⟨Z610,Z3968,Z610,Z610⟩,(R (R Z1451 u25 25) u61 61),Z2197,Z2906⟩,⟨⟨Z873,Z4047,Z873,Z873⟩,Z1576,Z2365,Z3297⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1102 70),Z4137,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1795,Z2651⟩,⟨⟨Z463,Z3912,Z463,Z463⟩,Z1356,(R u71 Z1997 71),(R Z2804 u114 114)⟩,⟨⟨(R u70 Z664 70),Z3985,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1484,Z2232,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z919,Z4064,Z919,Z919⟩,(R Z1613 u64 64),(R u112 Z2410 112),Z3321⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3778,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1167,Z4161,Z1167,Z1167⟩,Z1846,Z2679⟩,⟨⟨Z516,Z3931,Z516,Z516⟩,Z1385,Z2060,Z2836⟩,⟨⟨(R u71 Z723 71),Z4010,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1523,(R u112 Z2262 112),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z973,Z4081,Z973,Z973⟩,Z1635,(R u112 Z2462 112),Z3390⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3858,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1249 121),Z1890,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z564,Z3949,Z564,Z564⟩,Z1410,Z2152,Z2859⟩,⟨⟨Z792,Z4030,Z792,Z792⟩,Z1549,Z2315,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z1004,Z4099,Z1004,Z1004⟩,(R u65 Z1685 65),(R u112 Z2485 112),Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3616,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u6 Z1065 6),Z4121,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1763,Z2630⟩,⟨⟨(R u65 Z411 65),Z3898,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1318 u122 122),(R u70 Z1951 70),Z2764⟩,⟨⟨Z619,Z3972,Z619,Z619⟩,Z1460,Z2203,(R u121 Z2942 121)⟩,⟨⟨(R Z895 u114 114),Z4051,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1582,(R u112 Z2369 112),(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3716,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1122 7),(R Z4149 u114 114),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1820,Z2655⟩,⟨⟨Z473,Z3916,Z473,Z473⟩,(R Z1372 u123 123),(R u71 Z2003 71),Z2808⟩,⟨⟨(R u70 Z673 70),Z3991,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1509,Z2243,(R u58 Z3068 58)⟩,⟨⟨Z929,Z4068,Z929,Z929⟩,Z1617,(R u112 Z2414 112),Z3335⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3791,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1181,Z4165,Z1181,Z1181⟩,Z1850,Z2683⟩,⟨⟨Z525,Z3935,Z525,Z525⟩,Z1390,(R u121 Z2100 121),Z2843⟩,⟨⟨(R u71 Z730 71),Z4015,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1529,(R u112 Z2266 112),Z3204⟩,⟨⟨Z977,Z4086,Z977,Z977⟩,Z1639,(R u112 Z2466 112),Z3422⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3862,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1257 121),(R Z1901 u69 69),Z2733⟩,⟨⟨Z569,Z3954,Z569,Z569⟩,Z1414,(R Z2164 u122 122),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z828 65),Z4034,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1562,(R Z2326 u125 125),Z3257⟩,⟨⟨(R Z1025 u5 5),Z4103,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1696,(R u121 Z2528 121),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3642,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1086 70),Z4127,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1777,(R Z2642 u123 123)⟩,⟨⟨Z437,Z3903,Z437,Z437⟩,Z1322,(R u7 Z1971 7),Z2783⟩,⟨⟨(R Z628 u69 69),Z3976,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1476 u125 125),(R Z2219 u123 123),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z899,(R Z4056 u114 114),Z899,Z899⟩,Z1586,Z2380,(R u112 Z3306 112)⟩⟩,⟨⟨⟨Z187,Z3724,Z187,Z187⟩,⟨(R u71 Z1144 71),Z4153,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1829,Z2660⟩,⟨⟨Z480,Z3920,Z480,Z480⟩,Z1376,(R Z2033 u48 48),Z2814⟩,⟨⟨(R u70 Z679 70),Z3997,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1513,Z2253,Z3097⟩,⟨⟨Z937,Z4073,Z937,Z937⟩,Z1621,Z2419,Z3372⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3823,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1202,Z1866,Z2693⟩,⟨⟨Z537,Z3939,Z537,Z537⟩,Z1395,(R u121 Z2107 121),Z2847⟩,⟨⟨Z751,Z4020,Z751,Z751⟩,Z1533,Z2276,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z993,Z4090,Z993,Z993⟩,(R u65 Z1670 65),(R u112 Z2471 112),Z3437⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3868,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1263,(R u6 Z1909 6),(R Z2747 u125 125)⟩,⟨⟨Z579,Z3958,Z579,Z579⟩,Z1419,(R Z2169 u122 122),Z2889⟩,⟨⟨(R u65 Z837 65),Z4038,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1566,(R u112 Z2356 112),(R Z3262 u123 123)⟩,⟨⟨Z1035,Z4108,Z1035,Z1035⟩,Z1730,(R Z2537 u114 114),Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1045,Z4113,Z1045,Z1045⟩,(R Z1745 u114 114),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u65 Z396 65),Z3881,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1301,(R u70 Z1940 70),Z2753⟩,⟨⟨Z593,(R Z3965 u114 114),Z593,Z593⟩,Z1426,(R (R Z2194 u41 41) u59 59),Z2902⟩,⟨⟨Z860,Z4044,Z860,Z860⟩,Z1572,Z2361,Z3294⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3658,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1097 70),(R Z4133 u114 114),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1786,Z2648⟩,⟨⟨Z457,Z3908,Z457,Z457⟩,Z1350,(R u71 Z1991 71),(R Z2800 u114 114)⟩,⟨⟨(R u6 Z647 6),Z3981,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1481,Z2225,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z907,Z4061,Z907,Z907⟩,(R Z1609 u64 64),Z2399,Z3318⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3763,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1155 71),Z4158,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1840,Z2665⟩,⟨⟨Z503,Z3928,Z503,Z503⟩,Z1382,Z2049,Z2833⟩,⟨⟨(R u71 Z717 71),Z4005,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1519,Z2259,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z949,Z4078,Z949,Z949⟩,Z1628,Z2425,Z3384⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3830,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1213,Z1883,(R Z2699 u114 114)⟩,⟨⟨Z556,Z3946,Z556,Z556⟩,Z1405,Z2147,Z2855⟩,⟨⟨(R u112 Z778 112),Z4027,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1543,(R (R Z2302 u41 41) u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z1001,Z4096,Z1001,Z1001⟩,(R u65 Z1681 65),(R u112 Z2482 112),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1054 u69 69),Z4118,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1751,Z2624⟩,⟨⟨(R u65 Z405 65),Z3885,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1309,(R u70 Z1947 70),Z2757⟩,⟨⟨Z612,Z3969,Z612,Z612⟩,(R (R Z1454 u25 25) u61 61),Z2198,Z2907⟩,⟨⟨Z876,Z4048,Z876,Z876⟩,Z1578,(R u112 Z2366 112),(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1103 70),Z4138,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1797,Z2652⟩,⟨⟨Z466,Z3913,Z466,Z466⟩,Z1365,(R u71 Z1999 71),(R Z2805 u114 114)⟩,⟨⟨(R u70 Z667 70),Z3986,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1485,Z2233,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z925,Z4065,Z925,Z925⟩,Z1614,(R u112 Z2411 112),Z3323⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3784,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1172,Z4162,Z1172,Z1172⟩,Z1847,Z2680⟩,⟨⟨Z519,Z3932,Z519,Z519⟩,Z1386,(R u121 Z2093 121),Z2837⟩,⟨⟨(R u71 Z726 71),Z4011,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1525,Z2263,Z3198⟩,⟨⟨Z974,(R Z4083 u114 114),Z974,Z974⟩,Z1636,(R u112 Z2463 112),Z3405⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3859,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1251 121),Z1892,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z565,Z3950,Z565,Z565⟩,Z1411,Z2156,(R Z2880 u64 64)⟩,⟨⟨(R u1 Z804 1),Z4031,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1550,Z2317,Z3245⟩,⟨⟨Z1013,Z4100,Z1013,Z1013⟩,Z1687,(R u112 Z2486 112),Z3512⟩⟩⟩,⟨⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨(R u6 Z1069 6),Z4122,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1768,Z2632⟩,⟨⟨(R u65 Z412 65),Z3899,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1319 u122 122),Z1952,Z2765⟩,⟨⟨Z622,Z3973,Z622,Z622⟩,Z1462,Z2209,(R u121 Z2943 121)⟩,⟨⟨(R Z896 u114 114),Z4052,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1583,(R u112 Z2371 112),Z3303⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3719,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1132,(R Z4150 u114 114),Z1132,Z1132⟩,Z1823,Z2657⟩,⟨⟨Z474,Z3917,Z474,Z474⟩,(R Z1373 u123 123),(R u71 Z2004 71),Z2809⟩,⟨⟨(R u70 Z674 70),Z3993,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1510,(R u112 Z2250 112),(R (R Z3077 u59 59) u64 64)⟩,⟨⟨Z931,(R Z4070 u114 114),Z931,Z931⟩,Z1618,(R u112 Z2415 112),Z3337⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3792,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1191,Z4166,Z1191,Z1191⟩,Z1851,Z2690⟩,⟨⟨Z526,Z3936,Z526,Z526⟩,Z1392,(R u121 Z2102 121),Z2844⟩,⟨⟨(R u71 Z732 71),Z4016,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1530,(R u112 Z2267 112),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z978,Z4087,Z978,Z978⟩,Z1640,(R u112 Z2467 112),Z3432⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3863,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1258 121),(R Z1902 u69 69),Z2736⟩,⟨⟨Z575,Z3955,Z575,Z575⟩,Z1415,(R Z2166 u122 122),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z830 65),Z4035,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1563,(R Z2327 u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z1031,Z4104,Z1031,Z1031⟩,Z1707,(R u121 Z2529 121),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3644,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1089 70),Z4128,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1778,(R Z2644 u123 123)⟩,⟨⟨Z446,Z3904,Z446,Z446⟩,(R (R Z1344 u25 25) u59 59),(R u7 Z1973 7),Z2787⟩,⟨⟨(R Z630 u69 69),Z3977,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1477 u125 125),(R Z2220 u123 123),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z900,Z4057,Z900,Z900⟩,Z1587,Z2382,(R u112 Z3307 112)⟩⟩,⟨⟨⟨Z188,Z3735,Z188,Z188⟩,⟨(R u71 Z1148 71),Z4154,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1831,Z2661⟩,⟨⟨Z481,Z3922,Z481,Z481⟩,Z1377,Z2040,Z2815⟩,⟨⟨Z682,Z3998,Z682,Z682⟩,Z1514,(R u112 Z2254 112),Z3098⟩,⟨⟨Z939,Z4074,Z939,Z939⟩,Z1622,Z2420,Z3373⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3826,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1204,Z1869,(R Z2694 u114 114)⟩,⟨⟨Z545,Z3942,Z545,Z545⟩,Z1399,(R u121 Z2109 121),Z2849⟩,⟨⟨Z768,Z4021,Z768,Z768⟩,Z1534,Z2285,(R Z3210 u122 122)⟩,⟨⟨Z995,Z4091,Z995,Z995⟩,(R u65 Z1673 65),(R u112 Z2474 112),Z3439⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3873,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1269,(R u6 Z1914 6),(R Z2748 u125 125)⟩,⟨⟨Z580,Z3959,Z580,Z580⟩,Z1420,Z2170,Z2890⟩,⟨⟨Z840,Z4039,Z840,Z840⟩,Z1567,(R u112 Z2357 112),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z1037,Z4109,Z1037,Z1037⟩,Z1741,(R Z2564 u49 49),Z3574⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
